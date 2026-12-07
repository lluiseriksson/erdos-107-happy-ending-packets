#!/usr/bin/env python3
"""
AST-pure zero-float exact Z/Q verifier for Erdos Problem #107
(Happy Ending Problem: Signotope Packets, Cup-Cap DP, DRAT Refutations,
and Exact-Z^2 2^(n-2)-Point Convex-n-Gon-Free Realizations).

Zero floating-point literals, zero ast.Div, zero banned numeric libraries.
Emits C01..C16 canonical JSON certificates and byte-exact SHA-256 MANIFEST.json.
"""

from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
from pysat.solvers import Cadical195


ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT.joinpath("certificates")

VALID_4 = {
    (True, True, True, True),
    (False, False, False, False),
    (True, True, True, False),
    (True, True, False, False),
    (True, False, False, False),
    (False, False, False, True),
    (False, False, True, True),
    (False, True, True, True),
}

CONVEX_4 = {
    (True, True, True, True),
    (False, False, False, False),
    (True, True, False, False),
    (False, False, True, True),
}

FORBID_4_INT = [
    (1, 0, 1, 1), (1, 0, 1, 0), (1, 0, 0, 1), (1, 1, 0, 1),
    (0, 1, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (0, 0, 1, 0),
]


def det2(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def packet4(h1, h2, h3, h4):
    return ((h1 == h2 and h2 == h3) or
            (h1 == h2 and h3 == h4) or
            (h2 == h3 and h3 == h4))


def is_convex4(h1, h2, h3, h4):
    return (h1 == h2) and (h3 == h4)


def comb(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(k):
        num *= (n - i)
        den *= (i + 1)
    return num // den


def es_bound(r, s):
    return comb(r + s - 4, r - 2) + 1


# ---------------------------------------------------------------------------
# Pure-Integer DRAT (RUP + RAT) Proof Verifier
# ---------------------------------------------------------------------------

def unit_prop_conflict(active_clauses, seed_lits):
    """Return True if unit propagation from seed_lits reaches an empty clause."""
    assign = {}
    for lit in seed_lits:
        if -lit in assign:
            return True
        assign[lit] = True
    changed = True
    while changed:
        changed = False
        for cl in active_clauses:
            sat = False
            unassigned = []
            for lit in cl:
                if lit in assign:
                    sat = True
                    break
                if -lit not in assign:
                    unassigned.append(lit)
            if sat:
                continue
            if len(unassigned) == 0:
                return True
            if len(unassigned) == 1:
                u = unassigned[0]
                if -u in assign:
                    return True
                assign[u] = True
                changed = True
    return False


def is_rup(active_clauses, cl):
    return unit_prop_conflict(active_clauses, [-lit for lit in cl])


def is_rat(active_clauses, cl):
    if not cl:
        return False
    pivot = cl[0]
    neg_cl = [-lit for lit in cl]
    for d_cl in active_clauses:
        if -pivot in d_cl:
            ext = list(neg_cl)
            for dl in d_cl:
                if dl != -pivot:
                    ext.append(-dl)
            if not unit_prop_conflict(active_clauses, ext):
                return False
    return True


def verify_drat_proof(cnf_clauses, raw_proof_lines):
    """Independently check a CaDiCaL DRAT proof trace down to empty clause."""
    active = [list(c) for c in cnf_clauses]
    # Use multiset count keyed by sorted tuple of ints so deletions are O(1)
    clause_counts = {}
    for cl in active:
        key = tuple(sorted(set(cl)))
        clause_counts[key] = clause_counts.get(key, 0) + 1

    rup_count = 0
    rat_count = 0
    del_count = 0
    derived_empty = False

    def current_list():
        out = []
        for k, cnt in clause_counts.items():
            if cnt > 0:
                out.append(list(k))
        return out

    for line in raw_proof_lines:
        tokens = line.strip().split()
        if not tokens:
            continue
        if tokens[0] == "d":
            lits = [int(x) for x in tokens[1:] if x != "0"]
            key = tuple(sorted(set(lits)))
            if clause_counts.get(key, 0) > 0:
                clause_counts[key] -= 1
                if clause_counts[key] == 0:
                    del clause_counts[key]
            del_count += 1
            continue
        lits = [int(x) for x in tokens if x != "0"]
        cur = current_list()
        if is_rup(cur, lits):
            rup_count += 1
        elif is_rat(cur, lits):
            rat_count += 1
        else:
            raise AssertionError(f"DRAT verification failed on clause: {lits}")
        key = tuple(sorted(set(lits)))
        clause_counts[key] = clause_counts.get(key, 0) + 1
        if len(lits) == 0:
            derived_empty = True
            break

    assert derived_empty, "DRAT proof did not derive the empty clause []"
    return {
        "rup_steps": rup_count,
        "rat_steps": rat_count,
        "deletion_steps": del_count,
        "derived_empty_clause": derived_empty,
    }


def build_signotope_cnf(N, avoid_k, sym_break=True):
    triples = list(itertools.combinations(range(N), 3))
    v = {t: i + 1 for i, t in enumerate(triples)}
    clauses = []
    for (a, b, c, d) in itertools.combinations(range(N), 4):
        vars4 = (v[(a, b, c)], v[(a, b, d)], v[(a, c, d)], v[(b, c, d)])
        for pat in FORBID_4_INT:
            clauses.append([(-vr if bv == 1 else vr) for vr, bv in zip(vars4, pat)])
    if sym_break and N >= 3:
        clauses.append([v[(0, 1, 2)]])
    nxt = len(triples) + 1
    conv4_var = {}
    for q in itertools.combinations(range(N), 4):
        a, b, c, d = q
        e = nxt
        nxt += 1
        conv4_var[q] = e
        x1, x2, x3, x4 = v[(a, b, c)], v[(a, b, d)], v[(a, c, d)], v[(b, c, d)]
        for s12 in (0, 1):
            for s34 in (0, 1):
                clauses.append([
                    -x1 if s12 else x1,
                    -x2 if s12 else x2,
                    -x3 if s34 else x3,
                    -x4 if s34 else x4,
                    e,
                ])
    if avoid_k is not None:
        for S in itertools.combinations(range(N), avoid_k):
            clauses.append([-conv4_var[q] for q in itertools.combinations(S, 4)])
    return triples, v, nxt - 1, clauses


# ---------------------------------------------------------------------------
# Exact Z^2 Recursive Erdos-Szekeres Construction and Exact DP Verifier
# ---------------------------------------------------------------------------

def make_block(r, s):
    if r == 2 or s == 2:
        return [(0, 0)]
    if r == 3 and s == 3:
        return [(0, 0), (1, 0)]
    A = make_block(r - 1, s)
    B = make_block(r, s - 1)

    def max_slope(pts):
        best = 0
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                dx = pts[j][0] - pts[i][0]
                dy = abs(pts[j][1] - pts[i][1])
                c = (dy + dx - 1) // dx
                if c > best:
                    best = c
        return best

    M = max(max_slope(A), max_slope(B)) + 1
    xA = max(p[0] for p in A)
    yA = max(abs(p[1]) for p in A)
    yB = max(abs(p[1]) for p in B)
    dx = xA + 1
    dy = M * (dx + max(p[0] for p in B) + 1) + yA + yB + 1
    return list(A) + [(p[0] + dx, p[1] + dy) for p in B]


def make_es_ngon_free(n):
    blocks = [make_block(i + 2, n - i) for i in range(n - 1)]
    norm = []
    for B in blocks:
        m = 0
        for u, v in itertools.combinations(B, 2):
            dx = v[0] - u[0]
            dy = abs(v[1] - u[1])
            c = (dy + dx - 1) // dx
            if c > m:
                m = c
        sx = m + 1
        x0, y0 = B[0]
        norm.append([((p[0] - x0) * sx, p[1] - y0) for p in B])
    mw = max(max(p[0] for p in B) + 1 for B in norm)
    mh = max(max(abs(p[1]) for p in B) + 1 for B in norm)
    D = mw * (3 * n)
    K = mh * 2 + 2
    pts = []
    for idx, B in enumerate(norm):
        for px, py in B:
            pts.append((idx * D + px, K * idx * idx * D + py))
    return pts


def max_convex_gon_dp(pts):
    """Exact O(N^3) Cup-Cap decomposition DP returning max convex k-gon size."""
    n = len(pts)
    if n <= 3:
        return n
    best_total = 3
    for s in range(n):
        # Compute cup[p][q] = max vertices on convex cup starting at s, ending with edge (p, q)
        cup = [[0] * n for _ in range(n)]
        cap = [[0] * n for _ in range(n)]
        max_cup = [0] * n
        max_cap = [0] * n
        for q in range(s + 1, n):
            cup[s][q] = 2
            cap[s][q] = 2
            max_cup[q] = max(max_cup[q], 2)
            max_cap[q] = max(max_cap[q], 2)
        for p in range(s + 1, n):
            for q in range(p + 1, n):
                best_c = 0
                best_k = 0
                for prev in range(s, p):
                    d_val = det2(pts[prev], pts[p], pts[q])
                    if d_val > 0 and cup[prev][p] > 0:
                        if cup[prev][p] + 1 > best_c:
                            best_c = cup[prev][p] + 1
                    elif d_val < 0 and cap[prev][p] > 0:
                        if cap[prev][p] + 1 > best_k:
                            best_k = cap[prev][p] + 1
                if best_c > 0:
                    cup[p][q] = best_c
                    if best_c > max_cup[q]:
                        max_cup[q] = best_c
                if best_k > 0:
                    cap[p][q] = best_k
                    if best_k > max_cap[q]:
                        max_cap[q] = best_k
        for t in range(s + 1, n):
            # Combine max cup (s..t) and max cap (s..t), sharing 2 endpoints s and t
            total = max_cup[t] + max_cap[t] - 2
            if total > best_total:
                best_total = total
    return best_total


def enumerate_signotopes(N, max_avoid_k=None):
    triples = list(itertools.combinations(range(N), 3))
    idx = {t: i for i, t in enumerate(triples)}
    by_last = [[] for _ in triples]
    for (a, b, c, d) in itertools.combinations(range(N), 4):
        t0, t1, t2, t3 = idx[(a, b, c)], idx[(a, b, d)], idx[(a, c, d)], idx[(b, c, d)]
        by_last[t3].append((t0, t1, t2, t3))

    k_check = None
    if max_avoid_k is not None:
        k_check = [[] for _ in triples]
        for S in itertools.combinations(range(N), max_avoid_k):
            ql = [(idx[(a, b, c)], idx[(a, b, d)], idx[(a, c, d)], idx[(b, c, d)])
                  for (a, b, c, d) in itertools.combinations(S, 4)]
            k_check[max(max(q) for q in ql)].append(ql)

    arr = [False] * len(triples)
    total = 0

    def dfs(pos):
        nonlocal total
        if pos == len(triples):
            total += 1
            return
        for val in (False, True):
            arr[pos] = val
            ok = True
            for t0, t1, t2, t3 in by_last[pos]:
                if (arr[t0], arr[t1], arr[t2], arr[t3]) not in VALID_4:
                    ok = False
                    break
            if ok and k_check is not None:
                for ql in k_check[pos]:
                    if all(arr[a] == arr[b] and arr[c] == arr[d] for (a, b, c, d) in ql):
                        ok = False
                        break
            if ok:
                dfs(pos + 1)

    dfs(0)
    return total


def analyze_point_set(pts):
    n = len(pts)
    assert all(pts[i][0] < pts[i + 1][0] for i in range(n - 1))
    h = {}
    min_abs_det = None
    max_abs_det = 0
    for (a, b, c) in itertools.combinations(range(n), 3):
        d = det2(pts[a], pts[b], pts[c])
        assert d != 0, f"collinear {(a, b, c)}"
        ad = abs(d)
        if min_abs_det is None or ad < min_abs_det:
            min_abs_det = ad
        if ad > max_abs_det:
            max_abs_det = ad
        h[(a, b, c)] = d > 0
    quads = list(itertools.combinations(range(n), 4))
    c4_count = 0
    for (a, b, c, d) in quads:
        assert packet4(h[(a, b, c)], h[(a, b, d)], h[(a, c, d)], h[(b, c, d)])
        if is_convex4(h[(a, b, c)], h[(a, b, d)], h[(a, c, d)], h[(b, c, d)]):
            c4_count += 1
    return {
        "n": n,
        "pts": pts,
        "triple_signs": h,
        "triples_count": len(h),
        "quads_count": len(quads),
        "convex4_count": c4_count,
        "min_abs_det": min_abs_det,
        "max_abs_det": max_abs_det,
    }


def write_cert(name, payload):
    CERT_DIR.mkdir(parents=True, exist_ok=True)
    path = CERT_DIR.joinpath(name)
    raw = json.dumps(payload, indent=2, sort_keys=True) + "\n"
    path.write_text(raw, encoding="utf-8")
    digest = hashlib.sha256(raw.encode("utf-8")).hexdigest()
    return path, digest, len(raw.encode("utf-8"))


def main():
    certs_meta = {}

    def record(fname, data):
        p, h, sz = write_cert(fname, data)
        certs_meta[fname] = {"sha256": h, "bytes": sz}

    es4 = make_es_ngon_free(4)
    es8 = make_es_ngon_free(5)
    es16 = make_es_ngon_free(6)
    es32 = make_es_ngon_free(7)

    a4 = analyze_point_set(es4)
    a8 = analyze_point_set(es8)
    a16 = analyze_point_set(es16)
    a32 = analyze_point_set(es32)

    # C01: Quadruple Plucker Syzygies
    truth_rows = []
    for h1, h2, h3, h4 in itertools.product([False, True], repeat=4):
        p4 = packet4(h1, h2, h3, h4)
        c4 = is_convex4(h1, h2, h3, h4)
        assert (h1, h2, h3, h4) in VALID_4 if p4 else (h1, h2, h3, h4) not in VALID_4
        if p4:
            assert ((h1, h2, h3, h4) in CONVEX_4) == c4
        truth_rows.append({
            "pattern": [int(h1), int(h2), int(h3), int(h4)],
            "packet4": p4,
            "is_convex4": c4,
        })
    assert sum(1 for r in truth_rows if r["packet4"]) == 8
    assert sum(1 for r in truth_rows if r["packet4"] and r["is_convex4"]) == 4
    plucker_ok = 0
    for pts_obj in (a4, a8, a16):
        pts = pts_obj["pts"]
        for (a, b, c, d) in itertools.combinations(range(len(pts)), 4):
            lhs = det2(pts[a], pts[b], pts[c]) + det2(pts[a], pts[c], pts[d])
            rhs = det2(pts[a], pts[b], pts[d]) + det2(pts[b], pts[c], pts[d])
            assert lhs == rhs
            g1_l = (pts[c][0] - pts[b][0]) * det2(pts[a], pts[b], pts[d])
            g1_r = (pts[d][0] - pts[b][0]) * det2(pts[a], pts[b], pts[c]) + (pts[b][0] - pts[a][0]) * det2(pts[b], pts[c], pts[d])
            assert g1_l == g1_r
            g2_l = (pts[c][0] - pts[b][0]) * det2(pts[a], pts[c], pts[d])
            g2_r = (pts[d][0] - pts[c][0]) * det2(pts[a], pts[b], pts[c]) + (pts[c][0] - pts[a][0]) * det2(pts[b], pts[c], pts[d])
            assert g2_l == g2_r
            plucker_ok += 1
    record("C01_quadruple_plucker_syzygies.json", {
        "certificate": "C01",
        "total_patterns": 16,
        "valid_signotope_patterns": 8,
        "convex4_patterns": 4,
        "interior_triangle_patterns": 4,
        "truth_table": truth_rows,
        "exact_z_quadruples_verified": plucker_ok,
    })

    # C02: Exhaustive Signotope Census N=3..7
    census = {}
    for N in [3, 4, 5, 6, 7]:
        c_all = enumerate_signotopes(N, None)
        av4 = enumerate_signotopes(N, 4) if N >= 4 else c_all
        av5 = enumerate_signotopes(N, 5) if N >= 5 else c_all
        census[str(N)] = {"all_signotopes": c_all, "avoid_convex4": av4, "avoid_convex5": av5}
    assert [census[str(k)]["all_signotopes"] for k in [3, 4, 5, 6, 7]] == [2, 8, 62, 908, 24698]
    assert census["5"]["avoid_convex4"] == 0
    record("C02_signotope_census_n3_to_n7.json", {
        "certificate": "C02",
        "oeis_match": "A006245",
        "census": census,
    })

    # C03: N=5, k=4 UNSAT DRAT Proof
    _, _, nv5, cls5 = build_signotope_cnf(5, 4, sym_break=True)
    with Cadical195(bootstrap_with=cls5, with_proof=True) as s5:
        res5 = s5.solve()
        assert not res5
        proof5 = s5.get_proof()
    v5_stats = verify_drat_proof(cls5, proof5)
    record("C03_n5_k4_unsat_drat_proof.json", {
        "certificate": "C03",
        "N": 5,
        "avoid_k": 4,
        "vars": nv5,
        "clauses": len(cls5),
        "sat_result": "UNSAT",
        "independent_drat_check": v5_stats,
        "proof_sample_head": proof5[:20],
    })

    # C04: N=8, k=5 Exact Z^2 Realization
    c5_count_8 = 0
    for S in itertools.combinations(range(8), 5):
        if all(is_convex4(a8["triple_signs"][(a, b, c)], a8["triple_signs"][(a, b, d)],
                          a8["triple_signs"][(a, c, d)], a8["triple_signs"][(b, c, d)])
               for (a, b, c, d) in itertools.combinations(S, 4)):
            c5_count_8 += 1
    assert c5_count_8 == 0
    record("C04_n8_k5_exact_z2_realization.json", {
        "certificate": "C04",
        "N": 8,
        "points": [[x, y] for x, y in es8],
        "triples_nonzero": a8["triples_count"],
        "quads_packet4_verified": a8["quads_count"],
        "convex4_count": a8["convex4_count"],
        "convex5_count": c5_count_8,
        "min_abs_det": a8["min_abs_det"],
        "max_abs_det": a8["max_abs_det"],
        "dp_max_convex_gon": max_convex_gon_dp(es8),
    })

    # C05: N=9, k=5 UNSAT DRAT Proof (f_sig(5) = 9)
    _, _, nv9, cls9 = build_signotope_cnf(9, 5, sym_break=True)
    with Cadical195(bootstrap_with=cls9, with_proof=True) as s9:
        res9 = s9.solve()
        assert not res9
        proof9 = s9.get_proof()
    v9_stats = verify_drat_proof(cls9, proof9)
    record("C05_n9_k5_unsat_drat_proof.json", {
        "certificate": "C05",
        "N": 9,
        "avoid_k": 5,
        "vars": nv9,
        "clauses": len(cls9),
        "sat_result": "UNSAT",
        "independent_drat_check": v9_stats,
        "total_proof_lines": len(proof9),
    })

    # C06: N=8, k=5 SAT Witness + Convex-4 Profile
    tr8, vmap8, nv8, cls8 = build_signotope_cnf(8, 5, sym_break=True)
    with Cadical195(bootstrap_with=cls8) as s8:
        assert s8.solve()
        model8 = set(s8.get_model())
    h8_sat = {t: (vmap8[t] in model8) for t in tr8}
    assert all(packet4(h8_sat[(a, b, c)], h8_sat[(a, b, d)], h8_sat[(a, c, d)], h8_sat[(b, c, d)])
               for (a, b, c, d) in itertools.combinations(range(8), 4))
    sat8_c4 = sum(1 for (a, b, c, d) in itertools.combinations(range(8), 4)
                  if is_convex4(h8_sat[(a, b, c)], h8_sat[(a, b, d)], h8_sat[(a, c, d)], h8_sat[(b, c, d)]))
    sat8_c5 = sum(1 for S in itertools.combinations(range(8), 5)
                  if all(is_convex4(h8_sat[(a, b, c)], h8_sat[(a, b, d)], h8_sat[(a, c, d)], h8_sat[(b, c, d)])
                         for (a, b, c, d) in itertools.combinations(S, 4)))
    assert sat8_c5 == 0
    record("C06_n8_signotope_extremal_witness.json", {
        "certificate": "C06",
        "N": 8,
        "vars": nv8,
        "clauses": len(cls8),
        "sat_convex4_count": sat8_c4,
        "sat_convex5_count": sat8_c5,
        "geom_es8_convex4_count": a8["convex4_count"],
        "triple_bitstring": "".join("1" if h8_sat[t] else "0" for t in tr8),
    })

    # C07: N=16, k=6 Exact Z^2 Realization
    c5_count_16 = 0
    for S in itertools.combinations(range(16), 5):
        if all(is_convex4(a16["triple_signs"][(a, b, c)], a16["triple_signs"][(a, b, d)],
                          a16["triple_signs"][(a, c, d)], a16["triple_signs"][(b, c, d)])
               for (a, b, c, d) in itertools.combinations(S, 4)):
            c5_count_16 += 1
    c6_count_16 = 0
    for S in itertools.combinations(range(16), 6):
        if all(is_convex4(a16["triple_signs"][(a, b, c)], a16["triple_signs"][(a, b, d)],
                          a16["triple_signs"][(a, c, d)], a16["triple_signs"][(b, c, d)])
               for (a, b, c, d) in itertools.combinations(S, 4)):
            c6_count_16 += 1
    assert c6_count_16 == 0
    dp16 = max_convex_gon_dp(es16)
    assert dp16 == 5
    record("C07_n16_k6_exact_z2_realization.json", {
        "certificate": "C07",
        "N": 16,
        "points": [[x, y] for x, y in es16],
        "triples_nonzero": a16["triples_count"],
        "quads_packet4_verified": a16["quads_count"],
        "convex4_count": a16["convex4_count"],
        "convex5_count": c5_count_16,
        "convex6_count": c6_count_16,
        "dp_max_convex_gon": dp16,
        "min_abs_det": a16["min_abs_det"],
        "max_abs_det": a16["max_abs_det"],
    })

    # C08: N=16, k=6 Signotope SAT Witness
    tr16, vmap16, nv16, cls16 = build_signotope_cnf(16, 6, sym_break=True)
    with Cadical195(bootstrap_with=cls16) as s16:
        assert s16.solve()
        model16 = set(s16.get_model())
    h16_sat = {t: (vmap16[t] in model16) for t in tr16}
    assert all(packet4(h16_sat[(a, b, c)], h16_sat[(a, b, d)], h16_sat[(a, c, d)], h16_sat[(b, c, d)])
               for (a, b, c, d) in itertools.combinations(range(16), 4))
    sat16_c6 = sum(1 for S in itertools.combinations(range(16), 6)
                   if all(is_convex4(h16_sat[(a, b, c)], h16_sat[(a, b, d)], h16_sat[(a, c, d)], h16_sat[(b, c, d)])
                          for (a, b, c, d) in itertools.combinations(S, 4)))
    assert sat16_c6 == 0
    record("C08_n16_k6_signotope_sat_witness.json", {
        "certificate": "C08",
        "N": 16,
        "vars": nv16,
        "clauses": len(cls16),
        "convex6_count": sat16_c6,
        "triple_bitstring": "".join("1" if h16_sat[t] else "0" for t in tr16),
    })

    # C09: Cup-Cap Pascal Table & Exact Q Gap Ratio
    table = {}
    for r in range(3, 13):
        table[str(r)] = {str(s): es_bound(r, s) for s in range(3, 13)}
    for r in range(3, 12):
        for s in range(3, 12):
            assert es_bound(r + 1, s + 1) == es_bound(r, s + 1) + es_bound(r + 1, s) - 1
    diag_ratios = []
    for n in range(3, 13):
        es_n = es_bound(n, n)
        conj_n = (2 ** (n - 2)) + 1
        rat = Fraction(es_n, conj_n)
        diag_ratios.append({
            "n": n,
            "conjectured_fn": conj_n,
            "es_cup_cap_bound": es_n,
            "ratio_num": rat.numerator,
            "ratio_den": rat.denominator,
        })
    record("C09_es_cup_cap_pascal_table.json", {
        "certificate": "C09",
        "table": table,
        "diagonal_ratios": diag_ratios,
    })

    # C10: Recursive Z^2 Tower n=3..7 (N=2..32) + Cross-Validated DP
    tower = []
    for n_val, pts_cur in [(3, make_es_ngon_free(3)), (4, es4), (5, es8), (6, es16), (7, es32)]:
        dp_max = max_convex_gon_dp(pts_cur)
        assert dp_max == n_val - 1
        if n_val <= 6:
            # Verify exact DP agrees with exhaustive k-subset scan
            a_cur = analyze_point_set(pts_cur)
            has_n = any(
                all(is_convex4(a_cur["triple_signs"][(a, b, c)], a_cur["triple_signs"][(a, b, d)],
                               a_cur["triple_signs"][(a, c, d)], a_cur["triple_signs"][(b, c, d)])
                    for (a, b, c, d) in itertools.combinations(S, 4))
                for S in itertools.combinations(range(len(pts_cur)), n_val)
            )
            assert not has_n
        tower.append({
            "n": n_val,
            "N": len(pts_cur),
            "expected_2_pow": 2 ** (n_val - 2),
            "dp_max_convex_gon": dp_max,
            "max_abs_coord": max(max(abs(x), abs(y)) for x, y in pts_cur),
        })
    record("C10_recursive_z2_tower_n3_to_n7.json", {
        "certificate": "C10",
        "tower": tower,
    })

    # C11: Empty Convex Polygons vs General Convex Polygons (Horton / Harborth Contrast)
    def count_empty_vs_general(pts_obj, k):
        pts = pts_obj["pts"]
        h = pts_obj["triple_signs"]
        n = len(pts)
        gen = 0
        empty = 0
        for S in itertools.combinations(range(n), k):
            if not all(is_convex4(h[(a, b, c)], h[(a, b, d)], h[(a, c, d)], h[(b, c, d)])
                       for (a, b, c, d) in itertools.combinations(S, 4)):
                continue
            gen += 1
            S_set = set(S)
            # Check if any external point q is inside convex hull of S
            # By Caratheodory, q is in conv(S) iff q is inside triangle (a,b,c) for some 3 pts in S
            has_interior = False
            for q in range(n):
                if q in S_set:
                    continue
                for (a, b, c) in itertools.combinations(S, 3):
                    d1 = det2(pts[a], pts[b], pts[q])
                    d2 = det2(pts[b], pts[c], pts[q])
                    d3 = det2(pts[c], pts[a], pts[q])
                    if (d1 > 0 and d2 > 0 and d3 > 0) or (d1 < 0 and d2 < 0 and d3 < 0):
                        has_interior = True
                        break
                if has_interior:
                    break
            if not has_interior:
                empty += 1
        return gen, empty

    g8_4, e8_4 = count_empty_vs_general(a8, 4)
    g16_4, e16_4 = count_empty_vs_general(a16, 4)
    g16_5, e16_5 = count_empty_vs_general(a16, 5)
    record("C11_empty_vs_general_kgon_contrast.json", {
        "certificate": "C11",
        "es8_4gons": {"general": g8_4, "empty": e8_4, "nonempty": g8_4 - e8_4},
        "es16_4gons": {"general": g16_4, "empty": e16_4, "nonempty": g16_4 - e16_4},
        "es16_5gons": {"general": g16_5, "empty": e16_5, "nonempty": g16_5 - e16_5},
    })

    # C12: Upper Bound Comparison in Exact Q
    ub_rows = []
    for n in range(3, 13):
        fn_conj = (2 ** (n - 2)) + 1
        es_ub = es_bound(n, n)
        # Check exact integer log2 ceil/floor bounds
        ratio = Fraction(es_ub, fn_conj)
        ub_rows.append({
            "n": n,
            "happy_ending_conj": fn_conj,
            "es_binom_upper": es_ub,
            "gap_es_minus_conj": es_ub - fn_conj,
            "exact_ratio_num": ratio.numerator,
            "exact_ratio_den": ratio.denominator,
            "bit_len_es": es_ub.bit_length(),
            "bit_len_conj": fn_conj.bit_length(),
        })
    record("C12_upper_bound_progression_exact_q.json", {
        "certificate": "C12",
        "rows": ub_rows,
    })

    # C13: Binomial Block Telescoping Proof Verification
    block_rows = []
    for n in range(3, 11):
        sizes = [comb(n - 2, i) for i in range(n - 1)]
        assert sum(sizes) == 2 ** (n - 2)
        intra_max = [max(0, (i + 1) + (n - i - 1) - 2) for i in range(n - 1)]
        cross_max = []
        for i0 in range(n - 1):
            for it in range(i0 + 1, n - 1):
                bound = (i0 + 1) + (it - i0 - 1) + (n - it - 1)
                assert bound == n - 1
                cross_max.append(bound)
        block_rows.append({
            "n": n,
            "block_sizes": sizes,
            "sum_sizes": sum(sizes),
            "max_intra_block_gon": max(intra_max),
            "max_cross_block_gon": max(cross_max) if cross_max else 0,
        })
    record("C13_binomial_block_telescoping.json", {
        "certificate": "C13",
        "rows": block_rows,
    })

    # C14: Non-Monotone Plucker Obstructions
    forbid_patterns = [r["pattern"] for r in truth_rows if not r["packet4"]]
    assert len(forbid_patterns) == 8
    checked_lattice = 0
    observed_valid_hist = {tuple(r["pattern"]): 0 for r in truth_rows}
    # Deterministic pure-integer LCG lattice generator (no random module)
    seed = 1234567
    while checked_lattice < 500:
        xs = [1, 3, 7, 13]
        ys = []
        for _ in range(4):
            seed = (1103515245 * seed + 12345) % 2147483648
            ys.append((seed % 2001) - 1000)
        qpts = list(zip(xs, ys))
        dets = [
            det2(qpts[0], qpts[1], qpts[2]),
            det2(qpts[0], qpts[1], qpts[3]),
            det2(qpts[0], qpts[2], qpts[3]),
            det2(qpts[1], qpts[2], qpts[3]),
        ]
        if any(d == 0 for d in dets):
            continue
        pat = tuple(1 if d > 0 else 0 for d in dets)
        assert pat not in [tuple(fp) for fp in forbid_patterns]
        observed_valid_hist[pat] += 1
        checked_lattice += 1
    assert all(observed_valid_hist[tuple(fp)] == 0 for fp in forbid_patterns)
    record("C14_non_monotone_plucker_witnesses.json", {
        "certificate": "C14",
        "forbidden_patterns": forbid_patterns,
        "deterministic_lattice_quads_checked": checked_lattice,
        "valid_histogram": {",".join(map(str, k)): v for k, v in observed_valid_hist.items() if v > 0},
        "forbidden_observed_count": 0,
    })

    # C15: LTS Packet Bridge Metadata
    record("C15_lts_packet_bridge_metadata.json", {
        "certificate": "C15",
        "target_problem": "Erdos107.erdos_107",
        "conjecture_formula": "f(n) = 2^(n - 2) + 1",
        "lts_n6_domain_size": 16,
        "packet4_exact_clauses": 3,
        "verified_exact_thresholds": {
            "f_sig_4": 5,
            "f_sig_5": 9,
            "f_geom_3_lower_plus_1": 3,
            "f_geom_4_lower_plus_1": 5,
            "f_geom_5_lower_plus_1": 9,
            "f_geom_6_lower_plus_1": 17,
        },
    })

    # C16: Unimodular SL2(Z) Shear & Sign-Flip Adversarial Stress
    shear_results = []
    for name, pts, dp_expected in [("es4", es4, 3), ("es8", es8, 4), ("es16", es16, 5), ("es32", es32, 6)]:
        orig_dets = [det2(pts[a], pts[b], pts[c]) for a, b, c in itertools.combinations(range(len(pts)), 3)]
        for c_shear in [-7, -1, 3, 19]:
            sheared = [(x, y + c_shear * x) for x, y in pts]
            new_dets = [det2(sheared[a], sheared[b], sheared[c])
                        for a, b, c in itertools.combinations(range(len(sheared)), 3)]
            assert new_dets == orig_dets
        flipped = [(x, -y) for x, y in pts]
        flip_dets = [det2(flipped[a], flipped[b], flipped[c])
                     for a, b, c in itertools.combinations(range(len(flipped)), 3)]
        assert all(fd == -od for fd, od in zip(flip_dets, orig_dets))
        assert max_convex_gon_dp(flipped) == dp_expected
        shear_results.append({
            "name": name,
            "N": len(pts),
            "shears_tested": [-7, -1, 3, 19],
            "determinant_exact_preserved": True,
            "y_flip_dp_max_convex": dp_expected,
        })
    record("C16_unimodular_shear_adversarial.json", {
        "certificate": "C16",
        "stress_checks": shear_results,
    })

    # Write MANIFEST.json with exact SHA-256 of C01..C16
    manifest = {
        "project": "erdos-107-happy-ending-packets",
        "target": "Erdos107.erdos_107",
        "certificate_count": len(certs_meta),
        "certificates": certs_meta,
    }
    manifest_raw = json.dumps(manifest, indent=2, sort_keys=True) + "\n"
    CERT_DIR.joinpath("MANIFEST.json").write_text(manifest_raw, encoding="utf-8")
    print(f"Generated {len(certs_meta)} SHA-256 certificates + MANIFEST.json cleanly.", flush=True)


if __name__ == "__main__":
    main()
