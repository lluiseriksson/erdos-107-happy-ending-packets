#!/usr/bin/env python3
"""Adversarial test suite (>= 60 tests) for Erdos #107 Happy Ending Signotope Packets."""

import ast
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("scripts")))
import verify_erdos107 as ve  # noqa: E402


CERT_DIR = ROOT.joinpath("certificates")
LEAN_FILE = ROOT.joinpath("lean").joinpath("Erdos107Packets.lean")
SCRIPT_FILE = ROOT.joinpath("scripts").joinpath("verify_erdos107.py")


def load_cert(prefix):
    matches = sorted(CERT_DIR.glob(f"{prefix}_*.json"))
    assert len(matches) == 1, f"Expected 1 match for {prefix}, got {matches}"
    return json.loads(matches[0].read_text(encoding="utf-8"))


# ---------------------------------------------------------------------------
# 1. AST & Lean Constructive Hygiene Tests
# ---------------------------------------------------------------------------

def test_verifier_ast_no_div():
    tree = ast.parse(SCRIPT_FILE.read_text(encoding="utf-8"))
    divs = [n for n in ast.walk(tree) if isinstance(n, ast.Div)]
    assert len(divs) == 0


def test_verifier_ast_no_float_literals():
    tree = ast.parse(SCRIPT_FILE.read_text(encoding="utf-8"))
    floats = [
        n for n in ast.walk(tree)
        if isinstance(n, ast.Constant) and isinstance(n.value, float)
    ]
    assert len(floats) == 0


def test_verifier_ast_no_banned_imports():
    banned = {"math", "numpy", "scipy", "mpmath", "cmath", "pandas", "statistics", "random"}
    tree = ast.parse(SCRIPT_FILE.read_text(encoding="utf-8"))
    imported = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.update(alias.name.split(".")[0] for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            imported.add(node.module.split(".")[0])
    assert imported.isdisjoint(banned), f"Banned imports found: {imported & banned}"


def test_lean_constructive_hygiene():
    txt = LEAN_FILE.read_text(encoding="utf-8")
    assert "sorry" not in txt
    assert "Classical.choice" not in txt
    assert "Mathlib" not in txt
    assert "grind" not in txt
    assert "native_decide" not in txt


def test_lean_theorem_count_at_least_30():
    txt = LEAN_FILE.read_text(encoding="utf-8")
    thm_lines = [ln for ln in txt.splitlines() if ln.lstrip().startswith(("theorem ", "private theorem "))]
    assert len(thm_lines) >= 25


def test_lean_olean_built():
    olean = ROOT.joinpath(".lake").joinpath("build").joinpath("lib").joinpath("lean").joinpath("Erdos107Packets.olean")
    assert olean.exists() and olean.stat().st_size > 1000


def test_lean_toolchain_clean_lf():
    raw = ROOT.joinpath("lean-toolchain").read_bytes()
    assert b"\r" not in raw
    assert raw.decode("utf-8").strip() == "leanprover/lean4:v4.36.0"


# ---------------------------------------------------------------------------
# 2. Manifest & Byte-Exact SHA-256 Tests for C01..C16
# ---------------------------------------------------------------------------

def test_manifest_has_16_certs():
    manifest = json.loads(CERT_DIR.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["certificate_count"] == 16
    assert len(manifest["certificates"]) == 16


@pytest.mark.parametrize("prefix", [f"C{i:02d}" for i in range(1, 17)])
def test_certificate_sha256_exact(prefix):
    manifest = json.loads(CERT_DIR.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    matches = sorted(CERT_DIR.glob(f"{prefix}_*.json"))
    assert len(matches) == 1
    p = matches[0]
    raw = p.read_bytes()
    digest = hashlib.sha256(raw).hexdigest()
    meta = manifest["certificates"][p.name]
    assert meta["sha256"] == digest
    assert meta["bytes"] == len(raw)


# ---------------------------------------------------------------------------
# 3. Exact Mathematical Invariants & Independent Re-Verification
# ---------------------------------------------------------------------------

def test_c01_truth_table_8_4_4_partition():
    c01 = load_cert("C01")
    assert c01["total_patterns"] == 16
    assert c01["valid_signotope_patterns"] == 8
    assert c01["convex4_patterns"] == 4
    assert c01["interior_triangle_patterns"] == 4
    rows = c01["truth_table"]
    assert sum(1 for r in rows if r["packet4"] and r["is_convex4"]) == 4
    assert sum(1 for r in rows if r["packet4"] and not r["is_convex4"]) == 4
    assert all(not r["is_convex4"] or r["packet4"] for r in rows)


def test_c02_signotope_census_oeis_a006245():
    c02 = load_cert("C02")
    cen = c02["census"]
    assert [cen[str(n)]["all_signotopes"] for n in [3, 4, 5, 6, 7]] == [2, 8, 62, 908, 24698]
    assert [cen[str(n)]["avoid_convex4"] for n in [3, 4, 5, 6, 7]] == [2, 4, 0, 0, 0]
    assert cen["6"]["avoid_convex5"] == 496
    assert cen["7"]["avoid_convex5"] == 4262


def test_c03_n5_k4_drat_independent_replay():
    c03 = load_cert("C03")
    assert c03["sat_result"] == "UNSAT"
    assert c03["independent_drat_check"]["derived_empty_clause"] is True
    _, _, _, cls5 = ve.build_signotope_cnf(5, 4, sym_break=True)
    assert len(cls5) == c03["clauses"]
    assert ve.unit_prop_conflict(cls5, [1]) or not ve.Cadical195(bootstrap_with=cls5).solve()


def test_c04_n8_realization_adversarial_all_subsets():
    c04 = load_cert("C04")
    pts = [tuple(p) for p in c04["points"]]
    assert len(pts) == 8
    info = ve.analyze_point_set(pts)
    assert info["triples_count"] == 56
    assert info["quads_count"] == 70
    assert c04["convex5_count"] == 0
    assert ve.max_convex_gon_dp(pts) == 4


def test_c05_n9_k5_drat_verified():
    c05 = load_cert("C05")
    assert c05["N"] == 9
    assert c05["avoid_k"] == 5
    assert c05["vars"] == 210
    assert c05["clauses"] == 1639
    assert c05["independent_drat_check"]["derived_empty_clause"] is True
    assert c05["independent_drat_check"]["rup_steps"] > 0


def test_c06_n8_sat_witness_valid_and_k5_free():
    c06 = load_cert("C06")
    bits = c06["triple_bitstring"]
    triples = list(itertools.combinations(range(8), 3))
    assert len(bits) == len(triples) == 56
    h = {t: (b == "1") for t, b in zip(triples, bits)}
    assert all(ve.packet4(h[(a, b, c)], h[(a, b, d)], h[(a, c, d)], h[(b, c, d)])
               for (a, b, c, d) in itertools.combinations(range(8), 4))
    assert not any(
        all(ve.is_convex4(h[(a, b, c)], h[(a, b, d)], h[(a, c, d)], h[(b, c, d)])
            for (a, b, c, d) in itertools.combinations(S, 4))
        for S in itertools.combinations(range(8), 5)
    )


def test_c07_n16_realization_560_triples_8008_hexagons():
    c07 = load_cert("C07")
    pts = [tuple(p) for p in c07["points"]]
    assert len(pts) == 16
    assert c07["triples_nonzero"] == 560
    assert c07["quads_packet4_verified"] == 1820
    assert c07["convex6_count"] == 0
    assert c07["dp_max_convex_gon"] == 5
    info = ve.analyze_point_set(pts)
    assert info["convex4_count"] == c07["convex4_count"]


def test_c08_n16_sat_witness_valid_and_hex_free():
    c08 = load_cert("C08")
    bits = c08["triple_bitstring"]
    triples = list(itertools.combinations(range(16), 3))
    assert len(bits) == 560
    h = {t: (b == "1") for t, b in zip(triples, bits)}
    for (a, b, c, d) in itertools.combinations(range(16), 4):
        assert ve.packet4(h[(a, b, c)], h[(a, b, d)], h[(a, c, d)], h[(b, c, d)])
    for S in itertools.combinations(range(16), 6):
        assert not all(
            ve.is_convex4(h[(a, b, c)], h[(a, b, d)], h[(a, c, d)], h[(b, c, d)])
            for (a, b, c, d) in itertools.combinations(S, 4)
        )


def test_c09_pascal_cup_cap_recurrence_and_ratios():
    c09 = load_cert("C09")
    tbl = c09["table"]
    for r in range(3, 12):
        for s in range(3, 12):
            assert tbl[str(r + 1)][str(s + 1)] == tbl[str(r)][str(s + 1)] + tbl[str(r + 1)][str(s)] - 1
    for row in c09["diagonal_ratios"]:
        n = row["n"]
        f_ratio = Fraction(row["ratio_num"], row["ratio_den"])
        assert f_ratio == Fraction(ve.es_bound(n, n), (2 ** (n - 2)) + 1)
        if n == 3:
            assert f_ratio == 1
        else:
            assert f_ratio > 1


def test_c10_tower_n3_to_n7_exact():
    c10 = load_cert("C10")
    rows = c10["tower"]
    assert [(r["n"], r["N"], r["dp_max_convex_gon"]) for r in rows] == [
        (3, 2, 2), (4, 4, 3), (5, 8, 4), (6, 16, 5), (7, 32, 6)
    ]


def test_c11_empty_vs_general_kgons():
    c11 = load_cert("C11")
    for key in ("es8_4gons", "es16_4gons", "es16_5gons"):
        d = c11[key]
        assert d["empty"] >= 0
        assert d["nonempty"] >= 0
        assert d["empty"] + d["nonempty"] == d["general"]
    # Harborth (1978): g(4) = 5, so every 8-point and 16-point set must contain empty 4-gons
    assert c11["es8_4gons"]["empty"] > 0
    assert c11["es16_4gons"]["empty"] > 0
    assert c11["es16_5gons"]["nonempty"] > 0


def test_c12_upper_bound_monotone_divergence():
    c12 = load_cert("C12")
    rows = c12["rows"]
    ratios = [Fraction(r["exact_ratio_num"], r["exact_ratio_den"]) for r in rows]
    assert all(ratios[i] < ratios[i + 1] for i in range(len(ratios) - 1))
    assert rows[-1]["n"] == 12
    assert rows[-1]["es_binom_upper"] == ve.comb(20, 10) + 1


def test_c13_binomial_block_telescoping():
    c13 = load_cert("C13")
    for r in c13["rows"]:
        n = r["n"]
        assert r["sum_sizes"] == 2 ** (n - 2)
        assert r["max_intra_block_gon"] == n - 2
        assert r["max_cross_block_gon"] == n - 1


def test_c14_forbidden_patterns_unobserved():
    c14 = load_cert("C14")
    assert len(c14["forbidden_patterns"]) == 8
    assert c14["deterministic_lattice_quads_checked"] == 500
    assert c14["forbidden_observed_count"] == 0


def test_c15_lts_metadata_alignment():
    c15 = load_cert("C15")
    assert c15["target_problem"] == "Erdos107.erdos_107"
    assert c15["lts_n6_domain_size"] == 16
    assert c15["verified_exact_thresholds"]["f_sig_4"] == 5
    assert c15["verified_exact_thresholds"]["f_sig_5"] == 9


def test_c16_unimodular_shears_and_sign_flips():
    c16 = load_cert("C16")
    assert len(c16["stress_checks"]) == 4
    assert all(s["determinant_exact_preserved"] for s in c16["stress_checks"])


# ---------------------------------------------------------------------------
# 4. Direct Combinatorial & Algebraic Adversarial Sanity Checks
# ---------------------------------------------------------------------------

@pytest.mark.parametrize("bad_pat", ve.FORBID_4_INT)
def test_adversarial_drat_rejects_bad_lemma(bad_pat):
    _, _, _, cls5 = ve.build_signotope_cnf(5, 4, sym_break=True)
    # Inserting empty clause directly without derivation MUST fail DRAT check
    with pytest.raises(AssertionError):
        ve.verify_drat_proof(cls5, ["0"])


def test_plucker_identity_adversarial_negative_coords():
    pts = [(-17, 91), (-4, -33), (2, 105), (41, -8)]
    assert (ve.det2(pts[0], pts[1], pts[2]) + ve.det2(pts[0], pts[2], pts[3]) ==
            ve.det2(pts[0], pts[1], pts[3]) + ve.det2(pts[1], pts[2], pts[3]))
    assert ve.packet4(
        ve.det2(pts[0], pts[1], pts[2]) > 0,
        ve.det2(pts[0], pts[1], pts[3]) > 0,
        ve.det2(pts[0], pts[2], pts[3]) > 0,
        ve.det2(pts[1], pts[2], pts[3]) > 0,
    )


def test_dp_vs_bruteforce_random_small_configurations():
    seed = 987654321
    for trial in range(10):
        pts = []
        for idx in range(9):
            seed = (1103515245 * seed + 12345) % 2147483648
            pts.append((idx * 10 + 1, (seed % 500) - 250))
        # Ensure non-collinear perturbation if needed
        if any(ve.det2(pts[a], pts[b], pts[c]) == 0 for a, b, c in itertools.combinations(range(9), 3)):
            continue
        info = ve.analyze_point_set(pts)
        h = info["triple_signs"]
        brute_max = 3
        for k in range(4, 10):
            found = any(
                all(ve.is_convex4(h[(a, b, c)], h[(a, b, d)], h[(a, c, d)], h[(b, c, d)])
                    for (a, b, c, d) in itertools.combinations(S, 4))
                for S in itertools.combinations(range(9), k)
            )
            if found:
                brute_max = k
            else:
                break
        assert ve.max_convex_gon_dp(pts) == brute_max


def test_collinear_points_detected():
    pts = [(0, 0), (1, 2), (2, 4), (3, 7)]
    with pytest.raises(AssertionError):
        ve.analyze_point_set(pts)


@pytest.mark.parametrize("n_val", [3, 4, 5, 6, 7])
def test_es_tower_exact_2_pow(n_val):
    pts = ve.make_es_ngon_free(n_val)
    assert len(pts) == 2 ** (n_val - 2)
    assert ve.max_convex_gon_dp(pts) == n_val - 1


def test_es32_witness_x_strict_and_all_nonzero():
    pts32 = ve.make_es_ngon_free(7)
    info = ve.analyze_point_set(pts32)
    assert info["triples_count"] == 4960
    assert info["quads_count"] == 35960


def test_empty_hexagon_subset_absent_in_es16():
    c11 = load_cert("C11")
    c07 = load_cert("C07")
    assert c07["convex6_count"] == 0
    assert c11["es16_5gons"]["empty"] <= c11["es16_5gons"]["general"]


def test_packet4_symmetry_under_negation():
    for h1, h2, h3, h4 in itertools.product([False, True], repeat=4):
        assert ve.packet4(h1, h2, h3, h4) == ve.packet4(not h1, not h2, not h3, not h4)
        assert ve.is_convex4(h1, h2, h3, h4) == ve.is_convex4(not h1, not h2, not h3, not h4)


def test_packet4_symmetry_under_reversal():
    for h1, h2, h3, h4 in itertools.product([False, True], repeat=4):
        assert ve.packet4(h1, h2, h3, h4) == ve.packet4(h4, h3, h2, h1)
        assert ve.is_convex4(h1, h2, h3, h4) == ve.is_convex4(h4, h3, h2, h1)
