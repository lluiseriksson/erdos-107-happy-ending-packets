/-!
Constructive Init-only formalization of Planar Determinant Signotope Packets,
Erdos-Szekeres Cup-Cap Bounds, and Exact Integer Convex-k-Gon-Free Realizations
for Erdos Problem #107 (Happy Ending Problem: f(n) = 2^(n-2) + 1).
Zero external dependencies; constructive axiom hygiene strictly enforced.
-/

namespace Erdos107Packets

-- ============================================================================
-- Section 1: Exact Planar Integer Determinants and Plucker/Gap Syzygies
-- ============================================================================

structure Pt where
  x : Int
  y : Int
  deriving DecidableEq, Repr, Inhabited

def wedge (p q : Pt) : Int :=
  p.x * q.y - p.y * q.x

def det2 (a b c : Pt) : Int :=
  (b.x - a.x) * (c.y - a.y) - (b.y - a.y) * (c.x - a.x)

theorem wedge_self (p : Pt) : wedge p p = 0 := by
  simp only [wedge]
  rw [Int.mul_comm p.x p.y]
  exact Int.sub_self (p.y * p.x)

theorem wedge_antisymm (p q : Pt) : wedge p q + wedge q p = 0 := by
  simp only [wedge]
  have h1 : p.x * q.y = q.y * p.x := Int.mul_comm p.x q.y
  have h2 : p.y * q.x = q.x * p.y := Int.mul_comm p.y q.x
  rw [h1, h2]
  omega

theorem det2_eq_wedge (a b c : Pt) :
    det2 a b c = wedge a b + wedge b c + wedge c a := by
  simp only [det2, wedge]
  simp only [Int.sub_mul, Int.mul_sub]
  have h1 : a.x * a.y = a.y * a.x := Int.mul_comm a.x a.y
  have h2 : a.y * b.x = b.x * a.y := Int.mul_comm a.y b.x
  have h3 : a.x * b.y = b.y * a.x := Int.mul_comm a.x b.y
  have h4 : c.x * a.y = a.y * c.x := Int.mul_comm c.x a.y
  have h5 : c.y * a.x = a.x * c.y := Int.mul_comm c.y a.x
  have h6 : b.y * c.x = c.x * b.y := Int.mul_comm b.y c.x
  have h7 : b.x * c.y = c.y * b.x := Int.mul_comm b.x c.y
  omega

theorem det2_diag_left (a c : Pt) : det2 a a c = 0 := by
  simp only [det2, Int.sub_self, Int.zero_mul]

theorem det2_diag_right (a b : Pt) : det2 a b b = 0 := by
  simp only [det2]
  have h : (b.x - a.x) * (b.y - a.y) = (b.y - a.y) * (b.x - a.x) :=
    Int.mul_comm (b.x - a.x) (b.y - a.y)
  rw [h]
  exact Int.sub_self ((b.y - a.y) * (b.x - a.x))

theorem det2_swap12 (a b c : Pt) : det2 b a c = -det2 a b c := by
  rw [det2_eq_wedge, det2_eq_wedge]
  have h1 := wedge_antisymm a b
  have h2 := wedge_antisymm b c
  have h3 := wedge_antisymm c a
  omega

theorem det2_swap23 (a b c : Pt) : det2 a c b = -det2 a b c := by
  rw [det2_eq_wedge, det2_eq_wedge]
  have h1 := wedge_antisymm a c
  have h2 := wedge_antisymm b c
  have h3 := wedge_antisymm a b
  omega

theorem det2_cycle (a b c : Pt) : det2 b c a = det2 a b c := by
  rw [det2_eq_wedge, det2_eq_wedge]
  omega

theorem det2_plucker (a b c d : Pt) :
    det2 a b c + det2 a c d = det2 a b d + det2 b c d := by
  rw [det2_eq_wedge, det2_eq_wedge, det2_eq_wedge, det2_eq_wedge]
  have hca := wedge_antisymm c a
  have hdb := wedge_antisymm d b
  omega

private theorem mul_right_rotate (a b c : Int) :
    a * (b * c) = b * (a * c) := by
  rw [← Int.mul_assoc, Int.mul_comm a b, Int.mul_assoc]

private theorem diff_cross_identity (x1 x2 x3 y1 y2 y3 : Int) :
    x2 * (x1 * (y2 + y3) - y1 * (x2 + x3)) =
      (x2 + x3) * (x1 * y2 - y1 * x2) + x1 * (x2 * y3 - y2 * x3) := by
  simp only [Int.mul_sub, Int.mul_add, Int.add_mul]
  have hA : x2 * (x1 * y3) = x1 * (x2 * y3) := mul_right_rotate x2 x1 y3
  have hB : x2 * (y1 * x3) = x3 * (y1 * x2) := by
    rw [Int.mul_comm y1 x3, mul_right_rotate x2 x3 y1, Int.mul_comm y1 x2]
  have hC : x3 * (x1 * y2) = x1 * (y2 * x3) := by
    rw [mul_right_rotate x3 x1 y2, Int.mul_comm x3 y2]
  omega

theorem gap_monotone_id1 (a b c d : Pt) :
    (c.x - b.x) * det2 a b d =
      (d.x - b.x) * det2 a b c + (b.x - a.x) * det2 b c d := by
  let x1 := b.x - a.x
  let x2 := c.x - b.x
  let x3 := d.x - c.x
  let y1 := b.y - a.y
  let y2 := c.y - b.y
  let y3 := d.y - c.y
  have hcx : c.x - a.x = x1 + x2 := by dsimp [x1, x2]; omega
  have hcy : c.y - a.y = y1 + y2 := by dsimp [y1, y2]; omega
  have hdx : d.x - a.x = x1 + (x2 + x3) := by dsimp [x1, x2, x3]; omega
  have hdy : d.y - a.y = y1 + (y2 + y3) := by dsimp [y1, y2, y3]; omega
  have hdbx : d.x - b.x = x2 + x3 := by dsimp [x2, x3]; omega
  have hdby : d.y - b.y = y2 + y3 := by dsimp [y2, y3]; omega
  have habd : det2 a b d = x1 * (y2 + y3) - y1 * (x2 + x3) := by
    simp only [det2]
    rw [hdx, hdy]
    have e1 : x1 * (y1 + (y2 + y3)) = x1 * y1 + x1 * (y2 + y3) := Int.mul_add _ _ _
    have e2 : y1 * (x1 + (x2 + x3)) = y1 * x1 + y1 * (x2 + x3) := Int.mul_add _ _ _
    have hself : x1 * y1 = y1 * x1 := Int.mul_comm x1 y1
    change x1 * (y1 + (y2 + y3)) - y1 * (x1 + (x2 + x3)) = x1 * (y2 + y3) - y1 * (x2 + x3)
    omega
  have habc : det2 a b c = x1 * y2 - y1 * x2 := by
    simp only [det2]
    rw [hcx, hcy]
    have e1 : x1 * (y1 + y2) = x1 * y1 + x1 * y2 := Int.mul_add _ _ _
    have e2 : y1 * (x1 + x2) = y1 * x1 + y1 * x2 := Int.mul_add _ _ _
    have hself : x1 * y1 = y1 * x1 := Int.mul_comm x1 y1
    change x1 * (y1 + y2) - y1 * (x1 + x2) = x1 * y2 - y1 * x2
    omega
  have hbcd : det2 b c d = x2 * y3 - y2 * x3 := by
    simp only [det2]
    rw [hdbx, hdby]
    have e1 : x2 * (y2 + y3) = x2 * y2 + x2 * y3 := Int.mul_add _ _ _
    have e2 : y2 * (x2 + x3) = y2 * x2 + y2 * x3 := Int.mul_add _ _ _
    have hself : x2 * y2 = y2 * x2 := Int.mul_comm x2 y2
    change x2 * (y2 + y3) - y2 * (x2 + x3) = x2 * y3 - y2 * x3
    omega
  rw [habd, habc, hbcd, hdbx]
  exact diff_cross_identity x1 x2 x3 y1 y2 y3

theorem gap_monotone_id2 (a b c d : Pt) :
    (c.x - b.x) * det2 a c d =
      (d.x - c.x) * det2 a b c + (c.x - a.x) * det2 b c d := by
  have hp := det2_plucker a b c d
  have h1 := gap_monotone_id1 a b c d
  have hmul : (c.x - b.x) * (det2 a b c + det2 a c d) =
      (c.x - b.x) * (det2 a b d + det2 b c d) := by rw [hp]
  rw [Int.mul_add, Int.mul_add, h1] at hmul
  have hsplit1 : (d.x - b.x) * det2 a b c =
      (c.x - b.x) * det2 a b c + (d.x - c.x) * det2 a b c := by
    rw [← Int.add_mul]
    have hx : d.x - b.x = (c.x - b.x) + (d.x - c.x) := by omega
    rw [hx]
  have hsplit2 : (b.x - a.x) * det2 b c d + (c.x - b.x) * det2 b c d =
      (c.x - a.x) * det2 b c d := by
    rw [← Int.add_mul]
    have hx : (b.x - a.x) + (c.x - b.x) = c.x - a.x := by omega
    rw [hx]
  omega

-- ============================================================================
-- Section 2: Signotope Packet 4-Tuple Axiom and Geometric Bridge
-- ============================================================================

def signBool (z : Int) : Bool := decide (0 < z)

def packet4 (h1 h2 h3 h4 : Bool) : Bool :=
  ((h1 == h2) && (h2 == h3)) ||
  ((h1 == h2) && (h3 == h4)) ||
  ((h2 == h3) && (h3 == h4))

def isConvex4 (h1 h2 h3 h4 : Bool) : Bool :=
  (h1 == h2) && (h3 == h4)

private theorem int_mul_pos_of_pos {a b : Int} (ha : 0 < a) (hb : 0 < b) : 0 < a * b :=
  Int.mul_pos ha hb

private theorem int_mul_neg_of_pos_neg {a b : Int} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by
  have hnb : 0 < -b := by omega
  have hm : 0 < a * (-b) := Int.mul_pos ha hnb
  rw [Int.mul_neg] at hm
  omega

theorem signBool_pos_iff {z : Int} : signBool z = true ↔ 0 < z := by
  simp [signBool]

theorem signBool_neg_iff {z : Int} (hne : z ≠ 0) : signBool z = false ↔ z < 0 := by
  simp only [signBool, decide_eq_false_iff_not]
  constructor
  · intro h; omega
  · intro h; omega

theorem plucker_forbids_1010 (a b c d : Pt)
    (h1 : 0 < det2 a b c) (h2 : det2 a b d < 0)
    (h3 : 0 < det2 a c d) (h4 : det2 b c d < 0) : False := by
  have hp := det2_plucker a b c d
  omega

theorem plucker_forbids_0101 (a b c d : Pt)
    (h1 : det2 a b c < 0) (h2 : 0 < det2 a b d)
    (h3 : det2 a c d < 0) (h4 : 0 < det2 b c d) : False := by
  have hp := det2_plucker a b c d
  omega

theorem geom_realization_satisfies_packet4 (a b c d : Pt)
    (hab : a.x < b.x) (hbc : b.x < c.x) (hcd : c.x < d.x)
    (hz1 : det2 a b c ≠ 0) (hz2 : det2 a b d ≠ 0)
    (hz3 : det2 a c d ≠ 0) (hz4 : det2 b c d ≠ 0) :
    packet4 (signBool (det2 a b c)) (signBool (det2 a b d))
            (signBool (det2 a c d)) (signBool (det2 b c d)) = true := by
  have hx1 : 0 < b.x - a.x := by omega
  have hx2 : 0 < c.x - b.x := by omega
  have hx3 : 0 < d.x - c.x := by omega
  have hxdb : 0 < d.x - b.x := by omega
  have hxca : 0 < c.x - a.x := by omega
  have id1 := gap_monotone_id1 a b c d
  have id2 := gap_monotone_id2 a b c d
  cases hb1 : signBool (det2 a b c) <;>
  cases hb2 : signBool (det2 a b d) <;>
  cases hb3 : signBool (det2 a c d) <;>
  cases hb4 : signBool (det2 b c d) <;>
  simp [packet4]
  · -- (0,0,1,0)
    have h_abc : det2 a b c < 0 := (signBool_neg_iff hz1).mp hb1
    have h_acd : 0 < det2 a c d := signBool_pos_iff.mp hb3
    have h_bcd : det2 b c d < 0 := (signBool_neg_iff hz4).mp hb4
    have hm1 := int_mul_neg_of_pos_neg hx3 h_abc
    have hm2 := int_mul_neg_of_pos_neg hxca h_bcd
    have hpos : 0 < (c.x - b.x) * det2 a c d := int_mul_pos_of_pos hx2 h_acd
    omega
  · -- (0,1,0,0)
    have h_abc : det2 a b c < 0 := (signBool_neg_iff hz1).mp hb1
    have h_abd : 0 < det2 a b d := signBool_pos_iff.mp hb2
    have h_bcd : det2 b c d < 0 := (signBool_neg_iff hz4).mp hb4
    have hm1 := int_mul_neg_of_pos_neg hxdb h_abc
    have hm2 := int_mul_neg_of_pos_neg hx1 h_bcd
    have hpos : 0 < (c.x - b.x) * det2 a b d := int_mul_pos_of_pos hx2 h_abd
    omega
  · -- (0,1,0,1)
    have h_abc : det2 a b c < 0 := (signBool_neg_iff hz1).mp hb1
    have h_abd : 0 < det2 a b d := signBool_pos_iff.mp hb2
    have h_acd : det2 a c d < 0 := (signBool_neg_iff hz3).mp hb3
    have h_bcd : 0 < det2 b c d := signBool_pos_iff.mp hb4
    exact plucker_forbids_0101 a b c d h_abc h_abd h_acd h_bcd
  · -- (0,1,1,0)
    have h_abc : det2 a b c < 0 := (signBool_neg_iff hz1).mp hb1
    have h_abd : 0 < det2 a b d := signBool_pos_iff.mp hb2
    have h_bcd : det2 b c d < 0 := (signBool_neg_iff hz4).mp hb4
    have hm1 := int_mul_neg_of_pos_neg hxdb h_abc
    have hm2 := int_mul_neg_of_pos_neg hx1 h_bcd
    have hpos : 0 < (c.x - b.x) * det2 a b d := int_mul_pos_of_pos hx2 h_abd
    omega
  · -- (1,0,0,1)
    have h_abc : 0 < det2 a b c := signBool_pos_iff.mp hb1
    have h_abd : det2 a b d < 0 := (signBool_neg_iff hz2).mp hb2
    have h_bcd : 0 < det2 b c d := signBool_pos_iff.mp hb4
    have hm1 := int_mul_pos_of_pos hxdb h_abc
    have hm2 := int_mul_pos_of_pos hx1 h_bcd
    have hneg : (c.x - b.x) * det2 a b d < 0 := int_mul_neg_of_pos_neg hx2 h_abd
    omega
  · -- (1,0,1,0)
    have h_abc : 0 < det2 a b c := signBool_pos_iff.mp hb1
    have h_abd : det2 a b d < 0 := (signBool_neg_iff hz2).mp hb2
    have h_acd : 0 < det2 a c d := signBool_pos_iff.mp hb3
    have h_bcd : det2 b c d < 0 := (signBool_neg_iff hz4).mp hb4
    exact plucker_forbids_1010 a b c d h_abc h_abd h_acd h_bcd
  · -- (1,0,1,1)
    have h_abc : 0 < det2 a b c := signBool_pos_iff.mp hb1
    have h_abd : det2 a b d < 0 := (signBool_neg_iff hz2).mp hb2
    have h_bcd : 0 < det2 b c d := signBool_pos_iff.mp hb4
    have hm1 := int_mul_pos_of_pos hxdb h_abc
    have hm2 := int_mul_pos_of_pos hx1 h_bcd
    have hneg : (c.x - b.x) * det2 a b d < 0 := int_mul_neg_of_pos_neg hx2 h_abd
    omega
  · -- (1,1,0,1)
    have h_abc : 0 < det2 a b c := signBool_pos_iff.mp hb1
    have h_acd : det2 a c d < 0 := (signBool_neg_iff hz3).mp hb3
    have h_bcd : 0 < det2 b c d := signBool_pos_iff.mp hb4
    have hm1 := int_mul_pos_of_pos hx3 h_abc
    have hm2 := int_mul_pos_of_pos hxca h_bcd
    have hneg : (c.x - b.x) * det2 a c d < 0 := int_mul_neg_of_pos_neg hx2 h_acd
    omega

-- ============================================================================
-- Section 3: Exact 16-Pattern Boolean Dichotomy on Signotope 4-Tuples
-- ============================================================================

private def bool4List : List (Bool × Bool × Bool × Bool) :=
  [false, true].flatMap fun a =>
  [false, true].flatMap fun b =>
  [false, true].flatMap fun c =>
  [false, true].map fun d => (a, b, c, d)

theorem packet4_valid_count_eq_8 :
    (bool4List.filter fun q => packet4 q.1 q.2.1 q.2.2.1 q.2.2.2).length = 8 := by
  decide

theorem packet4_convex_count_eq_4 :
    (bool4List.filter fun q =>
      packet4 q.1 q.2.1 q.2.2.1 q.2.2.2 && isConvex4 q.1 q.2.1 q.2.2.1 q.2.2.2).length = 4 := by
  decide

theorem packet4_nonconvex_count_eq_4 :
    (bool4List.filter fun q =>
      packet4 q.1 q.2.1 q.2.2.1 q.2.2.2 && !(isConvex4 q.1 q.2.1 q.2.2.1 q.2.2.2)).length = 4 := by
  decide

theorem convex4_implies_packet4 (h1 h2 h3 h4 : Bool) :
    isConvex4 h1 h2 h3 h4 = true → packet4 h1 h2 h3 h4 = true := by
  cases h1 <;> cases h2 <;> cases h3 <;> cases h4 <;> decide

theorem packet4_end_eq_forces_constant (h1 h2 h3 h4 : Bool) :
    packet4 h1 h2 h3 h4 = true → h1 = h4 → h2 = h1 ∧ h3 = h1 := by
  cases h1 <;> cases h2 <;> cases h3 <;> cases h4 <;> simp [packet4] <;>
    exact fun a b => ⟨a, b⟩

-- ============================================================================
-- Section 4: Constructive Binomial and Erdos-Szekeres Cup-Cap Recurrence
-- ============================================================================

def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem binom_zero (n : Nat) : binom n 0 = 1 := by
  cases n <;> rfl

theorem binom_gt_zero {n k : Nat} (h : n < k) : binom n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n' ih =>
    cases k with
    | zero => omega
    | succ _ =>
      simp only [binom]
      rw [ih (by omega), ih (by omega)]

theorem binom_self (n : Nat) : binom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [binom]
    rw [ih, binom_gt_zero (by omega)]

theorem binom_one (n : Nat) : binom n 1 = n := by
  induction n with
  | zero => rfl
  | succ n' ih =>
    simp only [binom, binom_zero, ih]
    omega

theorem binom_succ_succ (n k : Nat) :
    binom (n + 1) (k + 1) = binom n k + binom n (k + 1) := rfl

theorem binom_symm (n k : Nat) (hk : k ≤ n) :
    binom n k = binom n (n - k) := by
  induction n generalizing k with
  | zero =>
    have hkz : k = 0 := by omega
    subst hkz; rfl
  | succ n' ih =>
    cases k with
    | zero =>
      simp only [Nat.sub_zero, binom_zero, binom_self]
    | succ k' =>
      have hk1 : k' ≤ n' := by omega
      have ih1 := ih k' hk1
      by_cases hkn : k' = n'
      · subst hkn
        simp only [Nat.sub_self, binom_self, binom_zero]
      · have hk2 : k' + 1 ≤ n' := by omega
        have ih2 := ih (k' + 1) hk2
        have hn1 : n' + 1 - (k' + 1) = n' - k' := by omega
        have hnk : n' - k' = (n' - k' - 1) + 1 := by omega
        have heq1 : n' - k' - 1 + 1 = n' - k' := by omega
        have hstep : n' - (k' + 1) = n' - k' - 1 := by omega
        have hrhs : binom (n' + 1) ((n' - k' - 1) + 1) =
            binom n' (n' - k' - 1) + binom n' ((n' - k' - 1) + 1) :=
          binom_succ_succ n' (n' - k' - 1)
        rw [binom_succ_succ, hn1, hnk, hrhs, heq1, ← hstep, ← ih1, ← ih2, Nat.add_comm]

theorem binom_pos {n k : Nat} (hk : k ≤ n) : 0 < binom n k := by
  induction n generalizing k with
  | zero =>
    have hkz : k = 0 := by omega
    subst hkz; decide
  | succ n' ih =>
    cases k with
    | zero => rw [binom_zero]; decide
    | succ k' =>
      simp only [binom]
      have hpos := ih (k := k') (by omega)
      omega

def sumRow (n : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => sumRow n k + binom n k

theorem sumRow_succ_eq_double_partial (n m : Nat) :
    sumRow (n + 1) (m + 1) = 2 * sumRow n m + binom n m := by
  induction m with
  | zero =>
    simp only [sumRow, binom_zero]
  | succ k ih =>
    calc
      sumRow (n + 1) (k + 2)
          = sumRow (n + 1) (k + 1) + binom (n + 1) (k + 1) := rfl
      _ = (2 * sumRow n k + binom n k) + (binom n k + binom n (k + 1)) := by
            rw [ih, binom_succ_succ]
      _ = 2 * (sumRow n k + binom n k) + binom n (k + 1) := by omega
      _ = 2 * sumRow n (k + 1) + binom n (k + 1) := rfl

theorem binom_row_sum_eq_pow2 (n : Nat) : sumRow n (n + 1) = 2 ^ n := by
  induction n with
  | zero => decide
  | succ n' ih =>
    rw [sumRow_succ_eq_double_partial n' (n' + 1)]
    have hgt : binom n' (n' + 1) = 0 := binom_gt_zero (by omega)
    rw [hgt, ih, Nat.pow_succ]
    omega

def esBound (r s : Nat) : Nat :=
  binom (r + s - 4) (r - 2) + 1

theorem esBound_symm (r s : Nat) (hr : 2 ≤ r) (hs : 2 ≤ s) :
    esBound r s = esBound s r := by
  simp only [esBound]
  have hlen : r - 2 ≤ r + s - 4 := by omega
  have h1 : r + s - 4 = s + r - 4 := by omega
  have h2 : r + s - 4 - (r - 2) = s - 2 := by omega
  rw [binom_symm (r + s - 4) (r - 2) hlen, h2, h1]

theorem esBound_cup3 (s : Nat) (hs : 3 ≤ s) : esBound 3 s = s := by
  simp only [esBound]
  have h1 : 3 + s - 4 = s - 1 := by omega
  have h2 : 3 - 2 = 1 := by omega
  rw [h1, h2, binom_one]
  omega

theorem esBound_cap3 (r : Nat) (hr : 3 ≤ r) : esBound r 3 = r := by
  rw [esBound_symm r 3 (by omega) (by omega)]
  exact esBound_cup3 r hr

theorem esBound_recurrence (r s : Nat) (hr : 3 ≤ r) (hs : 3 ≤ s) :
    esBound (r + 1) (s + 1) = esBound r (s + 1) + esBound (r + 1) s - 1 := by
  simp only [esBound]
  have ha : r + 1 + (s + 1) - 4 = (r + s - 3) + 1 := by omega
  have hb : r + 1 - 2 = (r - 2) + 1 := by omega
  have hc : r + (s + 1) - 4 = r + s - 3 := by omega
  have hd : r + 1 + s - 4 = r + s - 3 := by omega
  rw [ha, hb, hc, hd, binom_succ_succ]
  have hpos := binom_pos (n := r + s - 3) (k := r - 2) (by omega)
  omega

theorem es_lower_le_upper (n : Nat) (hn : 3 ≤ n) :
    2 ^ (n - 2) + 1 ≤ esBound n n := by
  have hcore : ∀ k : Nat, 2 ^ k ≤ binom (2 * k) k := by
    intro k
    induction k with
    | zero => decide
    | succ k' ih =>
      have ha : 2 * (k' + 1) = 2 * k' + 1 + 1 := by omega
      rw [ha, binom_succ_succ]
      have hsym : binom (2 * k' + 1) (k' + 1) = binom (2 * k' + 1) k' := by
        rw [binom_symm (2 * k' + 1) (k' + 1) (by omega)]
        congr 1; omega
      rw [hsym]
      cases k' with
      | zero => decide
      | succ j =>
        have hstep : binom (2 * (j + 1) + 1) (j + 1) =
            binom (2 * (j + 1)) j + binom (2 * (j + 1)) (j + 1) :=
          binom_succ_succ _ _
        rw [hstep, Nat.pow_succ]
        omega
  have hspec := hcore (n - 2)
  have h1 : n + n - 4 = 2 * (n - 2) := by omega
  simp only [esBound, h1]
  omega

theorem esBound_strict_gap_ge4 (n : Nat) (hn : 4 ≤ n) :
    2 ^ (n - 2) + 1 < esBound n n := by
  have hcore : ∀ d : Nat, 2 ^ (d + 2) < binom (2 * (d + 2)) (d + 2) := by
    intro d
    induction d with
    | zero => decide
    | succ d' ih =>
      have ha : 2 * (d' + 1 + 2) = 2 * (d' + 2) + 1 + 1 := by omega
      have hb : d' + 1 + 2 = (d' + 2) + 1 := by omega
      rw [ha, hb, binom_succ_succ]
      have hsym : binom (2 * (d' + 2) + 1) (d' + 2 + 1) =
          binom (2 * (d' + 2) + 1) (d' + 2) := by
        rw [binom_symm (2 * (d' + 2) + 1) (d' + 2 + 1) (by omega)]
        congr 1; omega
      rw [hsym]
      have hstep : binom (2 * (d' + 2) + 1) (d' + 2) =
          binom (2 * (d' + 2)) (d' + 1) + binom (2 * (d' + 2)) (d' + 2) :=
        binom_succ_succ _ _
      rw [hstep]
      have hpow : 2 ^ (d' + 2 + 1) = 2 ^ (d' + 2) * 2 := Nat.pow_succ 2 (d' + 2)
      omega
  have h1 : n + n - 4 = 2 * (n - 2) := by omega
  have hd : n - 2 = (n - 4) + 2 := by omega
  simp only [esBound, h1, hd]
  have hstrict := hcore (n - 4)
  omega

theorem esBound_small_values :
    esBound 3 3 = 3 ∧ esBound 4 4 = 7 ∧ esBound 5 5 = 21 ∧ esBound 6 6 = 71 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

-- ============================================================================
-- Section 5: Structural Recursion Signotope Census and Exact Z^2 Witnesses
-- ============================================================================

private def maskAt (mask bitIdx : Nat) : Bool :=
  ((mask >>> bitIdx) &&& 1) == 1

private def isValidPacketOn5 (mask : Nat) : Bool :=
  let g := maskAt mask
  packet4 (g 0) (g 1) (g 3) (g 6) &&
  packet4 (g 0) (g 2) (g 4) (g 7) &&
  packet4 (g 1) (g 2) (g 5) (g 8) &&
  packet4 (g 3) (g 4) (g 5) (g 9) &&
  packet4 (g 6) (g 7) (g 8) (g 9)

private def hasConvex4On5 (mask : Nat) : Bool :=
  let g := maskAt mask
  isConvex4 (g 0) (g 1) (g 3) (g 6) ||
  isConvex4 (g 0) (g 2) (g 4) (g 7) ||
  isConvex4 (g 1) (g 2) (g 5) (g 8) ||
  isConvex4 (g 3) (g 4) (g 5) (g 9) ||
  isConvex4 (g 6) (g 7) (g 8) (g 9)

-- Binary tree sum over [off, off + 2^d): recursion depth d <= 10!
private def sumPow2 (f : Nat → Nat) : Nat → Nat → Nat
  | 0, off => f off
  | d + 1, off => sumPow2 f d off + sumPow2 f d (off + 2 ^ d)

theorem signotope_n4_count_8 :
    sumPow2 (fun n =>
      let g := maskAt n
      if packet4 (g 0) (g 1) (g 2) (g 3) then 1 else 0) 4 0 = 8 := by
  decide

theorem signotope_n4_avoid_convex4_count_4 :
    sumPow2 (fun n =>
      let g := maskAt n
      if packet4 (g 0) (g 1) (g 2) (g 3) && !(isConvex4 (g 0) (g 1) (g 2) (g 3)) then 1 else 0) 4 0 = 4 := by
  decide

theorem signotope_n5_total_count_62 :
    sumPow2 (fun n => if isValidPacketOn5 n then 1 else 0) 10 0 = 62 := by
  decide

theorem signotope_n5_no_convex4_free_unsat :
    sumPow2 (fun n => if isValidPacketOn5 n && !(hasConvex4On5 n) then 1 else 0) 10 0 = 0 := by
  decide

-- Pure structural Nat combinator `allUpTo n f = true iff ∀ i < n, f i = true`
def allUpTo : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n + 1, f => allUpTo n f && f n

def isStrictXOrdered : List Pt → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.x < b.x) && isStrictXOrdered (b :: rest)

def listAtPt : List Pt → Nat → Pt
  | [], _ => ⟨0, 0⟩
  | p :: _, 0 => p
  | _ :: ps, n + 1 => listAtPt ps n

def tripleHList (pts : List Pt) (i j k : Nat) : Bool :=
  signBool (det2 (listAtPt pts i) (listAtPt pts j) (listAtPt pts k))

def allTriplesNonZeroList (pts : List Pt) : Bool :=
  let n := pts.length
  allUpTo n fun k =>
    allUpTo k fun j =>
      allUpTo j fun i =>
        decide (det2 (listAtPt pts i) (listAtPt pts j) (listAtPt pts k) ≠ 0)

def allQuadsPacket4List (pts : List Pt) : Bool :=
  let n := pts.length
  allUpTo n fun l =>
    allUpTo l fun k =>
      allUpTo k fun j =>
        allUpTo j fun i =>
          packet4 (tripleHList pts i j k) (tripleHList pts i j l)
                  (tripleHList pts i k l) (tripleHList pts j k l)

def hasNoConvex4List (pts : List Pt) : Bool :=
  let n := pts.length
  allUpTo n fun l =>
    allUpTo l fun k =>
      allUpTo k fun j =>
        allUpTo j fun i =>
          !(isConvex4 (tripleHList pts i j k) (tripleHList pts i j l)
                      (tripleHList pts i k l) (tripleHList pts j k l))

def hasNoConvex5List (pts : List Pt) : Bool :=
  let n := pts.length
  let c4 (a b c d : Nat) :=
    isConvex4 (tripleHList pts a b c) (tripleHList pts a b d)
              (tripleHList pts a c d) (tripleHList pts b c d)
  allUpTo n fun e =>
    allUpTo e fun d =>
      allUpTo d fun c =>
        allUpTo c fun b =>
          allUpTo b fun a =>
            !(c4 a b c d && c4 a b c e && c4 a b d e && c4 a c d e && c4 b c d e)

-- Nested structural list lookup for fast N=16 kernel checking
def buildSignRows (pts : List Pt) : List (List (List Bool)) :=
  let n := pts.length
  let mkRow (i : Nat) :=
    (List.range n).map fun j =>
      (List.range n).map fun k =>
        if i < j && j < k then tripleHList pts i j k else false
  (List.range n).map mkRow

def boolAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, n + 1 => boolAt bs n

def listAtBool2 : List (List Bool) → Nat → Nat → Bool
  | [], _, _ => false
  | r :: _, 0, k => boolAt r k
  | _ :: rs, j + 1, k => listAtBool2 rs j k

def tblGet (tbl : List (List (List Bool))) (i j k : Nat) : Bool :=
  match tbl with
  | [] => false
  | r :: rs => if i == 0 then listAtBool2 r j k else tblGet rs (i - 1) j k

def hasNoConvex6List (pts : List Pt) : Bool :=
  let n := pts.length
  let tbl := buildSignRows pts
  let c4 (a b c d : Nat) : Bool :=
    isConvex4 (tblGet tbl a b c) (tblGet tbl a b d)
              (tblGet tbl a c d) (tblGet tbl b c d)
  allUpTo n fun f =>
    allUpTo f fun e =>
      allUpTo e fun d =>
        allUpTo d fun c =>
          allUpTo c fun b =>
            allUpTo b fun a =>
              if c4 a b c d && c4 a b c e && c4 a b d e && c4 a c d e && c4 b c d e then
                !(c4 a b c f && c4 a b d f && c4 a b e f &&
                  c4 a c d f && c4 a c e f && c4 a d e f &&
                  c4 b c d f && c4 b c e f && c4 b d e f && c4 c d e f)
              else true

def es4List : List Pt := [
  ⟨0, 0⟩, ⟨24, 96⟩, ⟨25, 96⟩, ⟨48, 384⟩
]

def es8List : List Pt := [
  ⟨0, 0⟩, ⟨165, 1980⟩, ⟨170, 1984⟩, ⟨175, 1984⟩,
  ⟨330, 7920⟩, ⟨335, 7920⟩, ⟨340, 7924⟩, ⟨495, 17820⟩
]

def es16List : List Pt := [
  ⟨0, 0⟩, ⟨3258, 293220⟩, ⟨3284, 293245⟩, ⟨3310, 293249⟩,
  ⟨3336, 293249⟩, ⟨6516, 1172880⟩, ⟨6552, 1172884⟩, ⟨6588, 1172884⟩,
  ⟨6624, 1172919⟩, ⟨6660, 1172919⟩, ⟨6696, 1172923⟩, ⟨9774, 2638980⟩,
  ⟨9796, 2638980⟩, ⟨9818, 2638984⟩, ⟨9840, 2639005⟩, ⟨13032, 4691520⟩
]

theorem geom_n4_exact_witness :
    es4List.length = 4 ∧
    isStrictXOrdered es4List = true ∧
    allTriplesNonZeroList es4List = true ∧
    allQuadsPacket4List es4List = true ∧
    hasNoConvex4List es4List = true := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> decide

theorem geom_n8_exact_witness :
    es8List.length = 8 ∧
    isStrictXOrdered es8List = true ∧
    allTriplesNonZeroList es8List = true ∧
    allQuadsPacket4List es8List = true ∧
    hasNoConvex5List es8List = true := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> decide

theorem geom_n16_exact_witness :
    es16List.length = 16 ∧
    isStrictXOrdered es16List = true ∧
    allTriplesNonZeroList es16List = true ∧
    hasNoConvex6List es16List = true := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> decide

#print axioms det2_plucker
#print axioms gap_monotone_id1
#print axioms gap_monotone_id2
#print axioms geom_realization_satisfies_packet4
#print axioms packet4_valid_count_eq_8
#print axioms packet4_convex_count_eq_4
#print axioms binom_row_sum_eq_pow2
#print axioms esBound_recurrence
#print axioms es_lower_le_upper
#print axioms esBound_strict_gap_ge4
#print axioms signotope_n5_no_convex4_free_unsat
#print axioms geom_n4_exact_witness
#print axioms geom_n8_exact_witness
#print axioms geom_n16_exact_witness

end Erdos107Packets
