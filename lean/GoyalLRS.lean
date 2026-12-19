/-!
GoyalLRS.lean
Pure-Init Lean 4.36.0 formalization of combinatorial, degree, exponent,
cardinality, symmetry-reduction, multiplication-threshold, and finite
polynomial-identity theorems for parabolic invariants of GL_n(F_q)
modulo q^2-Frobenius powers (Goyal 2018; Lewis-Reiner-Stanton 2017, m = 2).

Zero Mathlib imports; uses only Lean 4 core Init.
Author: Lluis Eriksson
-/

namespace GoyalLRS

/-! ## Section 1: Basic q^2-Frobenius Arithmetic & Exponent Bounds -/

theorem thm_q2_sub_1_fact (q : Nat) (hq : 1 ≤ q) :
    q * q - 1 = (q + 1) * (q - 1) := by
  have h1 : (q + 1) * (q - 1) = q * (q - 1) + (q - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  have h2 : q * (q - 1) + q = q * q := by
    calc
      q * (q - 1) + q = q * (q - 1) + q * 1 := by rw [Nat.mul_one]
      _ = q * ((q - 1) + 1) := by rw [← Nat.mul_add]
      _ = q * q := by rw [Nat.sub_add_cancel hq]
  omega

theorem thm_q_mul_sub_1_lt_q2_sub_1 (q : Nat) (hq : 2 ≤ q) :
    q * (q - 1) < q * q - 1 := by
  have h := thm_q2_sub_1_fact q (by omega)
  rw [h]
  have : q * (q - 1) + (q - 1) = (q + 1) * (q - 1) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

theorem thm_step4_exp_bound (q : Nat) (hq : 2 ≤ q) :
    q * (q - 1) + 1 < q * q := by
  have h : q * (q - 1) + q = q * q := by
    calc
      q * (q - 1) + q = q * (q - 1) + q * 1 := by rw [Nat.mul_one]
      _ = q * ((q - 1) + 1) := by rw [← Nat.mul_add]
      _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
  omega

theorem thm_step5_exp_bound (q : Nat) (hq : 1 ≤ q) :
    q * (q - 1) + (q - 1) = q * q - 1 := by
  rw [thm_q2_sub_1_fact q hq, Nat.add_mul, Nat.one_mul]

theorem thm_base_exp_eq (q b : Nat) (hb1 : 1 ≤ b) (hbq : b ≤ q) :
    (b - 1) * q + (q - b) = b * (q - 1) := by
  have h1 : (b - 1) * q + q = b * q := by
    calc
      (b - 1) * q + q = (b - 1) * q + 1 * q := by rw [Nat.one_mul]
      _ = ((b - 1) + 1) * q := by rw [← Nat.add_mul]
      _ = b * q := by rw [Nat.sub_add_cancel hb1]
  have h2 : b * (q - 1) + b = b * q := by
    calc
      b * (q - 1) + b = b * (q - 1) + b * 1 := by rw [Nat.mul_one]
      _ = b * ((q - 1) + 1) := by rw [← Nat.mul_add]
      _ = b * q := by rw [Nat.sub_add_cancel (by omega)]
  omega

theorem thm_pow_mono_lt {p u e : Nat} (hp : 2 ≤ p) (hu : u < e) :
    p ^ u ≤ p ^ (e - 1) := by
  exact Nat.pow_le_pow_right (by omega) (Nat.le_sub_one_of_lt hu)

theorem thm_base_digit_bound {p e u : Nat}
    (hp : 2 ≤ p) (he : 1 ≤ e) (hu : u < e) (hq3 : 3 ≤ p ^ e) :
    p ^ u < p ^ e - 1 := by
  have hle : p ^ u ≤ p ^ (e - 1) := thm_pow_mono_lt hp hu
  have hpow : p ^ e = p * p ^ (e - 1) := by
    conv => lhs; rw [← Nat.sub_add_cancel he, Nat.pow_succ, Nat.mul_comm]
  have hpos : 1 ≤ p ^ (e - 1) := Nat.one_le_pow _ _ (by omega)
  have hgap : p ^ (e - 1) + 2 ≤ p * p ^ (e - 1) := by
    by_cases hp2 : p = 2
    · subst hp2
      have hge2 : 2 ≤ 2 ^ (e - 1) := by
        by_cases he1 : e = 1
        · subst he1; simp at hq3
        · calc
            2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ (e - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have hp3 : 3 ≤ p := by omega
      have h3 : 3 * p ^ (e - 1) ≤ p * p ^ (e - 1) := Nat.mul_le_mul_right _ hp3
      omega
  omega

theorem thm_step7_x_exp_bound {q s : Nat} (hq : 2 ≤ q) (hs : s < q) :
    q * (q - 1) + s < q * q := by
  have h : q * (q - 1) + q = q * q := by
    calc
      q * (q - 1) + q = q * (q - 1) + q * 1 := by rw [Nat.mul_one]
      _ = q * ((q - 1) + 1) := by rw [← Nat.mul_add]
      _ = q * q := by rw [Nat.sub_add_cancel (by omega)]
  omega

theorem thm_two_var_deg_match (q r t : Nat) (ht : t ≤ r) (hr : r ≤ q) :
    (q - t) * (q - 1) + (q - r + t) * (q - 1) = (2 * q - r) * (q - 1) := by
  rw [← Nat.add_mul]
  congr 1
  omega

theorem thm_two_var_trunc_bound (q k u : Nat) (hq : 2 ≤ q) (huk : u + 2 ≤ k) :
    q * q ≤ (q + k - u) * (q - 1) := by
  have hge : q + 2 ≤ q + k - u := by omega
  have h1 : (q + 2) * (q - 1) ≤ (q + k - u) * (q - 1) :=
    Nat.mul_le_mul_right _ hge
  have h2 : (q + 2) * (q - 1) = (q + 1) * (q - 1) + (q - 1) := by
    have : q + 2 = (q + 1) + 1 := by omega
    rw [this, Nat.add_mul, Nat.one_mul]
  have h3 := thm_q2_sub_1_fact q (by omega)
  omega

theorem thm_two_var_boundary_eq (q k : Nat) (hq : 1 ≤ q) (hk : 1 ≤ k) :
    (q + k - (k - 1)) * (q - 1) = q * q - 1 := by
  have h : q + k - (k - 1) = q + 1 := by omega
  rw [h, thm_q2_sub_1_fact q hq]

theorem thm_n_geom_sum_deg (q a b k : Nat) (hq : 1 ≤ q) :
    (b - a - 1) * (q * q - q) + k * (q - 1) = ((b - a - 1) * q + k) * (q - 1) := by
  have hqq : q * q - q = q * (q - 1) := by
    have : q * (q - 1) + q = q * q := by
      calc
        q * (q - 1) + q = q * (q - 1) + q * 1 := by rw [Nat.mul_one]
        _ = q * ((q - 1) + 1) := by rw [← Nat.mul_add]
        _ = q * q := by rw [Nat.sub_add_cancel hq]
    omega
  rw [hqq, ← Nat.mul_assoc, ← Nat.add_mul]

theorem thm_n2_k_overlap_deg (q a b : Nat) (hab : a < b) :
    a * (q * q - 1) + ((b - a - 1) * q + q) * (q - 1) =
    a * (q * q - 1) + ((b + 1 - a - 1) * q + 0) * (q - 1) := by
  have h1 : (b - a - 1) + 1 = b + 1 - a - 1 := by omega
  have h2 : (b - a - 1) * q + q = ((b - a - 1) + 1) * q := by
    rw [Nat.add_mul, Nat.one_mul]
  simp only [h2, h1, Nat.add_zero]

theorem thm_H_inner_range (m q k sumRest : Nat)
    (hm : 3 ≤ m) (hsum : sumRest ≤ (m - 2) * q) :
    sumRest + q ≤ (m - 1) * q + k := by
  have h : (m - 2) * q + q = (m - 1) * q := by
    have : m - 2 + 1 = m - 1 := by omega
    rw [← this, Nat.add_mul, Nat.one_mul]
  omega

/-! ## Section 2: Degree Agreement with Lewis-Reiner-Stanton Exponent e(2, alpha, beta) -/

def degA (q n : Nat) : Nat := n * (q * q - 1)

def degB (q n prevSum k : Nat) : Nat :=
  prevSum * (q * q - 1) + (n - prevSum - 1) * (q * q - q) + k * (q - 1)

def degC (q prevR prevS k : Nat) : Nat :=
  prevR * (q * q - 1) + (prevS - prevR - 1) * (q * q - q) + k * (q - 1)

def degD (q prevR : Nat) : Nat := prevR * (q * q - 1)

/-- LRS exponent e(2, alpha, beta) = sum_i (alpha_i - beta_i) * (q^2 - q^{B_i}). -/
def expLRS (q : Nat) : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (a, b) :: rest, B =>
      let B' := B + b
      (a - b) * (q * q - q ^ B') + expLRS q rest B'

/-- Case 1 (beta = 0): e(2, alpha, 0) = n * (q^2 - 1). -/
theorem thm_degA_eq_expLRS (q : Nat) (alpha : List Nat) :
    expLRS q (alpha.map (fun a => (a, 0))) 0 = degA q alpha.sum := by
  unfold degA
  induction alpha with
  | nil => simp [expLRS]
  | cons a rest ih =>
      simp only [List.map_cons, expLRS, Nat.add_zero, Nat.sub_zero, Nat.pow_zero,
                 List.sum_cons, ih]
      rw [Nat.add_mul]

/-- After B reaches 2, every remaining term contributes 0. -/
theorem expLRS_tail_B2 (q : Nat) (alpha : List Nat) :
    expLRS q (alpha.map (fun a => (a, 0))) 2 = 0 := by
  induction alpha with
  | nil => simp [expLRS]
  | cons a rest ih =>
      simp [expLRS, ih, Nat.pow_two]

/-- After B reaches 1, every remaining term contributes a * (q^2 - q). -/
theorem expLRS_tail_B1 (q : Nat) (alpha : List Nat) :
    expLRS q (alpha.map (fun a => (a, 0))) 1 = alpha.sum * (q * q - q) := by
  induction alpha with
  | nil => simp [expLRS]
  | cons a rest ih =>
      simp only [List.map_cons, expLRS, Nat.add_zero, Nat.sub_zero, Nat.pow_one,
                 List.sum_cons, ih]
      rw [Nat.add_mul]

/-- Case 2 (beta = e_r): deg(b_{r,k}) = e(2, alpha, e_r) + k*(q-1). -/
theorem thm_degB_eq_expLRS (q k : Nat) (pre suff : List Nat) (ar : Nat) (har : 1 ≤ ar) :
    expLRS q (pre.map (fun a => (a, 0)) ++ (ar, 1) :: suff.map (fun a => (a, 0))) 0
      + k * (q - 1)
    = degB q (pre.sum + ar + suff.sum) pre.sum k := by
  unfold degB
  have h1 : ∀ (xs : List Nat) (tail : List (Nat × Nat)),
      expLRS q (xs.map (fun a => (a, 0)) ++ tail) 0 =
        xs.sum * (q * q - 1) + expLRS q tail 0 := by
    intro xs tail
    induction xs with
    | nil => simp
    | cons a rs ih =>
        simp only [List.map_cons, List.cons_append, expLRS, Nat.add_zero, Nat.sub_zero,
                   Nat.pow_zero, List.sum_cons, ih]
        rw [Nat.add_mul, Nat.add_assoc]
  rw [h1]
  simp only [expLRS, Nat.zero_add, Nat.pow_one, expLRS_tail_B1]
  have hsum : pre.sum + ar + suff.sum - pre.sum - 1 = (ar - 1) + suff.sum := by omega
  rw [hsum, Nat.add_mul]

/-- Case 3 (beta = e_r + e_s, r < s): deg(c_{r,s,k}) = e(2, alpha, e_r + e_s) + k*(q-1). -/
theorem thm_degC_eq_expLRS (q k : Nat) (pre mid suff : List Nat)
    (ar as_ : Nat) (har : 1 ≤ ar) :
    expLRS q (pre.map (fun a => (a, 0)) ++ (ar, 1) ::
              (mid.map (fun a => (a, 0)) ++ (as_, 1) :: suff.map (fun a => (a, 0)))) 0
      + k * (q - 1)
    = degC q pre.sum (pre.sum + ar + mid.sum) k := by
  unfold degC
  have h0 : ∀ (xs : List Nat) (tail : List (Nat × Nat)),
      expLRS q (xs.map (fun a => (a, 0)) ++ tail) 0 =
        xs.sum * (q * q - 1) + expLRS q tail 0 := by
    intro xs tail
    induction xs with
    | nil => simp
    | cons a rs ih =>
        simp only [List.map_cons, List.cons_append, expLRS, Nat.add_zero, Nat.sub_zero,
                   Nat.pow_zero, List.sum_cons, ih]
        rw [Nat.add_mul, Nat.add_assoc]
  have h1 : ∀ (xs : List Nat) (tail : List (Nat × Nat)),
      expLRS q (xs.map (fun a => (a, 0)) ++ tail) 1 =
        xs.sum * (q * q - q) + expLRS q tail 1 := by
    intro xs tail
    induction xs with
    | nil => simp
    | cons a rs ih =>
        simp only [List.map_cons, List.cons_append, expLRS, Nat.add_zero, Nat.sub_zero,
                   Nat.pow_one, List.sum_cons, ih]
        rw [Nat.add_mul, Nat.add_assoc]
  rw [h0]
  simp only [expLRS, Nat.zero_add, Nat.pow_one, h1]
  rw [show (1 + 1 : Nat) = 2 by rfl, Nat.pow_two, Nat.sub_self, Nat.mul_zero,
      expLRS_tail_B2, Nat.add_zero]
  have hsub : pre.sum + ar + mid.sum - pre.sum - 1 = (ar - 1) + mid.sum := by omega
  rw [hsub, Nat.add_mul]

/-- Case 4 (beta = 2*e_r, ar >= 2): deg(d_r) = e(2, alpha, 2*e_r). -/
theorem thm_degD_eq_expLRS (q : Nat) (pre suff : List Nat) (ar : Nat) :
    expLRS q (pre.map (fun a => (a, 0)) ++ (ar, 2) :: suff.map (fun a => (a, 0))) 0
    = degD q pre.sum := by
  unfold degD
  have h0 : ∀ (xs : List Nat) (tail : List (Nat × Nat)),
      expLRS q (xs.map (fun a => (a, 0)) ++ tail) 0 =
        xs.sum * (q * q - 1) + expLRS q tail 0 := by
    intro xs tail
    induction xs with
    | nil => simp
    | cons a rs ih =>
        simp only [List.map_cons, List.cons_append, expLRS, Nat.add_zero, Nat.sub_zero,
                   Nat.pow_zero, List.sum_cons, ih]
        rw [Nat.add_mul, Nat.add_assoc]
  rw [h0]
  simp [expLRS, Nat.pow_two, expLRS_tail_B2]

/-! ## Section 3: Exact Cardinality / Dimension Formulas -/

def choose2 (n : Nat) : Nat := n * (n + 1) / 2

def dimBorel (n q : Nat) : Nat := 1 + choose2 n * (q + 1)

def countGe2 : List Nat → Nat
  | [] => 0
  | a :: rest => (if 2 ≤ a then 1 else 0) + countGe2 rest

def dimParabolic (alpha : List Nat) (q : Nat) : Nat :=
  1 + choose2 alpha.length * (q + 1) + countGe2 alpha

def countPairs : Nat → Nat
  | 0 => 0
  | n + 1 => countPairs n + (n + 1)

theorem dvd_two_mul_succ (k : Nat) : 2 ∣ k * (k + 1) := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
      rcases ih with ⟨t, ht⟩
      refine ⟨t + (m + 1), ?_⟩
      have h : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by
        rw [Nat.mul_add, Nat.mul_comm (m + 1) m, Nat.mul_comm (m + 1) 2]
      calc
        (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := rfl
        _ = m * (m + 1) + 2 * (m + 1) := h
        _ = 2 * t + 2 * (m + 1) := by rw [ht]
        _ = 2 * (t + (m + 1)) := by rw [← Nat.mul_add]

theorem thm_countPairs_eq_choose2 (n : Nat) :
    countPairs n = choose2 n := by
  unfold choose2
  induction n with
  | zero => simp [countPairs]
  | succ k ih =>
      simp only [countPairs, ih]
      rcases dvd_two_mul_succ k with ⟨t, ht⟩
      have hmul : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by
        rw [show k + 1 + 1 = k + 2 from rfl, Nat.mul_add,
            Nat.mul_comm (k + 1) k, Nat.mul_comm (k + 1) 2]
      rw [hmul, ht]
      have h1 : 2 * t / 2 = t := Nat.mul_div_cancel_left t (by omega)
      have h2 : (2 * t + 2 * (k + 1)) / 2 = t + (k + 1) := by
        rw [← Nat.mul_add, Nat.mul_div_cancel_left _ (by omega)]
      rw [h1, h2]

theorem thm_dimBorel_card (n q : Nat) :
    1 + countPairs n * (q + 1) = dimBorel n q := by
  unfold dimBorel
  rw [thm_countPairs_eq_choose2]

theorem countGe2_replicate_one (n : Nat) :
    countGe2 (List.replicate n 1) = 0 := by
  induction n with
  | zero => simp [countGe2]
  | succ k ih => simp [List.replicate_succ, countGe2, ih]

theorem thm_dimParabolic_eq_Borel_of_all_ones (n q : Nat) :
    dimParabolic (List.replicate n 1) q = dimBorel n q := by
  unfold dimParabolic dimBorel
  rw [List.length_replicate, countGe2_replicate_one, Nat.add_zero]

theorem thm_dimParabolic_gl_one (q : Nat) :
    dimParabolic [1] q = q + 2 := by
  simp [dimParabolic, choose2, countGe2]
  omega

theorem thm_dimParabolic_gl_ge2 (n q : Nat) (hn : 2 ≤ n) :
    dimParabolic [n] q = q + 3 := by
  simp [dimParabolic, choose2, countGe2, hn]
  omega

/-! ## Section 4: S_alpha-Reduction & Disjointness Lemmas -/

def partialSumsFrom (acc : Nat) : List Nat → List Nat
  | [] => [acc]
  | a :: rest => acc :: partialSumsFrom (acc + a) rest

theorem mem_partialSumsFrom_ge (acc t : Nat) (alpha : List Nat)
    (h : t ∈ partialSumsFrom acc alpha) : acc ≤ t := by
  induction alpha generalizing acc with
  | nil =>
      simp [partialSumsFrom] at h
      omega
  | cons a rest ih =>
      simp [partialSumsFrom] at h
      rcases h with rfl | hr
      · omega
      · have := ih (acc + a) hr
        omega

/-- Key Step 1 lemma of Theorem 1.3:
    Any index t strictly between A_{u-1} and A_u is never a partial sum. -/
theorem thm_perm_kills_non_partial_sum (acc t a : Nat) (pre suff : List Nat)
    (hlo : acc + pre.sum < t) (hhi : t < acc + pre.sum + a) :
    t ∉ partialSumsFrom acc (pre ++ a :: suff) := by
  induction pre generalizing acc with
  | nil =>
      simp only [List.nil_append, List.sum_nil, Nat.add_zero] at *
      simp only [partialSumsFrom, List.mem_cons, not_or]
      constructor
      · omega
      · intro hmem
        have hge := mem_partialSumsFrom_ge (acc + a) t suff hmem
        omega
  | cons p rs ih =>
      simp only [List.cons_append, List.sum_cons, partialSumsFrom, List.mem_cons, not_or] at *
      constructor
      · omega
      · exact ih (acc + p) (by omega) (by omega)

/-- Key Step 2 lemma of Theorem 1.3:
    For r <= u, t in [A_{u-1}+1, A_u - 1], and k <= q,
    (t = A_{r-1}+1 ∧ k = 0) holds iff r = u ∧ t = A_{u-1}+1 ∧ alpha_u >= 2 ∧ k = 0. -/
theorem thm_perm_b_survival (Ar Au au t k : Nat)
    (hru : Ar ≤ Au) (hlo : Au + 1 ≤ t) (hhi : t + 1 ≤ Au + au)
    (hstrict : Ar < Au → Ar + 1 ≤ Au) :
    (t = Ar + 1 ∧ k = 0) ↔
    (Ar = Au ∧ t = Au + 1 ∧ 2 ≤ au ∧ k = 0) := by
  constructor
  · rintro ⟨ht, hk⟩
    have heq : Ar = Au := by
      by_cases h : Ar < Au
      · have := hstrict h; omega
      · omega
    subst heq
    exact ⟨rfl, ht, by omega, hk⟩
  · rintro ⟨rfl, ht, _, hk⟩
    exact ⟨ht, hk⟩

/-- Disjointness of d_u from b_{r,k} and c_{r,s,k}:
    When au >= 2, b = Au + 1 is strictly between Au and Au + au,
    so it is never a partial sum A_{s-1} or n. -/
theorem thm_d_disjoint_from_bc (acc au : Nat) (pre suff : List Nat) (hau : 2 ≤ au) :
    (acc + pre.sum + 1) ∉ partialSumsFrom acc (pre ++ au :: suff) := by
  exact thm_perm_kills_non_partial_sum acc (acc + pre.sum + 1) au pre suff
    (by omega) (by omega)

/-! ## Section 5: Multiplication Law Threshold & Exact Binomial Residues -/

theorem thm_gl_mul_threshold (n q : Nat) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    n * (q + 1) < 2 * (n - 1) * q ↔ 2 < (n - 2) * (q - 1) := by
  have ha : 2 * (n - 1) * q + 2 * q = 2 * n * q := by
    calc
      2 * (n - 1) * q + 2 * q = 2 * ((n - 1) * q + q) := by
        rw [Nat.mul_assoc, Nat.mul_add]
      _ = 2 * (n * q) := by
        congr 1
        calc
          (n - 1) * q + q = (n - 1) * q + 1 * q := by rw [Nat.one_mul]
          _ = (n - 1 + 1) * q := by rw [← Nat.add_mul]
          _ = n * q := by rw [Nat.sub_add_cancel (by omega)]
      _ = 2 * n * q := by rw [Nat.mul_assoc]
  have hb : (n - 2) * (q - 1) + (n - 2) + (2 * (q - 1) + 2) = n * q := by
    calc
      (n - 2) * (q - 1) + (n - 2) + (2 * (q - 1) + 2)
          = ((n - 2) * (q - 1) + (n - 2) * 1) + (2 * (q - 1) + 2 * 1) := by
            rw [Nat.mul_one, Nat.mul_one]
      _ = (n - 2) * ((q - 1) + 1) + 2 * ((q - 1) + 1) := by
            rw [← Nat.mul_add, ← Nat.mul_add]
      _ = (n - 2) * q + 2 * q := by rw [Nat.sub_add_cancel (by omega)]
      _ = (n - 2 + 2) * q := by rw [← Nat.add_mul]
      _ = n * q := by rw [Nat.sub_add_cancel hn]
  have hc : n * (q + 1) = n * q + n := by rw [Nat.mul_add, Nat.mul_one]
  have h2nq : 2 * n * q = n * q + n * q := by
    rw [Nat.mul_assoc, Nat.two_mul]
  have h2q : 2 * (q - 1) + 2 = 2 * q := by
    calc
      2 * (q - 1) + 2 = 2 * (q - 1) + 2 * 1 := by rw [Nat.mul_one]
      _ = 2 * ((q - 1) + 1) := by rw [← Nat.mul_add]
      _ = 2 * q := by rw [Nat.sub_add_cancel (by omega)]
  have hrel : 2 * (n - 1) * q + 2 = n * (q + 1) + (n - 2) * (q - 1) := by
    omega
  omega

/-- Pure-Init binomial coefficient (Pascal's triangle). -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => binom n k + binom n (k + 1)

theorem thm_gl_b0_sq_q_eq_2_n_4 : binom 4 2 % 2 = 0 := by decide

theorem thm_gl_b0_sq_q_eq_3_n_3 : (binom 5 2 - 3) % 3 = 1 := by decide

theorem thm_gl_b0_b1_q_eq_2_n_3 : binom 3 1 % 2 = 1 := by decide

theorem thm_gl_n2_b0_b2_coeff (q : Nat) (hq : 1 ≤ q) :
    (q - 1) + 1 = q := Nat.sub_add_cancel hq

/-! ## Section 6: Exact Kernel-Checked Verification of Theorem 1.1 (q = 2, 3, 4) -/

def coeffOf (p : Nat) (poly : List ((Nat × Nat) × Nat)) (key : Nat × Nat) : Nat :=
  (poly.foldl (fun acc (entry : (Nat × Nat) × Nat) =>
    if entry.1 == key then (acc + entry.2) % p else acc) 0) % p

def powAddMod (p qm a b : Nat) : List ((Nat × Nat) × Nat) :=
  (List.range (b + 1)).filterMap fun c =>
    if a + c < qm && b - c < qm then
      let cf := binom b c % p
      if cf == 0 then none else some ((a + c, b - c), cf)
    else none

def H2k (q k : Nat) : List ((Nat × Nat) × Nat) :=
  (List.range (q + 1)).filterMap fun i1 =>
    let s := q + k
    if i1 ≤ s && s - i1 ≤ q then
      some ((i1 * (q - 1), (s - i1) * (q - 1)), 1)
    else none

def applyT (p q : Nat) (poly : List ((Nat × Nat) × Nat)) : List ((Nat × Nat) × Nat) :=
  let qm := q * q
  poly.flatMap fun ((a, b), c) =>
    (powAddMod p qm a b).map fun (k, v) => (k, (c * v) % p)

def checkH2kInvariant (p q : Nat) : Bool :=
  (List.range (q + 1)).all fun k =>
    let h := H2k q k
    let th := applyT p q h
    let keys := (h.map Prod.fst) ++ (th.map Prod.fst)
    keys.all fun key => coeffOf p h key == coeffOf p th key

def rhsThm11 (p q k : Nat) : List ((Nat × Nat) × Nat) :=
  let qm := q * q
  let term1 :=
    let a := k * (q - 1) + (qm - q)
    if a < qm then [((a, 0), 1)] else []
  let term2 :=
    (List.range q).filterMap fun t =>
      let a := k * (q - 1) + t * (q - 1)
      let b := (q - t) * (q - 1)
      if a < qm && b < qm then some ((a, b), 1) else none
  let term3 :=
    if 1 ≤ k then
      let b := (k - 1) * (q - 1)
      if b < qm then [((qm - 1, b), (p - 1) % p)] else []
    else []
  term1 ++ term2 ++ term3

def checkThm11Identity (p q : Nat) : Bool :=
  (List.range (q + 1)).all fun k =>
    let lhs := H2k q k
    let rhs := rhsThm11 p q k
    let keys := (lhs.map Prod.fst) ++ (rhs.map Prod.fst)
    keys.all fun key => coeffOf p lhs key == coeffOf p rhs key

theorem thm_h2k_identity_check_q2 : checkThm11Identity 2 2 = true := by decide
theorem thm_h2k_identity_check_q3 : checkThm11Identity 3 3 = true := by decide
theorem thm_h2k_identity_check_q4 : checkThm11Identity 2 4 = true := by decide

theorem thm_h2k_invariant_check_q2 : checkH2kInvariant 2 2 = true := by decide
theorem thm_h2k_invariant_check_q3 : checkH2kInvariant 3 3 = true := by decide
theorem thm_h2k_invariant_check_q4 : checkH2kInvariant 2 4 = true := by decide

end GoyalLRS
