import Conjectures.EdgePublic.TothAdditiveCorrelation.Defs

namespace TothAddCorrProof
noncomputable section
open scoped Classical

/-! ### Section 1: 3-variable coefficient table and Vandermonde conjugation -/

abbrev ss_P3 := MvPolynomial (Fin 3) ℝ
abbrev ss_T3 := ℤ × ℤ × ℕ → ℝ

def ss_X0 : ss_P3 := MvPolynomial.X 0
def ss_X1 : ss_P3 := MvPolynomial.X 1
def ss_X2 : ss_P3 := MvPolynomial.X 2

def ss_d (i : Fin 3) (Q : ss_P3) : ss_P3 :=
  MvPolynomial.X i * MvPolynomial.pderiv i Q

lemma ss_d_add (i : Fin 3) (Q R : ss_P3) : ss_d i (Q + R) = ss_d i Q + ss_d i R := by
  simp [ss_d, mul_add]

lemma ss_d_sub (i : Fin 3) (Q R : ss_P3) : ss_d i (Q - R) = ss_d i Q - ss_d i R := by
  simp [ss_d, mul_sub]

lemma ss_d_neg (i : Fin 3) (Q : ss_P3) : ss_d i (-Q) = -ss_d i Q := by
  simp [ss_d]

lemma ss_d_mul (i : Fin 3) (Q R : ss_P3) : ss_d i (Q * R) = ss_d i Q * R + Q * ss_d i R := by
  simp only [ss_d, MvPolynomial.pderiv_mul]
  ring

lemma ss_d_C (i : Fin 3) (r : ℝ) : ss_d i (MvPolynomial.C r) = 0 := by
  simp [ss_d]

lemma ss_d_one (i : Fin 3) : ss_d i 1 = 0 := by
  simp [ss_d]

lemma ss_d_zero (i : Fin 3) : ss_d i 0 = 0 := by
  simp [ss_d]

lemma ss_d_X (i j : Fin 3) :
    ss_d i (MvPolynomial.X j) = if j = i then MvPolynomial.X i else 0 := by
  by_cases h : j = i
  · subst h; simp [ss_d]
  · simp [ss_d, h, MvPolynomial.pderiv_X_of_ne h]

lemma ss_d_X_pow (i j : Fin 3) (k : ℕ) :
    ss_d i ((MvPolynomial.X j : ss_P3) ^ k) =
      if j = i then (k : ss_P3) * (MvPolynomial.X i) ^ k else 0 := by
  induction k with
  | zero => simp [ss_d_one]
  | succ k ih =>
    rw [pow_succ, ss_d_mul, ih, ss_d_X]
    by_cases h : j = i
    · subst h; simp; ring
    · simp [h]

lemma ss_d_monomial (i : Fin 3) (m : Fin 3 →₀ ℕ) (r : ℝ) :
    ss_d i (MvPolynomial.monomial m r) = MvPolynomial.monomial m ((m i : ℝ) * r) := by
  rw [ss_d, MvPolynomial.X_mul_pderiv_monomial, nsmul_eq_mul, ← map_natCast MvPolynomial.C,
    MvPolynomial.C_mul_monomial]

def ss_act (Q : ss_P3) (H : ss_T3) : ss_T3 := fun ⟨a, b, d⟩ =>
  ∑ m ∈ Q.support,
    if m 2 ≤ d then Q.coeff m * H (a - (m 0 : ℤ), b - (m 1 : ℤ), d - m 2) else 0

lemma ss_act_eq_sum_of_subset (Q : ss_P3) (H : ss_T3) (s : Finset (Fin 3 →₀ ℕ))
    (hs : Q.support ⊆ s) (a b : ℤ) (d : ℕ) :
    ss_act Q H (a, b, d) =
      ∑ m ∈ s, if m 2 ≤ d then Q.coeff m * H (a - (m 0 : ℤ), b - (m 1 : ℤ), d - m 2) else 0 := by
  simp only [ss_act]
  refine Finset.sum_subset hs fun m _ hm => ?_
  rw [MvPolynomial.notMem_support_iff.mp hm]
  simp

lemma ss_act_monomial (m : Fin 3 →₀ ℕ) (r : ℝ) (H : ss_T3) (a b : ℤ) (d : ℕ) :
    ss_act (MvPolynomial.monomial m r) H (a, b, d) =
      if m 2 ≤ d then r * H (a - (m 0 : ℤ), b - (m 1 : ℤ), d - m 2) else 0 := by
  rw [ss_act_eq_sum_of_subset (MvPolynomial.monomial m r) H {m} MvPolynomial.support_monomial_subset]
  simp [MvPolynomial.coeff_monomial]

lemma ss_act_zero (H : ss_T3) : ss_act 0 H = 0 := by
  ext ⟨a, b, d⟩; simp [ss_act]

lemma ss_act_one (H : ss_T3) : ss_act 1 H = H := by
  ext ⟨a, b, d⟩
  change ss_act (MvPolynomial.monomial 0 1) H (a, b, d) = H (a, b, d)
  rw [ss_act_monomial]; simp

lemma ss_act_add (Q R : ss_P3) (H : ss_T3) : ss_act (Q + R) H = ss_act Q H + ss_act R H := by
  ext ⟨a, b, d⟩
  simp only [Pi.add_apply]
  have hQR : (Q + R).support ⊆ Q.support ∪ R.support := MvPolynomial.support_add
  rw [ss_act_eq_sum_of_subset (Q + R) H _ hQR,
    ss_act_eq_sum_of_subset Q H _ Finset.subset_union_left,
    ss_act_eq_sum_of_subset R H _ Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> ring

lemma ss_act_neg (Q : ss_P3) (H : ss_T3) : ss_act (-Q) H = -ss_act Q H := by
  have h := ss_act_add Q (-Q) H
  rw [add_neg_cancel, ss_act_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma ss_act_sub (Q R : ss_P3) (H : ss_T3) : ss_act (Q - R) H = ss_act Q H - ss_act R H := by
  rw [sub_eq_add_neg, ss_act_add, ss_act_neg, sub_eq_add_neg]

lemma ss_act_C (r : ℝ) (H : ss_T3) : ss_act (MvPolynomial.C r) H = r • H := by
  ext ⟨a, b, d⟩
  change ss_act (MvPolynomial.monomial 0 r) H (a, b, d) = r * H (a, b, d)
  rw [ss_act_monomial]; simp

lemma ss_act_map_zero (Q : ss_P3) : ss_act Q 0 = 0 := by
  ext ⟨a, b, d⟩; simp [ss_act]

lemma ss_act_map_add (Q : ss_P3) (H₁ H₂ : ss_T3) :
    ss_act Q (H₁ + H₂) = ss_act Q H₁ + ss_act Q H₂ := by
  ext ⟨a, b, d⟩
  simp only [ss_act, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

lemma ss_act_map_neg (Q : ss_P3) (H : ss_T3) : ss_act Q (-H) = -ss_act Q H := by
  have h := ss_act_map_add Q H (-H)
  rw [add_neg_cancel, ss_act_map_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

lemma ss_act_map_sub (Q : ss_P3) (H₁ H₂ : ss_T3) :
    ss_act Q (H₁ - H₂) = ss_act Q H₁ - ss_act Q H₂ := by
  rw [sub_eq_add_neg, ss_act_map_add, ss_act_map_neg, sub_eq_add_neg]

lemma ss_act_map_smul (Q : ss_P3) (c : ℝ) (H : ss_T3) :
    ss_act Q (c • H) = c • ss_act Q H := by
  ext ⟨a, b, d⟩
  simp only [ss_act, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

lemma ss_act_mul (Q R : ss_P3) (H : ss_T3) :
    ss_act (Q * R) H = ss_act Q (ss_act R H) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m₁ r₁ =>
    induction R using MvPolynomial.induction_on' with
    | monomial m₂ r₂ =>
      ext ⟨a, b, d⟩
      rw [MvPolynomial.monomial_mul_monomial, ss_act_monomial, ss_act_monomial]
      by_cases h1 : m₁ 2 ≤ d
      · simp only [h1, ↓reduceIte, ss_act_monomial]
        by_cases h2 : m₂ 2 ≤ d - m₁ 2
        · have h12 : m₁ 2 + m₂ 2 ≤ d := by omega
          simp only [Finsupp.add_apply, h12, h2, ↓reduceIte, Nat.cast_add]
          have ha : a - ((m₁ 0 : ℤ) + (m₂ 0 : ℤ)) = a - (m₁ 0 : ℤ) - (m₂ 0 : ℤ) := by omega
          have hb : b - ((m₁ 1 : ℤ) + (m₂ 1 : ℤ)) = b - (m₁ 1 : ℤ) - (m₂ 1 : ℤ) := by omega
          have hd : d - (m₁ 2 + m₂ 2) = d - m₁ 2 - m₂ 2 := by omega
          rw [ha, hb, hd]; ring
        · have h12 : ¬ (m₁ + m₂) 2 ≤ d := by simp only [Finsupp.add_apply]; omega
          simp only [h12, h2, ↓reduceIte, mul_zero]
      · have h12 : ¬ (m₁ + m₂) 2 ≤ d := by simp only [Finsupp.add_apply]; omega
        simp only [h12, h1, ↓reduceIte]
    | add R₁ R₂ ih₁ ih₂ =>
      rw [mul_add, ss_act_add, ih₁, ih₂, ss_act_add, ss_act_map_add]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [add_mul, ss_act_add, ih₁, ih₂, ss_act_add]

lemma ss_act_X0 (H : ss_T3) (a b : ℤ) (d : ℕ) :
    ss_act ss_X0 H (a, b, d) = H (a - 1, b, d) := by
  change ss_act (MvPolynomial.monomial (Finsupp.single 0 1) 1) H (a, b, d) = _
  rw [ss_act_monomial]; simp

lemma ss_act_X1 (H : ss_T3) (a b : ℤ) (d : ℕ) :
    ss_act ss_X1 H (a, b, d) = H (a, b - 1, d) := by
  change ss_act (MvPolynomial.monomial (Finsupp.single 1 1) 1) H (a, b, d) = _
  rw [ss_act_monomial]; simp

lemma ss_act_X2 (H : ss_T3) (a b : ℤ) (d : ℕ) :
    ss_act ss_X2 H (a, b, d) = if 1 ≤ d then H (a, b, d - 1) else 0 := by
  change ss_act (MvPolynomial.monomial (Finsupp.single 2 1) 1) H (a, b, d) = _
  rw [ss_act_monomial]; simp

def ss_toT3 (P : ss_P3) : ss_T3 := fun ⟨a, b, d⟩ =>
  if 0 ≤ a ∧ 0 ≤ b then
    P.coeff (Finsupp.single 0 a.toNat + Finsupp.single 1 b.toNat + Finsupp.single 2 d)
  else 0

lemma ss_toT3_zero : ss_toT3 0 = 0 := by
  ext ⟨a, b, d⟩; simp [ss_toT3]

lemma ss_toT3_add (P Q : ss_P3) : ss_toT3 (P + Q) = ss_toT3 P + ss_toT3 Q := by
  ext ⟨a, b, d⟩
  simp only [ss_toT3, Pi.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
  split_ifs <;> ring

lemma ss_toT3_sub (P Q : ss_P3) : ss_toT3 (P - Q) = ss_toT3 P - ss_toT3 Q := by
  ext ⟨a, b, d⟩
  simp only [ss_toT3, Pi.sub_apply, MvPolynomial.coeff_sub]
  split_ifs <;> ring

lemma ss_toT3_smul (c : ℝ) (P : ss_P3) : ss_toT3 (c • P) = c • ss_toT3 P := by
  ext ⟨a, b, d⟩
  simp only [ss_toT3, Pi.smul_apply, smul_eq_mul, MvPolynomial.coeff_smul]
  split_ifs <;> ring

lemma ss_toT3_sum {ι : Type*} (s : Finset ι) (f : ι → ss_P3) :
    ss_toT3 (∑ i ∈ s, f i) = ∑ i ∈ s, ss_toT3 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ss_toT3_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ss_toT3_add, ih]

lemma ss_finsupp_fin3_eq (m : Fin 3 →₀ ℕ) :
    m = Finsupp.single 0 (m 0) + Finsupp.single 1 (m 1) + Finsupp.single 2 (m 2) := by
  ext i; fin_cases i <;> simp

lemma ss_toT3_monomial (m : Fin 3 →₀ ℕ) (r : ℝ) (a b : ℤ) (d : ℕ) :
    ss_toT3 (MvPolynomial.monomial m r) (a, b, d) =
      if a = (m 0 : ℤ) ∧ b = (m 1 : ℤ) ∧ d = m 2 then r else 0 := by
  simp only [ss_toT3, MvPolynomial.coeff_monomial]
  by_cases h : a = (m 0 : ℤ) ∧ b = (m 1 : ℤ) ∧ d = m 2
  · rcases h with ⟨rfl, rfl, rfl⟩
    have hm : m = Finsupp.single 0 ((m 0 : ℤ).toNat) + Finsupp.single 1 ((m 1 : ℤ).toNat) +
        Finsupp.single 2 (m 2) := by
      simpa using ss_finsupp_fin3_eq m
    simp only [Int.natCast_nonneg, and_self, ↓reduceIte, ← hm]
  · simp only [h, ↓reduceIte]
    split_ifs with hnn heq
    · exfalso; apply h
      have h0 := congr_arg (fun f : Fin 3 →₀ ℕ => f 0) heq
      have h1 := congr_arg (fun f : Fin 3 →₀ ℕ => f 1) heq
      have h2 := congr_arg (fun f : Fin 3 →₀ ℕ => f 2) heq
      simp at h0 h1 h2
      omega
    · rfl
    · rfl

lemma ss_act_toT3 (Q R : ss_P3) : ss_act Q (ss_toT3 R) = ss_toT3 (Q * R) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m₁ r₁ =>
    induction R using MvPolynomial.induction_on' with
    | monomial m₂ r₂ =>
      ext ⟨a, b, d⟩
      rw [MvPolynomial.monomial_mul_monomial, ss_act_monomial, ss_toT3_monomial, ss_toT3_monomial]
      simp only [Finsupp.add_apply, Nat.cast_add]
      split_ifs with h1 h2 h3 h4
      · ring
      · exfalso; omega
      · exfalso; omega
      · ring
      · exfalso; omega
      · ring
    | add R₁ R₂ ih₁ ih₂ =>
      rw [mul_add, ss_toT3_add, ss_act_map_add, ih₁, ih₂, ss_toT3_add]
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [add_mul, ss_act_add, ih₁, ih₂, ss_toT3_add]

def ss_th (i : Fin 3) (H : ss_T3) : ss_T3 := fun ⟨a, b, d⟩ =>
  match i with
  | 0 => (a : ℝ) * H (a, b, d)
  | 1 => (b : ℝ) * H (a, b, d)
  | 2 => (d : ℝ) * H (a, b, d)

lemma ss_th_add (i : Fin 3) (H₁ H₂ : ss_T3) : ss_th i (H₁ + H₂) = ss_th i H₁ + ss_th i H₂ := by
  ext ⟨a, b, d⟩; fin_cases i <;> simp [ss_th] <;> ring

lemma ss_th_sub (i : Fin 3) (H₁ H₂ : ss_T3) : ss_th i (H₁ - H₂) = ss_th i H₁ - ss_th i H₂ := by
  ext ⟨a, b, d⟩; fin_cases i <;> simp [ss_th] <;> ring

lemma ss_th_neg (i : Fin 3) (H : ss_T3) : ss_th i (-H) = -ss_th i H := by
  ext ⟨a, b, d⟩; fin_cases i <;> simp [ss_th]

lemma ss_th_smul (i : Fin 3) (c : ℝ) (H : ss_T3) : ss_th i (c • H) = c • ss_th i H := by
  ext ⟨a, b, d⟩; fin_cases i <;> simp [ss_th] <;> ring

lemma ss_th_act (i : Fin 3) (Q : ss_P3) (H : ss_T3) :
    ss_th i (ss_act Q H) = ss_act (ss_d i Q) H + ss_act Q (ss_th i H) := by
  induction Q using MvPolynomial.induction_on' with
  | monomial m r =>
    ext ⟨a, b, d⟩
    rw [ss_d_monomial]
    fin_cases i
    · simp only [ss_th, Pi.add_apply, ss_act_monomial]
      split_ifs <;> push_cast <;> ring
    · simp only [ss_th, Pi.add_apply, ss_act_monomial]
      split_ifs <;> push_cast <;> ring
    · simp only [ss_th, Pi.add_apply, ss_act_monomial]
      split_ifs with h
      · have hd : ((d - m 2 : ℕ) : ℝ) = (d : ℝ) - (m 2 : ℝ) := Nat.cast_sub h
        have h2 : m ⟨2, by decide⟩ = m 2 := rfl
        rw [hd, h2]; ring
      · ring
  | add Q₁ Q₂ ih₁ ih₂ =>
    rw [ss_act_add, ss_th_add, ih₁, ih₂, ss_d_add, ss_act_add, ss_act_add]
    ext ⟨a, b, d⟩; simp; ring

lemma ss_th_toT3 (i : Fin 3) (P : ss_P3) : ss_th i (ss_toT3 P) = ss_toT3 (ss_d i P) := by
  have h := ss_th_act i P (ss_toT3 1)
  rw [ss_act_toT3, mul_one, ss_act_toT3, mul_one] at h
  have h0 : ss_th i (ss_toT3 1) = 0 := by
    ext ⟨a, b, d⟩
    have h1 : (1 : ss_P3) = MvPolynomial.monomial 0 1 := rfl
    rw [h1]
    fin_cases i <;> (simp only [ss_th, ss_toT3_monomial, Pi.zero_apply]; split_ifs with hc <;> simp_all)
  rw [h0, ss_act_map_zero, add_zero] at h
  exact h

def ss_div1 (F : ss_T3) : ss_T3 := fun ⟨a, b, d⟩ =>
  ∑ p ∈ Finset.range (d + 1), F (a + 1 + (p : ℤ), b, d - p)

def ss_div2 (F : ss_T3) : ss_T3 := fun ⟨a, b, d⟩ =>
  ∑ q ∈ Finset.range (d + 1), F (a, b + 1 + (q : ℤ), d - q)

lemma ss_div1_add (F G : ss_T3) : ss_div1 (F + G) = ss_div1 F + ss_div1 G := by
  ext ⟨a, b, d⟩; simp [ss_div1, Finset.sum_add_distrib]

lemma ss_div2_add (F G : ss_T3) : ss_div2 (F + G) = ss_div2 F + ss_div2 G := by
  ext ⟨a, b, d⟩; simp [ss_div2, Finset.sum_add_distrib]

lemma ss_div1_smul (c : ℝ) (F : ss_T3) : ss_div1 (c • F) = c • ss_div1 F := by
  ext ⟨a, b, d⟩; simp [ss_div1, Finset.mul_sum]

lemma ss_div2_smul (c : ℝ) (F : ss_T3) : ss_div2 (c • F) = c • ss_div2 F := by
  ext ⟨a, b, d⟩; simp [ss_div2, Finset.mul_sum]

lemma ss_act_X0_sub_X2_div1 (F : ss_T3) : ss_act (ss_X0 - ss_X2) (ss_div1 F) = F := by
  ext ⟨a, b, d⟩
  rw [ss_act_sub, Pi.sub_apply, ss_act_X0, ss_act_X2]
  cases d with
  | zero => simp [ss_div1]
  | succ d =>
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, ss_div1]
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range (d + 1), F (a - 1 + 1 + ((k + 1 : ℕ) : ℤ), b, d + 1 - (k + 1)) =
        ∑ p ∈ Finset.range (d + 1), F (a + 1 + (p : ℤ), b, d - p) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : a - 1 + 1 + ((k + 1 : ℕ) : ℤ) = a + 1 + (k : ℤ) := by push_cast; omega
      have h2 : d + 1 - (k + 1) = d - k := Nat.succ_sub_succ d k
      rw [h1, h2]
    rw [hshift]
    simp

lemma ss_div1_act_X0_sub_X2 (F : ss_T3) : ss_div1 (ss_act (ss_X0 - ss_X2) F) = F := by
  ext ⟨a, b, d⟩
  simp only [ss_div1, ss_act_sub, Pi.sub_apply, ss_act_X0, ss_act_X2]
  induction d generalizing a with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, add_sub_cancel_right, Nat.sub_zero,
      le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
    have htail : ∑ k ∈ Finset.range (d + 1),
        (F (a + 1 + ((k + 1 : ℕ) : ℤ) - 1, b, d + 1 - (k + 1)) -
          if 1 ≤ d + 1 - (k + 1) then F (a + 1 + ((k + 1 : ℕ) : ℤ), b, d + 1 - (k + 1) - 1) else 0) =
        F (a + 1, b, d) := by
      convert ih (a + 1) using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : a + 1 + ((k + 1 : ℕ) : ℤ) - 1 = a + 1 + 1 + (k : ℤ) - 1 := by push_cast; omega
      have h2 : a + 1 + ((k + 1 : ℕ) : ℤ) = a + 1 + 1 + (k : ℤ) := by push_cast; omega
      rw [h1, h2]; simp
    rw [htail]; ring

lemma ss_act_X1_sub_X2_div2 (F : ss_T3) : ss_act (ss_X1 - ss_X2) (ss_div2 F) = F := by
  ext ⟨a, b, d⟩
  rw [ss_act_sub, Pi.sub_apply, ss_act_X1, ss_act_X2]
  cases d with
  | zero => simp [ss_div2]
  | succ d =>
    simp only [le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel, ss_div2]
    rw [Finset.sum_range_succ']
    have hshift : ∑ k ∈ Finset.range (d + 1), F (a, b - 1 + 1 + ((k + 1 : ℕ) : ℤ), d + 1 - (k + 1)) =
        ∑ q ∈ Finset.range (d + 1), F (a, b + 1 + (q : ℤ), d - q) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : b - 1 + 1 + ((k + 1 : ℕ) : ℤ) = b + 1 + (k : ℤ) := by push_cast; omega
      have h2 : d + 1 - (k + 1) = d - k := Nat.succ_sub_succ d k
      rw [h1, h2]
    rw [hshift]
    simp

lemma ss_div2_act_X1_sub_X2 (F : ss_T3) : ss_div2 (ss_act (ss_X1 - ss_X2) F) = F := by
  ext ⟨a, b, d⟩
  simp only [ss_div2, ss_act_sub, Pi.sub_apply, ss_act_X1, ss_act_X2]
  induction d generalizing b with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, add_zero, add_sub_cancel_right, Nat.sub_zero,
      le_add_iff_nonneg_left, zero_le, ↓reduceIte, Nat.add_sub_cancel]
    have htail : ∑ k ∈ Finset.range (d + 1),
        (F (a, b + 1 + ((k + 1 : ℕ) : ℤ) - 1, d + 1 - (k + 1)) -
          if 1 ≤ d + 1 - (k + 1) then F (a, b + 1 + ((k + 1 : ℕ) : ℤ), d + 1 - (k + 1) - 1) else 0) =
        F (a, b + 1, d) := by
      convert ih (b + 1) using 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : b + 1 + ((k + 1 : ℕ) : ℤ) - 1 = b + 1 + 1 + (k : ℤ) - 1 := by push_cast; omega
      have h2 : b + 1 + ((k + 1 : ℕ) : ℤ) = b + 1 + 1 + (k : ℤ) := by push_cast; omega
      rw [h1, h2]; simp
    rw [htail]; ring

def ss_P_poly : ss_P3 := (ss_X0 - ss_X2) * (ss_X1 - ss_X2)

lemma ss_act_P_injective : Function.Injective (ss_act ss_P_poly) := by
  intro H₁ H₂ h
  have h1 : ss_act (ss_X0 - ss_X2) (ss_act (ss_X1 - ss_X2) H₁) =
      ss_act (ss_X0 - ss_X2) (ss_act (ss_X1 - ss_X2) H₂) := by
    simpa [ss_P_poly, ss_act_mul] using h
  have h2 := congr_arg ss_div1 h1
  rw [ss_div1_act_X0_sub_X2, ss_div1_act_X0_sub_X2] at h2
  have h3 := congr_arg ss_div2 h2
  rwa [ss_div2_act_X1_sub_X2, ss_div2_act_X1_sub_X2] at h3

lemma ss_act_P_pow_injective (k : ℕ) : Function.Injective (ss_act (ss_P_poly ^ k)) := by
  induction k with
  | zero => intro H₁ H₂ h; simpa [ss_act_one] using h
  | succ k ih =>
    intro H₁ H₂ h
    rw [pow_succ', ss_act_mul, ss_act_mul] at h
    exact ih (ss_act_P_injective h)

def ss_mulDelta (F : ss_T3) : ss_T3 :=
  ss_div2 (ss_div1 (ss_act (ss_X0 - ss_X1) F))

lemma ss_mulDelta_add (F G : ss_T3) : ss_mulDelta (F + G) = ss_mulDelta F + ss_mulDelta G := by
  simp [ss_mulDelta, ss_act_map_add, ss_div1_add, ss_div2_add]

lemma ss_mulDelta_smul (c : ℝ) (F : ss_T3) : ss_mulDelta (c • F) = c • ss_mulDelta F := by
  simp [ss_mulDelta, ss_act_map_smul, ss_div1_smul, ss_div2_smul]

lemma ss_mulDelta_zero : ss_mulDelta 0 = 0 := by
  have h := ss_mulDelta_smul 0 (0 : ss_T3)
  simpa using h

lemma ss_mulDelta_sum {ι : Type*} (s : Finset ι) (f : ι → ss_T3) :
    ss_mulDelta (∑ i ∈ s, f i) = ∑ i ∈ s, ss_mulDelta (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [ss_mulDelta_zero]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, ss_mulDelta_add, ih]

lemma ss_act_P_mulDelta (F : ss_T3) :
    ss_act ss_P_poly (ss_mulDelta F) = ss_act (ss_X0 - ss_X1) F := by
  rw [ss_P_poly, ss_act_mul, ss_mulDelta, ss_act_X1_sub_X2_div2, ss_act_X0_sub_X2_div1]

def ss_L0 (H : ss_T3) : ss_T3 := fun ⟨a, b, d⟩ =>
  ((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - ((d : ℝ) + 1) ^ 2) * H (a, b, d)

lemma ss_L0_eq (H : ss_T3) :
    ss_L0 H = ss_th 0 (ss_th 0 H) + ss_th 1 (ss_th 1 H) -
      (ss_th 2 (ss_th 2 H) + (2 : ℝ) • ss_th 2 H + H) := by
  ext ⟨a, b, d⟩
  simp only [ss_L0, ss_th, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

lemma ss_act_P3_th_sq (i : Fin 3) (P : ss_P3) (H : ss_T3) :
    ss_act (P ^ 3) (ss_th i (ss_th i H)) =
      ss_act (P ^ 2) (ss_th i (ss_th i (ss_act P H))) -
      ss_act (P * ss_d i (ss_d i P)) (ss_act P H) -
      (2 : ℝ) • ss_act (ss_d i P * P) (ss_th i (ss_act P H)) +
      (2 : ℝ) • ss_act (ss_d i P ^ 2) (ss_act P H) := by
  set M := ss_act P H
  have h1 : ss_act P (ss_th i H) = ss_th i M - ss_act (ss_d i P) H := by
    have := ss_th_act i P H; exact eq_sub_of_add_eq' this.symm
  have h1' : ss_act (P ^ 2) (ss_th i H) = ss_act P (ss_th i M) - ss_act (ss_d i P) M := by
    rw [pow_two, ss_act_mul, h1, ss_act_map_sub, ← ss_act_mul, mul_comm P (ss_d i P), ss_act_mul]
  have h2 : ss_act P (ss_th i (ss_th i H)) =
      ss_th i (ss_th i M) - ss_act (ss_d i (ss_d i P)) H - (2 : ℝ) • ss_act (ss_d i P) (ss_th i H) := by
    have ha := ss_th_act i P (ss_th i H)
    have hb := ss_th_act i (ss_d i P) H
    have hc : ss_th i (ss_th i M) =
        ss_th i (ss_act (ss_d i P) H) + ss_th i (ss_act P (ss_th i H)) := by
      rw [← ss_th_add, ← ss_th_act]
    rw [ha, hb] at hc
    ext ⟨a, b, d⟩
    have hpt := congr_fun hc (a, b, d)
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpt ⊢
    linarith
  have hsq : ss_act (ss_d i P) (ss_act (ss_d i P) M) = ss_act (ss_d i P ^ 2) M := by
    rw [← ss_act_mul, pow_two]
  have hmid : ss_act (P ^ 2) (ss_act (ss_d i (ss_d i P)) H) = ss_act (P * ss_d i (ss_d i P)) M := by
    rw [← ss_act_mul, ← ss_act_mul]; congr 1; ring
  have hthird : ss_act (P ^ 2) (ss_act (ss_d i P) (ss_th i H)) =
      ss_act (ss_d i P * P) (ss_th i M) - ss_act (ss_d i P ^ 2) M := by
    calc ss_act (P ^ 2) (ss_act (ss_d i P) (ss_th i H))
        = ss_act (ss_d i P) (ss_act (P ^ 2) (ss_th i H)) := by
            rw [← ss_act_mul, ← ss_act_mul, mul_comm (P ^ 2)]
      _ = ss_act (ss_d i P) (ss_act P (ss_th i M) - ss_act (ss_d i P) M) := by rw [h1']
      _ = ss_act (ss_d i P * P) (ss_th i M) - ss_act (ss_d i P ^ 2) M := by
            rw [ss_act_map_sub, ← ss_act_mul, hsq]
  calc ss_act (P ^ 3) (ss_th i (ss_th i H))
      = ss_act (P ^ 2) (ss_act P (ss_th i (ss_th i H))) := by rw [← ss_act_mul, ← pow_succ]
    _ = ss_act (P ^ 2) (ss_th i (ss_th i M)) -
        ss_act (P ^ 2) (ss_act (ss_d i (ss_d i P)) H) -
        (2 : ℝ) • ss_act (P ^ 2) (ss_act (ss_d i P) (ss_th i H)) := by
          rw [h2, ss_act_map_sub, ss_act_map_sub, ss_act_map_smul]
    _ = ss_act (P ^ 2) (ss_th i (ss_th i M)) -
        ss_act (P * ss_d i (ss_d i P)) M -
        (2 : ℝ) • (ss_act (ss_d i P * P) (ss_th i M) - ss_act (ss_d i P ^ 2) M) := by
          rw [hmid, hthird]
    _ = ss_act (P ^ 2) (ss_th i (ss_th i M)) -
        ss_act (P * ss_d i (ss_d i P)) M -
        (2 : ℝ) • ss_act (ss_d i P * P) (ss_th i M) +
        (2 : ℝ) • ss_act (ss_d i P ^ 2) M := by
          ext ⟨a, b, d⟩
          simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          ring

lemma ss_act_P3_th2 (P : ss_P3) (H : ss_T3) :
    ss_act (P ^ 3) (ss_th 2 H) =
      ss_act (P ^ 2) (ss_th 2 (ss_act P H)) - ss_act (P * ss_d 2 P) (ss_act P H) := by
  have h1 : ss_act P (ss_th 2 H) = ss_th 2 (ss_act P H) - ss_act (ss_d 2 P) H := by
    have := ss_th_act 2 P H; exact eq_sub_of_add_eq' this.symm
  have h2 : ss_act (P ^ 2) (ss_act (ss_d 2 P) H) = ss_act (P * ss_d 2 P) (ss_act P H) := by
    rw [← ss_act_mul, ← ss_act_mul]; congr 1; ring
  calc ss_act (P ^ 3) (ss_th 2 H)
      = ss_act (P ^ 2) (ss_act P (ss_th 2 H)) := by rw [← ss_act_mul, ← pow_succ]
    _ = ss_act (P ^ 2) (ss_th 2 (ss_act P H)) - ss_act (P ^ 2) (ss_act (ss_d 2 P) H) := by
          rw [h1, ss_act_map_sub]
    _ = ss_act (P ^ 2) (ss_th 2 (ss_act P H)) - ss_act (P * ss_d 2 P) (ss_act P H) := by
          rw [h2]

def ss_A_poly : ss_P3 := ss_P_poly * (ss_X0 - ss_X1)

def ss_rhsOp (F : ss_P3) : ss_P3 :=
  ss_A_poly * (ss_d 0 (ss_d 0 F) + ss_d 1 (ss_d 1 F) - ss_d 2 (ss_d 2 F) - (2 : ss_P3) * ss_d 2 F) +
  (2 : ss_P3) * ss_X0 * (ss_X1 - ss_X2) ^ 2 * ss_d 0 F -
  (2 : ss_P3) * ss_X1 * (ss_X0 - ss_X2) ^ 2 * ss_d 1 F -
  (2 : ss_P3) * ss_X2 * (ss_X0 - ss_X1) * (ss_X0 + ss_X1 - (2 : ss_P3) * ss_X2) * ss_d 2 F

def ss_rhsOp_T3 (F : ss_T3) : ss_T3 :=
  ss_act ss_A_poly (ss_th 0 (ss_th 0 F) + ss_th 1 (ss_th 1 F) - ss_th 2 (ss_th 2 F) - (2 : ℝ) • ss_th 2 F) +
  ss_act ((2 : ss_P3) * ss_X0 * (ss_X1 - ss_X2) ^ 2) (ss_th 0 F) -
  ss_act ((2 : ss_P3) * ss_X1 * (ss_X0 - ss_X2) ^ 2) (ss_th 1 F) -
  ss_act ((2 : ss_P3) * ss_X2 * (ss_X0 - ss_X1) * (ss_X0 + ss_X1 - (2 : ss_P3) * ss_X2)) (ss_th 2 F)

lemma ss_rhsOp_toT3 (F : ss_P3) : ss_rhsOp_T3 (ss_toT3 F) = ss_toT3 (ss_rhsOp F) := by
  have h2 : (2 : ℝ) • ss_d 2 F = (2 : ss_P3) * ss_d 2 F := by
    rw [Algebra.smul_def, map_ofNat]
  simp only [ss_rhsOp_T3, ss_rhsOp, ss_th_toT3, ← ss_toT3_smul, h2, ← ss_toT3_add,
    ← ss_toT3_sub, ss_act_toT3]

lemma ss_d_P_poly_0 : ss_d 0 ss_P_poly = ss_X0 * (ss_X1 - ss_X2) := by
  simp [ss_P_poly, ss_d_mul, ss_d_sub, ss_X0, ss_X1, ss_X2, ss_d_X]

lemma ss_d_P_poly_1 : ss_d 1 ss_P_poly = (ss_X0 - ss_X2) * ss_X1 := by
  simp [ss_P_poly, ss_d_mul, ss_d_sub, ss_X0, ss_X1, ss_X2, ss_d_X]

lemma ss_d_P_poly_2 : ss_d 2 ss_P_poly = -ss_X2 * (ss_X1 - ss_X2) - (ss_X0 - ss_X2) * ss_X2 := by
  simp only [ss_P_poly, ss_d_mul, ss_d_sub, ss_X0, ss_X1, ss_X2, ss_d_X]
  simp; ring

lemma ss_dd_P_poly_0 : ss_d 0 (ss_d 0 ss_P_poly) = ss_X0 * (ss_X1 - ss_X2) := by
  rw [ss_d_P_poly_0]
  simp [ss_d_mul, ss_d_sub, ss_X0, ss_X1, ss_X2, ss_d_X]

lemma ss_dd_P_poly_1 : ss_d 1 (ss_d 1 ss_P_poly) = (ss_X0 - ss_X2) * ss_X1 := by
  rw [ss_d_P_poly_1]
  simp [ss_d_mul, ss_d_sub, ss_X0, ss_X1, ss_X2, ss_d_X]

lemma ss_dd_P_poly_2 : ss_d 2 (ss_d 2 ss_P_poly) =
    -ss_X2 * (ss_X1 - ss_X2) + (2 : ss_P3) * ss_X2 ^ 2 - (ss_X0 - ss_X2) * ss_X2 := by
  rw [ss_d_P_poly_2]
  simp [ss_d_sub, ss_d_neg, ss_d_mul, ss_X0, ss_X1, ss_X2, ss_d_X]
  ring

lemma ss_vandermonde_conj (F : ss_T3) :
    ss_act (ss_P_poly ^ 3) (ss_L0 (ss_mulDelta F)) = ss_act ss_P_poly (ss_rhsOp_T3 F) := by
  set H := ss_mulDelta F
  have hM : ss_act ss_P_poly H = ss_act (ss_X0 - ss_X1) F := ss_act_P_mulDelta F
  have hth0M : ss_th 0 (ss_act ss_P_poly H) =
      ss_act ss_X0 F + ss_act (ss_X0 - ss_X1) (ss_th 0 F) := by
    rw [hM, ss_th_act, ss_d_sub]; simp [ss_X0, ss_X1, ss_d_X]
  have hth00M : ss_th 0 (ss_th 0 (ss_act ss_P_poly H)) =
      ss_act ss_X0 F + (2 : ℝ) • ss_act ss_X0 (ss_th 0 F) +
      ss_act (ss_X0 - ss_X1) (ss_th 0 (ss_th 0 F)) := by
    rw [hth0M, ss_th_add, ss_th_act, ss_th_act, ss_d_sub]
    simp only [ss_X0, ss_X1, ss_d_X, ↓reduceIte, Fin.isValue, Fin.reduceEq, sub_zero]
    ext ⟨a, b, d⟩; simp; ring
  have hth1M : ss_th 1 (ss_act ss_P_poly H) =
      -ss_act ss_X1 F + ss_act (ss_X0 - ss_X1) (ss_th 1 F) := by
    rw [hM, ss_th_act, ss_d_sub]; simp [ss_X0, ss_X1, ss_d_X, ss_act_neg]
  have hth11M : ss_th 1 (ss_th 1 (ss_act ss_P_poly H)) =
      -ss_act ss_X1 F - (2 : ℝ) • ss_act ss_X1 (ss_th 1 F) +
      ss_act (ss_X0 - ss_X1) (ss_th 1 (ss_th 1 F)) := by
    rw [hth1M, ss_th_add, ss_th_neg, ss_th_act, ss_th_act, ss_d_sub]
    simp only [ss_X0, ss_X1, ss_d_X, Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_sub, ss_act_neg]
    ext ⟨a, b, d⟩; simp; ring
  have hth2M : ss_th 2 (ss_act ss_P_poly H) = ss_act (ss_X0 - ss_X1) (ss_th 2 F) := by
    rw [hM, ss_th_act, ss_d_sub]; simp [ss_X0, ss_X1, ss_d_X, ss_act_zero]
  have hth22M : ss_th 2 (ss_th 2 (ss_act ss_P_poly H)) =
      ss_act (ss_X0 - ss_X1) (ss_th 2 (ss_th 2 F)) := by
    rw [hth2M, ss_th_act, ss_d_sub]; simp [ss_X0, ss_X1, ss_d_X, ss_act_zero]
  have hlhs : ss_act (ss_P_poly ^ 3) (ss_L0 H) =
      ss_act (ss_P_poly ^ 3) (ss_th 0 (ss_th 0 H)) +
      ss_act (ss_P_poly ^ 3) (ss_th 1 (ss_th 1 H)) -
      ss_act (ss_P_poly ^ 3) (ss_th 2 (ss_th 2 H)) -
      (2 : ℝ) • ss_act (ss_P_poly ^ 3) (ss_th 2 H) -
      ss_act (ss_P_poly ^ 2) (ss_act ss_P_poly H) := by
    rw [ss_L0_eq, ss_act_map_sub, ss_act_map_add, ss_act_map_add, ss_act_map_add, ss_act_map_smul]
    have hP3 : ss_act (ss_P_poly ^ 3) H = ss_act (ss_P_poly ^ 2) (ss_act ss_P_poly H) := by
      rw [← ss_act_mul, ← pow_succ]
    rw [hP3]
    ext ⟨a, b, d⟩; simp; ring
  rw [hlhs, ss_act_P3_th_sq 0, ss_act_P3_th_sq 1, ss_act_P3_th_sq 2, ss_act_P3_th2]
  rw [hth00M, hth0M, hth11M, hth1M, hth22M, hth2M, hM]
  have hsmul : ∀ (r : ℝ) (Q : ss_P3) (G : ss_T3), r • ss_act Q G = ss_act (MvPolynomial.C r * Q) G := by
    intro r Q G; rw [ss_act_mul, ss_act_C]
  simp only [ss_act_map_add, ss_act_map_sub, ss_act_map_neg, ss_act_map_smul, smul_add, smul_sub,
    smul_neg, ← ss_act_mul, ss_rhsOp_T3, hsmul]
  -- Now every single term on both sides is of the form ± ss_act (poly) (basis_elem)!
  have hcoeffF :
      ss_P_poly ^ 2 * ss_X0 -
      ss_P_poly * ss_d 0 (ss_d 0 ss_P_poly) * (ss_X0 - ss_X1) -
      MvPolynomial.C 2 * (ss_d 0 ss_P_poly * ss_P_poly * ss_X0) +
      MvPolynomial.C 2 * (ss_d 0 ss_P_poly ^ 2 * (ss_X0 - ss_X1)) +
      (-ss_P_poly ^ 2 * ss_X1 -
        ss_P_poly * ss_d 1 (ss_d 1 ss_P_poly) * (ss_X0 - ss_X1) +
        MvPolynomial.C 2 * (ss_d 1 ss_P_poly * ss_P_poly * ss_X1) +
        MvPolynomial.C 2 * (ss_d 1 ss_P_poly ^ 2 * (ss_X0 - ss_X1))) -
      (-ss_P_poly * ss_d 2 (ss_d 2 ss_P_poly) * (ss_X0 - ss_X1) +
        MvPolynomial.C 2 * (ss_d 2 ss_P_poly ^ 2 * (ss_X0 - ss_X1))) +
      MvPolynomial.C 2 * (ss_P_poly * ss_d 2 ss_P_poly * (ss_X0 - ss_X1)) -
      ss_P_poly ^ 2 * (ss_X0 - ss_X1) = 0 := by
    rw [ss_dd_P_poly_0, ss_dd_P_poly_1, ss_dd_P_poly_2, ss_d_P_poly_0, ss_d_P_poly_1, ss_d_P_poly_2]
    simp only [ss_P_poly, map_ofNat]
    ring
  have hcoeff0 :
      ss_P_poly ^ 2 * (MvPolynomial.C 2 * ss_X0) -
      MvPolynomial.C 2 * (ss_d 0 ss_P_poly * ss_P_poly * (ss_X0 - ss_X1)) =
      ss_P_poly * ((2 : ss_P3) * ss_X0 * (ss_X1 - ss_X2) ^ 2) := by
    rw [ss_d_P_poly_0]; simp only [ss_P_poly, map_ofNat]; ring
  have hcoeff1 :
      -(ss_P_poly ^ 2 * (MvPolynomial.C 2 * ss_X1)) -
      MvPolynomial.C 2 * (ss_d 1 ss_P_poly * ss_P_poly * (ss_X0 - ss_X1)) =
      -(ss_P_poly * ((2 : ss_P3) * ss_X1 * (ss_X0 - ss_X2) ^ 2)) := by
    rw [ss_d_P_poly_1]; simp only [ss_P_poly, map_ofNat]; ring
  have hcoeff2 :
      MvPolynomial.C 2 * (ss_d 2 ss_P_poly * ss_P_poly * (ss_X0 - ss_X1)) -
      MvPolynomial.C 2 * (ss_P_poly ^ 2 * (ss_X0 - ss_X1)) =
      -(ss_P_poly * (MvPolynomial.C 2 * ss_A_poly)) -
      ss_P_poly * ((2 : ss_P3) * ss_X2 * (ss_X0 - ss_X1) * (ss_X0 + ss_X1 - (2 : ss_P3) * ss_X2)) := by
    rw [ss_d_P_poly_2]; simp only [ss_A_poly, ss_P_poly, map_ofNat]; ring
  have hcoeff00 : ss_P_poly ^ 2 * (ss_X0 - ss_X1) = ss_P_poly * ss_A_poly := by
    simp only [ss_A_poly]; ring
  have hcomb :
      ss_act (ss_P_poly ^ 2 * ss_X0 -
        ss_P_poly * ss_d 0 (ss_d 0 ss_P_poly) * (ss_X0 - ss_X1) -
        MvPolynomial.C 2 * (ss_d 0 ss_P_poly * ss_P_poly * ss_X0) +
        MvPolynomial.C 2 * (ss_d 0 ss_P_poly ^ 2 * (ss_X0 - ss_X1)) +
        (-ss_P_poly ^ 2 * ss_X1 -
          ss_P_poly * ss_d 1 (ss_d 1 ss_P_poly) * (ss_X0 - ss_X1) +
          MvPolynomial.C 2 * (ss_d 1 ss_P_poly * ss_P_poly * ss_X1) +
          MvPolynomial.C 2 * (ss_d 1 ss_P_poly ^ 2 * (ss_X0 - ss_X1))) -
        (-ss_P_poly * ss_d 2 (ss_d 2 ss_P_poly) * (ss_X0 - ss_X1) +
          MvPolynomial.C 2 * (ss_d 2 ss_P_poly ^ 2 * (ss_X0 - ss_X1))) +
        MvPolynomial.C 2 * (ss_P_poly * ss_d 2 ss_P_poly * (ss_X0 - ss_X1)) -
        ss_P_poly ^ 2 * (ss_X0 - ss_X1)) F +
      ss_act (ss_P_poly ^ 2 * (MvPolynomial.C 2 * ss_X0) -
        MvPolynomial.C 2 * (ss_d 0 ss_P_poly * ss_P_poly * (ss_X0 - ss_X1))) (ss_th 0 F) +
      ss_act (-(ss_P_poly ^ 2 * (MvPolynomial.C 2 * ss_X1)) -
        MvPolynomial.C 2 * (ss_d 1 ss_P_poly * ss_P_poly * (ss_X0 - ss_X1))) (ss_th 1 F) +
      ss_act (MvPolynomial.C 2 * (ss_d 2 ss_P_poly * ss_P_poly * (ss_X0 - ss_X1)) -
        MvPolynomial.C 2 * (ss_P_poly ^ 2 * (ss_X0 - ss_X1))) (ss_th 2 F) +
      ss_act (ss_P_poly ^ 2 * (ss_X0 - ss_X1)) (ss_th 0 (ss_th 0 F)) +
      ss_act (ss_P_poly ^ 2 * (ss_X0 - ss_X1)) (ss_th 1 (ss_th 1 F)) -
      ss_act (ss_P_poly ^ 2 * (ss_X0 - ss_X1)) (ss_th 2 (ss_th 2 F)) =
      ss_act (ss_P_poly * ss_A_poly) (ss_th 0 (ss_th 0 F)) +
      ss_act (ss_P_poly * ss_A_poly) (ss_th 1 (ss_th 1 F)) -
      ss_act (ss_P_poly * ss_A_poly) (ss_th 2 (ss_th 2 F)) -
      ss_act (ss_P_poly * (MvPolynomial.C 2 * ss_A_poly)) (ss_th 2 F) +
      ss_act (ss_P_poly * ((2 : ss_P3) * ss_X0 * (ss_X1 - ss_X2) ^ 2)) (ss_th 0 F) -
      ss_act (ss_P_poly * ((2 : ss_P3) * ss_X1 * (ss_X0 - ss_X2) ^ 2)) (ss_th 1 F) -
      ss_act (ss_P_poly * ((2 : ss_P3) * ss_X2 * (ss_X0 - ss_X1) * (ss_X0 + ss_X1 - (2 : ss_P3) * ss_X2)))
        (ss_th 2 F) := by
    rw [hcoeffF, ss_act_zero, zero_add, hcoeff0, hcoeff1, hcoeff2, hcoeff00]
    simp only [ss_act_sub, ss_act_neg]
    ext ⟨a, b, d⟩; simp; ring
  rw [← hcomb]
  simp only [ss_act_add, ss_act_sub, ss_act_neg, neg_mul]
  ext ⟨a, b, d⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-! ### Section 2: Action of `ss_rhsOp` on `p_L` and products -/

def ss_p (L : ℕ) : ss_P3 := ss_X0 ^ L + ss_X1 ^ L - ss_X2 ^ L

def ss_gamma (F G : ss_P3) : ss_P3 :=
  ss_d 0 F * ss_d 0 G + ss_d 1 F * ss_d 1 G - ss_d 2 F * ss_d 2 G

lemma ss_rhsOp_add (F G : ss_P3) : ss_rhsOp (F + G) = ss_rhsOp F + ss_rhsOp G := by
  simp only [ss_rhsOp, ss_d_add]; ring

lemma ss_rhsOp_mul (F G : ss_P3) :
    ss_rhsOp (F * G) = F * ss_rhsOp G + G * ss_rhsOp F + (2 : ss_P3) * ss_A_poly * ss_gamma F G := by
  simp only [ss_rhsOp, ss_gamma, ss_d_mul, ss_d_add]; ring

lemma ss_rhsOp_one : ss_rhsOp 1 = 0 := by
  simp only [ss_rhsOp, ss_d_one, ss_d_zero]; ring

lemma ss_gamma_add_left (F₁ F₂ G : ss_P3) :
    ss_gamma (F₁ + F₂) G = ss_gamma F₁ G + ss_gamma F₂ G := by
  simp only [ss_gamma, ss_d_add]; ring

lemma ss_gamma_mul_left (F₁ F₂ G : ss_P3) :
    ss_gamma (F₁ * F₂) G = F₁ * ss_gamma F₂ G + F₂ * ss_gamma F₁ G := by
  simp only [ss_gamma, ss_d_mul]; ring

lemma ss_gamma_comm (F G : ss_P3) : ss_gamma F G = ss_gamma G F := by
  simp only [ss_gamma]; ring

lemma ss_gamma_one_left (G : ss_P3) : ss_gamma 1 G = 0 := by
  simp only [ss_gamma, ss_d_one]; ring

lemma ss_cons_erase_of_mem {ι : Type*} [DecidableEq ι] {x i : ι} {s : Finset ι}
    (hx : x ∉ s) (hi : i ∈ s) :
    (Finset.cons x s hx).erase i = Finset.cons x (s.erase i) (by simp [hx]) := by
  have hne : x ≠ i := fun h => hx (h ▸ hi)
  ext y
  simp only [Finset.mem_erase, Finset.mem_cons]
  constructor
  · rintro ⟨hyi, rfl | hys⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨hyi, hys⟩
  · rintro (rfl | ⟨hyi, hys⟩)
    · exact ⟨hne, Or.inl rfl⟩
    · exact ⟨hyi, Or.inr hys⟩

lemma ss_gamma_prod_left {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ss_P3) (G : ss_P3) :
    ss_gamma (∏ i ∈ s, f i) G = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * ss_gamma (f i) G := by
  induction s using Finset.cons_induction with
  | empty => simp [ss_gamma_one_left]
  | cons x s hx ih =>
    rw [Finset.prod_cons, ss_gamma_mul_left, ih, Finset.sum_cons, Finset.erase_cons]
    rw [Finset.mul_sum]
    have hcongr : ∑ i ∈ s, f x * ((∏ j ∈ s.erase i, f j) * ss_gamma (f i) G) =
        ∑ i ∈ s, (∏ j ∈ (Finset.cons x s hx).erase i, f j) * ss_gamma (f i) G := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ss_cons_erase_of_mem hx hi, Finset.prod_cons]; ring
    rw [hcongr, add_comm]

lemma ss_rhsOp_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ss_P3) :
    ss_rhsOp (∏ i ∈ s, f i) =
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j) * ss_rhsOp (f i)) +
      ss_A_poly * ∑ i ∈ s, ∑ j ∈ s.erase i,
        (∏ k ∈ (s.erase i).erase j, f k) * ss_gamma (f i) (f j) := by
  induction s using Finset.cons_induction with
  | empty => simp [ss_rhsOp_one]
  | cons x s hx ih =>
    rw [Finset.prod_cons, ss_rhsOp_mul, ih, ss_gamma_comm, ss_gamma_prod_left]
    rw [Finset.sum_cons, Finset.erase_cons]
    have h1 : f x * ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * ss_rhsOp (f i) =
        ∑ i ∈ s, (∏ j ∈ (Finset.cons x s hx).erase i, f j) * ss_rhsOp (f i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ss_cons_erase_of_mem hx hi, Finset.prod_cons]; ring
    have hdouble :
        ∑ i ∈ Finset.cons x s hx, ∑ j ∈ (Finset.cons x s hx).erase i,
          (∏ k ∈ ((Finset.cons x s hx).erase i).erase j, f k) * ss_gamma (f i) (f j) =
        (∑ j ∈ s, (∏ k ∈ s.erase j, f k) * ss_gamma (f x) (f j)) +
        (∑ i ∈ s, (∏ k ∈ s.erase i, f k) * ss_gamma (f i) (f x)) +
        f x * ∑ i ∈ s, ∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, f k) * ss_gamma (f i) (f j) := by
      rw [Finset.sum_cons, Finset.erase_cons]
      have hinner : ∀ i ∈ s,
          ∑ j ∈ (Finset.cons x s hx).erase i,
            (∏ k ∈ ((Finset.cons x s hx).erase i).erase j, f k) * ss_gamma (f i) (f j) =
          (∏ k ∈ s.erase i, f k) * ss_gamma (f i) (f x) +
          f x * ∑ j ∈ s.erase i, (∏ k ∈ (s.erase i).erase j, f k) * ss_gamma (f i) (f j) := by
        intro i hi
        rw [ss_cons_erase_of_mem hx hi, Finset.sum_cons, Finset.erase_cons, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [ss_cons_erase_of_mem (by simp [hx]) hj, Finset.prod_cons]; ring
      rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    rw [hdouble]
    have hsymm : ∑ j ∈ s, (∏ k ∈ s.erase j, f k) * ss_gamma (f x) (f j) =
        ∑ i ∈ s, (∏ k ∈ s.erase i, f k) * ss_gamma (f i) (f x) := by
      refine Finset.sum_congr rfl fun i _ => by rw [ss_gamma_comm]
    rw [← hsymm, mul_add, h1]
    ring

lemma ss_d_p (i : Fin 3) (L : ℕ) :
    ss_d i (ss_p L) =
      match i with
      | 0 => (L : ss_P3) * ss_X0 ^ L
      | 1 => (L : ss_P3) * ss_X1 ^ L
      | 2 => -((L : ss_P3) * ss_X2 ^ L) := by
  fin_cases i <;> simp [ss_p, ss_d_add, ss_d_sub, ss_X0, ss_X1, ss_X2, ss_d_X_pow]

lemma ss_gamma_p (L₁ L₂ : ℕ) :
    ss_gamma (ss_p L₁) (ss_p L₂) = (L₁ : ss_P3) * (L₂ : ss_P3) * ss_p (L₁ + L₂) := by
  rw [ss_gamma, ss_d_p 0, ss_d_p 0, ss_d_p 1, ss_d_p 1, ss_d_p 2, ss_d_p 2,
    ss_p, pow_add, pow_add, pow_add]
  ring

lemma ss_geom_sum_pair (u v : ss_P3) (L : ℕ) (hL : 1 ≤ L) :
    (u - v) * ∑ a ∈ Finset.Ico 1 L, u ^ a * v ^ (L - a) = u ^ L * v - u * v ^ L := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL
  clear hL
  induction m with
  | zero => simp
  | succ m ih =>
    have hsplit : Finset.Ico 1 (m + 1 + 1) = insert (m + 1) (Finset.Ico 1 (m + 1)) := by
      ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have hstep : ∑ a ∈ Finset.Ico 1 (m + 1), u ^ a * v ^ (m + 1 + 1 - a) =
        v * ∑ a ∈ Finset.Ico 1 (m + 1), u ^ a * v ^ (m + 1 - a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha => ?_
      simp only [Finset.mem_Ico] at ha
      have hexp : m + 1 + 1 - a = (m + 1 - a) + 1 := by omega
      rw [hexp, pow_succ]; ring
    rw [hstep, mul_add]
    have h2 : (u - v) * (v * ∑ a ∈ Finset.Ico 1 (m + 1), u ^ a * v ^ (m + 1 - a)) =
        v * ((u - v) * ∑ a ∈ Finset.Ico 1 (m + 1), u ^ a * v ^ (m + 1 - a)) := by ring
    rw [h2, ih]
    have hsub : m + 1 + 1 - (m + 1) = 1 := by omega
    rw [hsub]; ring

lemma ss_rhsOp_p (L : ℕ) (hL : 1 ≤ L) :
    ss_rhsOp (ss_p L) =
      ss_A_poly * ((L : ss_P3) * ss_p L +
        (L : ss_P3) * ∑ a ∈ Finset.Ico 1 L, ss_p a * ss_p (L - a)) := by
  have hsum : ∑ a ∈ Finset.Ico 1 L, ss_p a * ss_p (L - a) =
      ((L - 1 : ℕ) : ss_P3) * ss_X0 ^ L + ((L - 1 : ℕ) : ss_P3) * ss_X1 ^ L +
      ((L - 1 : ℕ) : ss_P3) * ss_X2 ^ L +
      (2 : ss_P3) * (∑ a ∈ Finset.Ico 1 L, ss_X0 ^ a * ss_X1 ^ (L - a)) -
      (2 : ss_P3) * (∑ a ∈ Finset.Ico 1 L, ss_X0 ^ a * ss_X2 ^ (L - a)) -
      (2 : ss_P3) * (∑ a ∈ Finset.Ico 1 L, ss_X1 ^ a * ss_X2 ^ (L - a)) := by
    have hexp : ∀ a ∈ Finset.Ico 1 L, ss_p a * ss_p (L - a) =
        ss_X0 ^ L + ss_X1 ^ L + ss_X2 ^ L +
        (ss_X0 ^ a * ss_X1 ^ (L - a) + ss_X1 ^ a * ss_X0 ^ (L - a)) -
        (ss_X0 ^ a * ss_X2 ^ (L - a) + ss_X2 ^ a * ss_X0 ^ (L - a)) -
        (ss_X1 ^ a * ss_X2 ^ (L - a) + ss_X2 ^ a * ss_X1 ^ (L - a)) := by
      intro a ha
      simp only [Finset.mem_Ico] at ha
      have hadd : a + (L - a) = L := Nat.add_sub_of_le (le_of_lt ha.2)
      simp only [ss_p]
      have h0 : ss_X0 ^ a * ss_X0 ^ (L - a) = ss_X0 ^ L := by rw [← pow_add, hadd]
      have h1 : ss_X1 ^ a * ss_X1 ^ (L - a) = ss_X1 ^ L := by rw [← pow_add, hadd]
      have h2 : ss_X2 ^ a * ss_X2 ^ (L - a) = ss_X2 ^ L := by rw [← pow_add, hadd]
      linear_combination h0 + h1 + h2
    rw [Finset.sum_congr rfl hexp]
    have hrev : ∀ u v : ss_P3,
        ∑ a ∈ Finset.Ico 1 L, u ^ a * v ^ (L - a) =
        ∑ a ∈ Finset.Ico 1 L, v ^ a * u ^ (L - a) := by
      intro u v
      refine Finset.sum_bij (fun a _ => L - a) ?_ ?_ ?_ ?_
      · intro a ha; simp only [Finset.mem_Ico] at ha ⊢; omega
      · intro a₁ ha₁ a₂ ha₂ h; simp only [Finset.mem_Ico] at ha₁ ha₂; omega
      · intro b hb; refine ⟨L - b, ?_, ?_⟩ <;> (simp only [Finset.mem_Ico] at hb ⊢; omega)
      · intro a ha; simp only [Finset.mem_Ico] at ha
        have : L - (L - a) = a := by omega
        rw [this, mul_comm]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
      nsmul_eq_mul]
    rw [← hrev ss_X0 ss_X1, ← hrev ss_X0 ss_X2, ← hrev ss_X1 ss_X2]
    ring
  rw [hsum]
  have hcast : ((L - 1 : ℕ) : ss_P3) = (L : ss_P3) - 1 := by
    rw [Nat.cast_sub hL, Nat.cast_one]
  rw [hcast]
  have hg01 := ss_geom_sum_pair ss_X0 ss_X1 L hL
  have hg02 := ss_geom_sum_pair ss_X0 ss_X2 L hL
  have hg12 := ss_geom_sum_pair ss_X1 ss_X2 L hL
  have hA01 : ss_A_poly * (∑ a ∈ Finset.Ico 1 L, ss_X0 ^ a * ss_X1 ^ (L - a)) =
      ss_P_poly * (ss_X0 ^ L * ss_X1 - ss_X0 * ss_X1 ^ L) := by
    rw [ss_A_poly, mul_assoc, hg01]
  have hA02 : ss_A_poly * (∑ a ∈ Finset.Ico 1 L, ss_X0 ^ a * ss_X2 ^ (L - a)) =
      (ss_X1 - ss_X2) * (ss_X0 - ss_X1) * (ss_X0 ^ L * ss_X2 - ss_X0 * ss_X2 ^ L) := by
    have : ss_A_poly = (ss_X1 - ss_X2) * (ss_X0 - ss_X1) * (ss_X0 - ss_X2) := by
      simp [ss_A_poly, ss_P_poly]; ring
    rw [this, mul_assoc, hg02]
  have hA12 : ss_A_poly * (∑ a ∈ Finset.Ico 1 L, ss_X1 ^ a * ss_X2 ^ (L - a)) =
      (ss_X0 - ss_X2) * (ss_X0 - ss_X1) * (ss_X1 ^ L * ss_X2 - ss_X1 * ss_X2 ^ L) := by
    have : ss_A_poly = (ss_X0 - ss_X2) * (ss_X0 - ss_X1) * (ss_X1 - ss_X2) := by
      simp [ss_A_poly, ss_P_poly]; ring
    rw [this, mul_assoc, hg12]
  have hd0 : ss_d 0 (ss_p L) = (L : ss_P3) * ss_X0 ^ L := ss_d_p 0 L
  have hd1 : ss_d 1 (ss_p L) = (L : ss_P3) * ss_X1 ^ L := ss_d_p 1 L
  have hd2 : ss_d 2 (ss_p L) = -((L : ss_P3) * ss_X2 ^ L) := ss_d_p 2 L
  have hdd0 : ss_d 0 (ss_d 0 (ss_p L)) = (L : ss_P3) ^ 2 * ss_X0 ^ L := by
    rw [hd0, ss_d_mul]
    have hL0 : ss_d 0 (L : ss_P3) = 0 := by rw [← map_natCast MvPolynomial.C, ss_d_C]
    rw [hL0, ss_X0, ss_d_X_pow]; simp; ring
  have hdd1 : ss_d 1 (ss_d 1 (ss_p L)) = (L : ss_P3) ^ 2 * ss_X1 ^ L := by
    rw [hd1, ss_d_mul]
    have hL1 : ss_d 1 (L : ss_P3) = 0 := by rw [← map_natCast MvPolynomial.C, ss_d_C]
    rw [hL1, ss_X1, ss_d_X_pow]; simp; ring
  have hdd2 : ss_d 2 (ss_d 2 (ss_p L)) = -((L : ss_P3) ^ 2 * ss_X2 ^ L) := by
    rw [hd2, ss_d_neg, ss_d_mul]
    have hL2 : ss_d 2 (L : ss_P3) = 0 := by rw [← map_natCast MvPolynomial.C, ss_d_C]
    rw [hL2, ss_X2, ss_d_X_pow]; simp; ring
  rw [ss_rhsOp, hdd0, hdd1, hdd2, hd0, hd1, hd2]
  have hdist :
      ss_A_poly * ((L : ss_P3) * ss_p L + (L : ss_P3) *
        (((L : ss_P3) - 1) * ss_X0 ^ L + ((L : ss_P3) - 1) * ss_X1 ^ L +
          ((L : ss_P3) - 1) * ss_X2 ^ L +
          2 * ∑ a ∈ Finset.Ico 1 L, ss_X0 ^ a * ss_X1 ^ (L - a) -
          2 * ∑ a ∈ Finset.Ico 1 L, ss_X0 ^ a * ss_X2 ^ (L - a) -
          2 * ∑ a ∈ Finset.Ico 1 L, ss_X1 ^ a * ss_X2 ^ (L - a))) =
      ss_A_poly * ((L : ss_P3) * ss_p L + (L : ss_P3) * (((L : ss_P3) - 1) * ss_X0 ^ L +
        ((L : ss_P3) - 1) * ss_X1 ^ L + ((L : ss_P3) - 1) * ss_X2 ^ L)) +
      (2 : ss_P3) * (L : ss_P3) * (ss_A_poly * ∑ a ∈ Finset.Ico 1 L, ss_X0 ^ a * ss_X1 ^ (L - a)) -
      (2 : ss_P3) * (L : ss_P3) * (ss_A_poly * ∑ a ∈ Finset.Ico 1 L, ss_X0 ^ a * ss_X2 ^ (L - a)) -
      (2 : ss_P3) * (L : ss_P3) * (ss_A_poly * ∑ a ∈ Finset.Ico 1 L, ss_X1 ^ a * ss_X2 ^ (L - a)) := by
    ring
  rw [hdist, hA01, hA02, hA12]
  simp only [ss_A_poly, ss_P_poly, ss_p]
  ring

/-! ### Section 3: Orbits, split/merge under `swap`, and exact eigenvalues of `snTransp` -/

def ss_orbit {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) : Finset α :=
  Finset.univ.filter fun y => σ.SameCycle x y

def ss_orbits {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : Finset (Finset α) :=
  Finset.univ.image (ss_orbit σ)

lemma ss_mem_orbit {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x y : α) :
    y ∈ ss_orbit σ x ↔ σ.SameCycle x y := by
  simp [ss_orbit]

lemma ss_self_mem_orbit {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    x ∈ ss_orbit σ x := by
  simp [ss_orbit, Equiv.Perm.SameCycle.rfl]

lemma ss_orbit_eq_of_mem {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) {x y : α}
    (h : y ∈ ss_orbit σ x) : ss_orbit σ y = ss_orbit σ x := by
  rw [ss_mem_orbit] at h
  ext z; simp only [ss_mem_orbit]
  exact ⟨fun hyz => h.trans hyz, fun hxz => h.symm.trans hxz⟩

lemma ss_orbit_card_pos {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    0 < (ss_orbit σ x).card :=
  Finset.card_pos.mpr ⟨x, ss_self_mem_orbit σ x⟩

lemma ss_orbit_eq_of_mem_orbits {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    {O : Finset α} (hO : O ∈ ss_orbits σ) {x : α} (hx : x ∈ O) : ss_orbit σ x = O := by
  rcases Finset.mem_image.mp hO with ⟨y, _, rfl⟩
  exact ss_orbit_eq_of_mem σ hx

lemma ss_orbits_pairwiseDisjoint {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (ss_orbits σ : Set (Finset α)).PairwiseDisjoint id := by
  intro O₁ hO₁ O₂ hO₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  exact hne ((ss_orbit_eq_of_mem_orbits σ hO₁ hx₁).symm.trans (ss_orbit_eq_of_mem_orbits σ hO₂ hx₂))

lemma ss_orbits_biUnion {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) :
    (ss_orbits σ).biUnion id = Finset.univ := by
  ext x; simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨ss_orbit σ x, Finset.mem_image_of_mem _ (Finset.mem_univ x), ss_self_mem_orbit σ x⟩

lemma ss_sum_over_orbits {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (σ : Equiv.Perm α) (f : α → β) :
    ∑ x : α, f x = ∑ O ∈ ss_orbits σ, ∑ x ∈ O, f x := by
  have h := Finset.sum_biUnion (ss_orbits_pairwiseDisjoint σ) (f := f)
  rw [ss_orbits_biUnion] at h
  exact h

lemma ss_orbit_card_eq_one_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    (ss_orbit σ x).card = 1 ↔ σ x = x := by
  constructor
  · intro h
    have hmem : σ x ∈ ss_orbit σ x := by
      rw [ss_mem_orbit]; exact ⟨1, by simp⟩
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp h
    have hx : x ∈ ({y} : Finset α) := hy ▸ ss_self_mem_orbit σ x
    rw [Finset.mem_singleton] at hx
    subst hx
    rw [hy, Finset.mem_singleton] at hmem
    exact hmem
  · intro h
    have hsub : ss_orbit σ x = {x} := by
      ext y; simp only [ss_mem_orbit, Finset.mem_singleton]
      constructor
      · rintro ⟨k, rfl⟩
        have hfix : ∀ m : ℤ, (σ ^ m) x = x := by
          intro m
          induction m using Int.induction_on with
          | zero => simp
          | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, h, ih]
          | pred n ih =>
            have hinv : σ⁻¹ x = x := by rw [Equiv.Perm.inv_eq_iff_eq]; exact h.symm
            rw [sub_eq_add_neg, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
        exact hfix k
      · rintro rfl; exact Equiv.Perm.SameCycle.rfl
    rw [hsub, Finset.card_singleton]

lemma ss_orbit_eq_support_cycleOf {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)
    {x : α} (hx : σ x ≠ x) :
    ss_orbit σ x = (σ.cycleOf x).support := by
  ext y
  simp only [ss_mem_orbit, Equiv.Perm.mem_support, ne_eq, Equiv.Perm.cycleOf_apply]
  by_cases h : σ.SameCycle x y
  · simp only [h, true_iff, ↓reduceIte]
    intro hy
    have hfix := (ss_orbit_card_eq_one_iff σ y).mpr hy
    have heq : ss_orbit σ x = ss_orbit σ y := (ss_orbit_eq_of_mem σ (by rwa [ss_mem_orbit])).symm
    exact hx ((ss_orbit_card_eq_one_iff σ x).mp (heq ▸ hfix))
  · simp [h]

lemma ss_pow_mem_orbit {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) (k : ℕ) :
    (σ ^ k) x ∈ ss_orbit σ x := by
  rw [ss_mem_orbit]; exact ⟨(k : ℤ), by simp⟩

lemma ss_pow_card_orbit_apply {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    (σ ^ (ss_orbit σ x).card) x = x := by
  by_cases hx : σ x = x
  · rw [(ss_orbit_card_eq_one_iff σ x).mpr hx, pow_one, hx]
  · rw [ss_orbit_eq_support_cycleOf σ hx, ← (σ.isCycle_cycleOf hx).orderOf,
      ← Equiv.Perm.cycleOf_pow_apply_self, pow_orderOf_eq_one]; simp

lemma ss_pow_orbit_injOn {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    Set.InjOn (fun k : ℕ => (σ ^ k) x) (Finset.range (ss_orbit σ x).card : Set ℕ) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  dsimp only at hab
  by_cases hx : σ x = x
  · rw [(ss_orbit_card_eq_one_iff σ x).mpr hx] at ha hb; omega
  · have hord : orderOf (σ.cycleOf x) = (ss_orbit σ x).card := by
      rw [ss_orbit_eq_support_cycleOf σ hx, (σ.isCycle_cycleOf hx).orderOf]
    have hle_case : ∀ u v : ℕ, u < (ss_orbit σ x).card → v < (ss_orbit σ x).card →
        (σ ^ u) x = (σ ^ v) x → u ≤ v → u = v := by
      intro u v hu hv huv hle
      have hdiff : ((σ.cycleOf x) ^ (v - u)) x = x := by
        rw [Equiv.Perm.cycleOf_pow_apply_self]
        have h1 : (σ ^ (v - u)) ((σ ^ u) x) = (σ ^ v) x := by
          rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hle]
        rw [← huv] at h1
        exact (σ ^ u).injective (by
          rw [← Equiv.Perm.mul_apply, ← pow_add, add_comm, pow_add, Equiv.Perm.mul_apply, h1])
      have hc : (σ.cycleOf x) ^ (v - u) = 1 := by
        ext y
        by_cases hy : σ.SameCycle x y
        · rcases hy with ⟨k, rfl⟩
          have hcomm : (σ.cycleOf x) ^ (v - u) * (σ.cycleOf x) ^ k =
              (σ.cycleOf x) ^ k * (σ.cycleOf x) ^ (v - u) := by
            rw [← zpow_natCast, ← zpow_add, ← zpow_add, add_comm]
          rw [← Equiv.Perm.cycleOf_zpow_apply_self, ← Equiv.Perm.mul_apply, hcomm,
            Equiv.Perm.mul_apply, hdiff]; simp
        · have hfix : ∀ m : ℕ, ((σ.cycleOf x) ^ m) y = y := by
            intro m; induction m with
            | zero => simp
            | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, ihm, Equiv.Perm.cycleOf_apply_of_not_sameCycle hy]
          simp [hfix]
      have hdvd : orderOf (σ.cycleOf x) ∣ (v - u) := orderOf_dvd_of_pow_eq_one hc
      rw [hord] at hdvd
      have hlt : v - u < (ss_orbit σ x).card := by omega
      have hzero : v - u = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      omega
    rcases le_total a b with hle | hle
    · exact hle_case a b ha hb hab hle
    · exact (hle_case b a hb ha hab.symm hle).symm

lemma ss_orbit_eq_image_range {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α) :
    ss_orbit σ x = (Finset.range (ss_orbit σ x).card).image (fun k => (σ ^ k) x) := by
  refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩
    exact ss_pow_mem_orbit σ x k
  · rw [Finset.card_image_of_injOn (ss_pow_orbit_injOn σ x), Finset.card_range]

lemma ss_pow_orbit_eq_iff {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) (x : α)
    {a b : ℕ} (ha : a < (ss_orbit σ x).card) (hb : b < (ss_orbit σ x).card) :
    (σ ^ a) x = (σ ^ b) x ↔ a = b :=
  ⟨fun h => ss_pow_orbit_injOn σ x (Finset.mem_range.mpr ha) (Finset.mem_range.mpr hb) h,
    fun h => h ▸ rfl⟩

lemma ss_exists_pow_eq_of_zpow {α : Type*} [Fintype α] [DecidableEq α] (τ : Equiv.Perm α)
    (x : α) (z : ℤ) : ∃ m : ℕ, (τ ^ z) x = (τ ^ m) x := by
  have hsc : τ.SameCycle x ((τ ^ z) x) := ⟨z, rfl⟩
  obtain ⟨m, _, _, hm⟩ := hsc.exists_pow_eq
  exact ⟨m, hm.symm⟩

def ss_cycleProd {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (w : ℕ → R) (σ : Equiv.Perm α) : R :=
  ∏ O ∈ ss_orbits σ, w O.card

lemma ss_cycleProd_split {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (w : ℕ → R) (σ : Equiv.Perm α) (i : α) (a : ℕ)
    (ha1 : 1 ≤ a) (ha2 : a < (ss_orbit σ i).card) :
    ss_cycleProd w (σ * Equiv.swap i ((σ ^ a) i)) =
      (∏ O ∈ (ss_orbits σ).erase (ss_orbit σ i), w O.card) *
        w a * w ((ss_orbit σ i).card - a) := by
  set L := (ss_orbit σ i).card with hL_def
  set j := (σ ^ a) i
  set τ := σ * Equiv.swap i j
  set S1 : Finset α := (Finset.Icc 1 a).image (fun k => (σ ^ k) i)
  set S2 : Finset α := (Finset.range (L - a)).image (fun m => (σ ^ (a + 1 + m)) i)
  have hS1_card : S1.card = a := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.coe_Icc, Set.mem_Icc] at hk₁ hk₂
      exact (ss_pow_orbit_eq_iff σ i (by omega) (by omega)).mp h
  have hS2_card : S2.card = L - a := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro m₁ hm₁ m₂ hm₂ h
      simp only [Finset.coe_range, Set.mem_Iio] at hm₁ hm₂
      dsimp only at h
      by_cases h1 : a + 1 + m₁ < L
      · by_cases h2 : a + 1 + m₂ < L
        · have := (ss_pow_orbit_eq_iff σ i (by omega) (by omega)).mp h
          omega
        · have hm2 : a + 1 + m₂ = L := by omega
          rw [hm2, hL_def, ss_pow_card_orbit_apply] at h
          have := (ss_pow_orbit_eq_iff σ i (a := a + 1 + m₁) (b := 0) (by omega) (by omega)).mp
            (by simpa [pow_zero] using h)
          omega
      · have hm1 : a + 1 + m₁ = L := by omega
        rw [hm1, hL_def, ss_pow_card_orbit_apply] at h
        by_cases h2 : a + 1 + m₂ < L
        · have := (ss_pow_orbit_eq_iff σ i (a := 0) (b := a + 1 + m₂) (by omega) (by omega)).mp
            (by simpa [pow_zero] using h)
          omega
        · omega
  have hτ_on_S1 : ∀ k : ℕ, 1 ≤ k → k < a → τ ((σ ^ k) i) = (σ ^ (k + 1)) i := by
    intro k hk1 hk2
    have hne_i : (σ ^ k) i ≠ i := by
      intro h
      have := (ss_pow_orbit_eq_iff σ i (a := k) (b := 0) (by omega) (by omega)).mp (by simpa using h)
      omega
    have hne_j : (σ ^ k) i ≠ j := by
      intro h
      have := (ss_pow_orbit_eq_iff σ i (a := k) (b := a) (by omega) (by omega)).mp h
      omega
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_i hne_j]
    rw [pow_succ', Equiv.Perm.mul_apply]
  have hτ_on_j : τ j = (σ ^ 1) i := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_right, pow_one]
  have hτ_pow_j : ∀ m : ℕ, m ≤ a - 1 → (τ ^ (m + 1)) j = (σ ^ (m + 1)) i := by
    intro m hm
    induction m with
    | zero => simpa using hτ_on_j
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      exact hτ_on_S1 (m + 1) (by omega) (by omega)
  have hτ_pow_j_a : (τ ^ a) j = j := by
    have := hτ_pow_j (a - 1) le_rfl
    have ha' : a - 1 + 1 = a := by omega
    rwa [ha'] at this
  have hS1_eq_orbit : ss_orbit τ j = S1 := by
    ext y
    simp only [ss_mem_orbit, S1, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨z, rfl⟩
      have hdiv : ∀ q : ℕ, (τ ^ (a * q)) j = j := by
        intro q; induction q with
        | zero => simp
        | succ q ihq => rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hτ_pow_j_a, ihq]
      have hmod : ∀ m : ℕ, (τ ^ m) j = (τ ^ (m % a)) j := by
        intro m
        conv_lhs => rw [← Nat.div_add_mod m a, add_comm, pow_add, Equiv.Perm.mul_apply, hdiv]
      obtain ⟨m, hm⟩ := ss_exists_pow_eq_of_zpow τ j z
      rw [hm, hmod m]
      by_cases hr : m % a = 0
      · rw [hr, pow_zero, Equiv.Perm.coe_one, id_eq]
        exact ⟨a, ⟨ha1, le_rfl⟩, rfl⟩
      · have hlt : m % a < a := Nat.mod_lt m (by omega)
        refine ⟨m % a, ⟨by omega, le_of_lt hlt⟩, ?_⟩
        have := hτ_pow_j (m % a - 1) (by omega)
        have hsub : m % a - 1 + 1 = m % a := by omega
        rw [hsub] at this; exact this.symm
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      refine ⟨(k : ℤ), ?_⟩
      simp only [zpow_natCast]
      have := hτ_pow_j (k - 1) (by omega)
      have hsub : k - 1 + 1 = k := by omega
      rwa [hsub] at this
  have hτ_on_i : τ i = (σ ^ (a + 1)) i := by
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_left, j, pow_succ']
  have hτ_on_S2 : ∀ m : ℕ, m + 1 < L - a → τ ((σ ^ (a + 1 + m)) i) = (σ ^ (a + 1 + (m + 1))) i := by
    intro m hm
    have hne_i : (σ ^ (a + 1 + m)) i ≠ i := by
      intro h
      have := (ss_pow_orbit_eq_iff σ i (a := a + 1 + m) (b := 0) (by omega) (by omega)).mp (by simpa using h)
      omega
    have hne_j : (σ ^ (a + 1 + m)) i ≠ j := by
      intro h
      have := (ss_pow_orbit_eq_iff σ i (a := a + 1 + m) (b := a) (by omega) (by omega)).mp h
      omega
    simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_i hne_j]
    have hexp : a + 1 + (m + 1) = (a + 1 + m) + 1 := by omega
    rw [hexp, pow_succ', Equiv.Perm.mul_apply]
  have hτ_pow_i : ∀ m : ℕ, m < L - a → (τ ^ (m + 1)) i = (σ ^ (a + 1 + m)) i := by
    intro m hm
    induction m with
    | zero => simpa using hτ_on_i
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      exact hτ_on_S2 m hm
  have hτ_pow_i_La : (τ ^ (L - a)) i = i := by
    have := hτ_pow_i (L - a - 1) (by omega)
    have h1 : L - a - 1 + 1 = L - a := by omega
    have h2 : a + 1 + (L - a - 1) = L := by omega
    rw [h1, h2, hL_def, ss_pow_card_orbit_apply] at this
    exact this
  have hS2_eq_orbit : ss_orbit τ i = S2 := by
    ext y
    simp only [ss_mem_orbit, S2, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      have hdiv2 : ∀ q : ℕ, (τ ^ ((L - a) * q)) i = i := by
        intro q; induction q with
        | zero => simp
        | succ q ihq => rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hτ_pow_i_La, ihq]
      have hmod : ∀ m : ℕ, (τ ^ m) i = (τ ^ (m % (L - a))) i := by
        intro m
        conv_lhs => rw [← Nat.div_add_mod m (L - a), add_comm, pow_add, Equiv.Perm.mul_apply, hdiv2]
      obtain ⟨m, hm⟩ := ss_exists_pow_eq_of_zpow τ i z
      rw [hm, hmod m]
      by_cases hr : m % (L - a) = 0
      · rw [hr, pow_zero, Equiv.Perm.coe_one, id_eq]
        refine ⟨L - a - 1, by omega, ?_⟩
        have h2 : a + 1 + (L - a - 1) = L := by omega
        rw [h2, hL_def, ss_pow_card_orbit_apply]
      · have hlt : m % (L - a) < L - a := Nat.mod_lt m (by omega)
        refine ⟨m % (L - a) - 1, by omega, ?_⟩
        have := hτ_pow_i (m % (L - a) - 1) (by omega)
        have h1 : m % (L - a) - 1 + 1 = m % (L - a) := by omega
        rw [h1] at this; exact this.symm
    · rintro ⟨m, hm, rfl⟩
      refine ⟨((m + 1 : ℕ) : ℤ), ?_⟩
      simp only [zpow_natCast]
      exact hτ_pow_i m hm
  have hS1_sub : S1 ⊆ ss_orbit σ i := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨k, _, rfl⟩; exact ss_pow_mem_orbit σ i k
  have hS2_sub : S2 ⊆ ss_orbit σ i := by
    intro y hy; rcases Finset.mem_image.mp hy with ⟨m, _, rfl⟩; exact ss_pow_mem_orbit σ i _
  have hS12_disj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    rcases Finset.mem_image.mp hy1 with ⟨k, hk, rfl⟩
    rcases Finset.mem_image.mp hy2 with ⟨m, hm, heq⟩
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_range] at hm
    by_cases hlt : a + 1 + m < L
    · have := (ss_pow_orbit_eq_iff σ i (by omega) (by omega)).mp heq
      omega
    · have hL : a + 1 + m = L := by omega
      rw [hL, hL_def, ss_pow_card_orbit_apply] at heq
      have := (ss_pow_orbit_eq_iff σ i (a := k) (b := 0) (by omega) (by omega)).mp (by simpa using heq.symm)
      omega
  have hS12_union : S1 ∪ S2 = ss_orbit σ i := by
    refine Finset.eq_of_subset_of_card_le (Finset.union_subset hS1_sub hS2_sub) ?_
    rw [Finset.card_union_of_disjoint hS12_disj, hS1_card, hS2_card]; omega
  have hS1_ne_S2 : S1 ≠ S2 := by
    intro h
    have hmem : j ∈ S1 := Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, le_rfl⟩, rfl⟩
    exact Finset.disjoint_left.mp hS12_disj hmem (h ▸ hmem)
  have horbit_other : ∀ x : α, x ∉ ss_orbit σ i → ss_orbit τ x = ss_orbit σ x := by
    intro x hx
    have hτ_eq : ∀ y ∈ ss_orbit σ x, τ y = σ y := by
      intro y hy
      have hy_not : y ∉ ss_orbit σ i := by
        intro hyi
        have hxi : x ∈ ss_orbit σ i := by
          rw [← ss_orbit_eq_of_mem σ hyi, ss_orbit_eq_of_mem σ hy]; exact ss_self_mem_orbit σ x
        exact hx hxi
      have hne_i : y ≠ i := fun h => hy_not (h ▸ ss_self_mem_orbit σ i)
      have hne_j : y ≠ j := fun h => hy_not (h ▸ ss_pow_mem_orbit σ i a)
      simp [τ, Equiv.swap_apply_of_ne_of_ne hne_i hne_j]
    have hpow_eq : ∀ m : ℕ, (τ ^ m) x = (σ ^ m) x := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]
        exact hτ_eq _ (ss_pow_mem_orbit σ x m)
    ext y
    simp only [ss_mem_orbit]
    constructor
    · intro h
      obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
      rw [hpow_eq m] at hm
      exact ⟨(m : ℤ), by simpa using hm⟩
    · intro h
      obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq
      rw [← hpow_eq m] at hm
      exact ⟨(m : ℤ), by simpa using hm⟩
  have hS1_not : S1 ∉ (ss_orbits σ).erase (ss_orbit σ i) := by
    intro h
    have hmem := Finset.mem_of_mem_erase h
    have hne := Finset.ne_of_mem_erase h
    have hj1 : j ∈ S1 := Finset.mem_image.mpr ⟨a, Finset.mem_Icc.mpr ⟨ha1, le_rfl⟩, rfl⟩
    have hj2 : j ∈ ss_orbit σ i := ss_pow_mem_orbit σ i a
    exact hne ((ss_orbit_eq_of_mem_orbits σ hmem hj1).symm.trans (ss_orbit_eq_of_mem σ hj2))
  have hS2_not : S2 ∉ (ss_orbits σ).erase (ss_orbit σ i) := by
    intro h
    have hmem := Finset.mem_of_mem_erase h
    have hne := Finset.ne_of_mem_erase h
    have hi2 : i ∈ S2 := by
      rw [← hS2_eq_orbit]; exact ss_self_mem_orbit τ i
    exact hne (ss_orbit_eq_of_mem_orbits σ hmem hi2).symm
  have horbits_eq : ss_orbits τ = insert S1 (insert S2 ((ss_orbits σ).erase (ss_orbit σ i))) := by
    ext O
    simp only [ss_orbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hx : x ∈ ss_orbit σ i
      · rw [← hS12_union, Finset.mem_union] at hx
        rcases hx with hx1 | hx2
        · left; rw [← hS1_eq_orbit] at hx1 ⊢; exact ss_orbit_eq_of_mem τ hx1
        · right; left; rw [← hS2_eq_orbit] at hx2 ⊢; exact ss_orbit_eq_of_mem τ hx2
      · right; right
        rw [horbit_other x hx]
        refine ⟨fun heq => hx (heq ▸ ss_self_mem_orbit σ x), x, rfl⟩
    · rintro (rfl | rfl | ⟨hne, x, rfl⟩)
      · exact ⟨j, hS1_eq_orbit⟩
      · exact ⟨i, hS2_eq_orbit⟩
      · have hx : x ∉ ss_orbit σ i := fun h => hne (ss_orbit_eq_of_mem σ h)
        exact ⟨x, horbit_other x hx⟩
  simp only [ss_cycleProd, horbits_eq]
  rw [Finset.prod_insert (by simp [hS1_ne_S2, hS1_not]),
    Finset.prod_insert hS2_not, hS1_card, hS2_card]
  ring

lemma ss_cycleProd_merge {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (w : ℕ → R) (σ : Equiv.Perm α) (i j : α) (hnot : ¬ σ.SameCycle i j) :
    ss_cycleProd w (σ * Equiv.swap i j) =
      (∏ O ∈ ((ss_orbits σ).erase (ss_orbit σ i)).erase (ss_orbit σ j), w O.card) *
        w ((ss_orbit σ i).card + (ss_orbit σ j).card) := by
  set L1 := (ss_orbit σ i).card with hL1_def
  set L2 := (ss_orbit σ j).card with hL2_def
  set τ := σ * Equiv.swap i j
  have hL1_pos : 0 < L1 := ss_orbit_card_pos σ i
  have hL2_pos : 0 < L2 := ss_orbit_card_pos σ j
  have hdisj : Disjoint (ss_orbit σ i) (ss_orbit σ j) := by
    rw [Finset.disjoint_left]
    intro x hxi hxj
    rw [ss_mem_orbit] at hxi hxj
    exact hnot (hxi.trans hxj.symm)
  have hτ_on_i : τ i = σ j := by simp [τ]
  have hτ_on_j : τ j = σ i := by simp [τ]
  have hτ_pow_i_1 : ∀ m : ℕ, m < L2 → (τ ^ (m + 1)) i = (σ ^ (m + 1)) j := by
    intro m hm
    induction m with
    | zero => simpa using hτ_on_i
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_i : (σ ^ (m + 1)) j ≠ i := fun h =>
        Finset.disjoint_left.mp hdisj (h ▸ ss_self_mem_orbit σ i) (ss_pow_mem_orbit σ j (m + 1))
      have hne_j : (σ ^ (m + 1)) j ≠ j := by
        intro h
        have := (ss_pow_orbit_eq_iff σ j (a := m + 1) (b := 0) (by omega) (by omega)).mp (by simpa using h)
        omega
      simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_i hne_j]
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hτ_L2_i : (τ ^ L2) i = j := by
    have := hτ_pow_i_1 (L2 - 1) (by omega)
    have h1 : L2 - 1 + 1 = L2 := by omega
    rw [h1, hL2_def, ss_pow_card_orbit_apply] at this
    exact this
  have hτ_pow_j_1 : ∀ m : ℕ, m < L1 → (τ ^ (m + 1)) j = (σ ^ (m + 1)) i := by
    intro m hm
    induction m with
    | zero => simpa using hτ_on_j
    | succ m ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih (by omega)]
      have hne_j : (σ ^ (m + 1)) i ≠ j := fun h =>
        Finset.disjoint_left.mp hdisj (ss_pow_mem_orbit σ i (m + 1)) (h ▸ ss_self_mem_orbit σ j)
      have hne_i : (σ ^ (m + 1)) i ≠ i := by
        intro h
        have := (ss_pow_orbit_eq_iff σ i (a := m + 1) (b := 0) (by omega) (by omega)).mp (by simpa using h)
        omega
      simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hne_i hne_j]
      rw [← Equiv.Perm.mul_apply, ← pow_succ']
  have hτ_L1_j : (τ ^ L1) j = i := by
    have := hτ_pow_j_1 (L1 - 1) (by omega)
    have h1 : L1 - 1 + 1 = L1 := by omega
    rw [h1, hL1_def, ss_pow_card_orbit_apply] at this
    exact this
  have hτ_L_i : (τ ^ (L1 + L2)) i = i := by
    rw [pow_add, Equiv.Perm.mul_apply, hτ_L2_i, hτ_L1_j]
  have horb_τ_i : ss_orbit τ i = ss_orbit σ i ∪ ss_orbit σ j := by
    ext y
    simp only [ss_mem_orbit, Finset.mem_union]
    constructor
    · rintro ⟨z, rfl⟩
      have hdiv : ∀ q : ℕ, (τ ^ ((L1 + L2) * q)) i = i := by
        intro q; induction q with
        | zero => simp
        | succ q ihq => rw [mul_add, mul_one, pow_add, Equiv.Perm.mul_apply, hτ_L_i, ihq]
      have hmod : ∀ m : ℕ, (τ ^ m) i = (τ ^ (m % (L1 + L2))) i := by
        intro m
        conv_lhs => rw [← Nat.div_add_mod m (L1 + L2), add_comm, pow_add, Equiv.Perm.mul_apply, hdiv]
      obtain ⟨m, hm⟩ := ss_exists_pow_eq_of_zpow τ i z
      rw [hm, hmod m]
      set r := m % (L1 + L2)
      have hr : r < L1 + L2 := Nat.mod_lt m (by omega)
      by_cases hr0 : r = 0
      · left; simp [hr0, Equiv.Perm.SameCycle.rfl]
      · by_cases hr2 : r ≤ L2
        · right
          have := hτ_pow_i_1 (r - 1) (by omega)
          have h1 : r - 1 + 1 = r := by omega
          rw [h1] at this; rw [this]
          exact ⟨(r : ℤ), by simp⟩
        · left
          have hsplit : (τ ^ r) i = (τ ^ (r - L2)) ((τ ^ L2) i) := by
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel (by omega)]
          rw [hsplit, hτ_L2_i]
          have := hτ_pow_j_1 (r - L2 - 1) (by omega)
          have h1 : r - L2 - 1 + 1 = r - L2 := by omega
          rw [h1] at this; rw [this]
          exact ⟨((r - L2 : ℕ) : ℤ), by simp⟩
    · rintro (hyi | hyj)
      · rw [← ss_mem_orbit, ss_orbit_eq_image_range] at hyi
        rcases Finset.mem_image.mp hyi with ⟨k, hk, rfl⟩
        simp only [Finset.mem_range] at hk
        by_cases hk0 : k = 0
        · subst hk0; simp [Equiv.Perm.SameCycle.rfl]
        · refine ⟨((k + L2 : ℕ) : ℤ), ?_⟩
          simp only [zpow_natCast, pow_add, Equiv.Perm.mul_apply, hτ_L2_i]
          have := hτ_pow_j_1 (k - 1) (by omega)
          have h1 : k - 1 + 1 = k := by omega
          rwa [h1] at this
      · rw [← ss_mem_orbit, ss_orbit_eq_image_range] at hyj
        rcases Finset.mem_image.mp hyj with ⟨k, hk, rfl⟩
        simp only [Finset.mem_range] at hk
        by_cases hk0 : k = 0
        · subst hk0; exact ⟨(L2 : ℤ), by simpa using hτ_L2_i⟩
        · refine ⟨(k : ℤ), ?_⟩
          simp only [zpow_natCast]
          have := hτ_pow_i_1 (k - 1) (by omega)
          have h1 : k - 1 + 1 = k := by omega
          rwa [h1] at this
  have horbit_other : ∀ x : α, x ∉ ss_orbit σ i → x ∉ ss_orbit σ j →
      ss_orbit τ x = ss_orbit σ x := by
    intro x hxi hxj
    have hτ_eq : ∀ y ∈ ss_orbit σ x, τ y = σ y := by
      intro y hy
      have hyi : y ∉ ss_orbit σ i := fun h => hxi (by
        rw [← ss_orbit_eq_of_mem σ h, ss_orbit_eq_of_mem σ hy]; exact ss_self_mem_orbit σ x)
      have hyj : y ∉ ss_orbit σ j := fun h => hxj (by
        rw [← ss_orbit_eq_of_mem σ h, ss_orbit_eq_of_mem σ hy]; exact ss_self_mem_orbit σ x)
      have hne_i : y ≠ i := fun h => hyi (h ▸ ss_self_mem_orbit σ i)
      have hne_j : y ≠ j := fun h => hyj (h ▸ ss_self_mem_orbit σ j)
      simp [τ, Equiv.swap_apply_of_ne_of_ne hne_i hne_j]
    have hpow_eq : ∀ m : ℕ, (τ ^ m) x = (σ ^ m) x := by
      intro m; induction m with
      | zero => simp
      | succ m ihm =>
        rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ihm]
        exact hτ_eq _ (ss_pow_mem_orbit σ x m)
    ext y; simp only [ss_mem_orbit]
    constructor
    · intro h; obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq; rw [hpow_eq m] at hm; exact ⟨(m : ℤ), by simpa using hm⟩
    · intro h; obtain ⟨m, _, _, hm⟩ := h.exists_pow_eq; rw [← hpow_eq m] at hm; exact ⟨(m : ℤ), by simpa using hm⟩
  have hunion_not : ss_orbit σ i ∪ ss_orbit σ j ∉
      ((ss_orbits σ).erase (ss_orbit σ i)).erase (ss_orbit σ j) := by
    intro h
    have hmem := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h)
    have hne_i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)
    have hi : i ∈ ss_orbit σ i ∪ ss_orbit σ j := Finset.mem_union_left _ (ss_self_mem_orbit σ i)
    exact hne_i (ss_orbit_eq_of_mem_orbits σ hmem hi).symm
  have horbits_eq : ss_orbits τ =
      insert (ss_orbit σ i ∪ ss_orbit σ j)
        (((ss_orbits σ).erase (ss_orbit σ i)).erase (ss_orbit σ j)) := by
    ext O
    simp only [ss_orbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_erase]
    constructor
    · rintro ⟨x, rfl⟩
      by_cases hxi : x ∈ ss_orbit σ i
      · left; rw [← horb_τ_i]; exact ss_orbit_eq_of_mem τ (by rw [horb_τ_i]; exact Finset.mem_union_left _ hxi)
      · by_cases hxj : x ∈ ss_orbit σ j
        · left; rw [← horb_τ_i]; exact ss_orbit_eq_of_mem τ (by rw [horb_τ_i]; exact Finset.mem_union_right _ hxj)
        · right
          rw [horbit_other x hxi hxj]
          refine ⟨fun heq => hxj (heq ▸ ss_self_mem_orbit σ x),
            fun heq => hxi (heq ▸ ss_self_mem_orbit σ x), x, rfl⟩
    · rintro (rfl | ⟨hnej, hnei, x, rfl⟩)
      · exact ⟨i, horb_τ_i⟩
      · have hxi : x ∉ ss_orbit σ i := fun h => hnei (ss_orbit_eq_of_mem σ h)
        have hxj : x ∉ ss_orbit σ j := fun h => hnej (ss_orbit_eq_of_mem σ h)
        exact ⟨x, horbit_other x hxi hxj⟩
  simp only [ss_cycleProd, horbits_eq]
  rw [Finset.prod_insert hunion_not, Finset.card_union_of_disjoint hdisj, mul_comm]

def ss_G {n : ℕ} (σ : Equiv.Perm (Fin n)) : ss_P3 :=
  ss_cycleProd ss_p σ

lemma ss_sum_swap_G {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ss_A_poly * ∑ i : Fin n, ∑ j : Fin n, ss_G (σ * Equiv.swap i j) = ss_rhsOp (ss_G σ) := by
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ss_G (σ * Equiv.swap i j) =
      (∑ O ∈ ss_orbits σ,
        (∏ O' ∈ (ss_orbits σ).erase O, ss_p O'.card) *
          ((O.card : ss_P3) * ss_p O.card +
            (O.card : ss_P3) * ∑ a ∈ Finset.Ico 1 O.card, ss_p a * ss_p (O.card - a))) +
      ∑ O₁ ∈ ss_orbits σ, ∑ O₂ ∈ (ss_orbits σ).erase O₁,
        (∏ O' ∈ ((ss_orbits σ).erase O₁).erase O₂, ss_p O'.card) *
          ((O₁.card : ss_P3) * (O₂.card : ss_P3) * ss_p (O₁.card + O₂.card)) := by
    rw [ss_sum_over_orbits σ]
    simp_rw [ss_sum_over_orbits σ (fun j => ss_G (σ * Equiv.swap _ j))]
    have hswap : ∀ O₁ ∈ ss_orbits σ,
        ∑ i ∈ O₁, ∑ O₂ ∈ ss_orbits σ, ∑ j ∈ O₂, ss_G (σ * Equiv.swap i j) =
        (∑ i ∈ O₁, ∑ j ∈ O₁, ss_G (σ * Equiv.swap i j)) +
        ∑ O₂ ∈ (ss_orbits σ).erase O₁, ∑ i ∈ O₁, ∑ j ∈ O₂, ss_G (σ * Equiv.swap i j) := by
      intro O₁ hO₁
      rw [Finset.sum_comm, ← Finset.add_sum_erase _ _ hO₁]
    rw [Finset.sum_congr rfl hswap, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun O hO => ?_
      have hdiag : ∀ i ∈ O,
          ∑ j ∈ O, ss_G (σ * Equiv.swap i j) =
          (∏ O' ∈ (ss_orbits σ).erase O, ss_p O'.card) *
            (ss_p O.card + ∑ a ∈ Finset.Ico 1 O.card, ss_p a * ss_p (O.card - a)) := by
        intro i hi
        have hOi : ss_orbit σ i = O := ss_orbit_eq_of_mem_orbits σ hO hi
        rw [← hOi]
        have hbij : ∑ j ∈ ss_orbit σ i, ss_G (σ * Equiv.swap i j) =
            ∑ a ∈ Finset.range (ss_orbit σ i).card, ss_G (σ * Equiv.swap i ((σ ^ a) i)) := by
          conv_lhs => rw [ss_orbit_eq_image_range σ i]
          exact Finset.sum_image (fun x hx y hy hxy => ss_pow_orbit_injOn σ i hx hy hxy)
        rw [hbij]
        have hpos : 0 < (ss_orbit σ i).card := ss_orbit_card_pos σ i
        have hsplit : Finset.range (ss_orbit σ i).card =
            insert 0 (Finset.Ico 1 (ss_orbit σ i).card) := by
          ext a; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hswap0 : σ * Equiv.swap i ((σ ^ 0) i) = σ := by
          simp only [pow_zero, Equiv.Perm.coe_one, id_eq, Equiv.swap_self]
          exact mul_one σ
        rw [hswap0]
        have h0 : ss_G σ = (∏ O' ∈ (ss_orbits σ).erase (ss_orbit σ i), ss_p O'.card) *
            ss_p (ss_orbit σ i).card := by
          simp only [ss_G, ss_cycleProd]
          rw [mul_comm, Finset.mul_prod_erase (ss_orbits σ) (fun O => ss_p O.card) (hOi.symm ▸ hO)]
        have hrest : ∑ a ∈ Finset.Ico 1 (ss_orbit σ i).card,
            ss_G (σ * Equiv.swap i ((σ ^ a) i)) =
            (∏ O' ∈ (ss_orbits σ).erase (ss_orbit σ i), ss_p O'.card) *
              ∑ a ∈ Finset.Ico 1 (ss_orbit σ i).card,
                ss_p a * ss_p ((ss_orbit σ i).card - a) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a ha => ?_
          simp only [Finset.mem_Ico] at ha
          rw [ss_G, ss_cycleProd_split ss_p σ i a ha.1 ha.2, mul_assoc]
        rw [h0, hrest, ← mul_add]
      rw [Finset.sum_congr rfl hdiag, Finset.sum_const, nsmul_eq_mul]
      ring
    · refine Finset.sum_congr rfl fun O₁ hO₁ => ?_
      refine Finset.sum_congr rfl fun O₂ hO₂ => ?_
      have hO₂_mem : O₂ ∈ ss_orbits σ := Finset.mem_of_mem_erase hO₂
      have hO₂_ne : O₂ ≠ O₁ := Finset.ne_of_mem_erase hO₂
      have hconst : ∀ i ∈ O₁, ∀ j ∈ O₂,
          ss_G (σ * Equiv.swap i j) =
            (∏ O' ∈ ((ss_orbits σ).erase O₁).erase O₂, ss_p O'.card) *
              ss_p (O₁.card + O₂.card) := by
        intro i hi j hj
        have hOi : ss_orbit σ i = O₁ := ss_orbit_eq_of_mem_orbits σ hO₁ hi
        have hOj : ss_orbit σ j = O₂ := ss_orbit_eq_of_mem_orbits σ hO₂_mem hj
        have hnot : ¬ σ.SameCycle i j := by
          intro h
          have heq : ss_orbit σ j = ss_orbit σ i := ss_orbit_eq_of_mem σ (by rwa [ss_mem_orbit])
          exact hO₂_ne (hOj.symm.trans (heq.trans hOi))
        rw [ss_G, ss_cycleProd_merge ss_p σ i j hnot, hOi, hOj]
      have hinner : ∀ i ∈ O₁, ∑ j ∈ O₂, ss_G (σ * Equiv.swap i j) =
          (O₂.card : ss_P3) * ((∏ O' ∈ ((ss_orbits σ).erase O₁).erase O₂, ss_p O'.card) *
            ss_p (O₁.card + O₂.card)) := by
        intro i hi
        rw [Finset.sum_congr rfl (hconst i hi), Finset.sum_const, nsmul_eq_mul]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul]
      ring
  rw [hsum, ss_G, ss_cycleProd, ss_rhsOp_prod, mul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun O hO => ?_
    rcases Finset.mem_image.mp hO with ⟨x, _, rfl⟩
    rw [ss_rhsOp_p (ss_orbit σ x).card (ss_orbit_card_pos σ x), mul_left_comm]
  · refine congrArg (ss_A_poly * ·) ?_
    refine Finset.sum_congr rfl fun O₁ _ => ?_
    refine Finset.sum_congr rfl fun O₂ _ => ?_
    rw [ss_gamma_p]

def ss_chi {n : ℕ} (a b d : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ss_mulDelta (ss_toT3 (ss_G σ)) ((a : ℤ), (b : ℤ), d)

lemma ss_L0_mulDelta_G {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ss_L0 (ss_mulDelta (ss_toT3 (ss_G σ))) =
      ss_mulDelta (ss_toT3 (∑ i : Fin n, ∑ j : Fin n, ss_G (σ * Equiv.swap i j))) := by
  apply ss_act_P_pow_injective 3
  rw [ss_vandermonde_conj, ss_rhsOp_toT3, ← ss_sum_swap_G]
  have hP3 : ss_P_poly ^ 3 = ss_P_poly ^ 2 * ss_P_poly := by ring
  rw [hP3, ss_act_mul, ss_act_P_mulDelta, ← ss_act_mul, ss_act_toT3, ss_act_toT3]
  congr 1
  simp only [ss_A_poly]
  ring

lemma ss_snTransp_chi {n : ℕ} (a b d : ℕ) (σ : Equiv.Perm (Fin n)) :
    snTransp (ss_chi a b d) σ =
      (((a : ℝ) ^ 2 + (b : ℝ) ^ 2 - ((d : ℝ) + 1) ^ 2) / ((n : ℝ) ^ 2)) * ss_chi a b d σ := by
  simp only [snTransp, ss_chi]
  have hpt := congr_fun (ss_L0_mulDelta_G σ) ((a : ℤ), (b : ℤ), d)
  simp only [ss_L0, Int.cast_natCast] at hpt
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ss_mulDelta (ss_toT3 (ss_G (σ * Equiv.swap i j)))
      ((a : ℤ), (b : ℤ), d) =
      ss_mulDelta (ss_toT3 (∑ i : Fin n, ∑ j : Fin n, ss_G (σ * Equiv.swap i j)))
        ((a : ℤ), (b : ℤ), d) := by
    simp only [ss_toT3_sum, ss_mulDelta_sum, Finset.sum_apply]
  rw [hsum, ← hpt]
  ring

/-! ### Section 4: Orbit-size bijection, exponential formula, and cycle expectations -/

def ss_orbitSizes {α : Type*} [Fintype α] [DecidableEq α] (σ : Equiv.Perm α) : Multiset ℕ :=
  (ss_orbits σ).val.map Finset.card

lemma ss_cycleProd_eq_orbitSizes {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (w : ℕ → R) (σ : Equiv.Perm α) :
    ss_cycleProd w σ = ((ss_orbitSizes σ).map w).prod := by
  rw [ss_cycleProd, ss_orbitSizes, Multiset.map_map]; rfl

def ss_fullCycleCount {α : Type*} [Fintype α] [DecidableEq α] (k : ℕ) (σ : Equiv.Perm α) : ℕ :=
  (ss_orbitSizes σ).count k

lemma ss_fullCycleCount_eq_card_filter {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (σ : Equiv.Perm α) :
    ss_fullCycleCount k σ = ((ss_orbits σ).filter fun O => O.card = k).card := by
  simp only [ss_fullCycleCount, ss_orbitSizes, Multiset.count_eq_card_filter_eq,
    Multiset.filter_map, Multiset.card_map, Finset.card_def]
  congr 1
  exact Multiset.filter_congr fun O _ => eq_comm

lemma ss_sum_card_eq_mul_fullCycleCount {α : Type*} [Fintype α] [DecidableEq α]
    (k : ℕ) (σ : Equiv.Perm α) :
    (Finset.univ.filter fun x : α => (ss_orbit σ x).card = k).card =
      k * ss_fullCycleCount k σ := by
  rw [ss_fullCycleCount_eq_card_filter]
  have h1 : (Finset.univ.filter fun x : α => (ss_orbit σ x).card = k).card =
      ∑ x : α, if (ss_orbit σ x).card = k then 1 else 0 :=
    Finset.card_filter _ _
  rw [h1, ss_sum_over_orbits σ]
  have h2 : ∀ O ∈ ss_orbits σ,
      (∑ x ∈ O, if (ss_orbit σ x).card = k then 1 else 0) =
        if O.card = k then k else 0 := by
    intro O hO
    have hcongr : ∀ x ∈ O, (if (ss_orbit σ x).card = k then 1 else 0) =
        if O.card = k then 1 else 0 := by
      intro x hx; rw [ss_orbit_eq_of_mem_orbits σ hO hx]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul]
    split_ifs with h <;> simp [h]
  rw [Finset.sum_congr rfl h2, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, mul_comm]

lemma ss_cycleCount_eq_zero_of_one {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    cycleCount 1 σ = 0 := by
  rw [cycleCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro c _ hc
  have h2 := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc.1).1.two_le_card_support
  omega

lemma ss_cycleCount_eq_fullCycleCount {n : ℕ} {k : ℕ} (hk : 2 ≤ k) (σ : Equiv.Perm (Fin n)) :
    cycleCount k σ = ss_fullCycleCount k σ := by
  rw [cycleCount, ss_fullCycleCount_eq_card_filter]
  refine Finset.card_bij (fun c _ => c.support) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    obtain ⟨hcyc, hfix⟩ := Equiv.Perm.mem_cycleFactorsFinset_iff.mp hc.1
    obtain ⟨x, hx, _⟩ := hcyc
    have hx_supp : x ∈ c.support := Equiv.Perm.mem_support.mpr hx
    have hσx : σ x ≠ x := by rw [← hfix x hx_supp]; exact hx
    have hceq : σ.cycleOf x = c := by
      have h1 : c ∈ σ.cycleFactorsFinset := hc.1
      have h2 : σ.cycleOf x ∈ σ.cycleFactorsFinset :=
        Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hσx)
      by_contra hne
      have hdisj := σ.cycleFactorsFinset_pairwise_disjoint h2 h1 hne
      rcases hdisj x with hfx | hcx
      · rw [Equiv.Perm.cycleOf_apply_self] at hfx; exact hσx hfx
      · exact hx hcx
    have horb : ss_orbit σ x = c.support := by
      rw [ss_orbit_eq_support_cycleOf σ hσx, hceq]
    exact ⟨Finset.mem_image.mpr ⟨x, Finset.mem_univ x, horb⟩, hc.2⟩
  · intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    by_contra hne
    have hdisj := σ.cycleFactorsFinset_pairwise_disjoint hc₁.1 hc₂.1 hne
    have hpos : 0 < c₁.support.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
    have hx2 : x ∈ c₂.support := heq ▸ hx
    rcases hdisj x with h1 | h2
    · exact Equiv.Perm.mem_support.mp hx h1
    · exact Equiv.Perm.mem_support.mp hx2 h2
  · intro O hO
    simp only [Finset.mem_filter] at hO
    rcases Finset.mem_image.mp hO.1 with ⟨x, _, rfl⟩
    have hσx : σ x ≠ x := by
      intro h; have := (ss_orbit_card_eq_one_iff σ x).mpr h; omega
    refine ⟨σ.cycleOf x, ?_, (ss_orbit_eq_support_cycleOf σ hσx).symm⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Equiv.Perm.mem_support.mpr hσx),
      by rw [← ss_orbit_eq_support_cycleOf σ hσx]; exact hO.2⟩

lemma ss_orbit_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) (x : α) :
    ss_orbit (e.permCongr σ) (e x) = (ss_orbit σ x).map e.toEmbedding := by
  ext y
  simp only [ss_mem_orbit, Finset.mem_map, Equiv.coe_toEmbedding]
  have hpow : ∀ m : ℤ, ((e.permCongr σ) ^ m) (e x) = e ((σ ^ m) x) := by
    intro m
    have h1 : (e.permCongr σ) ^ m = e.permCongr (σ ^ m) :=
      (map_zpow (Equiv.permCongrHom e) σ m).symm
    rw [h1]; simp [Equiv.permCongr_apply]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨e.symm y, ⟨z, ?_⟩, by simp⟩
    rw [hpow z] at hz
    exact e.injective (by simpa using hz)
  · rintro ⟨a, ⟨z, rfl⟩, rfl⟩
    exact ⟨z, hpow z⟩

lemma ss_orbitSizes_permCongr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) (σ : Equiv.Perm α) :
    ss_orbitSizes (e.permCongr σ) = ss_orbitSizes σ := by
  let emb : Finset α ↪ Finset β :=
    ⟨fun O => O.map e.toEmbedding, fun O₁ O₂ h => by
      ext x
      have hx := Finset.ext_iff.mp h (e x)
      simpa using hx⟩
  have horb : ss_orbits (e.permCongr σ) = (ss_orbits σ).map emb := by
    ext O
    simp only [ss_orbits, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_map]
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨ss_orbit σ (e.symm y), ⟨e.symm y, rfl⟩, ?_⟩
      change (ss_orbit σ (e.symm y)).map e.toEmbedding = ss_orbit (e.permCongr σ) y
      rw [← ss_orbit_permCongr e σ (e.symm y), Equiv.apply_symm_apply]
    · rintro ⟨O', ⟨x, rfl⟩, rfl⟩
      exact ⟨e x, ss_orbit_permCongr e σ x⟩
  simp only [ss_orbitSizes, horb, Finset.map_val, Multiset.map_map]
  refine Multiset.map_congr rfl fun O _ => ?_
  exact Finset.card_map e.toEmbedding

end
end TothAddCorrProof
