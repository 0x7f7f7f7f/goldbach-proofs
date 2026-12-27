import Conjectures.Goldbach.DswStepCuspShortBlock.Zgroup064CoverTwistFrame

/- We use quietsmile's DSWBlock column decomposition for the scalar term
in the Hermite count associated to wuyichao71's CGU correspondence. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane DSWBlock.Cover DSWBlock.Transfer
open scoped Classical

namespace Herm

private lemma main_interval {q : ℝ} (hq : 1 ≤ q) {e m : ℕ} (he : e ≤ m) :
    0 ≤ q^e * (1-q⁻¹) ∧ q^e * (1-q⁻¹) ≤ q^m := by
  have hp : 0 < q := by linarith
  have hi : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  exact ⟨mul_nonneg (by positivity) (by linarith),
    (mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))).trans
      (pow_le_pow_right₀ hq he)⟩

private lemma full_col {K : Type} [Field K] [Fintype K] (D : Arr K)
    {u v r : ℕ} (hv : v ≤ u) (hr : r ≤ v) :
    weightCol u v r D = (Fintype.card K : ℝ)^(u+v-r) := by
  rw [weightCol, cols_exact hv hr, Nat.cast_pow, ← pow_add]
  congr 1
  omega

private lemma one_col {K : Type} [Field K] [Fintype K] (D : Arr K)
    (hd : D.a ≠ 0 ∨ D.c ≠ 0) {u v n s d : ℕ} (hv : v ≤ u) (he : n+s = u+v) :
    let q := (Fintype.card K : ℝ)
    |weightPrim u v (s+d) D - q^(n-d) * (1-q⁻¹)| ≤ q^u := by
  intro q
  have hq : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Fintype.one_lt_card (α := K)).le
  have hp : 0 < q := by linarith
  by_cases h : s+d < v
  · rw [weightPrim_eq hv hd, full_col D hv h.le, full_col D hv h,
      show u+v-(s+d) = n-d by omega]
    have hh : q^(u+v-(s+d+1)) = q^(n-d) * q⁻¹ := by
      rw [← div_eq_mul_inv, eq_div_iff hp.ne', ← pow_succ]
      congr 1
      omega
    change |q^(n-d) - q^(u+v-(s+d+1)) - q^(n-d) * (1-q⁻¹)| ≤ q^u
    rw [hh, mul_sub, mul_one, sub_self, abs_zero]
    positivity
  have hb : weightPrim u v (s+d) D ≤ q^u := by
    rw [weightPrim_eq hv hd]
    apply (sub_le_self _ (show 0 ≤ weightCol u v (s+d+1) D by unfold weightCol; positivity)).trans
    rw [weightCol]
    by_cases hu : u < s+d
    · rw [cols_empty hv hd hu, card_empty, Nat.cast_zero, mul_zero]
      positivity
    have hc := Nat.cast_le (α := ℝ) |>.mpr (cols_card u v (s+d) D)
    rw [Nat.cast_pow] at hc
    apply (mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ q^(s+d))).trans
    change q^(s+d) * q^((u-(s+d))+(v-(s+d))) ≤ q^u
    rw [← pow_add, show s+d+((u-(s+d))+(v-(s+d))) = u by omega]
  have hm := main_interval hq (show n-d ≤ u by omega)
  exact abs_le.mpr ⟨by linarith [weightPrim_nonneg u v (s+d) D], by linarith⟩

private lemma scalar_raw {K : Type} [Field K] [Fintype K] (H : K[X]) (hn : H ≠ 0)
    (s t : ℕ) (D : Arr K) (hD : D.det = H.leadingCoeff)
    (hpar : (H.natDegree + s) % 2 = t % 2) :
    let v := drift s t H
    let q := (Fintype.card K : ℝ)
    ∃ m : ℕ, 2*m + (s-(t+H.natDegree) + (t-(s+H.natDegree))) ≤ H.natDegree+s+t ∧
      |((framed (t+v) v s 0 H D).card : ℝ) -
        ∑ g ∈ OddEulerRemoval.divs H, q^(H.natDegree-g.natDegree) * (1-q⁻¹)| ≤
        ((OddEulerRemoval.divs H).card : ℝ) * q^m := by
  intro v q
  by_cases h : t ≤ s+H.natDegree ∧ s ≤ t+H.natDegree
  · have he : H.natDegree+s = t+v+v := by unfold v drift; omega
    have hd : Transfer.Valid (t+v) v s H D :=
      ⟨by rw [hD]; exact leadingCoeff_ne_zero.mpr hn, Or.inr he.le,
        (rim_eq he).trans hD.symm⟩
    refine ⟨t+v, by omega, ?_⟩
    rw [Cover.framed_card hd, ← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun g _ => one_col D hd.left (by omega) he
  have hh : framed (t+v) v s 0 H D = ∅ := by
    apply eq_empty_of_forall_notMem
    intro M hM
    have hl : M ∈ links s t H := (mem_filter.mp hM).1
    exact h (link_deg hl).2.2
  refine ⟨H.natDegree, by omega, ?_⟩
  rw [hh, card_empty, Nat.cast_zero, zero_sub, abs_neg]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  have hq : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Fintype.one_lt_card (α := K)).le
  refine sum_le_sum fun g _ => ?_
  obtain ⟨h₁,h₂⟩ := main_interval hq (Nat.sub_le H.natDegree g.natDegree)
  rwa [abs_of_nonneg h₁]

private lemma sqrt_card_pow {q : ℝ} (hq : 0 ≤ q) (n : ℕ) :
    Real.sqrt (q^n) = (Real.sqrt q)^n := by
  have he : ((Real.sqrt q)^n)^2 = q^n := by
    rw [← pow_mul, Nat.mul_comm, pow_mul, Real.sq_sqrt hq]
  rw [← he, Real.sqrt_sq (by positivity)]

private lemma scalar_volume (K : Type) [Field K] [Fintype K] (s : ℕ) :
    Real.sqrt (volume K s) ≤ ((Real.sqrt (Fintype.card K : ℝ))^s)⁻¹ := by
  rw [← sqrt_card_pow (by positivity), ← Real.sqrt_inv]
  apply Real.sqrt_le_sqrt
  rw [volume, invAut]
  apply inv_anti₀ (by positivity)
  exact_mod_cast (show Fintype.card K ^ s ≤ (autos K s 0).card by simpa using card_autos K s 0)

private lemma scalar_scale {q x : ℝ} (hq : 1 ≤ q) (hx : 0 ≤ x)
    {s t n m d : ℕ} (he : 2*m+d ≤ n+s+t) :
    ((Real.sqrt q)^s)⁻¹ * ((Real.sqrt q)^t)⁻¹ * (x * q^m) ≤
      2*q^3*x * Real.sqrt (q^n) * (Real.sqrt q)⁻¹^d := by
  have hp : 0 < q := by linarith
  have ha := Real.one_le_sqrt.mpr hq
  have hb : 1 ≤ 2*q^3 := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hq)
  rw [sqrt_card_pow hp.le, inv_pow, le_mul_inv_iff₀ (by positivity), ← mul_inv, ← pow_add, mul_assoc,
    inv_mul_le_iff₀ (by positivity)]
  have hh := pow_le_pow_right₀ ha he
  rw [pow_add, pow_mul, Real.sq_sqrt hp.le, pow_add, pow_add] at hh
  calc
    _ = x * (q^m * (Real.sqrt q)^d) := by ring
    _ ≤ (2*q^3*x) * ((Real.sqrt q)^n * (Real.sqrt q)^s * (Real.sqrt q)^t) :=
      mul_le_mul (le_mul_of_one_le_left hx hb) hh (by positivity) (by positivity)
    _ = _ := by ring

theorem scalar {K : Type} [Field K] [Fintype K] (H : K[X]) (hn : H ≠ 0) :
    ∃ c : ℝ, ∀ (s t : ℕ) (D : Arr K), D.det = H.leadingCoeff →
    (H.natDegree + s) % 2 = t % 2 →
    let v := drift s t H
    let q := (Fintype.card K : ℝ)
    Real.sqrt (volume K s) * Real.sqrt (volume K t) *
      |((framed (t+v) v s 0 H D).card : ℝ) - c| ≤
    (2 * q^3) * ((OddEulerRemoval.divs H).card : ℝ) * rootSize H *
      (Real.sqrt q)⁻¹ ^ (s-(t+H.natDegree) + (t-(s+H.natDegree))) := by
  let q := (Fintype.card K : ℝ)
  refine ⟨∑ g ∈ OddEulerRemoval.divs H, q^(H.natDegree-g.natDegree) * (1-q⁻¹), ?_⟩
  intro s t D hD hpar v q'
  obtain ⟨m,he,hm⟩ := scalar_raw H hn s t D hD hpar
  have hq : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Fintype.one_lt_card (α := K)).le
  exact (mul_le_mul (mul_le_mul (scalar_volume K s) (scalar_volume K t)
    (by positivity) (by positivity)) hm (abs_nonneg _) (by positivity)).trans
    (scalar_scale hq (by positivity) he)

end Herm
end
