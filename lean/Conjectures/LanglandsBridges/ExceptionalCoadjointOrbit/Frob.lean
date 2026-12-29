import Mathlib

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {I k : Type} [Field k] {p h d : ℕ} {w : I → ℕ} {q : I}
  {F : MvPolynomial I k} {m : I →₀ ℕ}

private theorem frob_scale_term (w : I → ℕ) (s : k) (x : I → k) (m : I →₀ ℕ) (c : k) :
    eval x (monomial m (s ^ (Finsupp.weight w m) * c)) =
      eval (fun i => s ^ w i * x i) (monomial m c) := by
  rw [eval_monomial, eval_monomial, Finsupp.weight_apply]
  simp only [Finsupp.prod, Finsupp.sum, smul_eq_mul, mul_pow, ← pow_mul, Nat.mul_comm (w _),
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ring

variable [Infinite k]

-- Scaling each variable multiplies a monomial by a single power of the scalar.
-- Polynomial extensionality in the variables and then the scalar recovers its weight.
theorem weighted_of_scaling
    (hscale : ∀ (s : k) (x : I → k), eval (fun i => s ^ w i * x i) F = s ^ d * eval x F) :
    F.IsWeightedHomogeneous w d := by
  classical
  intro m hm
  have hs (s : k) : s ^ (Finsupp.weight w m) = s ^ d := by
    have he : (∑ n ∈ F.support, monomial n (s ^ (Finsupp.weight w n) * F.coeff n)) =
        C (s ^ d) * F := by
      apply MvPolynomial.funext
      intro x
      rw [map_mul, eval_C, ← hscale, map_sum]
      simp_rw [frob_scale_term]
      rw [← map_sum, ← F.as_sum]
    have hm' : m ∈ F.support := mem_support_iff.mpr hm
    apply mul_right_cancel₀ hm
    have hcoeff := congrArg (fun G : MvPolynomial I k => G.coeff m) he
    simpa only [coeff_sum, coeff_monomial, Finset.sum_ite_eq', ite_eq_left hm', coeff_C_mul]
      using hcoeff
  have hexp : (Polynomial.X : Polynomial k) ^ (Finsupp.weight w m) = Polynomial.X ^ d := by
    apply Polynomial.funext
    intro s
    simp only [Polynomial.eval_pow, Polynomial.eval_X, hs]
  simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hexp

theorem dvd_exp_of_pderiv [CharP k p]
    (hder : ∀ x : I → k, eval x (pderiv q F) = 0) (hm : F.coeff m ≠ 0) :
    p ∣ m q := by
  by_cases hz : m q = 0
  · rw [hz]
    exact dvd_zero _
  have he : pderiv q F = 0 := MvPolynomial.funext (fun x => by rw [hder, map_zero])
  have hc := coeff_pderiv (i := q) F (m - Finsupp.single q 1)
  have hq := congrArg (fun n : I →₀ ℕ => n q) (Finsupp.sub_add_single_one_cancel hz)
  simp only [Finsupp.add_apply, Finsupp.single_eq_same] at hq
  rw [he, AddMonoidAlgebra.coeff_zero, Finsupp.sub_add_single_one_cancel hz,
    ← Nat.cast_add_one, hq] at hc
  exact (CharP.cast_eq_zero_iff k p _).mp ((mul_eq_zero.mp hc.symm).resolve_left hm)

-- A monomial involving q already uses the full weight budget in its q factor.
private theorem frob_only_single (hw : ∀ i, 0 < w i) (hq : w q = h)
    (hd : d ≤ p*h) (hm : Finsupp.weight w m = d) (hp : p ∣ m q) (hmq : m q ≠ 0) :
    d = p*h ∧ m = Finsupp.single q p := by
  let : Finsupp.NonTorsionWeight ℕ w := Finsupp.nonTorsionWeight_of ℕ w (fun i => (hw i).ne')
  have hle : Finsupp.single q p ≤ m :=
    Finsupp.single_le_iff.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hmq) hp)
  have hsum := congrArg (Finsupp.weight w) (tsub_add_cancel_of_le hle)
  rw [map_add, Finsupp.weight_single, smul_eq_mul, hq, hm] at hsum
  have hz : Finsupp.weight w (m - Finsupp.single q p) = 0 := by omega
  have he := (Finsupp.weight_eq_zero_iff_eq_zero w).mp hz
  exact ⟨by omega, le_antisymm (tsub_eq_zero_iff_le.mp he) hle⟩

variable [DecidableEq I]

omit [Infinite k] in
private theorem frob_monomial_eval (hp : 0 < p) (hw : ∀ i, 0 < w i) (hq : w q = h)
    (hd : d ≤ p*h) (hm : Finsupp.weight w m = d) (hmq : p ∣ m q)
    (c : k) (x : I → k) :
    eval x (monomial m c) = eval (fun i => if i = q then 0 else x i) (monomial m c) +
      (if d = p*h then eval (fun i => if i = q then 1 else 0) (monomial m c) * x q ^ p
        else 0) := by
  by_cases hz : m q = 0
  · have he : eval x (monomial m c) =
        eval (fun i => if i = q then 0 else x i) (monomial m c) := by
      rw [eval_monomial, eval_monomial]
      congr 1
      apply Finsupp.prod_congr
      intro i hi
      have hne : i ≠ q := by
        rintro rfl
        exact Finsupp.mem_support_iff.mp hi hz
      rw [ite_eq_right hne]
    rw [he]
    split
    · rename_i hdeg
      have hn : m ≠ 0 := by
        intro h0
        rw [h0, map_zero, hdeg] at hm
        exact (Nat.mul_pos hp (hq ▸ hw q)).ne hm
      obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hn
      have hne : i ≠ q := by
        rintro rfl
        exact Finsupp.mem_support_iff.mp hi hz
      have ht : eval (fun j => if j = q then 1 else 0) (monomial m c) = 0 := by
        rw [eval_monomial, Finsupp.prod, Finset.prod_eq_zero hi, mul_zero]
        rw [ite_eq_right hne, zero_pow (Finsupp.mem_support_iff.mp hi)]
      rw [ht, zero_mul, add_zero]
    · rw [add_zero]
  · obtain ⟨hdeg, he⟩ := frob_only_single hw hq hd hm hmq hz
    rw [he, ite_eq_left hdeg, eval_monomial, eval_monomial, eval_monomial,
      Finsupp.prod_single_index (by simp), Finsupp.prod_single_index (by simp),
      Finsupp.prod_single_index (by simp)]
    simp [zero_pow hp.ne']

theorem frob_eval [CharP k p] (hp : 0 < p) (hw : ∀ i, 0 < w i) (hq : w q = h)
    (hd : d ≤ p*h) (hder : ∀ x : I → k, eval x (pderiv q F) = 0)
    (hscale : ∀ (s : k) (x : I → k), eval (fun i => s ^ w i * x i) F = s ^ d * eval x F)
    (x : I → k) :
    eval x F = eval (fun i => if i = q then 0 else x i) F +
      (if d = p*h then eval (fun i => if i = q then 1 else 0) F * x q ^ p else 0) := by
  have hterm (n : I →₀ ℕ) (hn : n ∈ F.support) :=
    frob_monomial_eval hp hw hq hd (weighted_of_scaling hscale (mem_support_iff.mp hn))
      (dvd_exp_of_pderiv hder (mem_support_iff.mp hn)) (F.coeff n) x
  rw [F.as_sum]
  simp only [map_sum]
  by_cases he : d = p*h
  · rw [ite_eq_left he, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    simpa only [ite_eq_left he] using hterm n hn
  · rw [ite_eq_right he, add_zero]
    apply Finset.sum_congr rfl
    intro n hn
    simpa only [ite_eq_right he, add_zero] using hterm n hn

end ECO
