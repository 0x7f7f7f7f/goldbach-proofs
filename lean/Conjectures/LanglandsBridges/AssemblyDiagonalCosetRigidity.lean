import Mathlib

theorem Conjectures.LanglandsBridges.AssemblyDiagonalCosetRigidity : (by
  classical
  exact
    ∀ (k : Type) [Field k] [CharZero k] (W : Type) [Group W] (d : ℕ)
      (b : W →* (Matrix (Fin d) (Fin d) k)ˣ),
      let M := Matrix (Fin d) (Fin d) k
      let T := {x : Mˣ | ∀ i j, i ≠ j → x.val i j = 0}
      let ev := fun (x : Mˣ) (P : MvPolynomial (Fin d × Fin d) k) =>
        MvPolynomial.eval (fun p => x.val p.1 p.2) P
      let Z := {x : Mˣ | ∀ P, (∀ w, ev (b w) P = 0) → ev x P = 0}
      (∀ S : Finset Mˣ, (∀ w, ∃ y ∈ S, y⁻¹ * b w ∈ T) →
        ∀ x ∈ Z, ∃ y ∈ S, y⁻¹ * x ∈ T) ∧
      (∀ x : Mˣ, IsNilpotent (x.val-1) → ∀ n : ℕ, 0 < n → x^n ∈ T → x = 1)) := by
  classical
  intro k _ _ W _ d b M T ev Z
  constructor
  · intro S hS x hx
    by_contra h
    push Not at h
    have h1 : ∀ y : Mˣ, ∃ ij : Fin d × Fin d, y ∈ S → ij.1 ≠ ij.2 ∧ (y⁻¹ * x).val ij.1 ij.2 ≠ 0 := by
      intro y
      by_cases hy : y ∈ S
      · have h2 := h y hy
        change ¬ ∀ i j, i ≠ j → (y⁻¹ * x).val i j = 0 at h2
        push Not at h2
        obtain ⟨i, j, hij, h3⟩ := h2
        exact ⟨(i, j), fun _ => ⟨hij, h3⟩⟩
      · by_cases hd : Nonempty (Fin d × Fin d)
        · exact ⟨hd.some, fun h => absurd h hy⟩
        · exfalso
          obtain ⟨y', hy', -⟩ := hS 1
          exact h y' hy' fun i => absurd ⟨(i, i)⟩ hd
    choose ij hij using h1
    let L : Mˣ → MvPolynomial (Fin d × Fin d) k := fun y =>
      ∑ l, MvPolynomial.C (y⁻¹.val (ij y).1 l) * MvPolynomial.X (l, (ij y).2)
    have hL : ∀ y z : Mˣ, ev z (L y) = (y⁻¹ * z).val (ij y).1 (ij y).2 := by
      intro y z
      change MvPolynomial.eval _ (∑ l, _) = _
      rw [map_sum, Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hP : ∀ z : Mˣ, ev z (∏ y ∈ S, L y) = ∏ y ∈ S, (y⁻¹ * z).val (ij y).1 (ij y).2 := by
      intro z
      change MvPolynomial.eval _ (∏ y ∈ S, L y) = _
      rw [map_prod]
      exact Finset.prod_congr rfl fun y _ => hL y z
    have h4 := hx (∏ y ∈ S, L y) fun w => by
      obtain ⟨y, hy, hyT⟩ := hS w
      rw [hP]
      exact Finset.prod_eq_zero hy (hyT _ _ (hij y hy).1)
    rw [hP] at h4
    obtain ⟨y, hy, h5⟩ := Finset.prod_eq_zero_iff.mp h4
    exact (hij y hy).2 h5
  · intro x hx n hn hT
    let N : M := x.val - 1
    have hcomm : ∀ i : ℕ, Commute N (∑ l ∈ Finset.range i, x.val ^ l) := by
      intro i
      refine Commute.sum_right _ _ _ fun l _ => ?_
      exact ((Commute.refl x.val).pow_right l).sub_left (Commute.one_left _)
    have hpow : ∀ i : ℕ, x.val ^ i - 1 = N * ∑ l ∈ Finset.range i, x.val ^ l := fun i =>
      (mul_geom_sum x.val i).symm
    have hD : x.val ^ n - 1 = 0 := by
      have h1 : IsNilpotent (x.val ^ n - 1) := by
        rw [hpow]; exact (hcomm n).isNilpotent_mul_right hx
      have h2 : x.val ^ n - 1 = Matrix.diagonal fun i => (x.val ^ n - 1) i i := by
        refine Matrix.ext fun i j => ?_
        by_cases hij : i = j
        · subst hij; rw [Matrix.diagonal_apply_eq]
        · rw [Matrix.diagonal_apply_ne _ hij, Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
          have := hT i j hij
          rwa [Units.val_pow_eq_pow_val] at this
      obtain ⟨r, hr⟩ := h1
      rw [h2, Matrix.diagonal_pow] at hr
      rw [h2]
      refine Matrix.ext fun i j => ?_
      by_cases hij : i = j
      · subst hij
        have h3 := congrFun (congrFun hr i) i
        rw [Matrix.diagonal_apply_eq] at h3
        rw [Matrix.diagonal_apply_eq]
        exact eq_zero_of_pow_eq_zero h3
      · rw [Matrix.diagonal_apply_ne _ hij]; rfl
    have hsum : ∑ i ∈ Finset.range n, x.val ^ i =
        algebraMap k M (n : k) + N * ∑ i ∈ Finset.range n, ∑ l ∈ Finset.range i, x.val ^ l := by
      rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ => hpow i, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_range, map_natCast, nsmul_eq_mul, mul_one, add_sub_cancel]
    have hunit : IsUnit (∑ i ∈ Finset.range n, x.val ^ i) := by
      rw [hsum]
      have h1 : IsUnit (algebraMap k M (n : k)) :=
        (IsUnit.mk0 (n:k) (Nat.cast_ne_zero.mpr hn.ne')).map _
      have h2 : Commute N (∑ i ∈ Finset.range n, ∑ l ∈ Finset.range i, x.val ^ l) :=
        Commute.sum_right _ _ _ fun i _ => hcomm i
      exact IsNilpotent.isUnit_add_left_of_commute (h2.isNilpotent_mul_right hx) h1
        (Algebra.commutes _ _).symm
    have h3 : N * ∑ i ∈ Finset.range n, x.val ^ i = 0 := by rw [← hpow, hD]
    have h4 : N = 0 := hunit.mul_left_eq_zero.mp h3
    exact Units.ext (sub_eq_zero.mp h4)
