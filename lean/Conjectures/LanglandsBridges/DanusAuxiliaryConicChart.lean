import Mathlib

theorem Conjectures.LanglandsBridges.DanusAuxiliaryConicChart : (by
  classical
  exact
    ∀ (R I : Type) [CommRing R] [Fintype I] (X : I → R) (u : I),
      IsUnit (X u) →
      ∃ e : (I → R) ≃ₗ[R] (I → R), (∀ Y, e Y u = ∑ i, X i * Y i) ∧
        (∀ Y i, i ≠ u → e Y i = Y i) ∧
        ∀ a b : R, IsUnit a → ∃! Y : I → R,
          (∀ i, i ≠ u → Y i = 0) ∧ b + a * (∑ i, X i * Y i) = 0) := by
  classical
  intro R I _ _ X u hu
  have inv (x : R) (hx : IsUnit x) : ∃ t : R, x * t = 1 := by
    obtain ⟨v, rfl⟩ := hx
    exact ⟨↑(v⁻¹), v.val_inv⟩
  obtain ⟨t, ht⟩ := inv _ hu
  have ht' : t * X u = 1 := (mul_comm _ _).trans ht
  let S (Y : I → R) := ∑ i ∈ Finset.univ.erase u, X i * Y i
  have stable (Y Z : I → R) (h : ∀ i, i ≠ u → Y i = Z i) : S Y = S Z := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [h i (Finset.mem_erase.mp hi).1]
  let f : (I → R) →ₗ[R] (I → R) := {
    toFun := fun Y i => if i = u then ∑ j, X j * Y j else Y i
    map_add' := by
      intro Y Z
      funext i
      by_cases hi : i = u
      · simp [hi, mul_add, Finset.sum_add_distrib]
      · simp [hi]
    map_smul' := by
      intro c Y
      funext i
      by_cases hi : i = u
      · simp only [hi, if_pos, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        exact mul_left_comm _ _ _
      · simp [hi] }
  have pivot (Y : I → R) : f Y u = ∑ i, X i * Y i := by simp [f]
  have off (Y : I → R) (i : I) (hi : i ≠ u) : f Y i = Y i := by simp [f, hi]
  have splitSum (Y : I → R) : f Y u = X u * Y u + S Y := by
    rw [pivot]
    exact (Finset.add_sum_erase Finset.univ (fun i => X i * Y i) (Finset.mem_univ u)).symm
  let g (Z : I → R) (i : I) := if i = u then t * (Z u - S Z) else Z i
  have goff (Z : I → R) (i : I) (hi : i ≠ u) : g Z i = Z i := if_neg hi
  have gp (Z : I → R) : g Z u = t * (Z u - S Z) := if_pos rfl
  have left : Function.LeftInverse g f := by
    intro Y
    funext i
    by_cases hi : i = u
    · subst i
      rw [gp, splitSum, stable (f Y) Y (off Y), add_sub_cancel_right, ← mul_assoc, ht', one_mul]
    · rw [goff _ _ hi, off _ _ hi]
  have right : Function.RightInverse g f := by
    intro Z
    funext i
    by_cases hi : i = u
    · subst i
      rw [splitSum, gp, stable (g Z) Z (goff Z), ← mul_assoc, ht, one_mul, sub_add_cancel]
    · rw [off _ _ hi, goff _ _ hi]
  let e := LinearEquiv.ofBijective f ⟨left.injective, right.surjective⟩
  refine ⟨e, pivot, off, ?_⟩
  intro a b ha
  obtain ⟨s, hs⟩ := inv _ ha
  let Z : I → R := fun i => if i = u then s * (-b) else 0
  have hz : b + a * Z u = 0 := by
    simp only [Z, if_pos rfl, ← mul_assoc, hs, one_mul, add_neg_cancel]
  refine ⟨g Z, ⟨?_, ?_⟩, ?_⟩
  · intro i hi
    rw [goff _ _ hi]
    exact if_neg hi
  · rw [← pivot, right Z]
    exact hz
  · intro Y hY
    apply left.injective
    rw [right Z]
    funext i
    by_cases hi : i = u
    · subst i
      have he : a * f Y u = a * Z u := by
        rw [pivot]
        exact add_left_cancel (hY.2.trans hz.symm)
      have hsa : s * a = 1 := (mul_comm _ _).trans hs
      simpa only [← mul_assoc, hsa, one_mul] using congrArg (fun x => s * x) he
    · rw [off _ _ hi, hY.1 i hi]
      simp [Z, hi]
