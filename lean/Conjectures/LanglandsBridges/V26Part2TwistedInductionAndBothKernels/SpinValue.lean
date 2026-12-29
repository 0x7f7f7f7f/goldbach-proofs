import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.SpinLift

namespace TJ.Spin

section Algebra
variable {k : Type} [Field k]
  (d : k) (X : M3 k) (hd : d ≠ 0) (hdet : X.det = 1)
  (hQ : ∀ x, Q d (X.mulVec x) = Q d x)
  (ord : k → ℤ) (hord : ∀ x y, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y)
  (s : ℂ) (hs : s = 1 ∨ s = -1)

include hd hord hs in
theorem value_eq {c c' : ℂ} (h : value d X ord s c) (h' : value d X ord s c') : c = c' := by
  obtain ⟨D, hD, rfl, hrD⟩ := h
  obtain ⟨E, hE, rfl, hrE⟩ := h'
  obtain ⟨t, ht, hdete⟩ := det_square d X hd D E hD hE hrD hrE
  have hs' : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  have hs₂ : s ^ (2 : ℤ) = 1 := by rcases hs with rfl | rfl <;> norm_num
  rw [hdete, hord _ _ (pow_ne_zero _ ht) hE, sq, hord _ _ ht ht, ← two_mul,
    zpow_add₀ hs', zpow_mul, hs₂, one_zpow, one_mul]

include hd hdet hQ hord hs in
theorem unique : ∃! c, value d X ord s c := by
  obtain ⟨D, hD, hr⟩ := exists_lift d X hd hdet hQ
  have h : value d X ord s (s ^ ord D.det) := ⟨D, hD, rfl, hr⟩
  exact ⟨_, h, fun _ h' => value_eq d X hd ord hord s hs h' h⟩

include hd hdet hQ in
theorem unit_value (hX : X 0 0 ≠ 0) (ho : ord (X 0 0) = 0) (s : ℂ) : value d X ord s 1 := by
  obtain ⟨D, hD, hr⟩ := lift_first d X hd hdet hQ hX
  exact ⟨D, hD.symm ▸ hX, by rw [hD, ho, zpow_zero], hr⟩

end Algebra

/-- The spin value is trivial on the neighborhood defined by the upper-left entry. -/
theorem near_value {k : Type} [NontriviallyNormedField k]
    (d : k) (X : M3 k) (hd : d ≠ 0) (hdet : X.det = 1)
    (hQ : ∀ x, Q d (X.mulVec x) = Q d x) (ord : k → ℤ)
    {q : ℕ} (hq : 2 ≤ q) (hu : ∀ x y : k, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hnorm : ∀ x : k, x ≠ 0 → ‖x‖ = (q : ℝ) ^ (-ord x))
    (hclose : ‖X 0 0 - 1‖ < 1) (s : ℂ) : value d X ord s 1 := by
  have hz : ‖X 0 0‖ = 1 := by
    apply le_antisymm
    · have h := hu (X 0 0 - 1) 1
      rw [sub_add_cancel, norm_one] at h
      exact h.trans (max_le hclose.le le_rfl)
    · have h := hu (-(X 0 0 - 1)) (X 0 0)
      rw [norm_neg, neg_sub, sub_add_cancel, norm_one] at h
      exact (le_max_iff.mp h).resolve_left hclose.not_ge
  have hx := norm_ne_zero_iff.mp (show ‖X 0 0‖ ≠ 0 by rw [hz]; norm_num)
  have hq' : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq
  have hpow := (hnorm _ hx).symm.trans hz
  have ho := (zpow_eq_one_iff_right₀ (by positivity : (0 : ℝ) ≤ q) hq'.ne').mp hpow
  exact unit_value d X hd hdet hQ ord hx (neg_eq_zero.mp ho) s

end TJ.Spin
