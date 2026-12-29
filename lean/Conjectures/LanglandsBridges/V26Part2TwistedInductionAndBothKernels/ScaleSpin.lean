import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.ScaleSetup

/-! The adjoint coordinates are identical after rescaling. Restriction
to the three selected entries works for every matrix in the group. -/

noncomputable section
namespace TJ.Raw
open LiuInert LiuInert.Inert

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ} (R : Raw k G n)

lemma pick_iff (x : Inert.P k n) :
    R.pick x ↔ ∀ i, i ∉ Set.range (Spin.idx R.hn) → x i = 0 := by
  simp only [pick, Input.picked, Spin.idx_range, not_or, and_imp]

lemma ad_Φ (x : Inert.P k n) :
    Spin.ad 1 (R.Φ x ∘ Spin.idx R.hn) = R.ad x := by
  change !![R.Φ x Inert.z, R.Φ x (e (hi R.hn))/1; R.Φ x (f (hi R.hn)), -R.Φ x Inert.z] = _
  rw [R.Φ_o, R.Φ_e, R.Φ_f, div_one, mul_comm, ← div_eq_mul_inv]
  rfl

lemma rel_iff (a : G) (D : Spin.M2 k) :
    Spin.Rel 1 (Spin.block R.hn (R.g₁ a)) D ↔
      ∀ x, R.pick x → D * R.ad x = R.ad ((R.g a).mulVec x) * D := by
  constructor
  · intro h x hx
    have hs := (R.pick_iff _).mp ((R.Φ_pick x).mpr hx)
    have hh := h (R.Φ x ∘ Spin.idx R.hn)
    rwa [Spin.block_mulVec _ _ _ hs, R.g₁_apply, R.C_act, R.ad_Φ, R.ad_Φ] at hh
  · intro h u
    obtain ⟨x, hx⟩ := R.Φ.surjective (Spin.pad R.hn u)
    have hp : R.pick x := by
      rw [← R.Φ_pick x, hx, R.pick_iff]
      exact Spin.pad_zero R.hn u
    have hu : R.Φ x ∘ Spin.idx R.hn = u := by rw [hx]; exact funext (Spin.pad_idx _ _)
    rw [Spin.block_pad, ← hx, R.g₁_apply, R.C_act, R.ad_Φ, ← hu, R.ad_Φ]
    exact h x hp

theorem setup_spin (a : G) (s c : ℂ) :
    Spin.value 1 (Spin.block R.setup.hn (R.setup.g a)) R.setup.ord s c ↔ R.spin a s c := by
  change Spin.value 1 (Spin.block R.hn (R.g₁ a)) R.ord s c ↔ _
  unfold Spin.value spin
  simp only [R.rel_iff]

end TJ.Raw
