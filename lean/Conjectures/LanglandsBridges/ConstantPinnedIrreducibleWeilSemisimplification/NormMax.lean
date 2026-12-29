import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormRad
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormUnip

noncomputable section
namespace PW

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
  [FiniteDimensional k V] {U : Submodule k (Module.End k V)}

-- Start at a nonzero vector in the image and descend the Engel flag until
-- it reaches a common fixed vector. Commutation keeps us in the image.
theorem center_fixed (hu : LieClosed U) (hn : NilSpace U) (x : Module.End k V)
    (hne : x ≠ 0) (hcomm : ∀ u ∈ U, Commute u x) :
    ∃ c : V, (∀ u ∈ U, u c = 0) ∧ c ≠ 0 ∧ c ∈ LinearMap.range x := by
  obtain ⟨F, m, h0, hm, step⟩ := nil_flag hu hn
  have descend (i : ℕ) (v : V) (hv : v ∈ F i) (hv' : v ≠ 0) (hr : v ∈ LinearMap.range x) :
      ∃ c : V, (∀ u ∈ U, u c = 0) ∧ c ≠ 0 ∧ c ∈ LinearMap.range x := by
    induction i generalizing v with
    | zero =>
      rw [h0, Submodule.mem_bot] at hv
      exact (hv' hv).elim
    | succ i ih =>
      by_cases hk : ∀ u ∈ U, u v = 0
      · exact ⟨v, hk, hv', hr⟩
      push Not at hk
      obtain ⟨u, ha, hf⟩ := hk
      refine ih _ ((step i v).mp hv u ha) hf ?_
      obtain ⟨w, rfl⟩ := hr
      exact ⟨u w, congrArg (fun f : Module.End k V => f w) (hcomm u ha).eq.symm⟩
  obtain ⟨v, hv⟩ : ∃ v, x v ≠ 0 := by
    by_contra! h
    exact hne (LinearMap.ext h)
  exact descend m (x v) (by rw [hm]; exact Submodule.mem_top) hv ⟨v, rfl⟩

variable [CharZero k] [IsAlgClosed k] {n : ℕ}

theorem exists_nil_normalizer (A : G →* UPEC.Mat k n) (K Y H : Subgroup G) [K.Normal]
    (hi : Function.Injective A) (hne : H ≠ ⊥) (hle : H ≤ K)
    (hu : ∀ g ∈ H, (A g - 1)^n = 0) (hn : ∀ g ∈ Y, ∀ h ∈ H, g * h * g⁻¹ ∈ H) :
    let ρ := UPEC.matRep A
    let L := tangent ρ K
    ∃ U, U ≤ L ∧ U ≠ ⊥ ∧ LieClosed U ∧ NilSpace U ∧ Stable ρ Y U ∧ nrm L U = orth L U := by
  let ρ := UPEC.matRep A
  let L := tangent ρ K
  let B := tangent ρ H
  let S : Set (Submodule k (Module.End k (UPEC.Vec k n))) :=
    {U | B ≤ U ∧ U ≤ L ∧ LieClosed U ∧ NilSpace U ∧ Stable ρ Y U}
  have hb : B ≠ ⊥ := tangent_nonzero A H hi hne hu
  have hs : B ∈ S := ⟨le_rfl, tangent_mono ρ hle, tangent_lie ρ H, tangent_nil A H hu,
    stable_tangent ρ hn⟩
  obtain ⟨U, ⟨hbu, hul, huc, hun, hus⟩, hmax⟩ := wellFounded_gt.has_min S ⟨B, hs⟩
  refine ⟨U, hul, fun h => hb (le_bot_iff.mp (h ▸ hbu)), huc, hun, hus, ?_⟩
  apply nrm_eq_orth (tangent_lie ρ K) hul huc hun
  let P := nrm L U
  have hpu : U ≤ P := le_nrm hul huc
  have hpc : LieClosed P := nrm_lie (tangent_lie ρ K) U
  have hps : Stable ρ Y P := stable_nrm (tangent_normal ρ K Y) hus
  have hr : U ≤ orth P P := by
    intro u ha
    refine ⟨hpu ha, ?_⟩
    intro x hx
    rw [LinearMap.trace_mul_comm]
    exact (nrm_le_orth L huc hun hx).2 u ha
  have hm : orth P P ∈ S := ⟨hbu.trans hr, fun _ h => h.1.1, orth_lie hpc,
    nrm_rad_nil (ρ.comp K.subtype) U, stable_orth hps hps⟩
  by_contra h
  exact hmax _ hm (lt_of_le_not_ge hr h)

end PW
