import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.PWTrace

/-! The trace on the common kernel determines a class modulo the nilpotent ideal.
We choose a representative commuting with the prescribed element by splitting
off the ideal using an invariant complement for the semisimple adjoint action. -/

noncomputable section
namespace PW
open Module

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {L U : Submodule k (End k V)}

def kerRes (L U : Submodule k (End k V)) : nrm L U →ₗ[k] End k (commonKer U) where
  toFun z := z.val.restrict (nrm_ker z.property)
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext rfl
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext rfl

def kerTrace (L U : Submodule k (End k V)) : Dual k (nrm L U) :=
  (LinearMap.trace k (commonKer U)).comp (kerRes L U)

theorem kerTrace_apply {z : End k V} (hz : z ∈ nrm L U) :
    kerTrace L U ⟨z,hz⟩ = LinearMap.trace k (commonKer U) (z.restrict (nrm_ker hz)) := rfl

private theorem kerTrace_comm (hl : LieClosed L)
    {z X : End k V} (hz : z ∈ nrm L U) (hX : X ∈ nrm L U) :
    kerTrace L U ⟨z*X-X*z,nrm_lie hl U hz hX⟩ = 0 := by
  have he : (z*X-X*z).restrict (nrm_ker (nrm_lie hl U hz hX)) =
      z.restrict (nrm_ker hz) * X.restrict (nrm_ker hX) -
      X.restrict (nrm_ker hX) * z.restrict (nrm_ker hz) :=
    LinearMap.ext fun _ => Subtype.ext rfl
  rw [kerTrace_apply, he, map_sub, LinearMap.trace_mul_comm, sub_self]

private theorem kerTrace_conj {ρ : Representation k G V} {Y : Subgroup G}
    (hsU : Stable ρ Y U) {g : G} (hg : g ∈ Y) {z : End k V} (hz : z ∈ nrm L U)
    (hz' : ρ g⁻¹ * z * ρ g ∈ nrm L U) :
    kerTrace L U ⟨ρ g⁻¹ * z * ρ g,hz'⟩ = kerTrace L U ⟨z,hz⟩ := by
  let a : End k (commonKer U) := (ρ g).restrict (stable_ker hsU hg)
  let b : End k (commonKer U) := (ρ g⁻¹).restrict (stable_ker hsU (Y.inv_mem hg))
  have hab : a * b = 1 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change ρ g (ρ g⁻¹ v.val) = v.val
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  have he : (ρ g⁻¹ * z * ρ g).restrict (nrm_ker hz') =
      b * z.restrict (nrm_ker hz) * a :=
    LinearMap.ext fun _ => Subtype.ext rfl
  rw [kerTrace_apply, kerTrace_apply, he, LinearMap.trace_mul_comm, ← mul_assoc, hab, one_mul]

private theorem kerTrace_mem (hle : U ≤ L) (hu : LieClosed U)
    (ho : nrm L U = orth L U) {D : End k V} (hD : D ∈ L)
    (htr : ∀ z (hz : z ∈ nrm L U), LinearMap.trace k V (D*z) = kerTrace L U ⟨z,hz⟩) :
    D ∈ nrm L U := by
  rw [ho]
  refine ⟨hD,?_⟩
  intro u hu'
  have hp := le_nrm hle hu hu'
  have he : u.restrict (nrm_ker hp) = 0 :=
    LinearMap.ext fun v => Subtype.ext ((mem_commonKer.mp v.property) u hu')
  rw [htr u hp, kerTrace_apply, he, map_zero]

variable [FiniteDimensional k V]

private theorem kerTrace_ad_mem (hl : LieClosed L) (hle : U ≤ L)
    (ho : nrm L U = orth L U) (hnd : orth L L ≤ ⊥)
    {X D : End k V} (hX : X ∈ nrm L U) (hD : D ∈ L)
    (htr : ∀ z (hz : z ∈ nrm L U), LinearMap.trace k V (D*z) = kerTrace L U ⟨z,hz⟩) :
    X*D-D*X ∈ U := by
  apply orth_orth_le hle hnd
  refine ⟨hl hX.1 hD,?_⟩
  intro z hz
  rw [← ho] at hz
  have hc : LinearMap.trace k V ((X*D-D*X)*z) = LinearMap.trace k V (D*(z*X-X*z)) := by
    rw [sub_mul, mul_sub, map_sub, map_sub, mul_assoc X, LinearMap.trace_mul_comm k X,
      mul_assoc, mul_assoc]
  rw [hc, htr _ (nrm_lie hl U hz hX), kerTrace_comm hl hz hX]

private theorem kerTrace_stable {ρ : Representation k G V} {Y : Subgroup G}
    (hle : U ≤ L) (ho : nrm L U = orth L U) (hnd : orth L L ≤ ⊥)
    (hsL : Stable ρ Y L) (hsU : Stable ρ Y U)
    {D : End k V} (hD : D ∈ L)
    (htr : ∀ z (hz : z ∈ nrm L U), LinearMap.trace k V (D*z) = kerTrace L U ⟨z,hz⟩)
    {g : G} (hg : g ∈ Y) : ρ g * D * ρ g⁻¹ - D ∈ U := by
  apply orth_orth_le hle hnd
  refine ⟨L.sub_mem (hsL g hg _ hD) hD,?_⟩
  intro z hz
  rw [← ho] at hz
  have hz' := stable_nrm hsL hsU g⁻¹ (Y.inv_mem hg) z hz
  rw [inv_inv] at hz'
  have he : LinearMap.trace k V (ρ g * D * ρ g⁻¹ * z) =
      LinearMap.trace k V (D * (ρ g⁻¹ * z * ρ g)) := by
    rw [mul_assoc, mul_assoc, LinearMap.trace_mul_comm k (ρ g), mul_assoc]
  rw [sub_mul, map_sub, he, htr _ hz', htr _ hz, kerTrace_conj hsU hg hz hz', sub_self]

theorem characteristic (ρ : Representation k G V) (Y : Subgroup G)
    (hl : LieClosed L) (hle : U ≤ L) (hu : LieClosed U)
    (ho : nrm L U = orth L U) (hnd : orth L L ≤ ⊥)
    (hsL : Stable ρ Y L) (hsU : Stable ρ Y U)
    (X : End k V) (hX : X ∈ nrm L U)
    (adX : End k (End k V)) (hadX : ∀ z, adX z = X*z-z*X) (hss : adX.IsSemisimple) :
    ∃ D ∈ nrm L U, Commute X D ∧
      (∀ z (hz : z ∈ nrm L U), LinearMap.trace k V (D*z) =
        LinearMap.trace k (commonKer U) (z.restrict (nrm_ker hz))) ∧
      ∀ g ∈ Y, ρ g * D * ρ g⁻¹ - D ∈ U := by
  obtain ⟨D₀,hD₀,htr⟩ := trace_lift (show nrm L U ≤ L from fun _ h => h.1) hnd (kerTrace L U)
  have had : adX D₀ ∈ U := by
    rw [hadX]
    exact kerTrace_ad_mem hl hle ho hnd hX hD₀ htr
  have hinv (u : End k V) (hu : u ∈ U) : adX u ∈ U := by
    rw [hadX]
    exact hX.2 u hu
  obtain ⟨B,hB,hc⟩ := End.isSemisimple_iff.mp hss U
    ((adX.mem_invtSubmodule).mpr fun _ h => hinv _ h)
  have hsup : D₀ ∈ U ⊔ B := by rw [hc.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u,hu',D,hD,rfl⟩ := Submodule.mem_sup.mp hsup
  have hD' : D ∈ L := by
    simpa only [add_sub_cancel_left] using L.sub_mem hD₀ (hle hu')
  have hzero : adX D = 0 := by
    apply Submodule.disjoint_def.mp hc.disjoint
    · rw [map_add] at had
      simpa only [add_sub_cancel_left] using U.sub_mem had (hinv u hu')
    · exact (adX.mem_invtSubmodule.mp hB) hD
  have htr' : ∀ z (hz : z ∈ nrm L U), LinearMap.trace k V (D*z) = kerTrace L U ⟨z,hz⟩ := by
    intro z hz
    have hz' : z ∈ orth L U := ho ▸ hz
    have hcut := htr z hz
    rw [add_mul, map_add, LinearMap.trace_mul_comm k u, hz'.2 u hu', zero_add] at hcut
    exact hcut
  refine ⟨D,kerTrace_mem hle hu ho hD' htr', ?_, htr', ?_⟩
  · rw [hadX, sub_eq_zero] at hzero
    exact hzero
  · exact fun _ hg => kerTrace_stable hle ho hnd hsL hsU hD' htr' hg

end PW
