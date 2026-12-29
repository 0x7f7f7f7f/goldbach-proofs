import Mathlib
import Conjectures.LanglandsBridges.ConstantPinnedIrreducibleWeilSemisimplification.NormDefs

/-! Common kernels and trace duality on a subspace of endomorphisms. -/

noncomputable section
namespace PW

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]
  {L U : Submodule k (Module.End k V)}

def commonKer (U : Submodule k (Module.End k V)) : Submodule k V := by
  refine UPEC.closedSubspace k {v | ∀ u ∈ U, u v = 0} ?_ ?_ ?_
  · exact fun u _ => u.map_zero
  · intro x y hx hy u hu
    rw [map_add,hx u hu,hy u hu,zero_add]
  · intro c x hx u hu
    rw [map_smul,hx u hu,smul_zero]

theorem mem_commonKer {v : V} :
    v ∈ commonKer U ↔ ∀ u ∈ U, u v = 0 := Iff.rfl

theorem nrm_ker {z : Module.End k V} (hz : z ∈ nrm L U) :
    ∀ v ∈ commonKer U, z v ∈ commonKer U := by
  intro v hv
  rw [mem_commonKer] at hv ⊢
  intro u hu
  have h := hv _ (hz.2 u hu)
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, hv u hu, map_zero,
    zero_sub, neg_eq_zero] at h
  exact h

theorem stable_ker {ρ : Representation k G V} {Y : Subgroup G}
    (hs : Stable ρ Y U) {g : G} (hg : g ∈ Y) :
    ∀ v ∈ commonKer U, ρ g v ∈ commonKer U := by
  intro v hv
  rw [mem_commonKer] at hv ⊢
  intro u hu
  have h := hv _ (hs g⁻¹ (Y.inv_mem hg) u hu)
  rw [inv_inv] at h
  have h' := congrArg (ρ g) h
  rw [← mul_apply_eq_comp, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one,
    one_mul, mul_apply_eq_comp, map_zero] at h'
  exact h'

def traceDual (L : Submodule k (Module.End k V)) : L →ₗ[k] Module.Dual k L where
  toFun x :=
    { toFun y := LinearMap.trace k V (x.val * y.val)
      map_add' y z := by
        change LinearMap.trace k V (x.val * (y.val + z.val)) = _
        rw [mul_add,map_add]
      map_smul' a y := by
        change LinearMap.trace k V (x.val * (a • y.val)) = _
        rw [mul_smul_comm,map_smul]
        rfl }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change LinearMap.trace k V ((x.val + y.val) * z.val) =
      LinearMap.trace k V (x.val * z.val) + LinearMap.trace k V (y.val * z.val)
    rw [add_mul,map_add]
  map_smul' a y := by
    apply LinearMap.ext
    intro z
    change LinearMap.trace k V ((a • y.val) * z.val) = a • LinearMap.trace k V (y.val * z.val)
    rw [smul_mul_assoc,map_smul]

variable [FiniteDimensional k V]

theorem traceDual_surjective (hnd : orth L L ≤ ⊥) : Function.Surjective (traceDual L) := by
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Subspace.dual_finrank_eq])).mp
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  apply Subtype.ext
  change x.val ∈ (⊥ : Submodule k (Module.End k V))
  apply hnd
  refine ⟨x.property,?_⟩
  intro z hz
  exact LinearMap.congr_fun hx ⟨z,hz⟩

theorem orth_orth_le (hle : U ≤ L) (hnd : orth L L ≤ ⊥) : orth L (orth L U) ≤ U := by
  intro x hx
  let t : L := ⟨x,hx.1⟩
  change t ∈ U.comap L.subtype
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).mp
  intro f hf
  obtain ⟨y,rfl⟩ := traceDual_surjective hnd f
  change LinearMap.trace k V (y.val*x) = 0
  rw [LinearMap.trace_mul_comm]
  refine hx.2 y.val ⟨y.property,?_⟩
  intro u hu
  exact (Submodule.mem_dualAnnihilator _).mp hf ⟨u,hle hu⟩ hu

theorem trace_lift {P : Submodule k (Module.End k V)} (hP : P ≤ L) (hnd : orth L L ≤ ⊥)
    (f : Module.Dual k P) :
    ∃ D ∈ L, ∀ z (hz : z ∈ P), LinearMap.trace k V (D*z) = f ⟨z,hz⟩ := by
  obtain ⟨φ,hφ⟩ := LinearMap.exists_extend f
  obtain ⟨D,hD⟩ := traceDual_surjective hnd (φ.comp L.subtype)
  refine ⟨D.val,D.property,?_⟩
  intro z hz
  exact (LinearMap.congr_fun hD ⟨z,hP hz⟩).trans (LinearMap.congr_fun hφ ⟨z,hz⟩)

end PW
