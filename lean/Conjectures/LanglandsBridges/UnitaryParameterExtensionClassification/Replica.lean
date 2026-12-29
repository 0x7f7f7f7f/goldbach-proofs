import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common
import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Tangent

noncomputable section
open scoped Classical
namespace UPEC

namespace Tangent

variable {k H V W Z : Type} [Field k] [Group H]
  [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup Z] [Module k Z]

private theorem bilinear_pow (A : Module.End k V) (D : Module.End k W) (C : Module.End k Z)
    (B : V →ₗ[k] W →ₗ[k] Z) (hB : ∀ v w, C (B v w) = B (A v) w + B v (D w))
    (a b : k) (m n : ℕ) (v : V) (w : W)
    (hv : ((A - a • 1) ^ m) v = 0) (hw : ((D - b • 1) ^ n) w = 0) :
    ((C - (a + b) • 1) ^ (m + n)) (B v w) = 0 := by
  induction m generalizing n v w with
  | zero =>
    simp only [pow_zero, one_apply_eq_self] at hv
    simp [hv]
  | succ m ih =>
    induction n generalizing w with
    | zero =>
      simp only [pow_zero, one_apply_eq_self] at hw
      simp [hw]
    | succ n ih' =>
      have step : (C - (a + b) • 1) (B v w) =
          B ((A - a • 1) v) w + B v ((D - b • 1) w) := by
        simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
          hB, add_smul, LinearMap.add_apply, map_sub, map_smul]
        abel
      have hv' : ((A - a • 1) ^ m) ((A - a • 1) v) = 0 := by
        rwa [← mul_apply_eq_comp, ← pow_succ]
      have hw' : ((D - b • 1) ^ n) ((D - b • 1) w) = 0 := by
        rwa [← mul_apply_eq_comp, ← pow_succ]
      rw [Nat.succ_add, pow_succ, mul_apply_eq_comp, step, map_add,
        ih _ _ _ hv' hw, zero_add]
      simpa only [Nat.succ_add, Nat.add_succ] using ih' _ hw'

private theorem bilinear_mem (A : Module.End k V) (D : Module.End k W) (C : Module.End k Z)
    (B : V →ₗ[k] W →ₗ[k] Z) (hB : ∀ v w, C (B v w) = B (A v) w + B v (D w))
    {a b : k} {v : V} {w : W} (hv : v ∈ A.maxGenEigenspace a)
    (hw : w ∈ D.maxGenEigenspace b) : B v w ∈ C.maxGenEigenspace (a + b) := by
  obtain ⟨m, hm⟩ := (A.mem_maxGenEigenspace a v).mp hv
  obtain ⟨n, hn⟩ := (D.mem_maxGenEigenspace b w).mp hw
  exact (C.mem_maxGenEigenspace _ _).mpr ⟨m + n, bilinear_pow A D C B hB a b m n v w hm hn⟩

variable [IsAlgClosed k] [FiniteDimensional k V]

private theorem weight_induction (A : Module.End k V) {motive : V → Prop} (v : V)
    (mem : ∀ a, ∀ x ∈ A.maxGenEigenspace a, motive x) (zero : motive 0)
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive v :=
  Submodule.iSup_induction A.maxGenEigenspace (motive := motive) (x := v)
    (by rw [A.iSup_maxGenEigenspace_eq_top]; exact Submodule.mem_top) mem zero add

private theorem internal_weights (A : Module.End k V) :
    Function.Bijective (DirectSum.coeLinearMap A.maxGenEigenspace) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A.independent_genEigenspace ⊤) A.iSup_maxGenEigenspace_eq_top

variable [CharZero k]

private def scaled (A : Module.End k V) (f : k →ₗ[ℚ] ℚ) : Module.End k V :=
  (DirectSum.toModule k k V (M := fun a => A.maxGenEigenspace a)
    (fun a => (f a : k) • (A.maxGenEigenspace a).subtype)).comp
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap A.maxGenEigenspace)
      (internal_weights A)).symm.toLinearMap

private theorem scaled_apply (A : Module.End k V) (f : k →ₗ[ℚ] ℚ)
    {a : k} {v : V} (hv : v ∈ A.maxGenEigenspace a) :
    scaled A f v = (f a : k) • v := by
  let u : A.maxGenEigenspace a := ⟨v, hv⟩
  change scaled A f u = (f a : k) • (u : V)
  rw [← DirectSum.coeLinearMap_lof A.maxGenEigenspace a u, scaled, LinearMap.comp_apply,
    LinearEquiv.coe_coe, LinearEquiv.ofBijective_symm_apply_apply,
    DirectSum.toModule_lof, DirectSum.coeLinearMap_lof]
  rfl

def replica (X : Tangent k H) (f : k →ₗ[ℚ] ℚ) : Tangent k H where
  act ρ := scaled (X.act ρ) f
  nat ρ σ B hB v := by
    induction v using weight_induction (X.act ρ) with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | mem a x hx =>
      have h : X.act σ ∘ₗ B = B ∘ₗ X.act ρ := LinearMap.ext (X.nat ρ σ B hB)
      have h' := Module.End.mapsTo_genEigenspace_of_comp B h a ⊤ hx
      rw [scaled_apply _ f h', scaled_apply _ f hx, map_smul]
  leib ρ σ π B hB v w := by
    induction v using weight_induction (X.act ρ) with
    | zero => simp
    | add x y hx hy =>
      simp only [map_add, LinearMap.add_apply, hx, hy]
      abel
    | mem a x hx =>
      induction w using weight_induction (X.act σ) with
      | zero => simp
      | add y z hy hz =>
        simp only [map_add, hy, hz]
        abel
      | mem b y hy =>
        have h := bilinear_mem _ _ _ B (X.leib ρ σ π B hB) hx hy
        rw [scaled_apply _ f h, scaled_apply _ f hx, scaled_apply _ f hy]
        simp only [map_add, Rat.cast_add, map_smul, LinearMap.smul_apply, add_smul]

theorem replica_apply (X : Tangent k H) (f : k →ₗ[ℚ] ℚ) (ρ : Representation k H V)
    {μ : k} {v : V} (h : v ∈ (X.act ρ).maxGenEigenspace μ) :
    (X.replica f).act ρ v = (f μ : k) • v :=
  scaled_apply _ f h

end Tangent

end UPEC
