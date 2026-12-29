import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Tangent

noncomputable section
namespace PW

variable {k V G : Type} [Field k] [AddCommGroup V] [Module k V] [Group G]

def LieClosed (U : Submodule k (Module.End k V)) : Prop :=
  ∀ {x y}, x ∈ U → y ∈ U → x * y - y * x ∈ U

def NilSpace (U : Submodule k (Module.End k V)) : Prop :=
  ∀ x ∈ U, IsNilpotent x

def Stable (ρ : Representation k G V) (Y : Subgroup G)
    (U : Submodule k (Module.End k V)) : Prop :=
  ∀ g ∈ Y, ∀ x ∈ U, ρ g * x * ρ g⁻¹ ∈ U

def nrm (L U : Submodule k (Module.End k V)) : Submodule k (Module.End k V) := by
  refine UPEC.closedSubspace k {x | x ∈ L ∧ ∀ u ∈ U, x * u - u * x ∈ U} ?_ ?_ ?_
  · exact ⟨L.zero_mem, fun u _ => by simp⟩
  · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨L.add_mem hx hy, ?_⟩
    intro u hu
    rw [add_mul, mul_add, add_sub_add_comm]
    exact U.add_mem (hx' u hu) (hy' u hu)
  · rintro a x ⟨hx, hx'⟩
    refine ⟨L.smul_mem a hx, ?_⟩
    intro u hu
    rw [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    exact U.smul_mem _ (hx' _ hu)

def orth (L U : Submodule k (Module.End k V)) : Submodule k (Module.End k V) := by
  refine UPEC.closedSubspace k {x | x ∈ L ∧ ∀ u ∈ U, LinearMap.trace k V (x * u) = 0} ?_ ?_ ?_
  · exact ⟨L.zero_mem, fun u _ => by simp⟩
  · rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    refine ⟨L.add_mem hx hy, ?_⟩
    intro u hu
    rw [add_mul, map_add, hx' u hu, hy' u hu, add_zero]
  · rintro a x ⟨hx, hx'⟩
    refine ⟨L.smul_mem a hx, ?_⟩
    intro u hu
    rw [smul_mul_assoc, map_smul, hx' _ hu, smul_zero]

variable {L U : Submodule k (Module.End k V)} {ρ : Representation k G V} {Y : Subgroup G}

theorem mem_nrm {x : Module.End k V} :
    x ∈ nrm L U ↔ x ∈ L ∧ ∀ u ∈ U, x * u - u * x ∈ U := Iff.rfl

theorem mem_orth {x : Module.End k V} :
    x ∈ orth L U ↔ x ∈ L ∧ ∀ u ∈ U, LinearMap.trace k V (x * u) = 0 := Iff.rfl

theorem le_nrm (hle : U ≤ L) (hu : LieClosed U) : U ≤ nrm L U :=
  fun _ hx => ⟨hle hx, fun _ hy => hu hx hy⟩

theorem nrm_lie (hl : LieClosed L) (U : Submodule k (Module.End k V)) : LieClosed (nrm L U) := by
  intro x y hx hy
  refine ⟨hl hx.1 hy.1, ?_⟩
  intro u hu
  have h := U.sub_mem (hx.2 _ (hy.2 u hu)) (hy.2 _ (hx.2 u hu))
  convert h using 1
  noncomm_ring

theorem stable_nrm (hl : Stable ρ Y L) (hu : Stable ρ Y U) : Stable ρ Y (nrm L U) := by
  intro g hg x hx
  refine ⟨hl g hg _ hx.1, ?_⟩
  intro u h
  have ha := hu g⁻¹ (Y.inv_mem hg) _ h
  rw [inv_inv] at ha
  have hb := hu g hg _ (hx.2 _ ha)
  have hm : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  rw [mul_sub, sub_mul] at hb
  convert hb using 1
  congr 1
  · simp only [mul_assoc, hm, mul_one]
  · simp only [← mul_assoc, hm, one_mul]

variable [FiniteDimensional k V]

def tangent (ρ : Representation k G V) (K : Subgroup G) :=
  UPEC.tangSpace (ρ.comp K.subtype)

def tangMap {H : Type} [Group H] (f : H →* G) (X : UPEC.Tangent k H) : UPEC.Tangent k G where
  act σ := X.act (σ.comp f)
  nat σ τ a ha v := X.nat (σ.comp f) (τ.comp f) a (fun h => ha (f h)) v
  leib σ τ π a ha v w := X.leib (σ.comp f) (τ.comp f) (π.comp f) a (fun h => ha (f h)) v w

theorem tangent_mono (ρ : Representation k G V) {H K : Subgroup G} (h : H ≤ K) :
    tangent ρ H ≤ tangent ρ K := by
  rintro _ ⟨X, rfl⟩
  exact ⟨tangMap (Subgroup.inclusion h) X, rfl⟩

theorem stable_tangent (ρ : Representation k G V) {K Y : Subgroup G}
    (hn : ∀ g ∈ Y, ∀ u ∈ K, g * u * g⁻¹ ∈ K) : Stable ρ Y (tangent ρ K) := by
  rintro g hg _ ⟨X, rfl⟩
  let c : K →* K :=
    { toFun := fun u => ⟨g * u * g⁻¹, hn g hg _ u.property⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := by
        intro u v
        apply Subtype.ext
        change g * (u.val * v.val) * g⁻¹ = g * u.val * g⁻¹ * (g * v.val * g⁻¹)
        group }
  let π : Representation k K V := ρ.comp K.subtype
  refine ⟨tangMap c X, ?_⟩
  have he (u : K) (v : V) : (ρ g) (π u v) = π (c u) (ρ g v) := by
    change ρ g (ρ u.val v) = ρ (g * u.val * g⁻¹) (ρ g v)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_right]
  apply LinearMap.ext
  intro v
  have hv := X.nat π (π.comp c) (ρ g) he (ρ g⁻¹ v)
  rw [← mul_apply_eq_comp (ρ g) (ρ g⁻¹), ← map_mul, mul_inv_cancel, map_one] at hv
  exact hv

theorem tangent_normal (ρ : Representation k G V) (K Y : Subgroup G) [K.Normal] :
    Stable ρ Y (tangent ρ K) :=
  stable_tangent ρ (fun g _ u hu => Subgroup.Normal.conj_mem u hu g)

-- Adapted from UPEC.NilSub, the evaluation pairing gives the adjoint action.
theorem tangent_ad {H : Type} [Group H] (π : Representation k H V) (X : UPEC.Tangent k H)
    (a : Module.End k V) : X.act (π.linHom π) a = X.act π * a - a * X.act π := by
  have he (g : H) (b : Module.End k V) (v : V) : (π.linHom π) g b (π g v) = π g (b v) := by
    change π g (b (π g⁻¹ (π g v))) = _
    rw [← mul_apply_eq_comp (π g⁻¹) (π g), ← map_mul, inv_mul_cancel, map_one]
    rfl
  apply LinearMap.ext
  intro v
  rw [LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, eq_sub_iff_add_eq]
  exact (X.leib (π.linHom π) π π LinearMap.id he a v).symm

theorem tangent_lie (ρ : Representation k G V) (K : Subgroup G) : LieClosed (tangent ρ K) := by
  rintro _ y ⟨X, rfl⟩ hy
  let π : Representation k K V := ρ.comp K.subtype
  change X.act π * y - y * X.act π ∈ UPEC.tangSpace π
  rw [← tangent_ad]
  exact X.stable (π.linHom π) _ (fun g a ha => UPEC.tangSpace_conj π g ha) hy

end PW
