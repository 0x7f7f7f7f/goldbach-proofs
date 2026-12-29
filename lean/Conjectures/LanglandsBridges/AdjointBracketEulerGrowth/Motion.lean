import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Stabilizer
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.Velocity

/-! Choose an infinite fibre of the finite scalar projection. Translate its
    matrix entries at the chosen point. This works for arbitrary sets H. -/
noncomputable section
open scoped Classical
open ACG ABEG.Germ
namespace ABEG.Monodromy
local instance endLieMotion {k : Type} [Field k] : LieRing (EndV k) :=
  LieRing.ofAssociativeRing

variable {K G : Type} [Field K] {A : Subalgebra K (G → K)} {x : G}
  {T : Tangent A x} {H : GroupSet K}

theorem on_quotient (B : G → Alg K →ₐ[K] Alg K)
    (hB : ∀ v, ∃ y, Velocity T (fun t => B t (letter K v)) y)
    (z : Alg K) : ∃ y, Velocity T (fun t => B t z) y := by
  obtain ⟨w,rfl⟩ := quot_surjective K z
  induction w using TensorAlgebra.induction with
  | algebraMap c =>
    simp only [AlgHom.commutes]
    exact ⟨0,Velocity.const T _⟩
  | ι v => exact hB v
  | add a b ha hb =>
    obtain ⟨y,hy⟩ := ha
    obtain ⟨z,hz⟩ := hb
    simp only [map_add]
    exact ⟨_,hy.add hz⟩
  | mul a b ha hb =>
    obtain ⟨y,hy⟩ := ha
    obtain ⟨z,hz⟩ := hb
    simp only [map_mul]
    exact ⟨_,Velocity.bilinear (LinearMap.mul K (Alg K)) hy hz⟩

theorem differentiate (B : G → Alg K →ₐ[K] Alg K) (u : G → Auto K)
    (hb : ∀ t v, B t (letter K v) = letter K (u t v))
    (hx : ∀ v, u x v = v) (hf : ∀ t z, fixed H z → B t z = z)
    (hp : ∀ (t : G) (P : Submodule K (V8 K)), Stable H P → ∀ v ∈ P, u t v ∈ P)
    (Y : EndV K) (hY : ∀ v, Velocity T (fun t => u t v) (Y v)) :
    ∃ D, Infinitesimal H Y D := by
  have he (z : Alg K) : B x z = z := by
    have h : B x = AlgHom.id K (Alg K) := hom_ext fun v => by rw [hb,hx]; rfl
    rw [h]
    rfl
  have hB (v : V8 K) : ∃ y, Velocity T (fun t => B t (letter K v)) y := by
    simp only [hb]
    exact ⟨_,(hY v).map (letter K)⟩
  choose d hd using on_quotient B hB
  let D : EndQ K :=
    { toFun := d
      map_add' := fun a b => (hd (a+b)).unique (by simp only [map_add]; exact (hd a).add (hd b))
      map_smul' := fun c a => (hd (c • a)).unique (by simp only [map_smul]; exact (hd a).smul c) }
  have hD : ∀ z, Velocity T (fun t => B t z) (D z) := hd
  refine ⟨D,?_⟩
  constructor
  · exact fun P hP v hv => (hY v).mem P (fun t => hp t P hP _ hv)
  · intro v w
    have h := Velocity.bilinear (LieAlgebra.ad K (V8 K)).toLinearMap (hY v) (hY w)
    change Velocity T (fun t => ⁅u t v,u t w⁆)
      (⁅Y v,u x w⁆ + ⁅u x v,Y w⁆) at h
    simp only [hx,← LieEquiv.map_lie] at h
    exact (hY _).unique h
  · intro v w
    have h := Velocity.bilinear (LinearMap.mul K (Alg K)) (hD v) (hD w)
    change Velocity T (fun t => B t v * B t w) (D v * B x w + B x v * D w) at h
    simp only [he,← map_mul] at h
    exact (hD _).unique h
  · intro v
    apply (hD _).unique
    simp only [hb]
    exact (hY v).map (letter K)
  · intro z hz
    apply (hD _).unique
    simp only [hf _ z hz]
    exact Velocity.const _ _

variable [FiniteDimensional K (V8 K)]

theorem from_fibre [Infinite G] (a : G → Auto K) (ha : Function.Injective a)
    (c : Kˣ) (hc : ∀ t, (a t,c) ∈ H) :
    ∃ (Y : EndV K) (D : EndQ K), Y ≠ 0 ∧ Infinitesimal H Y D := by
  let m := fun t => (a t).toLinearEquiv.toLinearMap
  have hi : Function.Injective m := by
    intro s t h
    exact ha (LieEquiv.ext (fun v => DFunLike.congr_fun h v))
  obtain ⟨x,T,Z,hZ,h⟩ := some_velocity (K := K) m hi
  let u := fun t => (a t).trans (a x).symm
  let B := fun t => (Twisted (a x).symm (c : K)).comp (Twisted (a t) (c : K)⁻¹)
  have hb (t : G) (v : V8 K) : B t (letter K v) = letter K (u t v) := by
    dsimp only [B]
    rw [AlgHom.comp_apply,Twisted_letter,map_smul,Twisted_letter,inv_smul_smul₀ c.ne_zero]
    rfl
  have hx (v : V8 K) : u x v = v := (a x).symm_apply_apply v
  have hf (t : G) (z : Alg K) (hz : fixed H z) : B t z = z := by
    dsimp only [B]
    rw [AlgHom.comp_apply,show Twisted (a t) (c : K)⁻¹ z = z from Twisted_fixed (hc t) hz]
    exact Twisted_fixed_inv (hc x) hz
  have hp (t : G) (P : Submodule K (V8 K)) (hP : Stable H P) (v : V8 K) (hv : v ∈ P) :
      u t v ∈ P := Stable_inv (hc x) hP (hP v hv _ (hc t))
  let Y := (a x).symm.toLinearEquiv.toLinearMap.comp Z
  have hY (v : V8 K) : Velocity T (fun t => u t v) (Y v) :=
    (h.map (LinearMap.applyₗ v)).map (a x).symm.toLinearEquiv.toLinearMap
  obtain ⟨D,hD⟩ := differentiate B u hb hx hf hp Y hY
  refine ⟨Y,D,fun he => hZ ?_,hD⟩
  ext v
  apply (a x).symm.injective
  change Y v = (a x).symm 0
  rw [he,map_zero]
  rfl

theorem nonzero (hinf : H.Infinite) (ht : ∃ n : ℕ, 0 < n ∧ ∀ a ∈ H, a.2 ^ n = 1) :
    ∃ (Y : EndV K) (D : EndQ K), Y ≠ 0 ∧ Infinitesimal H Y D := by
  let _ := hinf.to_subtype
  obtain ⟨n,hn,h⟩ := ht
  let _ : NeZero n := ⟨hn.ne'⟩
  let r : H → rootsOfUnity n K := fun t => ⟨t.val.2,h _ t.property⟩
  obtain ⟨c,hc⟩ := Finite.exists_infinite_fiber r
  let F := r ⁻¹' {c}
  let a : F → Auto K := fun t => t.val.val.1
  have he (t : F) : t.val.val.2 = c.val :=
    congrArg Subtype.val (show r t.val = c from t.property)
  have ha : Function.Injective a := by
    intro s t hst
    exact Subtype.ext (Subtype.ext (Prod.ext hst ((he s).trans (he t).symm)))
  apply from_fibre a ha c.val
  intro t
  rw [← he t]
  exact t.val.property

end ABEG.Monodromy
