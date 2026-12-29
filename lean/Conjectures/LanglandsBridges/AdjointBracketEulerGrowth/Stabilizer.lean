import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.DegreeDefs

/-! Infinitesimal transformations of the generators. We retain the conditions
    on precisely the subspaces and tensors occurring in the statement. -/
noncomputable section
open scoped Classical
open ACG
namespace ABEG.Monodromy

variable {K : Type} [Field K] {H : GroupSet K}

abbrev EndV (K : Type) [Field K] := Module.End K (V8 K)
abbrev EndQ (K : Type) [Field K] := Module.End K (Alg K)

def Twisted (g : Auto K) (c : K) : Alg K →ₐ[K] Alg K :=
  lift (c • ((letter K).comp g.toLinearEquiv.toLinearMap)) (by
    intro v hv
    rw [LinearMap.smul_apply,smul_mul_assoc,mul_smul_comm,equiv_sq g v hv,smul_zero,smul_zero])

theorem Twisted_letter (g : Auto K) (c : K) (v : V8 K) :
    Twisted g c (letter K v) = c • letter K (g v) := by
  rw [Twisted,lift_letter]
  rfl

theorem Twisted_inv (g : Auto K) {c : K} (hc : c ≠ 0) (z : Alg K) :
    Twisted g.symm c (Twisted g c⁻¹ z) = z := by
  have he : (Twisted g.symm c).comp (Twisted g c⁻¹) = AlgHom.id K (Alg K) := by
    apply hom_ext
    intro v
    rw [AlgHom.comp_apply,Twisted_letter,map_smul,Twisted_letter,g.symm_apply_apply,
      inv_smul_smul₀ hc]
    rfl
  exact DFunLike.congr_fun he z

theorem Twisted_fixed {a : Auto K × Kˣ} (ha : a ∈ H) {z : Alg K} (hz : fixed H z) :
    Twisted a.1 (a.2 : K)⁻¹ z = z := by
  obtain ⟨w,rfl⟩ := quot_surjective K z
  exact hz a ha w rfl

theorem Twisted_fixed_inv {a : Auto K × Kˣ} (ha : a ∈ H) {z : Alg K} (hz : fixed H z) :
    Twisted a.1.symm (a.2 : K) z = z := by
  have he := Twisted_inv a.1 a.2.ne_zero z
  rw [Twisted_fixed ha hz] at he
  exact he

theorem Stable_inv [FiniteDimensional K (V8 K)] {a : Auto K × Kˣ}
    (ha : a ∈ H) {P : Submodule K (V8 K)} (hP : Stable H P) {x : V8 K} (hx : x ∈ P) :
    a.1.symm x ∈ P := by
  let F : P →ₗ[K] P :=
    (a.1.toLinearEquiv.toLinearMap.comp P.subtype).codRestrict P
      (fun y => hP y.val y.property a ha)
  have hi : Function.Injective F := fun _ _ h => Subtype.ext <|
    a.1.injective (congrArg Subtype.val h)
  obtain ⟨y,hy⟩ := (LinearMap.injective_iff_surjective.mp hi) ⟨x,hx⟩
  have he : a.1 y.val = x := congrArg Subtype.val hy
  rw [← he,a.1.symm_apply_apply]
  exact y.property

structure Infinitesimal (H : GroupSet K) (T : EndV K) (D : EndQ K) : Prop where
  invariant : ∀ P : Submodule K (V8 K), Stable H P → ∀ x ∈ P, T x ∈ P
  bracket : ∀ x y, T ⁅x,y⁆ = ⁅T x,y⁆ + ⁅x,T y⁆
  leibniz : ∀ x y, D (x*y) = D x*y + x*D y
  letter : ∀ x, D (ABEG.letter K x) = ABEG.letter K (T x)
  zero : ∀ z, fixed H z → D z = 0

variable {T S : EndV K} {D F : EndQ K}

theorem Infinitesimal.add (h : Infinitesimal H T D) (k : Infinitesimal H S F) :
    Infinitesimal H (T+S) (D+F) := by
  constructor
  · exact fun P hp x hx => P.add_mem (h.invariant P hp x hx) (k.invariant P hp x hx)
  · intro x y
    simp only [LinearMap.add_apply,h.bracket,k.bracket,add_lie,lie_add]
    abel
  · intro x y
    simp only [LinearMap.add_apply,h.leibniz,k.leibniz,add_mul,mul_add]
    abel
  · intro x
    simp only [LinearMap.add_apply,h.letter,k.letter,map_add]
  · intro z hz
    simp only [LinearMap.add_apply,h.zero z hz,k.zero z hz,zero_add]

theorem Infinitesimal.smul (h : Infinitesimal H T D) (c : K) :
    Infinitesimal H (c • T) (c • D) := by
  constructor
  · exact fun P hp x hx => P.smul_mem c (h.invariant P hp x hx)
  · intro x y
    simp only [LinearMap.smul_apply,h.bracket,smul_lie,lie_smul,smul_add]
  · intro x y
    simp only [LinearMap.smul_apply,h.leibniz,smul_mul_assoc,mul_smul_comm,smul_add]
  · intro x
    simp only [LinearMap.smul_apply,h.letter,map_smul]
  · intro z hz
    simp only [LinearMap.smul_apply,h.zero z hz,smul_zero]

theorem Infinitesimal.commutator (h : Infinitesimal H T D) (k : Infinitesimal H S F) :
    Infinitesimal H ⁅T,S⁆ ⁅D,F⁆ := by
  rw [LieRing.of_associative_ring_bracket,LieRing.of_associative_ring_bracket]
  constructor
  · exact fun P hp x hx => P.sub_mem
      (h.invariant P hp _ (k.invariant P hp x hx)) (k.invariant P hp _ (h.invariant P hp x hx))
  · intro x y
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,h.bracket,k.bracket,map_add,sub_lie,lie_sub]
    abel
  · intro x y
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,h.leibniz,k.leibniz,map_add,sub_mul,mul_sub]
    abel
  · intro x
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,h.letter,k.letter,map_sub]
  · intro z hz
    simp only [LinearMap.sub_apply,mul_apply_eq_comp,h.zero z hz,k.zero z hz,map_zero,sub_zero]

local instance endLieStabilizer {k : Type} [Field k] : LieRing (EndV k) :=
  LieRing.ofAssociativeRing

def stabilizer (H : GroupSet K) : LieSubalgebra K (EndV K) := by
  refine ⟨⟨⟨⟨{T | ∃ D, Infinitesimal H T D},?_⟩,?_⟩,?_⟩,?_⟩
  · rintro T S ⟨D,h⟩ ⟨F,k⟩
    exact ⟨_,h.add k⟩
  · refine ⟨0,?_⟩
    constructor
    · exact fun P _ _ _ => P.zero_mem
    · simp
    · simp
    · simp
    · simp
  · rintro c T ⟨D,h⟩
    exact ⟨_,h.smul c⟩
  · rintro T S ⟨D,h⟩ ⟨F,k⟩
    exact ⟨_,h.commutator k⟩

theorem conjugate [FiniteDimensional K (V8 K)] (h : Infinitesimal H T D)
    {a : Auto K × Kˣ} (ha : a ∈ H) :
    a.1.symm.toLinearEquiv.toLinearMap.comp (T.comp a.1.toLinearEquiv.toLinearMap)
      ∈ stabilizer H := by
  let c := (a.2 : K)
  let g := a.1
  let A := Twisted g c⁻¹
  let B := Twisted g.symm c
  have he (z : Alg K) : B (A z) = z := Twisted_inv g a.2.ne_zero z
  refine ⟨B.toLinearMap.comp (D.comp A.toLinearMap),?_⟩
  constructor
  · intro P hp x hx
    exact Stable_inv ha hp (h.invariant P hp _ (hp _ hx _ ha))
  · intro x y
    change g.symm (T (g ⁅x,y⁆)) = ⁅g.symm (T (g x)),y⁆ + ⁅x,g.symm (T (g y))⁆
    rw [g.map_lie,h.bracket,map_add,g.symm.map_lie,g.symm.map_lie,
      g.symm_apply_apply,g.symm_apply_apply]
  · intro x y
    change B (D (A (x*y))) = B (D (A x))*y + x*B (D (A y))
    rw [map_mul,h.leibniz,map_add,map_mul,map_mul,he,he]
  · intro x
    change B (D (A (letter K x))) = letter K (g.symm (T (g x)))
    unfold A B
    rw [Twisted_letter,map_smul,h.letter,map_smul,Twisted_letter,inv_smul_smul₀ a.2.ne_zero]
  · intro z hz
    change B (D (A z)) = 0
    rw [show A z = z from Twisted_fixed ha hz,h.zero z hz,map_zero]

end ABEG.Monodromy
