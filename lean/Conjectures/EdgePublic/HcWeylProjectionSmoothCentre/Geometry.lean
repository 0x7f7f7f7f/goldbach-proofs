import Mathlib

noncomputable section
open Finset Matrix
open scoped Classical
namespace Weyl

theorem geometry (F : Type) [Field F] (t r : ℕ) (a v : Fin r → Fin t → ℤ) :
  let C:Matrix (Fin r) (Fin r) ℤ:=fun i j => ∑ k,a i k*v j k
  (C.det : F) ≠ 0 →
  let V:=Submodule.span F (Set.range (fun i k => (v i k:F)))
  let A:=fun (x:Fin t → F) i => ∑ k,(a i k:F)*x k
  let Z:Submodule F (Fin t → F):=⨅ i,LinearMap.ker
    (∑ k:Fin t,(a i k:F) • (LinearMap.proj k : (Fin t → F) →ₗ[F] F))
  LinearIndependent F (fun i k => (v i k:F)) ∧
  (∀ x,x∈Z ↔ ∀ i,A x i=0) ∧ IsCompl Z V ∧
  Module.finrank F Z+r=t := by
  intro C hc V A Z
  let U : Matrix (Fin r) (Fin t) F := fun i j => (a i j:F)
  let Y : Matrix (Fin t) (Fin r) F := fun i j => (v j i:F)
  have hmat : (Int.castRingHom F).mapMatrix C = U * Y := by
    ext i j
    change (↑(∑ k, a i k * v j k) : F) = ∑ k, (a i k:F) * (v j k:F)
    simp
  have hu : IsUnit (U * Y) := by
    rw [Matrix.isUnit_iff_isUnit_det, ← hmat, ← RingHom.map_det]
    exact isUnit_iff_ne_zero.mpr hc
  let u := U.mulVecLin
  let y := Y.mulVecLin
  have inj : Function.Injective (u.comp y) := by
    change Function.Injective (U.mulVecLin.comp Y.mulVecLin)
    rw [← Matrix.mulVecLin_mul]
    exact Matrix.mulVec_injective_of_isUnit hu
  have hs : Function.Surjective (u.comp y) := LinearMap.injective_iff_surjective.mp inj
  have hy : Function.Injective y := fun _ _ h => inj (congrArg u h)
  have hr : LinearMap.range u = ⊤ := LinearMap.range_eq_top.mpr (fun x => by obtain ⟨b,h⟩ := hs x; exact ⟨y b,h⟩)
  have hv : LinearMap.range y = V := Matrix.range_mulVecLin Y
  have ha (x : Fin t → F) : x ∈ Z ↔ ∀ i, A x i = 0 := by
    simp [Z, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sum_apply, A]
  have hz : Z = LinearMap.ker u := by
    ext x
    rw [ha,LinearMap.mem_ker,funext_iff]
    rfl
  refine ⟨?_,ha,?_,?_⟩
  · have lin := (Pi.basisFun F (Fin r)).linearIndependent.map' y
      (LinearMap.ker_eq_bot.mpr hy)
    convert lin using 1
    funext j
    change Y.col j = Y.mulVecLin ((Pi.basisFun F (Fin r)) j)
    rw [Pi.basisFun_apply,Matrix.mulVecLin_apply,Matrix.mulVec_single_one]
  · rw [hz,← hv]
    constructor
    · apply Disjoint.symm
      rw [Submodule.disjoint_def]
      rintro _ ⟨b,rfl⟩ hx
      rw [LinearMap.mem_ker] at hx
      have hb : b = 0 := inj (hx.trans (map_zero (u.comp y)).symm)
      rw [hb,map_zero]
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      obtain ⟨b,hb⟩ := hs (u x)
      exact Submodule.mem_sup.mpr ⟨x-y b, LinearMap.mem_ker.mpr (by
        rw [map_sub, show u (y b) = u x from hb, sub_self]), y b, ⟨b,rfl⟩, sub_add_cancel _ _⟩
  · have hd := u.finrank_range_add_finrank_ker
    rw [hr,finrank_top, Module.finrank_pi,Fintype.card_fin, Module.finrank_pi,Fintype.card_fin] at hd
    rw [hz,add_comm]
    exact hd
end Weyl
