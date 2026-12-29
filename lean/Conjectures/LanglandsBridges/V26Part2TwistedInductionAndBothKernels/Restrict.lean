import Conjectures.LanglandsBridges.V26Part2TwistedInductionAndBothKernels.RestrictBasic

/-! The subgroup fixing the orthogonal complement is the split special
orthogonal group in any isometric parametrization of its moving space. -/

noncomputable section
namespace TJ
open LiuInert LiuInert.Inert
open LiuSplit (Idx Mat)

variable {k G : Type} [NontriviallyNormedField k] [Group G] {n : ℕ}

namespace Restrict

theorem orth_sum (u v : P k n) (h : pol u v = 0) : Q (u + v) = Q u + Q v := by
  rw [pol, sub_eq_zero, sub_eq_iff_eq_add, add_comm (Q v)] at h
  exact h

variable (D : Setup k G n) (A : (Idx n → k) →ₗ[k] P k n)

theorem parts (hA : ∀ y, y ∈ Z D.L ↔ ∃ x, A x = y) (y : P k n) :
    ∃ (u : P k n) (x : Idx n → k), y = u + A x ∧ ∀ v ∈ Z D.L, pol u v = 0 := by
  obtain ⟨v, hv, hu⟩ := IW.split_space D.hZ y
  obtain ⟨x, rfl⟩ := (hA v).mp hv
  exact ⟨y - A x, x, (sub_add_cancel _ _).symm, hu⟩

theorem hom (hA : ∀ y, y ∈ Z D.L ↔ ∃ x, A x = y)
    (hI : Function.Injective A) (hQ : ∀ x, Q (A x) = LiuSplit.Q x) :
    ∃ gH : ↥D.H →* Mat k n, ∀ (h : ↥D.H) x, A ((gH h).mulVec x) = (D.g h).mulVec (A x) := by
  let C : ↥D.H → Mat k n := fun h =>
    LinearMap.toMatrix' (proj A) * D.g h * LinearMap.toMatrix' A
  have hc (h : ↥D.H) (x : Idx n → k) :
      A ((C h).mulVec x) = (D.g h).mulVec (A x) := by
    have hz := ((D.hs h).mp h.property).1 (A x) ((hA _).mpr ⟨x, rfl⟩)
    obtain ⟨y, hy⟩ := (hA _).mp hz
    unfold C
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, ← hy, proj_left A hQ]
  have hone : C 1 = 1 := by
    apply Matrix.mulVec_injective
    funext x
    apply hI
    rw [hc, Subgroup.coe_one, map_one, Matrix.one_mulVec, Matrix.one_mulVec]
  have hmul (h l : ↥D.H) : C (h*l) = C h * C l := by
    apply Matrix.mulVec_injective
    funext x
    apply hI
    rw [hc, ← Matrix.mulVec_mulVec x (C h) (C l), hc, hc, Subgroup.coe_mul, map_mul,
      Matrix.mulVec_mulVec]
  exact ⟨{ toFun := C, map_one' := hone, map_mul' := hmul }, hc⟩

theorem extend_hom (hA : ∀ y, y ∈ Z D.L ↔ ∃ x, A x = y)
    (hQ : ∀ x, Q (A x) = LiuSplit.Q x) (gH : ↥D.H →* Mat k n)
    (hc : ∀ (h : ↥D.H) x, A ((gH h).mulVec x) = (D.g h).mulVec (A x))
    (h : ↥D.H) : extend A (gH h) = D.g h := by
  apply Matrix.mulVec_injective
  funext y
  obtain ⟨u, x, rfl, hu⟩ := parts D A hA y
  have hf := ((D.hs h).mp h.property).2.1 u hu
  have hp (z) := hu (A z) ((hA _).mpr ⟨z, rfl⟩)
  rw [Matrix.mulVec_add, Matrix.mulVec_add, hf, extend_orth A _ u hp, extend_A A hQ, hc]

theorem extend_lift (hA : ∀ y, y ∈ Z D.L ↔ ∃ x, A x = y)
    (hQ : ∀ x, Q (A x) = LiuSplit.Q x) (T : Mat k n)
    (hd : T.det = 1) (ht : ∀ x, LiuSplit.Q (T.mulVec x) = LiuSplit.Q x)
    (he : (2 : k) = 0 → Even (T - 1).rank) :
    ∃ h : ↥D.H, D.g h = extend A T := by
  have hz (x) : A x ∈ Z D.L := (hA _).mpr ⟨x, rfl⟩
  have hq (y) : Q ((extend A T).mulVec y) = Q y := by
    obtain ⟨u, x, rfl, hu⟩ := parts D A hA y
    have hp (z) := hu (A z) (hz z)
    rw [Matrix.mulVec_add, extend_orth A _ u hp, extend_A A hQ,
      orth_sum _ _ (hp _), orth_sum _ _ (hp _), hQ, hQ, ht]
  obtain ⟨h, hh⟩ := (D.hg _).mpr ⟨(extend_det A hQ T).trans hd, hq⟩
  have hm : h ∈ D.H := by
    apply (D.hs h).mpr
    rw [hh]
    refine ⟨?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨x, rfl⟩ := (hA y).mp hy
      rw [extend_A A hQ]
      exact hz _
    · exact fun y hy => extend_orth A T y (fun x => hy (A x) (hz x))
    · rw [extend_rank A hQ]
      exact he
  exact ⟨⟨h, hm⟩, hh⟩

end Restrict

namespace Setup
open Restrict

theorem restricted_model (D : Setup k G n) (A : (Idx n → k) →ₗ[k] P k n)
    (hA : ∀ y, y ∈ Z D.L ↔ ∃ x, A x = y)
    (hI : Function.Injective A) (hQ : ∀ x, Q (A x) = LiuSplit.Q x) :
    ∃ gH : ↥D.H →* Mat k n, LiuSplit.model gH ∧
      (∀ (h : ↥D.H) x, A ((gH h).mulVec x) = (D.g h).mulVec (A x)) ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ↥D.H,
        (∀ i j, ‖(gH h - 1) i j‖ < δ) → D.near h ε := by
  obtain ⟨gH, hc⟩ := Restrict.hom D A hA hI hQ
  have he := extend_hom D A hA hQ gH hc
  refine ⟨gH, ?_, hc, ?_⟩
  · intro T
    constructor
    · rintro ⟨h, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · rw [← extend_det A hQ, he]
        exact md D.hg _
      · intro x
        rw [← hQ, ← hQ, hc, mq D.hg]
      · rw [← extend_rank A hQ, he]
        exact ((D.hs h).mp h.property).2.2
    · rintro ⟨hd, ht, hp⟩
      obtain ⟨h, hh⟩ := extend_lift D A hA hQ T hd ht hp
      refine ⟨h, Matrix.mulVec_injective ?_⟩
      funext x
      apply hI
      rw [hc, hh, extend_A A hQ]
  · intro ε hε
    obtain ⟨δ, hδ, h⟩ := extend_small A ε hε
    refine ⟨δ, hδ, fun a ha => ?_⟩
    rw [near, ← he a]
    exact h _ ha

end Setup
end TJ
end
