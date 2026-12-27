import Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit.Analysis
import Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit.Det
import Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit.Line
import Conjectures.GeneralizedRamanujan.SurjectiveMonodromyOrbit.Lift

open NormedSpace Filter
open scoped Topology

set_option maxHeartbeats 400000 in
theorem smoCore {A : Type} [NormedRing A] [NormedAlgebra ℂ A] [Module.Finite ℂ A]
    (S T : Submodule ℂ A) (n : S) (R : A → Prop) (hr : R n.val)
    (hs : ∀ x : S, ∃ y ∈ T, y * n.val - n.val * y = x.val)
    (hact : ∀ (y : A), y ∈ T → ∀ x : S, (exp y * x.val * exp (-y) ∈ S) ∧
      (R (exp y * x.val * exp (-y)) ↔ R x.val))
    (hl : ∀ (p : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ) (a b : A),
      ∃ f : Polynomial ℂ, ∀ t : ℂ, f.eval t =
        MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l ((1-t) • a + t • b)) p) :
    ∃ q : MvPolynomial (A →ₗ[ℂ] ℂ) ℂ,
      MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l n.val) q ≠ 0 ∧
      ∀ x : S, MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l x.val) q ≠ 0 → R x.val := by
  obtain ⟨π, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  have hπ (x : S) : π x.val = x := DFunLike.congr_fun hp x
  obtain ⟨Y,L,hY,hn,hL⟩ := smoLift S T n π hπ hs
  obtain ⟨q,hq,hbij⟩ := smoDet S L n hn
  refine ⟨q,hq,?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := hl q n.val x.val
  let c : ℂ → S := fun t => (1-t) • n + t • x
  have hc : Continuous c := by unfold c; fun_prop
  have hc0 : c 0 = n := by simp [c]
  have hc1 : c 1 = x := by simp [c]
  have hfe (t : ℂ) : f.eval t = MvPolynomial.eval (fun l : A →ₗ[ℂ] ℂ => l (c t).val) q := hf t
  have h0 : f.eval 0 ≠ 0 := by rw [hfe,hc0]; exact hq
  have h1 : f.eval 1 ≠ 0 := by rw [hfe,hc1]; exact hx
  rw [← hc1]
  refine smoLine f h0 h1 (fun t => R (c t).val) (by rw [hc0]; exact hr) ?_
  intro t ht
  rw [hfe] at ht
  have hs' : Function.Surjective (fun y => π (Y y * (c t).val - (c t).val * Y y)) := by
    intro z
    obtain ⟨y,hy⟩ := (hbij (c t) ht).2 z
    exact ⟨y,(hL (c t) y).symm.trans hy⟩
  refine hc.continuousAt.eventually (smoNeighborhood S π hπ Y (c t) hs'
    (fun z => R z.val ↔ R (c t).val) ?_)
  intro y
  obtain ⟨hmem,he⟩ := hact _ (hY y) (c t)
  have e := congrArg (fun z : S => z.val) (hπ ⟨_,hmem⟩)
  change (π (exp (Y y) * (c t).val * exp (-Y y))).val = _ at e
  rw [e]
  exact he
