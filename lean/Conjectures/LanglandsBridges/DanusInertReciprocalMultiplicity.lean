import Mathlib
open Finset
set_option maxHeartbeats 1600000 in

theorem Conjectures.LanglandsBridges.DanusInertReciprocalMultiplicity : (by
  classical
  exact
    ∀ (A I : Type) [Group A] [Fintype I] (z w : I → A) (r : ℕ),
      let spectrum := fun x : I → A =>
        (Finset.univ.val.map x + Finset.univ.val.map (fun i => (x i)⁻¹)) +
          Multiset.replicate r (1 : A)
      spectrum z = spectrum w →
      ∃ σ : Equiv.Perm I, ∀ i, z i = w (σ i) ∨ z i = (w (σ i))⁻¹) := by
  classical
  intro A I _ _ z w r spectrum h
  let f (x : A) : Finset A := {x,x⁻¹}
  have fi (x) : f x⁻¹ = f x := by simp [f,Finset.pair_comm]
  unfold spectrum at h
  have e := congrArg (Multiset.map f) (add_right_cancel h)
  simp only [Multiset.map_add,Multiset.map_map,Function.comp_def,fi] at e
  have hc (x : I → A) (a : Finset A) : Multiset.count a (univ.val.map (fun i => f (x i))) =
      Fintype.card {i // f (x i) = a} := by
    rw [Multiset.count_map,Fintype.card_subtype]
    change ((univ : Finset I).filter (fun i => a = f (x i))).card = _
    congr 1
    ext i
    simp [eq_comm]
  have eq (a : Finset A) : Fintype.card {i // f (z i) = a} = Fintype.card {i // f (w i) = a} := by
    have he := congrArg (Multiset.count a) e
    simp only [Multiset.count_add,hc] at he
    omega
  let b (a) : {i // f (z i) = a} ≃ {i // f (w i) = a} := Fintype.equivOfCardEq (eq a)
  let σ := (Equiv.sigmaFiberEquiv (fun i => f (z i))).symm.trans
    ((Equiv.sigmaCongrRight b).trans (Equiv.sigmaFiberEquiv (fun i => f (w i))))
  refine ⟨σ,fun i => ?_⟩
  have he : f (w (σ i)) = f (z i) := (b _ ⟨i,rfl⟩).property
  have hm : z i ∈ f (w (σ i)) := by rw [he];simp [f]
  simpa [f] using hm
