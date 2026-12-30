import Mathlib.Data.List.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Tauto

set_option maxHeartbeats 1400000 in

theorem Conjectures.LanglandsBridges.DanusDisjointHistoryPrefixes : (by
  classical
  exact
    ∀ (I X : Type) (R : I → I → Prop) (F : I → X → X) (P : X → Prop)
      (Q : I → X → Prop),
      (∀ i j, R i j → ∀ x, F i (F j x) = F j (F i x)) →
      (∀ i j, R i j → ∀ x, P x →
        (P (F i x) ∧ P (F j (F i x)) ↔ P (F j x) ∧ P (F i (F j x)))) →
      (∀ i j, R i j → ∀ x, (Q i (F j x) ↔ Q i x) ∧ (Q j (F i x) ↔ Q j x)) →
      let step := fun p : X × Prop => fun i => (F i p.1, p.2 ∧ P (F i p.1) ∧ Q i p.1)
      let swap := fun a b : List I => ∃ u v i j, R i j ∧
        a = u ++ (i :: j :: v) ∧ b = u ++ (j :: i :: v)
      ∀ a b, Relation.EqvGen swap a b → ∀ x : X,
        a.foldl step (x, P x) = b.foldl step (x, P x)) := by
  classical
  intro I X R F P Q hc hp hq step swap a b hab x
  have aux (l : List I) (z : X × Prop) (hz : z.2 → P z.1) :
      (l.foldl step z).2 → P (l.foldl step z).1 := by
    induction l generalizing z with
    | nil => exact hz
    | cons i l ih => exact ih (step z i) fun h => h.2.1
  induction hab with
  | rel a b h =>
    obtain ⟨u,v,i,j,hij,rfl,rfl⟩ := h
    rw [List.foldl_append,List.foldl_append,List.foldl_cons,List.foldl_cons,
      List.foldl_cons,List.foldl_cons]
    apply congrArg (v.foldl step)
    have hu := aux u (x,P x) (fun h => h)
    generalize u.foldl step (x,P x) = z at hu ⊢
    apply Prod.ext
    · exact (hc i j hij z.1).symm
    · apply propext
      dsimp only [step]
      rw [(hq _ _ hij _).1,(hq _ _ hij _).2]
      by_cases hz : z.2
      · have ht := hp _ _ hij _ (hu hz)
        tauto
      · simp [hz]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik
