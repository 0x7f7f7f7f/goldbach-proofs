import Mathlib

theorem Conjectures.SampleCompression.RepairSkeleton : (by
  exact
    (∀ {Msg Sample Group : Type*}
      (valid : Msg → Sample → Prop)
      (dec₀ : Msg → Sample → Prop)
      (repairDec : Group → Sample → Prop)
      (groupOf : Sample → Group)
      (present : Group → Prop)
      (slot : Group → Msg),
      (∀ A B, present A → present B → slot A = slot B → A = B) →
      (∀ S, present (groupOf S) → valid (slot (groupOf S)) S) →
      (∀ S, present (groupOf S) → repairDec (groupOf S) S) →
      (∀ S, ¬ present (groupOf S) →
        ∃ m, valid m S ∧ dec₀ m S ∧ ∀ A, present A → slot A ≠ m) →
      ∃ dec : Msg → Sample → Prop,
        ∀ S, ∃ m, valid m S ∧ dec m S) ∧
    (∀ {Msg Sample Group : Type*}
      (valid : Msg → Sample → Prop)
      (dec₀ : Msg → Sample → Prop)
      (repairDec : Group → Sample → Prop)
      (groupOf : Sample → Group)
      (present : Group → Prop)
      (slot : Group → Msg),
      (∀ A B, present A → present B → slot A = slot B → A = B) →
      (∀ S, present (groupOf S) → valid (slot (groupOf S)) S) →
      (∀ S, present (groupOf S) → repairDec (groupOf S) S) →
      (∀ S, ¬ present (groupOf S) →
        ∃ m, valid m S ∧ dec₀ m S ∧ ∀ A, present A → slot A ≠ m) →
      ∃ (enc : Sample → Msg) (dec : Msg → Sample → Prop),
        ∀ S, valid (enc S) S ∧ dec (enc S) S)) := by
  classical
  constructor <;> intro M S G v d r g p f _ h i j
  · refine ⟨fun m s => d m s ∨ r (g s) s,fun s => ?_⟩
    by_cases b : p (g s)
    · exact ⟨_,h s b,Or.inr (i s b)⟩
    obtain ⟨m,x,y,_⟩ := j s b
    exact ⟨m,x,Or.inl y⟩
  · have a (s) : ∃ m, v m s := by
      by_cases b : p (g s)
      · exact ⟨_,h s b⟩
      obtain ⟨m,x,_⟩ := j s b
      exact ⟨m,x⟩
    choose e t using a
    exact ⟨e,v,fun s => ⟨t s,t s⟩⟩
