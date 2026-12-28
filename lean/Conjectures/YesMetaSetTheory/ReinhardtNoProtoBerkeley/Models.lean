import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Compilation

namespace Bk
noncomputable section
variable {V : Type} [Membership V V]

structure ModelsZF (V : Type) [Membership V V] : Prop where
  ext : ∀ {x y : V}, (∀ z, z ∈ x ↔ z ∈ y) → x = y
  empty : ∃ e : V, ∀ z : V, z ∉ e
  pair : ∀ x y : V, ∃ u : V, ∀ z : V, z ∈ u ↔ z = x ∨ z = y
  union : ∀ x : V, ∃ u : V, ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ x ∧ z ∈ y
  power : ∀ x : V, ∃ u : V, ∀ z : V, z ∈ u ↔ ∀ w : V, w ∈ z → w ∈ x
  infinity : ∃ a : V, (∃ e, e ∈ a ∧ ∀ z : V, z ∉ e) ∧
    ∀ x, x ∈ a → ∃ y, y ∈ a ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x
  foundation : ∀ a : V, (∃ y, y ∈ a) → ∃ y, y ∈ a ∧ ∀ z, z ∈ y → z ∉ a
  separation : ∀ {α : Type} (φ : Formula (Option α)) (v : α → V) (a : V),
    ∃ b : V, ∀ x, x ∈ b ↔ x ∈ a ∧ φ.holds (extendEnv v x)
  replacement : ∀ {α : Type} (φ : Formula (Option (Option α))) (v : α → V) (a : V),
    (∀ x, x ∈ a → ∃ y, ∀ z, φ.holds (extendEnv (extendEnv v x) z) ↔ z = y) →
    ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ φ.holds (extendEnv (extendEnv v x) y)

theorem D₁.pure {p : V → Prop} (d : D₁ p) :
    ∃ φ : Formula (Option V), ∀ x, φ.holds (extendEnv id x) ↔ p x := by
  have v : DT (Ctx.nil V).more (fun i => i.2) := .var (.inl rfl)
  obtain ⟨φ,hφ⟩ := (d v).compile (names_nil V).more
  exact ⟨φ,fun x => hφ ((),x)⟩

theorem T₁.pure {f : V → V} (d : T₁ f) :
    ∃ φ : Formula (Option (Option V)), ∀ x y,
      φ.holds (extendEnv (extendEnv id x) y) ↔ y = f x := by
  have v : DT (Ctx.nil V).more (fun i => i.2) := .var (.inl rfl)
  obtain ⟨φ,hφ⟩ := (d v).compile (names_nil V).more
  exact ⟨φ,fun x y => hφ ((),x) y⟩

abbrev ModelsZF.interface (m : ModelsZF V) : ZF V where
  toMembership := inferInstance
  extensionality := m.ext
  empty := Classical.choose m.empty
  empty_ax := Classical.choose_spec m.empty
  pairing := m.pair
  union_ax := m.union
  power := m.power
  infinity := by
    obtain ⟨a,⟨e,h,he⟩,step⟩ := m.infinity
    have eq : e = Classical.choose m.empty :=
      m.ext fun z => iff_of_false (he z) (Classical.choose_spec m.empty z)
    exact ⟨a,eq ▸ h,step⟩
  regular := by
    intro a h
    apply m.foundation
    apply Classical.byContradiction
    exact fun no => h (m.ext fun z =>
      iff_of_false (fun hz => no ⟨z,hz⟩) (Classical.choose_spec m.empty z))
  separate := by
    intro a p dp
    obtain ⟨φ,hφ⟩ := dp.pure
    obtain ⟨b,hb⟩ := m.separation φ id a
    exact ⟨b,fun x => (hb x).trans (and_congr_right fun _ => hφ x)⟩
  replace := by
    intro a f df
    obtain ⟨φ,hφ⟩ := df.pure
    obtain ⟨b,hb⟩ := m.replacement φ id a (fun x _ => ⟨f x,hφ x⟩)
    exact ⟨b,fun y => (hb y).trans (exists_congr (fun x => and_congr_right (fun _ => hφ x y)))⟩

end
end Bk
