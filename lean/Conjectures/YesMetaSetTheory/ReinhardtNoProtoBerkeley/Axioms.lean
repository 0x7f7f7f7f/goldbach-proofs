import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Models

namespace Bk

variable {α β V : Type} [Membership V V]

namespace Formula

def inst1 (φ : Formula (Option α)) (x : β) (ρ : α → β) : Formula β :=
  φ.ren (fun | none => x | some i => ρ i)

def inst2 (φ : Formula (Option (Option α))) (x y : β) (ρ : α → β) : Formula β :=
  φ.ren (fun | none => y | some none => x | some (some i) => ρ i)

theorem holds_inst1 (φ : Formula (Option α)) (x : β) (ρ : α → β) (v : β → V) :
    (φ.inst1 x ρ).holds v ↔ φ.holds (extendEnv (fun i => v (ρ i)) (v x)) := by
  unfold inst1
  apply holds_ren
  intro i
  cases i <;> rfl

theorem holds_inst2 (φ : Formula (Option (Option α))) (x y : β) (ρ : α → β) (v : β → V) :
    (φ.inst2 x y ρ).holds v ↔
      φ.holds (extendEnv (extendEnv (fun i => v (ρ i)) (v x)) (v y)) := by
  unfold inst2
  apply holds_ren
  rintro (_ | (_ | i)) <;> rfl

end Formula

namespace ZFFormula

private abbrev z₀ : Option α := none
private abbrev z₁ : Option (Option α) := some none
private abbrev z₂ : Option (Option (Option α)) := some (some none)
private abbrev z₃ : Option (Option (Option (Option α))) := some (some (some none))

private abbrev lift3 (i : α) := some (some (some i))
private abbrev lift4 (i : α) := some (some (some (some i)))

def extensionality : Formula α :=
  .all (.all (.imp
    (.all (.equiv (.mem z₀ z₂) (.mem z₀ z₁)))
    (.eq z₁ z₀)))

def empty : Formula α :=
  .ex (.all (.neg (.mem z₀ z₁)))

def pair : Formula α :=
  .all (.all (.ex (.all (.equiv
    (.mem z₀ z₁)
    (.or (.eq z₀ z₃) (.eq z₀ z₂))))))

def union : Formula α :=
  .all (.ex (.all (.equiv
    (.mem z₀ z₁)
    (.ex (.and (.mem z₀ z₃) (.mem z₁ z₀))))))

def power : Formula α :=
  .all (.ex (.all (.equiv
    (.mem z₀ z₁)
    (.all (.imp (.mem z₀ z₁) (.mem z₀ z₃))))))

def infinity : Formula α :=
  .ex (.and
    (.ex (.and (.mem z₀ z₁) (.all (.neg (.mem z₀ z₁)))))
    (.all (.imp (.mem z₀ z₁)
      (.ex (.and (.mem z₀ z₂)
        (.all (.equiv (.mem z₀ z₁)
          (.or (.mem z₀ z₂) (.eq z₀ z₂)))))))))

def foundation : Formula α :=
  .all (.imp
    (.ex (.mem z₀ z₁))
    (.ex (.and (.mem z₀ z₁)
      (.all (.imp (.mem z₀ z₁) (.neg (.mem z₀ z₂)))))))

def separation (φ : Formula (Option α)) : Formula α :=
  .all (.ex (.all (.equiv
    (.mem z₀ z₁)
    (.and (.mem z₀ z₂) (φ.inst1 z₀ lift3)))))

def replacement (φ : Formula (Option (Option α))) : Formula α :=
  .all (.imp
    (.all (.imp (.mem z₀ z₁)
      (.ex (.all (.equiv (φ.inst2 z₂ z₀ lift4) (.eq z₀ z₁))))))
    (.ex (.all (.equiv (.mem z₀ z₁)
      (.ex (.and (.mem z₀ z₃) (φ.inst2 z₀ z₁ lift4)))))))

open Formula

theorem holds_extensionality (v : α → V) :
    extensionality.holds v ↔
      ∀ x y : V, (∀ z : V, z ∈ x ↔ z ∈ y) → x = y := by
  simp only [extensionality, holds, holds_imp, holds_equiv, z₀, z₁, z₂, extendEnv]

theorem holds_empty (v : α → V) :
    empty.holds v ↔ ∃ e : V, ∀ z : V, z ∉ e := by
  simp only [empty, holds_ex, holds, z₀, z₁, extendEnv]

theorem holds_pair (v : α → V) :
    pair.holds v ↔ ∀ x y : V, ∃ u : V, ∀ z : V, z ∈ u ↔ z = x ∨ z = y := by
  simp only [pair, holds, holds_ex, holds_equiv, holds_or, z₀, z₁, z₂, z₃, extendEnv]

theorem holds_union (v : α → V) :
    union.holds v ↔ ∀ x : V, ∃ u : V, ∀ z : V, z ∈ u ↔ ∃ y : V, y ∈ x ∧ z ∈ y := by
  simp only [union, holds, holds_ex, holds_equiv, z₀, z₁, z₃, extendEnv]

theorem holds_power (v : α → V) :
    power.holds v ↔ ∀ x : V, ∃ u : V, ∀ z : V, z ∈ u ↔ ∀ w : V, w ∈ z → w ∈ x := by
  simp only [power, holds, holds_ex, holds_equiv, holds_imp, z₀, z₁, z₃, extendEnv]

theorem holds_infinity (v : α → V) :
    infinity.holds v ↔
      ∃ a : V, (∃ e, e ∈ a ∧ ∀ z : V, z ∉ e) ∧
        ∀ x, x ∈ a → ∃ y, y ∈ a ∧ ∀ z, z ∈ y ↔ z ∈ x ∨ z = x := by
  simp only [infinity, holds, holds_ex, holds_imp, holds_equiv, holds_or, z₀, z₁, z₂, extendEnv]

theorem holds_foundation (v : α → V) :
    foundation.holds v ↔
      ∀ a : V, (∃ y, y ∈ a) → ∃ y, y ∈ a ∧ ∀ z, z ∈ y → z ∉ a := by
  simp only [foundation, holds, holds_ex, holds_imp, z₀, z₁, z₂, extendEnv]

theorem holds_separation (φ : Formula (Option α)) (v : α → V) :
    (separation φ).holds v ↔
      ∀ a : V, ∃ b : V, ∀ x, x ∈ b ↔ x ∈ a ∧ φ.holds (extendEnv v x) := by
  simp only [separation, holds, holds_ex, holds_equiv, holds_inst1, z₀, z₁, z₂, extendEnv]

theorem holds_replacement (φ : Formula (Option (Option α))) (v : α → V) :
    (replacement φ).holds v ↔
      ∀ a : V, (∀ x, x ∈ a → ∃ y, ∀ z, φ.holds (extendEnv (extendEnv v x) z) ↔ z = y) →
        ∃ b : V, ∀ y, y ∈ b ↔ ∃ x, x ∈ a ∧ φ.holds (extendEnv (extendEnv v x) y) := by
  simp only [replacement, holds, holds_ex, holds_imp, holds_equiv, holds_inst2,
    z₀, z₁, z₂, z₃, extendEnv]

end ZFFormula

inductive ZFAxiom {α : Type} : Formula α → Prop where
  | extensionality : ZFAxiom ZFFormula.extensionality
  | empty : ZFAxiom ZFFormula.empty
  | pair : ZFAxiom ZFFormula.pair
  | union : ZFAxiom ZFFormula.union
  | power : ZFAxiom ZFFormula.power
  | infinity : ZFAxiom ZFFormula.infinity
  | foundation : ZFAxiom ZFFormula.foundation
  | separation (φ : Formula (Option α)) : ZFAxiom (ZFFormula.separation φ)
  | replacement (φ : Formula (Option (Option α))) : ZFAxiom (ZFFormula.replacement φ)

theorem Formula.fuseRename {γ : Type} (φ : Formula α) (f : α → β) (g : β → γ) :
    (φ.ren f).ren g = φ.ren (fun x => g (f x)) := by
  induction φ generalizing β γ with
  | eq i j => rfl
  | mem i j => rfl
  | neg φ ih => exact congrArg Formula.neg (ih _ _)
  | and φ ψ ih ik => rw [Formula.ren, Formula.ren, Formula.ren, ih, ik]
  | all φ ih =>
    rw [Formula.ren, Formula.ren, Formula.ren, ih]
    have he : (fun x => Option.map g (Option.map f x)) = Option.map (fun x => g (f x)) := by
      funext x
      cases x <;> rfl
    rw [he]

theorem ZFFormula.ren_separation (φ : Formula (Option α)) (f : α → β) :
    (ZFFormula.separation φ).ren f = ZFFormula.separation (φ.ren (Option.map f)) := by
  simp only [ZFFormula.separation, Formula.ex, Formula.equiv, Formula.imp, Formula.inst1,
    Formula.ren, Formula.fuseRename]
  congr <;> funext x <;> cases x <;> rfl

theorem ZFFormula.ren_replacement (φ : Formula (Option (Option α))) (f : α → β) :
    (ZFFormula.replacement φ).ren f =
      ZFFormula.replacement (φ.ren (Option.map (Option.map f))) := by
  simp only [ZFFormula.replacement, Formula.ex, Formula.equiv, Formula.imp, Formula.inst2,
    Formula.ren, Formula.fuseRename]
  congr <;> funext x <;> cases x with
  | none => rfl
  | some x => cases x <;> rfl

theorem ZFAxiom.ren {φ : Formula α} (h : ZFAxiom φ) (f : α → β) : ZFAxiom (φ.ren f) := by
  cases h with
  | extensionality => exact .extensionality
  | empty => exact .empty
  | pair => exact .pair
  | union => exact .union
  | power => exact .power
  | infinity => exact .infinity
  | foundation => exact .foundation
  | separation φ =>
    rw [ZFFormula.ren_separation]
    exact .separation _
  | replacement φ =>
    rw [ZFFormula.ren_replacement]
    exact .replacement _

def ModelsZFAxioms (V : Type) [Membership V V] : Prop :=
  ∀ {α : Type} (φ : Formula α), ZFAxiom φ → ∀ v : α → V, φ.holds v

theorem ModelsZFAxioms.modelsZF (m : ModelsZFAxioms V) : ModelsZF V := by
  let v : Empty → V := Empty.elim
  refine ⟨?_, (ZFFormula.holds_empty v).mp (m _ .empty v),
    (ZFFormula.holds_pair v).mp (m _ .pair v),
    (ZFFormula.holds_union v).mp (m _ .union v),
    (ZFFormula.holds_power v).mp (m _ .power v),
    (ZFFormula.holds_infinity v).mp (m _ .infinity v),
    (ZFFormula.holds_foundation v).mp (m _ .foundation v), ?_, ?_⟩
  · intro x y
    exact (ZFFormula.holds_extensionality v).mp (m _ .extensionality v) x y
  · intro β φ w
    exact (ZFFormula.holds_separation φ w).mp (m _ (.separation φ) w)
  · intro β φ w
    exact (ZFFormula.holds_replacement φ w).mp (m _ (.replacement φ) w)

theorem ModelsZF.axioms (m : ModelsZF V) : ModelsZFAxioms V := by
  intro α φ h v
  cases h with
  | extensionality => exact (ZFFormula.holds_extensionality v).mpr (fun _ _ h => m.ext h)
  | empty => exact (ZFFormula.holds_empty v).mpr m.empty
  | pair => exact (ZFFormula.holds_pair v).mpr m.pair
  | union => exact (ZFFormula.holds_union v).mpr m.union
  | power => exact (ZFFormula.holds_power v).mpr m.power
  | infinity => exact (ZFFormula.holds_infinity v).mpr m.infinity
  | foundation => exact (ZFFormula.holds_foundation v).mpr m.foundation
  | separation φ => exact (ZFFormula.holds_separation φ v).mpr (m.separation φ v)
  | replacement φ => exact (ZFFormula.holds_replacement φ v).mpr (m.replacement φ v)

theorem modelsZFAxioms_iff : ModelsZFAxioms V ↔ ModelsZF V :=
  ⟨ModelsZFAxioms.modelsZF, ModelsZF.axioms⟩

theorem ModelsZFAxioms.of_names (v : α → V) (hs : ∀ x : V, ∃ i, v i = x)
    (h : ∀ φ : Formula α, ZFAxiom φ → φ.holds v) : ModelsZFAxioms V := by
  intro β φ hz w
  let r := fun i => Classical.choose (hs (w i))
  have hr : ∀ i, v (r i) = w i := fun i => Classical.choose_spec (hs (w i))
  exact (φ.holds_ren r hr).mp (h _ (hz.ren r))

theorem modelsZFAxioms_iff_id :
    ModelsZFAxioms V ↔ ∀ φ : Formula V, ZFAxiom φ → φ.holds id :=
  ⟨fun h φ hz => h φ hz id,
   ModelsZFAxioms.of_names id (fun x => ⟨x, rfl⟩)⟩

end Bk
