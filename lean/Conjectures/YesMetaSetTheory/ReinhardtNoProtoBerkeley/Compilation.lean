import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Embeddings

namespace Bk
variable {V : Type} [Membership V V] {α β : Type}
namespace Formula

def holds : {α : Type} → Formula α → (α → V) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => v i ∈ v j
  | _, .neg a, v => ¬ a.holds v
  | _, .and a b, v => a.holds v ∧ b.holds v
  | _, .all a, v => ∀ x : V, a.holds (extendEnv v x)

def ex (φ : Formula (Option α)) : Formula α := φ.neg.all.neg

theorem holds_ex {v : α → V} {φ : Formula (Option α)} :
    φ.ex.holds v ↔ ∃ x, φ.holds (extendEnv v x) := by simp [ex,holds]

theorem holds_imp {v : α → V} {φ ψ : Formula α} :
    (φ.imp ψ).holds v ↔ (φ.holds v → ψ.holds v) := by simp [imp,holds]

theorem holds_or {v : α → V} {φ ψ : Formula α} :
    (φ.or ψ).holds v ↔ φ.holds v ∨ ψ.holds v := by
  simp only [or,holds]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr (fun ha =>
    Classical.byContradiction fun hb => h ⟨ha,hb⟩),fun h n => h.elim n.1 n.2⟩

theorem holds_equiv {v : α → V} {φ ψ : Formula α} :
    (φ.equiv ψ).holds v ↔ (φ.holds v ↔ ψ.holds v) := by
  simp only [equiv,holds,holds_imp,iff_iff_implies_and_implies]

def ren : {α β : Type} → Formula α → (α → β) → Formula β
  | _, _, .eq i j, f => .eq (f i) (f j)
  | _, _, .mem i j, f => .mem (f i) (f j)
  | _, _, .neg a, f => .neg (a.ren f)
  | _, _, .and a b, f => .and (a.ren f) (b.ren f)
  | _, _, .all a, f => .all (a.ren (Option.map f))

theorem holds_ren (φ : Formula α) {v : α → V} {w : β → V} (f : α → β)
    (e : ∀ i, w (f i) = v i) : (φ.ren f).holds w ↔ φ.holds v := by
  induction φ generalizing β with
  | eq i j => simp only [ren,holds,e]
  | mem i j => simp only [ren,holds,e]
  | neg φ ih => exact not_congr (ih _ e)
  | and φ ψ ih ik => exact and_congr (ih _ e) (ik _ e)
  | all φ ih =>
    simp only [ren,holds]
    apply forall_congr'
    intro x
    apply ih
    intro i
    cases i with
    | none => rfl
    | some i => exact e i

def compare (φ ψ : Formula (Option α)) (op : Formula (Option (Option α))) :
    Formula α :=
  ex (ex ((φ.ren some).and ((ψ.ren (Option.map some)).and op)))

theorem holds_compare (φ ψ : Formula (Option α))
    (op : Formula (Option (Option α))) (v : α → V) :
    (compare φ ψ op).holds v ↔
      ∃ x y, φ.holds (extendEnv v x) ∧ ψ.holds (extendEnv v y) ∧
        op.holds (extendEnv (extendEnv v x) y) := by
  simp only [compare,holds_ex,holds]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  exact and_congr (holds_ren _ _ (fun _ => rfl))
    (and_congr (holds_ren _ _ (by intro i; cases i <;> rfl)) Iff.rfl)

end Formula

structure Names {Γ : Ctx V} (v : Γ.I → α → V) : Prop where
  parameter : ∀ z, ∃ a, ∀ i, v i a = z
  variableAt : ∀ x, Γ.var x → ∃ a, ∀ i, v i a = x i

omit [Membership V V] in
theorem Names.more {Γ : Ctx V} {v : Γ.I → α → V}
    (h : Names (Γ := Γ) v) :
    Names (Γ := Γ.more) (fun i => extendEnv (v i.1) i.2) := by
  constructor
  · intro z
    obtain ⟨a,ha⟩ := h.parameter z
    exact ⟨some a, fun i => ha i.1⟩
  · rintro _ (rfl|⟨x,hx,rfl⟩)
    · exact ⟨none,fun _ => rfl⟩
    · obtain ⟨a,ha⟩ := h.variableAt x hx
      exact ⟨some a,fun i => ha i.1⟩

theorem names_nil (V : Type) :
    Names (Γ := Ctx.nil V) (fun _ => id) :=
  ⟨fun z => ⟨z,fun _ => rfl⟩,fun _ h => False.elim h⟩

mutual

theorem DT.compile {Γ : Ctx V} {x : Γ.I → V} (d : DT Γ x)
    {α : Type} {v : Γ.I → α → V} (h : Names (Γ := Γ) v) :
    ∃ φ : Formula (Option α), ∀ i y, φ.holds (extendEnv (v i) y) ↔ y = x i :=
  match d with
  | .par c => by
    obtain ⟨a,ha⟩ := h.parameter c
    exact ⟨.eq none (some a), fun i y => by simp [Formula.holds, extendEnv,ha]⟩
  | .var hx => by
    obtain ⟨a,ha⟩ := h.variableAt _ hx
    exact ⟨.eq none (some a), fun i y => by simp [Formula.holds, extendEnv,ha]⟩
  | .unique hp u => by
    obtain ⟨φ,hφ⟩ := hp.compile h.more
    exact ⟨φ,fun i y => (hφ (i,y)).trans (u i y)⟩

theorem DP.compile {Γ : Ctx V} {p : Γ.I → Prop} (d : DP Γ p)
    {α : Type} {v : Γ.I → α → V} (h : Names (Γ := Γ) v) :
    ∃ φ : Formula α, ∀ i, φ.holds (v i) ↔ p i :=
  match d with
  | .mem hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    refine ⟨.compare a b (.mem (some none) none),?_⟩
    intro i
    simp [Formula.holds_compare,Formula.holds,extendEnv,ha,hb]
  | .eq hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    refine ⟨.compare a b (.eq (some none) none),?_⟩
    intro i
    simp [Formula.holds_compare,Formula.holds,extendEnv,ha,hb]
  | .neg hx => by
    obtain ⟨a,ha⟩ := hx.compile h
    exact ⟨a.neg,fun i => not_congr (ha i)⟩
  | .and hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.and b,fun i => and_congr (ha i) (hb i)⟩
  | .or hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.or b,fun i => Formula.holds_or.trans (or_congr (ha i) (hb i))⟩
  | .imp hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.imp b,fun i => Formula.holds_imp.trans (imp_congr (ha i) (hb i))⟩
  | .iff hx hy => by
    obtain ⟨a,ha⟩ := hx.compile h
    obtain ⟨b,hb⟩ := hy.compile h
    exact ⟨a.equiv b,fun i => Formula.holds_equiv.trans (iff_congr (ha i) (hb i))⟩
  | .all hx => by
    obtain ⟨a,ha⟩ := hx.compile h.more
    exact ⟨a.all,fun i => forall_congr' fun x => ha (i,x)⟩
  | .ex hx => by
    obtain ⟨a,ha⟩ := hx.compile h.more
    exact ⟨a.ex,fun i => Formula.holds_ex.trans (exists_congr fun x => ha (i,x))⟩
end

end Bk
