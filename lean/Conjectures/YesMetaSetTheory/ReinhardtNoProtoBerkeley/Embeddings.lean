import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Ordinal

namespace Bk
noncomputable section

inductive Formula : Type → Type 1
  | eq {α : Type} (i j : α) : Formula α
  | mem {α : Type} (i j : α) : Formula α
  | neg {α : Type} (a : Formula α) : Formula α
  | and {α : Type} (a b : Formula α) : Formula α
  | all {α : Type} (a : Formula (Option α)) : Formula α

variable {V : Type} [ZF V] {α : Type}
def extendEnv (v : α → V) (x : V) : Option α → V
  | none => x
  | some i => v i

def Formula.sat (M : V) : {α : Type} → Formula α → (α → V) → Prop
  | _, .eq i j, v => v i = v j
  | _, .mem i j, v => v i ∈ v j
  | _, .neg a, v => ¬a.sat M v
  | _, .and a b, v => a.sat M v ∧ b.sat M v
  | _, .all a, v => ∀ x, x ∈ M → a.sat M (extendEnv v x)

def Formula.or (a b : Formula α) := (a.neg.and b.neg).neg
def Formula.imp (a b : Formula α) := (a.and b.neg).neg
def Formula.equiv (a b : Formula α) := (a.imp b).and (b.imp a)

theorem Formula.sat_or {M : V} {v : α → V} {a b : Formula α} :
    (a.or b).sat M v ↔ a.sat M v ∨ b.sat M v := by
  simp only [or, sat]
  exact ⟨fun h => Classical.or_iff_not_imp_left.mpr (fun ha =>
    Classical.byContradiction fun hb => h ⟨ha,hb⟩),
    fun h n => h.elim n.1 n.2⟩

theorem Formula.sat_imp {M : V} {v : α → V} {a b : Formula α} :
    (a.imp b).sat M v ↔ (a.sat M v → b.sat M v) := by
  simp [imp, sat]

theorem Formula.sat_equiv {M : V} {v : α → V} {a b : Formula α} :
    (a.equiv b).sat M v ↔ (a.sat M v ↔ b.sat M v) := by
  simp only [equiv,sat,sat_imp,iff_iff_implies_and_implies]

def Elementary (M j : V) : Prop :=
  IsFun j M M ∧ ∀ {ι : Type} (φ : Formula ι) (v : ι → V), (∀ i, v i ∈ M) →
    (φ.sat M v ↔ φ.sat M (fun i => app j (v i)))

def CriticalAt (j c : V) : Prop :=
  Ord c ∧ app j c ≠ c ∧ ∀ x, x ∈ c → app j x = x

def Berkeley (δ : V) : Prop :=
  Ord δ ∧ δ ≠ ∅ ∧ ∀ M, TransSet M → δ ∈ M → ∀ η, η ∈ δ →
    ∃ j c, Elementary M j ∧ CriticalAt j c ∧ η ∈ c ∧ c ∈ δ

def ProtoBerkeley (δ : V) : Prop :=
  Ord δ ∧ ∀ M, TransSet M → δ ∈ M →
    ∃ j c, Elementary M j ∧ CriticalAt j c ∧ c ∈ δ

def Top (M x : V) := ∀ y, y ∈ M → x ∉ y

structure Fragment (M j : V) : Prop where
  selfMap : IsFun j M M
  preserves : ∀ {x y}, x ∈ M → y ∈ M → (x ∈ y ↔ app j x ∈ app j y)
  injective : ∀ {x y}, x ∈ M → y ∈ M → (x = y ↔ app j x = app j y)
  top : ∀ {x}, x ∈ M → Top M x → Top M (app j x)
  unordered : ∀ {x y}, up x y ∈ M → app j (up x y) = up (app j x) (app j y)

variable {M j a b x y : V}
def env2 (x y : V) : Bool → V
  | true => x
  | false => y

theorem env2_in (hx : x ∈ M) (hy : y ∈ M) : ∀ i, env2 x y i ∈ M := by
  intro i
  cases i
  · exact hy
  · exact hx

def pairSentence : Formula (Option Bool) :=
  Formula.all ((Formula.mem none (some none)).equiv
    ((Formula.eq none (some (some true))).or (.eq none (some (some false)))))

theorem pairSentence_spec (v : Option Bool → V) :
    pairSentence.sat M v ↔ ∀ z, z ∈ M →
      (z ∈ v none ↔ z = v (some true) ∨ z = v (some false)) := by
  simp only [pairSentence,Formula.sat,Formula.sat_equiv,Formula.sat_or,extendEnv]

theorem up_parts (h : TransSet M) (hu : up x y ∈ M) : x ∈ M ∧ y ∈ M :=
  ⟨h _ hu x (mem_up.mpr (.inl rfl)), h _ hu y (mem_up.mpr (.inr rfl))⟩

theorem Elementary.fragment (e : Elementary M j) (h : TransSet M) : Fragment M j := by
  refine ⟨e.1,?_,?_,?_,?_⟩
  · intro x y hx hy
    exact e.2 (.mem true false) _ (env2_in hx hy)
  · intro x y hx hy
    exact e.2 (.eq true false) _ (env2_in hx hy)
  · intro x hx ht
    exact (e.2 (.all (.neg (.mem (some ()) none))) (fun _ => x) (fun _ => hx)).mp ht
  · intro x y hu
    obtain ⟨hx,hy⟩ := up_parts h hu
    let v := extendEnv (env2 x y) (up x y)
    have hv : ∀ i, v i ∈ M := by
      intro i
      cases i with
      | none => exact hu
      | some i => exact env2_in hx hy i
    have img := (pairSentence_spec _).mp ((e.2 pairSentence v hv).mp
      ((pairSentence_spec _).mpr fun _ _ => mem_up))
    apply ext
    intro z
    rw [mem_up]
    by_cases hz : z ∈ M
    · exact img z hz
    · constructor
      · exact fun hz' => (hz (h _ (e.1.app hu) z hz')).elim
      · rintro (rfl|rfl)
        · exact (hz (e.1.app hx)).elim
        · exact (hz (e.1.app hy)).elim

end
end Bk
