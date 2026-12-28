import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Agenda

namespace Bk.Tableau

abbrev Theory := F → Prop
def Below (S T : Theory) : Prop := ∀ ⦃f⦄, S f → T f

theorem Below.refl (S : Theory) : Below S S := fun _ h => h

theorem Below.trans {S T U : Theory} (h : Below S T) (k : Below T U) :
    Below S U := fun _ x => k (h x)

theorem tail (Γ : Branch) (f : F) : Below (atBranch Γ) (atBranch (f :: Γ)) :=
  fun _ h => List.mem_cons.mpr (.inr h)

def Done (T : Theory) (i : Nat) : F → Prop
  | .neg (.neg a) => T a
  | .and a b => T a ∧ T b
  | .neg (.and a b) => T a.neg ∨ T b.neg
  | .all a => T (a.inst1 i id)
  | .neg (.all a) => ∃ k, T (a.inst1 k id).neg
  | _ => True

theorem Done.mono {S T : Theory} (e : Below S T) {i : Nat} {φ : F}
    (d : Done S i φ) : Done T i φ := by
  cases φ with
  | eq | mem => trivial
  | and => exact ⟨e d.1, e d.2⟩
  | all => exact e d
  | neg a =>
    cases a with
    | eq | mem => trivial
    | neg => exact e d
    | and => exact Or.imp (fun h => e h) (fun h => e h) d
    | all =>
      obtain ⟨j,h⟩ := d
      exact ⟨j,e h⟩

variable {Γ : Branch}

theorem process (h : ¬ Closed Γ) (i : Nat) (φ : F) (m : φ ∈ Γ) :
    ∃ Δ : Branch, ¬ Closed Δ ∧ Below (atBranch Γ) (atBranch Δ) ∧ Done (atBranch Δ) i φ := by
  cases φ with
  | eq | mem => exact ⟨Γ,h,Below.refl _,trivial⟩
  | and a b =>
    refine ⟨a :: b :: Γ, fun c => h (.conj m c),
      Below.trans (tail Γ b) (tail _ a), List.mem_cons_self, ?_⟩
    exact List.mem_cons.mpr (.inr List.mem_cons_self)
  | all a =>
    exact ⟨a.inst1 i id :: Γ, fun c => h (.inst m c), tail _ _, List.mem_cons_self⟩
  | neg a =>
    cases a with
    | eq | mem => exact ⟨Γ,h,Below.refl _,trivial⟩
    | neg a => exact ⟨a :: Γ, fun c => h (.forgetNeg m c), tail _ _, List.mem_cons_self⟩
    | and a b =>
      by_cases ha : Closed (a.neg :: Γ)
      · exact ⟨b.neg :: Γ, fun c => h (.split m ha c), tail _ _, Or.inr List.mem_cons_self⟩
      · exact ⟨a.neg :: Γ, ha, tail _ _, Or.inl List.mem_cons_self⟩
    | all a =>
      let k := newName Γ
      exact ⟨(a.inst1 k id).neg :: Γ,
        fun c => h (.witness m (fresh_new _) c), tail _ _, k, List.mem_cons_self⟩

def Success (S T : Theory) (x : Job) : Prop :=
  (ZFAxiom x.1 → T x.1) ∧ (S x.1 → Done T x.2 x.1)

theorem singleJob (h : ¬ Closed Γ) (x : Job) :
    ∃ Δ, ¬ Closed Δ ∧ Below (atBranch Γ) (atBranch Δ) ∧
        Success (atBranch Γ) (atBranch Δ) x := by
  by_cases m : x.1 ∈ Γ
  · obtain ⟨Δ,a,b,c⟩ := process h x.2 x.1 m
    exact ⟨Δ,a,b, fun _ => b m, fun _ => c⟩
  by_cases z : ZFAxiom x.1
  · exact ⟨x.1 :: Γ, fun c => h (.addZF z c), tail _ _,
      fun _ => List.mem_cons_self, fun s => (m s).elim⟩
  · exact ⟨Γ,h,Below.refl _,fun s => (z s).elim,fun s => (m s).elim⟩

theorem batch (tasks : List Job) (h : ¬ Closed Γ) :
    ∃ Δ, ¬ Closed Δ ∧ Below (atBranch Γ) (atBranch Δ) ∧
        ∀ x ∈ tasks, Success (atBranch Γ) (atBranch Δ) x := by
  induction tasks generalizing Γ with
  | nil => exact ⟨Γ,h,Below.refl _,fun _ hx => by cases hx⟩
  | cons x xs ih =>
    obtain ⟨Δ,a,b,c⟩ := singleJob h x
    obtain ⟨Θ,d,e,f⟩ := ih a
    refine ⟨Θ,d,b.trans e, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact ⟨fun z => e (c.1 z),fun m => (c.2 m).mono e⟩
    · exact ⟨(f _ hy).1,fun m => (f _ hy).2 (b m)⟩

structure Saturated (T : Theory) : Prop where
  zf : ∀ φ, ZFAxiom φ → T φ
  done : ∀ φ, T φ → ∀ i, Done T i φ
  neq : ∀ {i j}, T (.neg (.eq i j)) → EqPath T i j → False
  nmem : ∀ {i j k l}, T (.neg (.mem i j)) → T (.mem k l) →
      EqPath T i k → EqPath T j l → False

abbrev OpenBranch := { Δ : Branch // ¬ Closed Δ }

noncomputable def run (a : OpenBranch) : Nat → OpenBranch
  | 0 => a
  | n+1 =>
    let result := batch (agenda n) (run a n).property
    ⟨Classical.choose result, (Classical.choose_spec result).1⟩

def stage (a : OpenBranch) (n : Nat) := atBranch (run a n).val
def union (a : OpenBranch) (φ : F) : Prop := ∃ n, stage a n φ

variable {a : OpenBranch}

theorem run_step (a : OpenBranch) (n : Nat) :
    Below (stage a n) (stage a (n+1)) ∧
    ∀ x ∈ agenda n, Success (stage a n) (stage a (n+1)) x := by
  exact (Classical.choose_spec (batch (agenda n) (run a n).property)).2

theorem increase {m n : Nat} (e : m ≤ n) : Below (stage a m) (stage a n) := by
  induction e with
  | refl => exact Below.refl _
  | step _ ih => exact ih.trans (run_step _ _).1

theorem intoUnion (a : OpenBranch) (m : Nat) : Below (stage a m) (union a) :=
  fun _ h => ⟨m,h⟩

theorem EqPath.mono {S T : Theory} {i j : Nat}
    (g : EqPath S i j) (e : Below S T) : EqPath T i j := by
  induction g with
  | atom h => exact .atom (e h)
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ik => exact .trans ih ik

theorem EqPath.finiteStage {i j : Nat} (g : EqPath (union a) i j) :
    ∃ n, EqPath (stage a n) i j := by
  induction g with
  | atom h =>
    obtain ⟨n,m⟩ := h
    exact ⟨n,.atom m⟩
  | refl => exact ⟨0,.refl _⟩
  | symm _ ih =>
    obtain ⟨n,g⟩ := ih
    exact ⟨n,.symm g⟩
  | trans _ _ ih ik =>
    obtain ⟨n,g⟩ := ih
    obtain ⟨m,f⟩ := ik
    exact ⟨max n m,.trans (g.mono (increase (Nat.le_max_left _ _)))
      (f.mono (increase (Nat.le_max_right _ _)))⟩

theorem saturated (a : OpenBranch) : Saturated (union a) := by
  constructor
  · intro φ z
    obtain ⟨n,_,hn⟩ := fair φ 0 0
    exact ⟨n+1,((run_step a n).2 _ hn).1 z⟩
  · rintro φ ⟨m,h⟩ i
    obtain ⟨n,le,hn⟩ := fair φ i m
    have c := ((run_step a n).2 _ hn).2 (increase le h)
    exact c.mono (intoUnion a _)
  · rintro i j ⟨m,h⟩ g
    obtain ⟨n,f⟩ := g.finiteStage
    apply (run a (n+m)).property
    apply Closed.eq (i:=i) (j:=j)
    · exact increase (Nat.le_add_left m n) h
    · exact f.mono (increase (Nat.le_add_right n m))
  · rintro i j k l ⟨m,h⟩ ⟨n,p⟩ g f
    obtain ⟨b,s⟩ := g.finiteStage
    obtain ⟨c,t⟩ := f.finiteStage
    apply (run a (m+n+b+c)).property
    apply Closed.mem (i:=i) (j:=j) (k:=k) (l:=l)
    · exact increase (n:=m+n+b+c) (by omega) h
    · exact increase (n:=m+n+b+c) (by omega) p
    · exact s.mono (increase (by omega))
    · exact t.mono (increase (by omega))

end Bk.Tableau
