import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Axioms

namespace Bk

variable {α V : Type}

def Formula.free : {α : Type} → Formula α → List α
  | _, .eq i j => [i,j]
  | _, .mem i j => [i,j]
  | _, .neg a => a.free
  | _, .and a b => a.free ++ b.free
  | _, .all a => a.free.filterMap id

theorem Formula.holds_agree [Membership V V] (φ : Formula α) (v w : α → V)
    (e : ∀ i ∈ φ.free, v i = w i) : φ.holds v ↔ φ.holds w := by
  induction φ with
  | eq i j => simp only [free] at e; simp only [holds, e i (by simp), e j (by simp)]
  | mem i j => simp only [free] at e; simp only [holds, e i (by simp), e j (by simp)]
  | neg a ih => exact not_congr (ih v w e)
  | and a b ih ik =>
    rw [free] at e
    exact and_congr (ih v w (fun i hi => e i (List.mem_append_left _ hi)))
      (ik v w (fun i hi => e i (List.mem_append_right _ hi)))
  | all a ih =>
    simp only [holds]
    apply forall_congr'
    intro x
    apply ih
    rintro (_|i) hi
    · rfl
    · apply e
      rw [free, List.mem_filterMap]
      exact ⟨some i, hi, rfl⟩

namespace Tableau

abbrev F := Formula Nat
abbrev Branch := List F

def Fresh (i : Nat) (Γ : Branch) : Prop :=
  ∀ φ ∈ Γ, i ∉ φ.free

inductive EqPath (S : F → Prop) : Nat → Nat → Prop where
  | atom {i j} : S (.eq i j) → EqPath S i j
  | refl (i) : EqPath S i i
  | symm {i j} : EqPath S i j → EqPath S j i
  | trans {i j k} : EqPath S i j → EqPath S j k → EqPath S i k

def atBranch (Γ : Branch) (φ : F) : Prop := φ ∈ Γ

inductive Closed : Branch → Prop where
  | eq {Γ i j} : (.neg (.eq i j) : F) ∈ Γ → EqPath (atBranch Γ) i j → Closed Γ
  | mem {Γ i j k l} : (.neg (.mem i j) : F) ∈ Γ → (.mem k l : F) ∈ Γ →
      EqPath (atBranch Γ) i k → EqPath (atBranch Γ) j l → Closed Γ
  | addZF {Γ φ} : ZFAxiom φ → Closed (φ :: Γ) → Closed Γ
  | conj {Γ φ ψ} : (.and φ ψ : F) ∈ Γ → Closed (φ :: ψ :: Γ) → Closed Γ
  | split {Γ φ ψ} : (.neg (.and φ ψ) : F) ∈ Γ →
      Closed (φ.neg :: Γ) → Closed (ψ.neg :: Γ) → Closed Γ
  | forgetNeg {Γ φ} : (.neg (.neg φ) : F) ∈ Γ → Closed (φ :: Γ) → Closed Γ
  | inst {Γ φ i} : (.all φ : F) ∈ Γ → Closed (φ.inst1 i id :: Γ) → Closed Γ
  | witness {Γ φ i} : (.neg (.all φ) : F) ∈ Γ → Fresh i Γ →
      Closed ((φ.inst1 i id).neg :: Γ) → Closed Γ

variable [Membership V V] {Γ : Branch}

def Realizes (v : Nat → V) (Γ : Branch) : Prop :=
  ∀ φ ∈ Γ, φ.holds v

theorem Realizes.cons {v : Nat → V} {φ : F}
    (m : Realizes v Γ) (h : φ.holds v) : Realizes v (φ :: Γ) := by
  intro ψ hx
  rcases List.mem_cons.mp hx with rfl|h'
  · exact h
  · exact m _ h'

theorem EqPath.sound {i j : Nat} {v : Nat → V}
    (g : EqPath (atBranch Γ) i j) (m : Realizes v Γ) : v i = v j := by
  induction g with
  | atom e => exact m _ e
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih ik => exact ih.trans ik

theorem Closed.sound (c : Closed Γ) (m : ModelsZFAxioms V) (v : Nat → V)
    (sat : Realizes v Γ) : False := by
  induction c generalizing v with
  | eq h e => exact (sat _ h) (e.sound sat)
  | mem h k e f =>
    apply sat _ h
    rw [Formula.holds, e.sound sat, f.sound sat]
    exact sat _ k
  | addZF a _ ih => exact ih v (sat.cons (m _ a v))
  | conj h _ ih =>
    have g := sat _ h
    rw [Formula.holds] at g
    exact ih v ((sat.cons g.2).cons g.1)
  | @split Γ φ ψ h _ _ ih ik =>
    by_cases hp : φ.holds v
    · exact ik v (sat.cons (show ¬ ψ.holds v from fun hq => (sat _ h) ⟨hp,hq⟩))
    · exact ih v (sat.cons hp)
  | forgetNeg h _ ih => exact ih v (sat.cons (Classical.byContradiction (sat _ h)))
  | @inst Γ φ i h _ ih =>
    exact ih v (sat.cons ((φ.holds_inst1 i id v).mpr ((sat _ h) (v i))))
  | @witness Γ φ i h fresh _ ih =>
    apply sat _ h
    intro x
    let w := fun j => if j = i then x else v j
    have agree : ∀ ψ ∈ Γ, ∀ j ∈ ψ.free, w j = v j := by
      intro ψ hψ j hj
      have hne : j ≠ i := by
        rintro rfl
        exact fresh _ hψ hj
      exact ite_eq_right hne
    have sw : Realizes w Γ := fun ψ hψ =>
      (ψ.holds_agree w v (agree ψ hψ)).mpr (sat _ hψ)
    apply Classical.byContradiction
    intro hn
    apply ih w
    apply sw.cons
    intro k
    apply hn
    have hwi : w i = x := ite_eq_left rfl
    apply (φ.holds_agree (extendEnv (fun j => w (id j)) (w i)) (extendEnv v x) ?_).mp
    · exact (φ.holds_inst1 i id w).mp k
    · rintro (_|j) hj
      · exact hwi
      · apply agree _ h
        simp only [Formula.free, List.mem_filterMap]
        exact ⟨some j, hj, rfl⟩

end Tableau
end Bk
