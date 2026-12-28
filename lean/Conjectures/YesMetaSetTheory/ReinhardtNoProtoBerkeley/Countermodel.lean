import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Saturation

namespace Bk.Tableau

def paths (S : Theory) : Setoid Nat where
  r := EqPath S
  iseqv := ⟨EqPath.refl, EqPath.symm, EqPath.trans⟩

def Domain (S : Theory) := Quotient (paths S)

def name (S : Theory) (i : Nat) : Domain S := Quotient.mk (paths S) i

instance namedMembership (S : Theory) : Membership (Domain S) (Domain S) where
  mem y x := ∃ i j, S (.mem i j) ∧ x = name S i ∧ y = name S j

theorem names_cover (S : Theory) (x : Domain S) : ∃ i, name S i = x :=
  by
    refine Quotient.inductionOn (s := paths S) x ?_
    exact fun i => ⟨i,rfl⟩

variable {S : Theory} {α : Type}

theorem name_eq_iff {i j : Nat} : name S i = name S j ↔ EqPath S i j :=
  ⟨Quotient.exact (s:=paths S), Quotient.sound (s:=paths S)⟩

def nameUnder (i : Nat) (r : α → Nat) : Option α → Nat
  | none => i
  | some j => r j

theorem rename_inst (φ : Formula (Option α)) (r : α → Nat) (i : Nat) :
    (φ.ren (Option.map r)).inst1 i id = φ.ren (nameUnder i r) := by
  unfold Formula.inst1
  rw [Formula.fuseRename]
  congr
  funext j
  cases j <;> rfl

theorem rename_env (i : Nat) (r : α → Nat) :
    (fun j => name S (nameUnder i r j)) = extendEnv (fun j => name S (r j)) (name S i) := by
  funext j
  cases j <;> rfl

theorem truth (s : Saturated S) (φ : Formula α) (r : α → Nat) :
    (S (φ.ren r) → φ.holds (fun j => name S (r j))) ∧
    (S (φ.ren r).neg → ¬ φ.holds (fun j => name S (r j))) := by
  induction φ with
  | eq i j =>
    exact ⟨fun e => name_eq_iff.mpr (.atom e), fun h e => s.neq h (name_eq_iff.mp e)⟩
  | mem i j =>
    refine ⟨fun h => ⟨_,_,h,rfl,rfl⟩, ?_⟩
    rintro h ⟨k,l,a,b,c⟩
    exact s.nmem h a (name_eq_iff.mp b) (name_eq_iff.mp c)
  | neg a ih =>
    refine ⟨(ih r).2, ?_⟩
    intro h n
    exact n ((ih r).1 (s.done (.neg (.neg (a.ren r))) h 0))
  | and a b ih ik =>
    constructor
    · intro h
      have ab := s.done (.and (a.ren r) (b.ren r)) h 0
      exact ⟨(ih r).1 ab.1,(ik r).1 ab.2⟩
    · intro h e
      rcases s.done (.neg (.and (a.ren r) (b.ren r))) h 0 with ha|hb
      · exact (ih r).2 ha e.1
      · exact (ik r).2 hb e.2
  | all a ih =>
    constructor
    · intro h x
      obtain ⟨i,rfl⟩ := names_cover S x
      rw [← rename_env]
      apply (ih (nameUnder i r)).1
      rw [← rename_inst]
      exact s.done (.all (a.ren (Option.map r))) h i
    · intro h e
      obtain ⟨i,hi⟩ := s.done (.neg (.all (a.ren (Option.map r)))) h 0
      rw [rename_inst] at hi
      apply (ih (nameUnder i r)).2 hi
      rw [rename_env]
      exact e (name S i)

theorem model (s : Saturated S) : ModelsZFAxioms (Domain S) := by
  apply ModelsZFAxioms.of_names (name S) (names_cover S)
  intro φ h
  exact (truth s φ id).1 (s.zf _ (h.ren id))

theorem countermodel {Γ : Branch} (o : ¬ Closed Γ) :
    ∃ (V : Type) (_ : Membership V V), ModelsZFAxioms V ∧ ∃ v, Realizes (V := V) v Γ := by
  let a : OpenBranch := ⟨Γ, o⟩
  have s := saturated a
  refine ⟨Domain (union a), namedMembership _, model s, name _, ?_⟩
  intro φ h
  have i : union a φ := ⟨0, h⟩
  have rid : ∀ {α : Type} (f : Formula α), f.ren id = f := by
    intro α f
    induction f with
    | eq | mem => rfl
    | neg _ ih => rw [Formula.ren,ih]
    | and _ _ ih ik => rw [Formula.ren,ih,ik]
    | all _ ih =>
      rw [Formula.ren]
      have e : ∀ {β : Type}, Option.map (@id β) = (@id (Option β)) := by
        intro β
        funext x
        cases x <;> rfl
      rw [e,ih]
  exact (truth s φ id).1 (by rw [rid]; exact i)

end Bk.Tableau
