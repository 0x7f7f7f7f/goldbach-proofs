import Conjectures.YesMetaSetTheory.ReinhardtNoProtoBerkeley.Tableau

namespace Bk

variable {α : Type}

def Formula.depth : {α : Type} → Formula α → Nat
  | _, .eq _ _ | _, .mem _ _ => 0
  | _, .neg a => a.depth + 1
  | _, .and a b => max a.depth b.depth + 1
  | _, .all a => a.depth + 1

namespace Tableau
def atoms (xs : List α) : List (Formula α) :=
  xs.flatMap fun i => xs.flatMap fun j => [.eq i j, .mem i j]

def enumerate : {α : Type} → Nat → List α → List (Formula α)
  | _, 0, xs => atoms xs
  | _, n+1, xs =>
    let fs := enumerate n xs
    let gs := enumerate n (none :: xs.map some)
    atoms xs ++ fs.map Formula.neg ++
      fs.flatMap (fun a => fs.map (Formula.and a)) ++ gs.map Formula.all

theorem atoms_in (xs : List α) (n : Nat) {φ : Formula α} (h : φ ∈ atoms xs) :
    φ ∈ enumerate n xs := by
  cases n with
  | zero => exact h
  | succ n => exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))

theorem covered (φ : Formula α) (n : Nat) (xs : List α)
    (d : φ.depth ≤ n) (f : ∀ i ∈ φ.free, i ∈ xs) : φ ∈ enumerate n xs := by
  induction φ generalizing n with
  | eq i j =>
    apply atoms_in
    simp only [Formula.free] at f
    exact List.mem_flatMap.mpr ⟨i, f _ (by simp), List.mem_flatMap.mpr ⟨j, f _ (by simp), by simp⟩⟩
  | mem i j =>
    apply atoms_in
    simp only [Formula.free] at f
    exact List.mem_flatMap.mpr ⟨i, f _ (by simp), List.mem_flatMap.mpr ⟨j, f _ (by simp), by simp⟩⟩
  | neg a ih =>
    rw [Formula.depth] at d
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ d).elim
    | succ n =>
      apply List.mem_append_left
      apply List.mem_append_left
      exact List.mem_append_right _ (List.mem_map.mpr ⟨_, ih n xs (Nat.le_of_succ_le_succ d) f, rfl⟩)
  | and a b ih ik =>
    rw [Formula.depth] at d
    rw [Formula.free] at f
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ d).elim
    | succ n =>
      have h := Nat.max_le.mp (Nat.le_of_succ_le_succ d)
      have ha := ih n xs h.1 (fun i hi => f i (List.mem_append_left _ hi))
      have hb := ik n xs h.2 (fun i hi => f i (List.mem_append_right _ hi))
      apply List.mem_append_left
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨_, ha, List.mem_map.mpr ⟨_,hb,rfl⟩⟩)
  | all a ih =>
    rw [Formula.depth] at d
    cases n with
    | zero => exact (Nat.not_succ_le_zero _ d).elim
    | succ n =>
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨a, ih n _ (Nat.le_of_succ_le_succ d) ?_, rfl⟩
      rintro (_|i) hi
      · exact List.mem_cons_self
      · rw [Formula.free] at f
        have hx := f i (List.mem_filterMap.mpr ⟨some i,hi,rfl⟩)
        exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,hx,rfl⟩))

def above : List Nat → Nat
  | [] => 0
  | x :: xs => max (x + 1) (above xs)

theorem lt_above {i : Nat} {xs : List Nat} (h : i ∈ xs) : i < above xs := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [above]
    rcases List.mem_cons.mp h with rfl|hi
    · exact Nat.le_max_left _ _
    · exact Nat.lt_of_lt_of_le (ih hi) (Nat.le_max_right _ _)

def newName (Γ : Branch) : Nat := above (Γ.flatMap Formula.free)

theorem fresh_new (Γ : Branch) : Fresh (newName Γ) Γ := by
  intro φ hφ h
  exact (Nat.lt_irrefl (newName Γ)) (lt_above (List.mem_flatMap.mpr ⟨φ,hφ,h⟩))

abbrev Job := F × Nat

def agenda (n : Nat) : List Job :=
  (enumerate n (List.range n)).flatMap fun φ => (List.range n).map (fun i => (φ,i))

theorem fair (φ : F) (i m : Nat) : ∃ n, m ≤ n ∧ (φ,i) ∈ agenda n := by
  let n := m + i + φ.depth + above φ.free + 1
  refine ⟨n, by unfold n; omega, List.mem_flatMap.mpr ⟨φ, ?_, ?_⟩⟩
  · apply covered _ _ _ (by unfold n; omega)
    intro k h
    apply List.mem_range.mpr
    have hk := lt_above h
    unfold n
    omega
  · exact List.mem_map.mpr ⟨i,List.mem_range.mpr (by unfold n; omega),rfl⟩

end Tableau
end Bk
