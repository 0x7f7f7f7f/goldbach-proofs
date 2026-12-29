import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Profiles

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

/-- Keep precisely those cuts for which the closed components obey a given test. -/
def scan (P : Bag → Prop) (x : RTree) (f : State → ℕ) : ℕ :=
  run x fun a => if P a.2 then f a else 0

def clean (p : ℕ → Prop) (s : Bag) := ∀ a ∈ s, p a
def flag (p q : ℕ → Prop) (s : Bag) := ∃ a, q a ∧ s.filter (fun i => ¬p i) = {a}

variable {p q : ℕ → Prop} {s t : Bag} {i : ℕ}

@[simp] theorem clean_zero : clean p 0 := by simp [clean]
@[simp] theorem flag_zero : ¬flag p q 0 := by simp [flag]

theorem clean_iff : clean p s ↔ s.filter (fun i => ¬p i) = 0 := by
  simp [clean,Multiset.filter_eq_nil]

theorem clean_flag (h : clean p s) : ¬flag p q s := by
  simp [flag,clean_iff.mp h]

@[simp] theorem clean_add : clean p (s+t) ↔ clean p s ∧ clean p t := by
  constructor
  · intro h
    exact ⟨fun i hi => h i (Multiset.mem_add.mpr (.inl hi)),
      fun i hi => h i (Multiset.mem_add.mpr (.inr hi))⟩
  rintro ⟨h,k⟩ i hi
  exact (Multiset.mem_add.mp hi).elim (h i) (k i)

@[simp] theorem clean_cons : clean p (i ::ₘ s) ↔ p i ∧ clean p s := by
  simp [clean]

theorem add_single {u v : Bag} (h : u+v = {i}) :
    u = {i} ∧ v = 0 ∨ u = 0 ∧ v = {i} := by
  by_cases hu : u = 0
  · right
    exact ⟨hu,by simpa [hu] using h⟩
  have hv := congrArg Multiset.card h
  simp only [Multiset.card_add,Multiset.card_singleton] at hv
  have h' : u.card ≠ 0 := mt Multiset.card_eq_zero.mp hu
  have hz : v = 0 := Multiset.card_eq_zero.mp (by omega)
  exact .inl ⟨by simpa [hz] using h,hz⟩

theorem flag_add : flag p q (s+t) ↔ flag p q s ∧ clean p t ∨ clean p s ∧ flag p q t := by
  simp only [flag,clean_iff,Multiset.filter_add]
  constructor
  · rintro ⟨a,ha,h⟩
    rcases add_single h with ⟨hs,ht⟩|⟨hs,ht⟩
    · exact .inl ⟨⟨a,ha,hs⟩,ht⟩
    exact .inr ⟨hs,a,ha,ht⟩
  rintro (⟨⟨a,ha,hs⟩,ht⟩|⟨hs,a,ha,ht⟩) <;> exact ⟨a,ha,by simp [hs,ht]⟩

theorem flag_single : flag p q {i} ↔ ¬p i ∧ q i := by
  change flag p q (i ::ₘ 0) ↔ _
  by_cases h : p i
  · have e := Multiset.filter_cons_of_neg (p := fun j => ¬p j) (a := i) (0 : Bag) (not_not.mpr h)
    simp only [flag,e]
    simp [h]
  have e := Multiset.filter_cons_of_pos (p := fun j => ¬p j) (a := i) (0 : Bag) h
  simp only [flag,e]
  simp [h]

theorem flag_cons : flag p q (i ::ₘ s) ↔ ¬p i ∧ q i ∧ clean p s ∨ p i ∧ flag p q s := by
  rw [← Multiset.singleton_add,flag_add,flag_single]
  simp only [clean,Multiset.mem_singleton,forall_eq,and_assoc]

def pass (p : ℕ → Prop) (f : State → ℕ) (a c : State) : ℕ :=
  f (keep a c) + if p c.1 then f (drop a c) else 0

def extra (p q : ℕ → Prop) (f : State → ℕ) (a c : State) : ℕ :=
  if ¬p c.1 ∧ q c.1 then f (drop a c) else 0

theorem scan_clean (p : ℕ → Prop) (x y : RTree) (f : State → ℕ) :
    scan (clean p) (branch x y) f =
      scan (clean p) x fun a => scan (clean p) y (pass p f a) := by
  unfold scan
  rw [run_branch]
  apply run_congr
  intro a _
  by_cases ha : clean p a.2
  · rw [ite_eq_left ha]
    apply run_congr
    intro c _
    by_cases hc : clean p c.2 <;> by_cases hp : p c.1 <;>
      simp [pass,keep,drop,close,ha,hc,hp]
  simp [keep,drop,ha]

theorem flag_fold (p q : ℕ → Prop) (f : State → ℕ) (a c : State) :
    ((if flag p q (keep a c).2 then f (keep a c) else 0) +
      if flag p q (drop a c).2 then f (drop a c) else 0)
    = (if flag p q a.2 then if clean p c.2 then pass p f a c else 0 else 0)
    + (if clean p a.2 then if flag p q c.2 then pass p f a c else 0 else 0)
    + (if clean p a.2 then if clean p c.2 then extra p q f a c else 0 else 0) := by
  have ha : clean p a.2 → ¬flag p q a.2 := clean_flag
  have hc : clean p c.2 → ¬flag p q c.2 := clean_flag
  simp only [pass,extra,keep,drop,close,flag_add,flag_cons,clean_cons]
  split_ifs <;> first | rfl | simp_all

theorem run_if (x : RTree) (f : State → ℕ) (A : Prop) [Decidable A] :
    (if A then run x f else 0) = run x fun a => if A then f a else 0 := by
  by_cases h : A <;> simp [h]

theorem scan_flag (p q : ℕ → Prop) (x y : RTree) (f : State → ℕ) :
    scan (flag p q) (branch x y) f =
      (scan (flag p q) x fun a => scan (clean p) y (pass p f a)) +
      (scan (clean p) x fun a => scan (flag p q) y (pass p f a)) +
      (scan (clean p) x fun a => scan (clean p) y (extra p q f a)) := by
  unfold scan
  rw [run_branch,← run_add,← run_add]
  apply run_congr
  intro a _
  rw [run_if,run_if,run_if,← run_add,← run_add]
  exact run_congr fun c _ => flag_fold p q f a c

@[simp] theorem scan_clean_tip (p : ℕ → Prop) (f : State → ℕ) :
    scan (clean p) tip f = f (1,0) := by simp [scan]

@[simp] theorem scan_flag_tip (p q : ℕ → Prop) (f : State → ℕ) :
    scan (flag p q) tip f = 0 := by simp [scan]

theorem scan_congr {P : Bag → Prop} {x : RTree} {f g : State → ℕ}
    (h : ∀ a ∈ cuts x, P a.2 → f a = g a) : scan P x f = scan P x g := by
  apply run_congr
  intro a ha
  by_cases h' : P a.2
  · simp [h',h a ha h']
  simp [h']

theorem scan_pos {P : Bag → Prop} {x : RTree} {f : State → ℕ} :
    0 < scan P x f ↔ ∃ a ∈ cuts x, P a.2 ∧ 0 < f a := by
  unfold scan run
  induction cuts x using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.map_cons,Multiset.sum_cons,show ∀ a b : ℕ, 0 < a+b ↔ 0<a ∨ 0<b by omega,ih]
    by_cases h : P a.2 <;> simp [h]

@[simp] theorem scan_zero (P : Bag → Prop) (x : RTree) : scan P x (fun _ => 0) = 0 := by
  simp [scan]

end StanleyRed.Subdivision
