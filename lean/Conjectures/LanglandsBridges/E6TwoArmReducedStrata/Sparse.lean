import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Diagonal

noncomputable section
open scoped Classical
open Polynomial
namespace ETS.Chain

variable {k : Type} [Field k] (x w z : Vec k)

theorem begin_row (s : D) (h : (∀ i : Fin 6, s ≠ (fun j => if j = i then -1 else 0)) ∧
    s ≠ ![2,1,1,0,1,0]) :
    (run x w z 0).1 s = 0 := by
  rw [run, init]
  simp only [not_exists.mpr h.1, h.2, ite_false]

theorem seed :
    (run x w z 0).1 ![2,1,1,0,1,0] = X := by
  have hn : ¬ ∃ i : Fin 6, (![2,1,1,0,1,0] : D) = (fun j => if j = i then -1 else 0) := by
    decide +kernel
  rw [run, init]
  simp only [hn, ite_false, ite_true]

theorem idle (s : D) (m n : ℕ) (hm : m ≤ n)
    (h : ∀ i ∈ Finset.Ico m n, s ≠ root i ∧
      ((∑ j, (s - root i) j * pair (s - root i) j) ≠ 2 ∨
      ht (s - root i) < 0 ∧ ∀ l : Fin 6, s - root i ≠ (fun j => if j = l then -1 else 0)))
    (hn : n ≤ 24) :
    (run x w z n).1 s = (run x w z m).1 s := by
  induction n, hm using Nat.le_induction with
  | base => rfl
  | succ i hi ih =>
    obtain ⟨hne, ho⟩ := h i (Finset.mem_Ico.mpr ⟨hi, Nat.lt_succ_self _⟩)
    have hp : i ≤ 24 := by omega
    have he := ih (fun j hj => h j (Finset.mem_Ico.mpr
      ⟨(Finset.mem_Ico.mp hj).1, Nat.lt_succ_of_lt (Finset.mem_Ico.mp hj).2⟩)) hp
    rw [run, applyOne]
    simp only [hne, ite_false, add_zero]
    rcases ho with hno | ⟨hl, hg⟩
    · have hv : ¬rt (s - root i) := hno
      rw [ite_eq_right hv, add_zero, he]
    · have hv : ¬ negative (s - root i) := not_exists.mpr hg
      rw [run_negative x w z hp hl, ite_eq_right hv, mul_zero, ite_self, add_zero, he]

theorem hit (s t : D) (i : ℕ)
    (h : s ≠ root i ∧ s - root i = t ∧ (∑ j, t j * pair t j) = 2) :
    (run x w z (i+1)).1 s =
      (run x w z i).1 s + val x w z i * (run x w z i).1 t := by
  have ht : rt t := h.2.2
  rw [run, applyOne]
  simp only [h.1, h.2.1, ht, ite_true, ite_false, add_zero]

theorem from_simple (s : D) (i : ℕ)
    (h : i ≤ 24 ∧ s ≠ root i ∧ (∑ j, (s - root i) j * pair (s - root i) j) = 2 ∧
      ht (s - root i) < 0 ∧ ∃ l : Fin 6, s - root i = (fun j => if j = l then -1 else 0)) :
    (run x w z (i+1)).1 s = (run x w z i).1 s + val x w z i := by
  rcases h with ⟨hi, hne, hrt, hl, hs⟩
  rw [hit x w z s (s - root i) i ⟨hne,rfl,hrt⟩, run_negative x w z hi hl,
    ite_eq_left (show negative (s - root i) from hs), mul_one]

end ETS.Chain
