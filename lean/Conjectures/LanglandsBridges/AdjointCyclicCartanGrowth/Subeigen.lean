import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.CoreSet
noncomputable section
open EIC
open scoped Classical
namespace ACG
namespace Subeig
def checkStd : Letter → Letter → Bool
  | .inl a, .inl b =>
     decide (∀ i, b.val i ≤ a.val i) &&
      (decide (∀ i, 0 ≤ b.val i) || decide (∀ i, 0 ≤ -a.val i) ||
        decide (∃ i, 0 < a.val i ∧ b.val i < 0) || decide (0 < ip a.val b.val))
  | .inl a, .inr i => decide (0 < a.val i)
  | .inr i, .inl b => decide (b.val i < 0)
  | .inr _, .inr _ => false

theorem checkStd_iff (x y : Letter) : checkStd x y = true ↔ Std x y := by
  cases x <;> cases y <;>
    simp [checkStd, Std, precedes, Nonneg, or_assoc]
  intro
  rfl

def mass (L : List (Letter × ℕ)) (x : Letter) :=
  (L.map fun z => if z.1 = x then z.2 else 0).sum

def bound (L : List (Letter × ℕ)) (x : Letter) :=
  (L.map fun z => if checkStd x z.1 then 0 else z.2).sum


/-- Integer weights on the low roots and toral letters. -/
def table : List (Letter × ℕ) := [
  (.inl ⟨![1,0,0,0,0,0,0,0], by decide +kernel⟩, 42),
  (.inl ⟨![0,1,0,0,0,0,0,0], by decide +kernel⟩, 48),
  (.inl ⟨![0,0,1,0,0,0,0,0], by decide +kernel⟩, 46),
  (.inl ⟨![0,0,0,1,0,0,0,0], by decide +kernel⟩, 53),
  (.inl ⟨![0,0,0,0,1,0,0,0], by decide +kernel⟩, 42),
  (.inl ⟨![0,0,0,0,0,1,0,0], by decide +kernel⟩, 46),
  (.inl ⟨![0,0,0,0,0,0,1,0], by decide +kernel⟩, 51),
  (.inl ⟨![0,0,0,0,0,0,0,1], by decide +kernel⟩, 56),
  (.inl ⟨![0,0,0,0,0,0,1,1], by decide +kernel⟩, 48),
  (.inl ⟨![0,0,0,0,0,1,1,0], by decide +kernel⟩, 42),
  (.inl ⟨![0,0,0,0,1,1,0,0], by decide +kernel⟩, 37),
  (.inl ⟨![0,0,1,1,0,0,0,0], by decide +kernel⟩, 43),
  (.inl ⟨![1,0,0,0,1,0,0,0], by decide +kernel⟩, 36),
  (.inl ⟨![1,0,1,0,0,0,0,0], by decide +kernel⟩, 38),
  (.inl ⟨![1,1,0,0,0,0,0,0], by decide +kernel⟩, 39),
  (.inl ⟨![0,0,0,0,0,1,1,1], by decide +kernel⟩, 38),
  (.inl ⟨![0,0,0,0,1,1,1,0], by decide +kernel⟩, 32),
  (.inl ⟨![1,0,0,0,1,1,0,0], by decide +kernel⟩, 30),
  (.inl ⟨![1,0,1,0,1,0,0,0], by decide +kernel⟩, 31),
  (.inl ⟨![1,0,1,1,0,0,0,0], by decide +kernel⟩, 34),
  (.inl ⟨![1,1,0,0,1,0,0,0], by decide +kernel⟩, 32),
  (.inl ⟨![1,1,1,0,0,0,0,0], by decide +kernel⟩, 34),
  (.inl ⟨![0,0,0,0,1,1,1,1], by decide +kernel⟩, 27),
  (.inl ⟨![1,0,0,0,1,1,1,0], by decide +kernel⟩, 24),
  (.inl ⟨![1,0,1,0,1,1,0,0], by decide +kernel⟩, 24),
  (.inl ⟨![1,0,1,1,1,0,0,0], by decide +kernel⟩, 26),
  (.inl ⟨![1,1,0,0,1,1,0,0], by decide +kernel⟩, 25),
  (.inl ⟨![1,1,1,0,1,0,0,0], by decide +kernel⟩, 25),
  (.inl ⟨![1,1,1,1,0,0,0,0], by decide +kernel⟩, 29),
  (.inr 0, 51),
  (.inr 1, 59),
  (.inr 2, 56),
  (.inr 3, 61),
  (.inr 4, 53),
  (.inr 5, 56),
  (.inr 6, 59),
  (.inr 7, 62),
  (.inl ⟨![-1,0,0,0,0,0,0,0], by decide +kernel⟩, 51),
  (.inl ⟨![0,-1,0,0,0,0,0,0], by decide +kernel⟩, 59),
  (.inl ⟨![0,0,-1,0,0,0,0,0], by decide +kernel⟩, 56),
  (.inl ⟨![0,0,0,-1,0,0,0,0], by decide +kernel⟩, 61),
  (.inl ⟨![0,0,0,0,-1,0,0,0], by decide +kernel⟩, 53),
  (.inl ⟨![0,0,0,0,0,-1,0,0], by decide +kernel⟩, 56),
  (.inl ⟨![0,0,0,0,0,0,-1,0], by decide +kernel⟩, 59),
  (.inl ⟨![0,0,0,0,0,0,0,-1], by decide +kernel⟩, 62),
  (.inl ⟨![0,0,0,0,0,0,-1,-1], by decide +kernel⟩, 63),
  (.inl ⟨![0,0,0,0,0,-1,-1,0], by decide +kernel⟩, 61),
  (.inl ⟨![0,0,0,0,-1,-1,0,0], by decide +kernel⟩, 59),
  (.inl ⟨![0,0,-1,-1,0,0,0,0], by decide +kernel⟩, 62),
  (.inl ⟨![-1,0,0,0,-1,0,0,0], by decide +kernel⟩, 57),
  (.inl ⟨![-1,0,-1,0,0,0,0,0], by decide +kernel⟩, 58),
  (.inl ⟨![-1,-1,0,0,0,0,0,0], by decide +kernel⟩, 60),
  (.inl ⟨![0,0,0,0,0,-1,-1,-1], by decide +kernel⟩, 64),
  (.inl ⟨![0,0,0,0,-1,-1,-1,0], by decide +kernel⟩, 63),
  (.inl ⟨![-1,0,0,0,-1,-1,0,0], by decide +kernel⟩, 62),
  (.inl ⟨![-1,0,-1,0,-1,0,0,0], by decide +kernel⟩, 62),
  (.inl ⟨![-1,0,-1,-1,0,0,0,0], by decide +kernel⟩, 63),
  (.inl ⟨![-1,-1,0,0,-1,0,0,0], by decide +kernel⟩, 63),
  (.inl ⟨![-1,-1,-1,0,0,0,0,0], by decide +kernel⟩, 63),
  (.inl ⟨![0,0,0,0,-1,-1,-1,-1], by decide +kernel⟩, 65),
  (.inl ⟨![-1,0,0,0,-1,-1,-1,0], by decide +kernel⟩, 65),
  (.inl ⟨![-1,0,-1,0,-1,-1,0,0], by decide +kernel⟩, 65),
  (.inl ⟨![-1,0,-1,-1,-1,0,0,0], by decide +kernel⟩, 65),
  (.inl ⟨![-1,-1,0,0,-1,-1,0,0], by decide +kernel⟩, 65),
  (.inl ⟨![-1,-1,-1,0,-1,0,0,0], by decide +kernel⟩, 65),
  (.inl ⟨![-1,-1,-1,-1,0,0,0,0], by decide +kernel⟩, 65)]

theorem valid : ∀ z ∈ table, (degree z.1).natAbs ≤ 23 := by decide +kernel
theorem nonzero : 0 < mass table (.inr 0) := by decide +kernel

set_option maxHeartbeats 50000000 in
theorem check : ∀ z ∈ table, 40 * mass table z.1 ≤ bound table z.1 := by
  decide +kernel
theorem mass_absent (L : List (Letter × ℕ)) (x : Letter)
    (h : ¬∃ z ∈ L, z.1 = x) : mass L x = 0 := by
  induction L with
  | nil => rfl
  | cons z L ih =>
    have hn : z.1 ≠ x := fun e => h ⟨z, List.mem_cons_self, e⟩
    have ht : ¬∃ w ∈ L, w.1 = x := by
      rintro ⟨w, hw, he⟩
      exact h ⟨w, List.mem_cons_of_mem _ hw, he⟩
    simpa only [mass, List.map_cons, List.sum_cons, ite_eq_right hn, zero_add] using ih ht

theorem all_rows (x : Letter) : 40 * mass table x ≤ bound table x := by
  by_cases h : ∃ z ∈ table, z.1 = x
  · obtain ⟨z, hz, rfl⟩ := h
    exact check z hz
  rw [mass_absent table x h, mul_zero]
  exact Nat.zero_le _

theorem contribution (i : ↥core) (z : Letter × ℕ) (hz : z.1 ∈ core) :
    (∑ j : ↥core, matN Std core i j * ((if z.1 = j.val then z.2 else 0 : ℕ) : ℝ)) =
      ((if checkStd i.val z.1 then 0 else z.2 : ℕ) : ℝ) := by
  let t : ↥core := ⟨z.1, hz⟩
  rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ _)]
  · by_cases h : Std i.val z.1 <;> simp [t, matN, checkStd_iff, h]
  · intro j _ hj
    have hn : z.1 ≠ j.val := fun h => hj (Subtype.ext h.symm)
    simp [hn]

/-- Matrix multiplication accumulates the allowed weights once per table entry. -/
theorem mul_eq (L : List (Letter × ℕ)) (hL : ∀ z ∈ L, z.1 ∈ core) (i : ↥core) :
    (matN Std core).mulVec (fun j => (mass L j.val : ℝ)) i = (bound L i.val : ℝ) := by
  change (∑ j : ↥core, matN Std core i j * (mass L j.val : ℝ)) = _
  induction L with
  | nil => simp [mass, bound]
  | cons z L ih =>
    have hz := hL z List.mem_cons_self
    have ht := ih (fun w hw => hL w (List.mem_cons_of_mem _ hw))
    simp only [mass, bound, List.map_cons, List.sum_cons, Nat.cast_add, mul_add,
      Finset.sum_add_distrib] at ht ⊢
    rw [contribution i z hz, ht]

theorem cast_bound {m n : ℕ} (h : 40 * m ≤ n) : 40 * (m : ℝ) ≤ (n : ℝ) := by
  exact_mod_cast h

end Subeig

open Subeig in
theorem subeigen40 :
    ∃ v : (↥core) → ℝ, (∀ i, 0 ≤ v i) ∧ v ≠ 0 ∧
      ∀ i, 40 * v i ≤ (matN Std core).mulVec v i := by
  refine ⟨fun i => (mass table i.val : ℝ), fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · intro h
    let t : ↥core := ⟨.inr 0, mem_core.mpr (by decide +kernel)⟩
    have hp : 0 < (mass table t.val : ℝ) := Nat.cast_pos.mpr nonzero
    exact hp.ne' (congrFun h t)
  · intro i
    rw [mul_eq table (fun z hz => mem_core.mpr (valid z hz)) i]
    exact cast_bound (all_rows i.val)

end ACG
