import Conjectures.TriangleLogSaving.Rv01.CRowIntegral

noncomputable section
namespace TriangleRv01.Low
open Osc Finset PrimeRows Real
open scoped Classical

def start (c : Case) := c.Y+c.Z
def finish (c : Case) := c.H-2*c.Z
def stop (c : Case) := ⌊Real.exp (finish c)⌋₊+1

variable {c : Case}

namespace Room
variable (d : Room c)
include d

lemma start_pos : 0 < start c := by unfold start;linarith [d.zlo,d.ylo]
lemma start_le : start c ≤ d.b.w 6 :=
  d.b.add_le d.yhi d.zhi le_rfl (by decide)

lemma finish_lt : finish c < c.H := by unfold finish;linarith [d.zlo]
lemma inside : start c ≤ finish c := by
  rw [finish,le_sub_iff_add_le]
  exact (d.b.add_le d.start_le d.twice_Z (k:=7) le_rfl (by decide)).trans
    ((d.b.le (by decide : (7:ℤ) ≤ 5760000000000)).trans_eq d.scale.symm)

lemma stop_gt : 1 < stop c := by
  have ht : 0 < ⌊Real.exp (finish c)⌋₊ :=
    Nat.floor_pos.mpr (Real.one_le_exp (d.start_pos.le.trans d.inside))
  unfold stop;omega

lemma K_pos : 0 < c.K := lt_of_lt_of_le (pow_pos d.legal.prime.pos 2) d.legal.sq

lemma stop_le : stop c ≤ c.K := by
  have ht : Real.exp (finish c) < (c.K:ℝ) :=
    (Real.lt_log_iff_exp_lt (Nat.cast_pos.mpr d.K_pos)).mp d.finish_lt
  exact Nat.succ_le_of_lt (Nat.cast_lt.mp ((Nat.floor_le (Real.exp_pos _).le).trans_lt ht))

lemma before {m : ℕ} (hm : 0 < m) : m < stop c ↔ Real.log m ≤ finish c := by
  rw [stop,Nat.lt_succ_iff,Nat.le_floor_iff (Real.exp_pos _).le,
    Real.log_le_iff_le_exp (Nat.cast_pos.mpr hm)]

lemma rich_log : 10000000000000000000 * Real.log d.b.x ≤ c.Z := by
  have hu := Real.log_le_log (d.b.p _) d.stretch_lo
  rw [stretch,Real.log_exp,d.b.w_log] at hu
  push_cast at hu
  have hd : delta c ≤ 1 := by
    unfold delta
    exact inv_le_one_of_one_le₀ (by linarith [d.log_lo])
  exact hu.trans (mul_le_of_le_one_left (zero_le_one.trans d.zlo) hd)

lemma tiny (sv : c.SieveLaw) : Real.exp (-(60*c.Z)) ≤ c.density := by
  refine le_trans ?_ sv.densLo
  rw [d.link,← Real.exp_log (d.b.p _),← Real.exp_neg,Real.exp_le_exp,d.b.w_log]
  push_cast
  linarith [d.rich_log,d.big]

omit d in
lemma tiny_inv {a : Base} {i : ℤ} {u : ℝ} (hb : a.w i ≤ u) : u⁻¹ ≤ a.w (-i) :=
  (inv_anti₀ (a.p i) hb).trans_eq (a.inv _)

lemma rise_tiny (e : Setup c) {m : ℕ} (hm : m ∈ e.rows (start c) (finish c)) :
    e.rise m ≤ c.b.w (-1200000000000) := by
  obtain ⟨hm,_,hf,hl,_⟩ := e.rows_mem.mp hm
  rw [Setup.rise]
  split
  · rename_i hk
    have hk' := (e.layer_mem.mp hk).2
    have hh := e.log_split hm hf
    have hlog : c.Z ≤ Real.log (rough c.p m) := by
      unfold start at hl
      linarith only [d.ylo,hl,hk',hh]
    have hp : (0:ℝ) < rough c.p m := Nat.cast_pos.mpr (r_pos c.p hm)
    have hb : c.b.w 1200000000000 ≤ Real.sqrt (rough c.p m) := by
      rw [Real.le_sqrt (c.b.nn _) hp.le,← Real.log_le_log_iff
        (pow_pos (c.b.p _) _) hp,Real.log_pow,c.b.w_log,d.link,d.b.w_log]
      push_cast
      linarith only [d.rich_log,d.big,hlog]
    refine (div_le_div_of_nonneg_right
      (pow_le_one₀ e.range.1 (e.range.2.trans (by norm_num))) (Real.sqrt_nonneg _)).trans ?_
    rw [one_div]
    exact tiny_inv hb
  exact c.b.nn _

end Room

namespace Setup
variable (e : Setup c)

def left := (Many.axes e.q c.K).filter (fun r : ℕ => Real.log r < start c)
def right := (Many.axes e.q c.K).filter (fun r : ℕ => finish c < Real.log r)
def body := e.rows (start c) (finish c)

lemma body_mem {m : ℕ} : m ∈ e.body ↔ 1 ≤ m ∧ m ≤ c.K ∧ free e.q m ∧
    start c ≤ Real.log m ∧ Real.log m ≤ finish c := e.rows_mem

variable (d : Room c)
include d

lemma body_sub : e.body ⊆ Many.axes e.q c.K := by
  intro m hm
  obtain ⟨hp,hk,hf,h,_⟩ := e.body_mem.mp hm
  refine Many.axes_mem.mpr ⟨lt_of_le_of_ne hp ?_,hk,hf⟩
  rintro rfl
  simp only [Nat.cast_one,Real.log_one] at h
  exact not_le.mpr d.start_pos h

lemma right_mem {m : ℕ} : m ∈ e.right ↔ m ∈ Many.axes e.q c.K ∧ stop c ≤ m := by
  rw [right,mem_filter]
  refine and_congr_right fun hm => ?_
  rw [← not_lt, d.before ((Many.axes_mem.mp hm).1.trans' zero_lt_one),not_le]

lemma split : (e.left ∪ e.right) ∪ e.body = Many.axes e.q c.K := by
  refine Subset.antisymm (union_subset (union_subset (filter_subset _ _) (filter_subset _ _))
    (e.body_sub d)) ?_
  intro m hm
  obtain ⟨hp,hk,hf⟩ := Many.axes_mem.mp hm
  simp only [mem_union,left,right,mem_filter,hm,true_and]
  by_cases h : Real.log m < start c
  · exact Or.inl (Or.inl h)
  by_cases h' : finish c < Real.log m
  · exact Or.inl (Or.inr h')
  exact Or.inr (e.body_mem.mpr ⟨hp.le,hk,hf,le_of_not_gt h,le_of_not_gt h'⟩)

omit d in
lemma sep : Disjoint (e.left ∪ e.right) e.body := by
  rw [Finset.disjoint_left]
  intro m hm hb
  obtain ⟨_,_,_,h₁,h₂⟩ := e.body_mem.mp hb
  rcases mem_union.mp hm with h|h
  · exact not_lt.mpr h₁ (mem_filter.mp h).2
  exact not_lt.mpr h₂ (mem_filter.mp h).2

end Setup
end TriangleRv01.Low
