import Conjectures.TriangleLogSaving.Rv01.SieveCells

noncomputable section
namespace TriangleRv01.Sieve.Probe
open Finset MeasureTheory Real
open scoped Classical

variable {c : Case} (d : Probe c) {n m : ℕ} {a : ℝ}

def rows (a : ℝ) := (Icc 1 c.K).filter fun n => d.u ≤ pt a n ∧ pt a n ≤ d.v
def firstN (a : ℝ) := ⌈exp (d.u-a)⌉₊
def lastN (a : ℝ) := ⌊exp (d.v-a)⌋₊

lemma rows_mem : n ∈ d.rows a ↔ (1 ≤ n ∧ n ≤ c.K) ∧ d.u ≤ pt a n ∧ pt a n ≤ d.v := by
  simp only [rows,mem_filter,mem_Icc]

lemma start_pos (a : ℝ) : 0 < d.firstN a := Nat.ceil_pos.mpr (exp_pos _)
lemma start_iff (hn : 0 < n) : d.firstN a ≤ n ↔ d.u ≤ pt a n := by
  rw [firstN,Nat.ceil_le,← le_log_iff_exp_le (Nat.cast_pos.mpr hn),pt]
  constructor <;> intro h <;> linarith
lemma stop_iff (hn : 0 < n) : n ≤ d.lastN a ↔ pt a n ≤ d.v := by
  rw [lastN,Nat.le_floor_iff (exp_pos _).le,← log_le_iff_le_exp (Nat.cast_pos.mpr hn),pt]
  constructor <;> intro h <;> linarith

lemma stop_cap (hk : 0 < c.K) (ha : 0 ≤ a) : d.lastN a ≤ c.K := by
  by_cases hn : d.lastN a = 0
  · rw [hn];exact Nat.zero_le _
  have hm := (d.stop_iff (a := a) (Nat.pos_of_ne_zero hn)).mp le_rfl
  have hl : log (d.lastN a) ≤ log c.K := by
    change log ↑(d.lastN a) ≤ c.H
    unfold pt at hm
    linarith [d.last]
  exact Nat.cast_le.mp ((log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))
    (Nat.cast_pos.mpr hk)).mp hl)

lemma rows_eq (hk : 0 < c.K) (ha : 0 ≤ a) :
    d.rows a = Icc (d.firstN a) (d.lastN a) := by
  ext n
  rw [rows_mem,mem_Icc]
  constructor
  · rintro ⟨⟨hn,_⟩,hx,hy⟩
    exact ⟨(d.start_iff hn).mpr hx,(d.stop_iff hn).mpr hy⟩
  rintro ⟨hx,hy⟩
  have hn : 0 < n := (d.start_pos a).trans_le hx
  exact ⟨⟨hn,hy.trans (d.stop_cap hk ha)⟩,(d.start_iff hn).mp hx,(d.stop_iff hn).mp hy⟩

lemma start_price (a : ℝ) : pt a (d.firstN a)-d.u ≤ exp (a-d.u) := by
  let r := exp (d.u-a)
  have hr : 0 < r := exp_pos _
  have hs : 0 < (d.firstN a:ℝ) := Nat.cast_pos.mpr (d.start_pos a)
  have he : pt a (d.firstN a)-d.u = log (d.firstN a / r) := by
    rw [log_div hs.ne' hr.ne',pt]
    unfold r
    rw [log_exp]
    ring
  rw [he,← neg_sub d.u a,exp_neg]
  apply (log_le_sub_one_of_pos (div_pos hs hr)).trans
  change (d.firstN a:ℝ) / r - 1 ≤ r⁻¹
  rw [sub_le_iff_le_add,div_le_iff₀ hr,add_mul,inv_mul_cancel₀ hr.ne',one_mul,add_comm]
  exact (Nat.ceil_lt_add_one hr.le).le

lemma reciprocal (hn : 0 < n) (hu : d.u ≤ pt a n) : (n:ℝ)⁻¹ ≤ exp (a-d.u) := by
  have he : exp (d.u-a) ≤ n :=
    (le_log_iff_exp_le (Nat.cast_pos.mpr hn)).mp (by unfold pt at hu;linarith)
  rw [← neg_sub d.u a,exp_neg]
  exact inv_anti₀ (exp_pos _) he

lemma start_le (a : ℝ) : d.u ≤ pt a (d.firstN a) := (d.start_iff (d.start_pos a)).mp le_rfl
lemma stop_lt (a : ℝ) : d.v < pt a (d.lastN a + 1) :=
  lt_of_not_ge fun h => (Nat.not_succ_le_self _) ((d.stop_iff (Nat.succ_pos _)).mpr h)

lemma stop_price (hn : d.firstN a ≤ d.lastN a) :
    d.v - pt a (d.lastN a) ≤ exp (a-d.u) := by
  have hm : 0 < d.lastN a := (d.start_pos a).trans_le hn
  exact (sub_le_sub_right (d.stop_lt a).le _).trans
    ((pt_bounds a hm).1.trans (d.reciprocal hm ((d.start_iff hm).mp hn)))

end TriangleRv01.Sieve.Probe
end
