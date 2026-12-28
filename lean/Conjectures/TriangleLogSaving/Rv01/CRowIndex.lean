import Conjectures.TriangleLogSaving.Rv01.CLowGuard

noncomputable section
namespace TriangleRv01.Low
open Finset Real PrimeRows
open scoped Classical
variable {c : Case}

lemma smooth_eq_one {q n : ℕ} (hf : free q n) : smooth q n = 1 := by
  refine prod_eq_one fun l hl => ?_
  rw [Many.free_fact hf ⟨l,hl⟩,pow_zero]

lemma free_down {q n u : ℕ} (hf : free q n) (hu : u ≤ q) : free u n :=
  fun l hl hd => lt_of_le_of_lt hu (hf _ hl hd)

lemma log_bound {n : ℕ} (hn : 0 < n) (hu : Real.log n ≤ c.H) (hk : 0 < c.K) :
    n ≤ c.K := Nat.cast_le.mp
  ((Real.log_le_log_iff (Nat.cast_pos.mpr hn) (Nat.cast_pos.mpr hk)).mp hu)

def shift (c : Case) (k : ℕ) := (k:ℝ) * Real.log c.p

lemma shift_nn (c : Case) (k : ℕ) : 0 ≤ shift c k :=
  mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)

lemma band_mem {r : ℕ} {u v : ℝ} :
    r ∈ c.band u v ↔ 1 ≤ r ∧ r ≤ c.K ∧ free c.p r ∧
      u ≤ Real.log r ∧ Real.log r ≤ v := by
  simp only [Case.band,mem_filter,mem_Icc,and_assoc]

namespace Setup
variable (e : Setup c)

include e in
lemma K_pos : 0 < c.K := lt_of_lt_of_le (pow_pos e.legal.prime.pos 2) e.legal.sq

include e in
lemma log_p : 1/2 ≤ Real.log c.p := by
  refine le_trans (b:=Real.log 2) (by linarith [Real.log_two_gt_d9]) ?_
  exact Real.log_le_log (by norm_num) (by exact_mod_cast e.legal.prime.two_le)

lemma pred : c.p-1 ≤ e.q := by rcases e.adjacent with h|h <;> omega

lemma decompose {m : ℕ} (hm : 0 < m) (hf : free e.q m) :
    rough c.p m * c.p^(m.factorization c.p) = m := by
  have he := Many.rough_mul c.p hm
  rw [smooth_step e.legal.prime,smooth_eq_one (free_down hf e.pred),mul_one] at he
  exact he

include e in
lemma val_mul {r : ℕ} (hr : 0 < r) (hf : free c.p r) (k : ℕ) :
    (r*c.p^k).factorization c.p = k := by
  rw [Nat.factorization_mul hr.ne' (pow_ne_zero _ e.legal.prime.ne_zero),
    e.legal.prime.factorization_pow,Finsupp.add_apply,Finsupp.single_eq_same,
    Many.free_fact hf ⟨c.p,e.p_mem⟩,zero_add]

include e in
lemma log_mul {r : ℕ} (hr : 0 < r) (k : ℕ) :
    Real.log (r*c.p^k:ℕ) = Real.log r + shift c k := by
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (Nat.cast_ne_zero.mpr hr.ne')
    (pow_ne_zero _ (Nat.cast_ne_zero.mpr e.legal.prime.ne_zero)),Real.log_pow,shift]

lemma log_split {m : ℕ} (hm : 0 < m) (hf : free e.q m) :
    Real.log m = Real.log (rough c.p m) + shift c (m.factorization c.p) := by
  rw [← e.log_mul (r_pos _ hm),e.decompose hm hf]

def layers := (Finset.range (depth c+1)).filter fun k =>
  (e.q = c.p → k=0) ∧ shift c k ≤ c.Z

lemma layer_mem {k : ℕ} : k ∈ e.layers ↔ (e.q = c.p → k=0) ∧ shift c k ≤ c.Z := by
  rw [layers,mem_filter,mem_range]
  refine and_iff_right_of_imp ?_
  intro h
  have hl := mul_le_mul_of_nonneg_left e.log_p (Nat.cast_nonneg k)
  have ht : shift c k ≤ c.Z := h.2
  unfold shift at ht
  have hu : (k:ℝ) ≤ depth c := by linarith [show 8*c.Z ≤ (depth c:ℝ) from Nat.le_ceil _]
  exact Nat.lt_succ_of_le (Nat.cast_le.mp hu)

lemma layer_zero : 0 ∈ e.layers := by
  apply e.layer_mem.mpr
  have hi : 1 ≤ c.H := le_trans (by norm_num : (1:ℝ) ≤ 100) e.legal.time.log
  exact ⟨fun _ => rfl,by rw [shift,Nat.cast_zero,zero_mul]; exact pow_nonneg (log_nonneg hi) _⟩

lemma active {m : ℕ} (hf : free e.q m) :
    m.factorization c.p ∈ e.layers ↔ shift c (m.factorization c.p) ≤ c.Z := by
  rw [e.layer_mem]
  refine and_iff_right ?_
  intro h
  rw [h] at hf
  exact Many.free_fact hf ⟨c.p,e.p_mem⟩

lemma layer_free {r k : ℕ} (hf : free c.p r) (hk : k ∈ e.layers) :
    free e.q (r*c.p^k) := by
  by_cases h : e.q = c.p
  · rw [(e.layer_mem.mp hk).1 h,pow_zero,mul_one,h]
    exact hf
  intro l hl hd
  rcases hl.dvd_mul.mp hd with hd|hd
  · exact lt_of_le_of_lt e.q_le (hf _ hl hd)
  rw [(Nat.prime_dvd_prime_iff_eq hl e.legal.prime).mp (hl.dvd_of_dvd_pow hd)]
  exact lt_of_le_of_ne e.q_le h

lemma row_rest {r k : ℕ} (hr : 0 < r) (hf : free c.p r) (hk : k ∈ e.layers) :
    rough c.p (r*c.p^k) = r := by
  have he := e.decompose (mul_pos hr (pow_pos e.legal.prime.pos k)) (e.layer_free hf hk)
  rw [e.val_mul hr hf] at he
  exact Nat.mul_right_cancel (pow_pos e.legal.prime.pos k) he

def rise (m : ℕ) := if m.factorization c.p ∈ e.layers then
  e.α^(m.factorization c.p) / Real.sqrt (rough c.p m) else 0

lemma rise_nn (m : ℕ) : 0 ≤ e.rise m := by
  have := e.range.1
  unfold rise
  split <;> positivity

lemma rise_one : e.rise 1 = 1 := by
  simp [rise,r_fixed (Many.free_one c.p),e.layer_zero]

lemma rise_mul {r k : ℕ} (hr : 0 < r) (hf : free c.p r) (hk : k ∈ e.layers) :
    e.rise (r*c.p^k)^2 = (e.α^2)^k * (r:ℝ)⁻¹ := by
  rw [rise,e.val_mul hr hf,ite_eq_left hk,e.row_rest hr hf hk,
    div_pow,Real.sq_sqrt (Nat.cast_nonneg _),← pow_mul,← pow_mul,mul_comm k,div_eq_mul_inv]

end Setup
end TriangleRv01.Low
