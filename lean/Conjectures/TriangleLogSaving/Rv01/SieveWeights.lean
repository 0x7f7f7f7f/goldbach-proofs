import Conjectures.TriangleLogSaving.Rv01.SievePrime

noncomputable section
namespace TriangleRv01.Sieve
open Finset Real PrimeRows
open scoped Classical

def rho (s : Finset ℕ) : ℝ := ∏ l ∈ s, (1 - (l : ℝ)⁻¹)
def price (s : Finset ℕ) : ℝ := ∏ l ∈ s, exp (8*(l:ℝ)⁻¹)
def ratio (δ : ℝ) (l : ℕ) := exp (δ*log l) * (l:ℝ)⁻¹
def delta (c : Case) := (4000*log c.H)⁻¹

structure Stage (c : Case) : Prop extends c.Legal where
  big : 100000000000 ≤ log c.b.x

variable {c : Case} {p l : ℕ}

lemma large_stage : EventuallyFor Stage := by
  apply (EventuallyFor.base (exp 100000000000)).imp
  intro c hc hb
  exact ⟨hc, (le_log_iff_exp_le (by linarith [c.b.large])).mpr hb⟩

lemma inv_small (hl : l.Prime) : (l:ℝ)⁻¹ ≤ 1/2 := by
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by exact_mod_cast hl.two_le)

lemma weight_density (hl : l.Prime) :
    exp (-2*(l:ℝ)⁻¹) ≤ 1-(l:ℝ)⁻¹ := by
  have h := inv_small hl
  have ha : 0 ≤ (l:ℝ)⁻¹ := by positivity
  rw [neg_mul, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  have hb := Real.add_one_le_exp (2*(l:ℝ)⁻¹)
  nlinarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1-(l:ℝ)⁻¹),
    mul_le_mul_of_nonneg_right h ha]

lemma price_nn (s : Finset ℕ) : 0 ≤ price s :=
  (prod_pos (fun _ _ => exp_pos _)).le

lemma ratio_nn (δ : ℝ) (l : ℕ) : 0 ≤ ratio δ l := by
  unfold ratio
  positivity

namespace Stage
variable (h : Stage c)
include h

lemma x_pos : 0 < c.b.x := by linarith [c.b.large]
lemma H_pos : 0 < c.H := by
  have hh : 100 ≤ c.H := h.time.log
  linarith
lemma logH : log c.H = 2400000 * log c.b.x := by
  rw [h.scale,Osc.Base.w,show (2400000:ℤ) = ↑(2400000:ℕ) from rfl,zpow_natCast,log_pow]
  norm_cast
lemma huge : 100000000000 ≤ log c.H := by linarith [h.logH,h.big]
lemma L_pos : 0 < log c.H := by linarith [h.huge]
lemma lp : log c.p ≤ 400 * log c.H := by
  have hp := log_le_log (Nat.cast_pos.mpr h.prime.pos) h.hi
  rw [log_pow] at hp
  norm_num at hp
  exact hp
lemma primes : (∑ l ∈ P c.p, (l:ℝ)⁻¹) ≤ log c.b.x / 2 := by
  have ht : 0 < log c.b.x / 4 := by linarith [h.big]
  have hp := prime_split h.prime.pos ht
  have hb : 2 * log c.p / (log c.b.x / 4) ≤ 7680000000 := by
    rw [div_le_iff₀ ht]
    linarith [h.lp,h.logH]
  linarith [h.big]

lemma density_low : c.b.x⁻¹ ≤ c.density := by
  have hl : -log c.b.x ≤ -2 * (∑ l ∈ P c.p, (l:ℝ)⁻¹) := by linarith [h.primes]
  have he := exp_le_exp.mpr hl
  rw [exp_neg,exp_log h.x_pos,mul_sum,exp_sum] at he
  exact he.trans (prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun _ hl => weight_density (memP.mp hl).1))

lemma price_le : price (P c.p) ≤ exp (4 * log c.H) := by
  rw [price,← exp_sum,← mul_sum, exp_le_exp]
  linarith [h.primes,h.logH,h.big]

lemma delta_pos : 0 < delta c := inv_pos.mpr (mul_pos (by norm_num) h.L_pos)
lemma delta_one : delta c ≤ 1 := by
  exact inv_le_one_of_one_le₀ (by linarith [h.huge] : 1 ≤ 4000*log c.H)

lemma ratio_le (hl : l ∈ P c.p) : ratio (delta c) l ≤ 4/3 * (l:ℝ)⁻¹ := by
  obtain ⟨ha,hb⟩ := memP.mp hl
  have hc := (log_le_log (Nat.cast_pos.mpr ha.pos) (Nat.cast_le.mpr hb)).trans h.lp
  have hd : delta c * log l ≤ 1/4 := by
    rw [delta,inv_mul_le_iff₀ (mul_pos (by norm_num : (0:ℝ) < 4000) h.L_pos)]
    linarith [h.L_pos]
  have he : exp (delta c * log l) ≤ 4/3 :=
    (exp_le_exp.mpr hd).trans ((exp_bound_div_one_sub_of_interval
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)).trans (by norm_num))
  exact mul_le_mul_of_nonneg_right he (by positivity)

lemma ratio_two (hl : l ∈ P c.p) : ratio (delta c) l ≤ 2/3 := by
  linarith [h.ratio_le hl,inv_small (memP.mp hl).1]

lemma ratio_sum (hl : l ∈ P c.p) : 1 + ratio (delta c) l ≤ exp (8*(l:ℝ)⁻¹) := by
  linarith [h.ratio_le hl,Real.add_one_le_exp (8*(l:ℝ)⁻¹),show 0 ≤ (l:ℝ)⁻¹ by positivity]

lemma ratio_gap (hl : l ∈ P c.p) :
    1 ≤ (1-ratio (delta c) l)*exp (8*(l:ℝ)⁻¹) := by
  have ha : 1/3 ≤ 1 - ratio (delta c) l := by linarith [h.ratio_two hl]
  have hb := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 8*(l:ℝ)⁻¹)
  have hc := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (8*(l:ℝ)⁻¹))
    (by linarith : 0 ≤ 1 - ratio (delta c) l)
  linarith [h.ratio_le hl,show 0 ≤ (l:ℝ)⁻¹ by positivity]
end Stage

lemma density_high (c : Case) : c.density ≤ 1 :=
  prod_le_one₀ (fun l hl => (exp_pos _).le.trans (weight_density (memP.mp hl).1))
    (fun _ _ => sub_le_self _ (by positivity))

end TriangleRv01.Sieve
end
