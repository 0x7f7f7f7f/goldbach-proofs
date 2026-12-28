import Conjectures.TriangleLogSaving.Rv01.CRowCosts

noncomputable section
namespace TriangleRv01.Low
open Osc Real Finset PrimeRows
open scoped Classical
variable {c : Case}

lemma density_half (h : c.Legal) : c.density ≤ 1/2 := by
  have h2 : 2 ∈ P c.p :=
    mem_prime.mpr ⟨Nat.prime_two,h.lo.trans h.next.le⟩
  have he : ∏ l ∈ (P c.p).erase 2, (1-(l:ℝ)⁻¹) ≤ 1 := by
    refine prod_le_one₀ ?_ (fun _ _ => sub_le_self _ (by positivity))
    intro l hl
    have hp := (mem_prime.mp (mem_erase.mp hl).2).1
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast hp.pos))
  rw [Case.density,← prod_erase_mul _ _ h2]
  push_cast
  linarith only [he]

def gain (c : Case) := Real.sqrt (10*c.b.x)

namespace Room
variable (d : Room c)
include d

lemma x_large : 10 ≤ c.b.x := by
  rw [d.link]
  exact (d.rich.num (by norm_num : (10:ℝ) ≤ 10^80)).trans (d.b.le (by decide))

lemma gain_le : gain c ≤ c.b.w 1 := by
  rw [gain,c.b.w1,Real.sqrt_le_iff]
  exact ⟨c.b.pos.le,by rw [sq];exact mul_le_mul_of_nonneg_right d.x_large c.b.pos.le⟩

lemma gain_ge : 1 ≤ gain c := by
  rw [gain,Real.le_sqrt (by norm_num) (by have := c.b.pos; positivity)]
  linarith only [d.x_large]

lemma debt_le : d.b.w 20 ≤ c.b.w 1 := by rw [c.b.w1,d.link];exact d.b.le (by decide)
lemma budget_le : d.b.w 1000 ≤ c.b.w 1 := by rw [c.b.w1,d.link];exact d.b.le (by decide)

end Room

namespace Setup
variable (e : Setup c)

def rate := e.mass*c.density
def scale := Real.sqrt ((2*e.rate)⁻¹)

lemma rate_ge (sv : c.SieveLaw) : c.b.x⁻¹ ≤ e.rate :=
  sv.densLo.trans (le_mul_of_one_le_left ((inv_pos.mpr c.b.pos).le.trans sv.densLo) e.one_mass)

lemma rate_pos (sv : c.SieveLaw) : 0 < e.rate :=
  (inv_pos.mpr c.b.pos).trans_le (e.rate_ge sv)

lemma rate_le (sv : c.SieveLaw) : e.rate ≤ 1 := by
  have hp := (inv_pos.mpr c.b.pos).le.trans sv.densLo
  exact (mul_le_mul e.mass_le (density_half e.legal) hp (by norm_num)).trans (by norm_num)

lemma scale_pos (sv : c.SieveLaw) : 0 < e.scale := by
  have := e.rate_pos sv
  unfold scale;positivity

lemma scale_eq (sv : c.SieveLaw) : e.scale ^ 2 = (2*e.rate)⁻¹ := by
  have := e.rate_pos sv
  rw [scale,Real.sq_sqrt (by positivity)]

lemma scale_rate (sv : c.SieveLaw) : e.scale ^ 2 * e.rate = 1/2 := by
  have := e.rate_pos sv
  rw [e.scale_eq sv]
  field_simp

lemma scale_ge (sv : c.SieveLaw) : 1 ≤ 2 * e.scale ^ 2 := by
  have he := e.scale_rate sv
  have hh := mul_le_of_le_one_right (sq_nonneg e.scale) (e.rate_le sv)
  linarith

lemma scale_le (sv : c.SieveLaw) : e.scale ≤ c.b.w 1 := by
  have hv := e.rate_pos sv
  have hx := c.b.pos
  rw [c.b.w1,scale,Real.sqrt_le_iff]
  refine ⟨hx.le,le_trans (b:=c.b.x) ?_ (by nlinarith only [c.b.large])⟩
  rw [inv_le_comm₀ (by positivity) hx]
  linarith only [e.rate_ge sv,hv]

end Setup
end TriangleRv01.Low
