import Conjectures.TriangleLogSaving.Rv01.CSlope
import Conjectures.TriangleLogSaving.Rv01.CBench

noncomputable section
namespace TriangleRv01.Low
open Osc
variable {c : Case} {d : Room c}

structure Stock (d : Room c) : Prop extends Large d where
  fund : Fund c.b
  lower : Fund d.b
  rem : rem_wide.choose ≤ c.b.w 1
  khin : kh 32 ≤ c.b.w 1

lemma stock (m : ℕ) :
    EventuallyFor fun c => ∃ d : Room c, Stock d ∧ cost m ≤ Real.log d.b.x := by
  obtain ⟨A,hA⟩ := fund_bound 1
  intro Q hQ
  obtain ⟨N,hN⟩ := room (max (max (Many.guardCost Q) (Many.speedCost Q))
    (max (max A (kh 32)) (cost m))) Q hQ
  refine ⟨N,fun c hc he hk => ?_⟩
  obtain ⟨d,hd⟩ := hN _ hc he hk
  obtain ⟨hd,hz⟩ := max_le_iff.mp hd
  obtain ⟨hz,hm⟩ := max_le_iff.mp hz
  have hh := (Real.log_le_sub_one_of_pos d.b.pos).trans (sub_le_self _ zero_le_one)
  have h := hd.trans hh
  rw [← d.b.w1,← he] at h
  obtain ⟨ha,ht⟩ := max_le_iff.mp (hz.trans hh)
  have hy : d.b.x ≤ c.b.x := by rw [d.link,← d.b.w1];exact d.b.le (by decide)
  have hx := hA _ (ha.trans hy)
  exact ⟨d,⟨⟨(max_le_iff.mp h).1,(max_le_iff.mp h).2⟩,hx.1,(hA _ ha).1,hx.2.1,
    (ht.trans hy).trans_eq c.b.w1.symm⟩,hm⟩

namespace Stock
variable (h : Stock d)
include h

lemma remainder (z : ℂ) (hz : Close c.K z) (k : Bool) :
    ‖small c.K c.H z k‖ ≤ c.b.w (-5000000000000) :=
  h.fund.toRich.rem_rate (Nat.cast_pos.mpr d.K_pos) d.legal.scale h.rem _ hz _

lemma cost_gain : countCost (gain c) ≤ c.b.w 1 := by
  have hg := d.gain_ge
  have hx : gain c ≤ d.b.w 2400000 := by
    rw [← d.link,← c.b.w1]
    exact d.gain_le
  have hl := (Real.log_le_log (zero_lt_one.trans_le hg) hx).trans
    (d.rich.log_cap (by decide))
  have hp : Real.log (gain c) + 1 ≤ d.b.w 1 := by linarith only [hl,d.b.w2]
  have hq := d.b.mul_le (d.rich.num (by norm_num : (4:ℝ)*10000^2 ≤ 10^80)) hp
    (by have := Real.log_nonneg hg;positivity) (k := 2) le_rfl
  have hu := d.b.add_le (d.b.add_le (d.rich.num (by norm_num : (10000:ℝ) ≤ 10^80))
    hq (k := 3) (by decide) le_rfl)
    (d.rich.num (by norm_num : (3072:ℝ)*10000^3 ≤ 10^80)) (k := 4) le_rfl (by decide)
  rw [countCost,div_eq_mul_inv,c.b.w1,d.link]
  exact d.b.mul_le (d.b.mul_le hu h.lower.area (zero_le_one.trans planeCost_one) (k := 5) le_rfl)
    h.lower.invmass (inv_nonneg.mpr mass_pos.le) (by decide)

lemma reserve (e : Setup c) (sv : c.SieveLaw) : Rising.Reserve (e.grid d sv) c.b where
  rate := c.b.ge (by decide)
  count := by
    change countCost (gain c * 1) ≤ _
    rw [mul_one]
    exact h.cost_gain
  khin := h.khin
  large := (c.b.le (by decide)).trans
    (h.fund.toRich.maximal (Nat.cast_pos.mpr d.K_pos) d.legal.scale)

end Stock
end TriangleRv01.Low
