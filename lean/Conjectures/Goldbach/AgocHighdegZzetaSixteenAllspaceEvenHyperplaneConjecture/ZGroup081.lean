import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup080

-- SPDX-License-Identifier: Apache-2.0

section
-- RateTable
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


namespace Meter
variable {R S : Meter l}

abbrev bulk (R : Meter l) := R.pow 100
abbrev mid (R : Meter l) := R.pow 40
abbrev spread (R : Meter l) := R.pow 60
abbrev part (R : Meter l) := R.logs.pow 7
abbrev cut (R : Meter l) := R.logs.pow 5
abbrev trim (R : Meter l) := R.logs.pow 40

lemma natural (R : Meter l) : R.Rate (fun i => (⌊exp (R.size i)⌋₊:ℝ)) 1 :=
  R.self.exp.floor zero_lt_one

lemma floor_scale (R : Meter l) : R.bulk.Rate (fun i => (scaleT (R.size i):ℝ)) 1 :=
  R.bulk.natural

lemma shell (R : Meter l) : R.bulk.Rate (fun i => (shellX (scaleT (R.size i)):ℝ)) 8 := by
  simp only [shellX,Nat.cast_pow,Nat.cast_mul,Nat.cast_ofNat]
  exact (((R.bulk.fixed (show 0 < (8:ℝ) by norm_num)).mul R.floor_scale).pow 8).cast (by norm_num)

lemma selection (R : Meter l) : R.bulk.Slope (fun i => selLog (R.size i)) 8 :=
  R.shell.slope

lemma bulk_log (R : Meter l) : R.bulk.Slope (fun i => sizeLog (R.size i)) 16 :=
  (R.bulk.self.scale 16).cast (by norm_num)

lemma depth_rate (R : Meter l) (r : Margin) (ha : 0 < a) :
    R.bulk.Rate (fun i => (Synthesis.depth r a (R.size i):ℝ)) (8*a*(1/2-4*r.u)) := by
  have hr : 0 < 1/4-2*r.u := by linarith only [r.small]
  exact (((R.selection.scale (2*a)).right (1/4-2*r.u)).exp.floor
    (by positivity)).cast (by ring)

lemma age (R : Meter l) : R.bulk.Slope R.mid.size 0 := R.step (by decide : 40 < 100)

lemma age' (R : Meter l) : R.bulk.Slope R.spread.size 0 := R.step (by decide : 60 < 100)

lemma since (R : Meter l) : R.mid.Slope R.part.size 0 :=
  (R.drop 7).lift (R.base 40 (by decide))

lemma range (R : Meter l) : R.spread.Slope R.mid.size 0 := R.step (by decide : 40 < 60)

lemma thin (R : Meter l) : R.part.Slope R.cut.size 0 :=
  R.logs.step (by decide : 5 < 7)

lemma small (R : Meter l) : R.trim.Slope R.part.size 0 :=
  R.logs.step (by decide : 7 < 40)

lemma begin (R : Meter l) : R.trim.Slope R.logs.size 0 := R.logs.base 40 (by decide)

lemma start (R : Meter l) : R.cut.Slope R.logs.size 0 := R.logs.base 5 (by decide)

lemma origin (R : Meter l) : R.mid.Slope R.logs.size 0 := R.slower.lift (R.base 40 (by decide))

lemma book (R : Meter l) : R.logs.Rate (fun i => sizeLog (R.size i)) 100 :=
  ((R.logs.fixed (show 0 < (16:ℝ) by norm_num)).mul (R.rise 100)).cast (zero_add _)

lemma tiny_log (R : Meter l) (h : S.Slope R.logs.size 0) :
    S.Rate (fun i => sizeLog (R.size i)) 0 := R.book.lift h

lemma Rate.scale (hf : R.Rate f a) (hb : 0 < b) : R.Rate (fun i => b*f i) a :=
  ((R.fixed hb).mul hf).cast (zero_add _)

lemma Rate.right (hf : R.Rate f a) (hb : 0 < b) : R.Rate (fun i => f i*b) a :=
  (hf.mul (R.fixed hb)).cast (add_zero _)

lemma Rate.power (hf : R.Rate f 0) (k : ℕ) : R.Rate (fun i => f i ^ k) 0 :=
  (hf.pow k).cast (mul_zero _)

lemma Rate.grow (hf : R.Rate f a) (hg : R.Rate g 0) : R.Rate (fun i => f i*g i) a :=
  (hf.mul hg).cast (add_zero _)

lemma Rate.shrink (hf : R.Rate f a) (hg : R.Rate g 0) : R.Rate (fun i => f i/g i) a :=
  (hf.div hg).cast (sub_zero _)

lemma Rate.grow' (hf : R.Rate f 0) (hg : R.Rate g a) : R.Rate (fun i => f i*g i) a :=
  (hf.mul hg).cast (zero_add _)

lemma Rate.shrink' (hf : R.Rate f 0) (hg : R.Rate g a) : R.Rate (fun i => f i/g i) (-a) :=
  (hf.div hg).cast (zero_sub _)

end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateSchedule
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


def groups (t : ℝ) := ⌈32*t^40⌉₊
def places (t : ℝ) := ⌈100*t^100⌉₊
def stepH (t : ℝ) := ⌈(log t)^5⌉₊
def stepK (t : ℝ) := ⌈10000*t^40⌉₊
def octave (t : ℝ) := ⌈60*log t/log 2⌉₊
def odds (t : ℝ) := 2*⌈(log t)^2⌉₊
def lower (t : ℝ) := ⌊exp ((log t)^40)⌋₊
def upper (t : ℝ) := ⌊exp (t^60)⌋₊
def passage (Y : ℕ) (t : ℝ) : Page := ⟨Y,lower t,upper t,odds t,t⟩

namespace Meter
variable (R : Meter l)
lemma units (x : ℝ) (hx : 0 < x) :
    R.Slope (fun i => (⌈x*R.size i⌉₊:ℝ)) x :=
  ((R.self.scale x).ceil (R.pos.mono fun _ h => (mul_pos hx h).le)).cast (mul_one _)

lemma main_j : R.mid.Slope (fun i => (groups (R.size i):ℝ)) 32 :=
  R.mid.units _ (by norm_num)

lemma strip_j : R.bulk.Slope (fun i => (places (R.size i):ℝ)) 100 :=
  R.bulk.units _ (by norm_num)

lemma step_main : R.mid.Slope (fun i => (stepK (R.size i):ℝ)) 10000 :=
  R.mid.units _ (by norm_num)

lemma step_strip : R.cut.Slope (fun i => (stepH (R.size i):ℝ)) 1 :=
  R.cut.self.ceil (R.cut.pos.mono fun _ p => p.le)

lemma order_strip : (R.logs.pow 2).Slope (fun i => (odds (R.size i):ℝ)) 2 := by
  simp only [odds,Nat.cast_mul,Nat.cast_ofNat]
  let h := (R.logs.pow 2)
  exact ((h.self.ceil (h.pos.mono fun _ p => p.le)).scale 2).cast (mul_one _)

lemma lower_rate : R.trim.Rate (fun i => (lower (R.size i):ℝ)) 1 := R.trim.natural

lemma upper_rate : R.spread.Rate (fun i => (upper (R.size i):ℝ)) 1 := R.spread.natural

lemma oct : R.logs.Slope (fun i => (octave (R.size i):ℝ)) (60/log 2) := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  exact (((R.logs.self.scale 60).divConst (log 2)).ceil
    (R.logs.pos.mono fun _ h => by positivity)).cast (by ring)

lemma oct_bound : R.logs.Rate (fun i => (2:ℝ)^octave (R.size i)) 60 := by
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  exact (Rate.powers (by norm_num : (0:ℝ) < 2) R.oct).cast (mul_div_cancel₀ 60 hp.ne')

lemma oct_large : ∀ᶠ i in l, (upper (R.size i):ℝ) ≤ exp (2^octave (R.size i)) := by
  filter_upwards [R.pos] with i hi
  apply (Nat.floor_le (exp_pos _).le).trans
  apply exp_le_exp.mpr
  rw [← log_le_log_iff (pow_pos hi 60) (by positivity),log_pow,log_pow]
  push_cast
  exact (div_le_iff₀ (log_pos (by norm_num : (1:ℝ)<2))).mp (Nat.le_ceil _)

lemma oct_small : ∀ᶠ i in l, (2:ℝ)^octave (R.size i) ≤ sizeLog (R.size i) :=
  R.oct_bound.le R.book (by norm_num)

lemma j_enough : ∀ᶠ i in l, exp (sizeLog (R.size i)) ≤ (upper (R.size i):ℝ)^groups (R.size i) := by
  have h : R.bulk.Rate (fun i => (upper (R.size i):ℝ)^groups (R.size i)) (32*1) := by
    apply at_varying_power R.upper_rate.pos
    apply (Tendsto.mul R.main_j R.upper_rate.slope).congr'
    filter_upwards with i
    change _ / (R.size i)^40 * (_ / (R.size i)^60) = _ / (R.size i)^100
    rw [div_mul_div_comm,← pow_add]
  exact R.bulk_log.exp.le h (by norm_num)

lemma j_simple : ∀ᶠ i in l, exp (sizeLog (R.size i)) ≤ (2:ℝ)^places (R.size i) := by
  apply R.bulk_log.exp.le (Rate.powers (by norm_num : (0:ℝ) < 2) R.strip_j)
  have h : (1:ℝ) < log 4 := by rw [lt_log_iff_exp_lt (by norm_num)]; linarith [exp_one_lt_d9]
  rw [show (4:ℝ)=2^2 by norm_num,log_pow] at h
  push_cast at h
  linarith
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateCut
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


namespace Meter
variable {R S : Meter l}

lemma log_four : (1:ℝ) < log 4 := by
  rw [lt_log_iff_exp_lt (by norm_num)]
  linarith [exp_one_lt_d9]

lemma log_seventeen : log 17 < 3 := by
  rw [log_lt_iff_lt_exp (by norm_num)]
  have h : (27:ℝ)/10 < exp 1 := by linarith [exp_one_gt_d9]
  have hh := pow_lt_pow_left₀ h (by norm_num) (by decide : 3 ≠ 0)
  rw [← exp_nat_mul] at hh
  norm_num at hh
  linarith

lemma log_cut : log (1/4) < -1 := by rw [one_div,log_inv]; linarith [log_four]

variable (R)

lemma error_K : R.mid.Rate (fun i => (1/4:ℝ)^stepK (R.size i)) (log (1/4)*10000) :=
  Rate.powers (by norm_num) R.step_main

lemma error_H : R.cut.Rate (fun i => (1/4:ℝ)^stepH (R.size i)) (log (1/4)) :=
  (Rate.powers (by norm_num : 0 < (1/4:ℝ)) R.step_strip).cast (mul_one _)

lemma bonus_H : ∀ᶠ i in l, (1/4:ℝ)^stepH (R.size i) ≤ 1/R.size i :=
  R.error_H.le ((R.cut.fixed zero_lt_one).div (R.unit.lift R.start)) (by linarith [log_cut])

lemma ordered : ∀ᶠ i in l, stepH (R.size i) ≤ stepK (R.size i) := by
  have h := (R.step_strip.lift (R.thin.lift R.since)).lt R.step_main (by norm_num)
  filter_upwards [h] with i hi
  exact_mod_cast hi.le

lemma starting : ∀ᶠ i in l, 1 ≤ stepH (R.size i) := by
  filter_upwards [(R.step_strip.big zero_lt_one).eventually (eventually_ge_atTop 1)] with i hi
  exact_mod_cast hi

lemma tip (d : ℝ) : Tendsto (fun i => noise d (stepH (R.size i)) +
    2*(1/4:ℝ)^stepH (R.size i)) l (𝓝 0) := by
  have h₁ := tendsto_const_nhds (x := toll d) |>.div_atTop
    (Real.tendsto_sqrt_atTop.comp (R.step_strip.big zero_lt_one))
  have h₂ := (R.error_H.small (by linarith [log_cut])).const_mul 2
  simpa only [mul_zero,add_zero,Function.comp_def,noise] using h₁.add h₂

lemma gauges {n : ℕ} (hn : precise n d) (hd : 0 < d) (ha : 0 < a) :
    ∀ᶠ i in l, ∃ s : Gauge, s.n = n ∧ s.t = R.size i ∧ s.d = d ∧ s.H = stepH (R.size i) ∧
      s.K = stepK (R.size i) ∧ s.slack ≤ a := by
  filter_upwards [R.ordered,R.starting,R.bonus_H,(R.tip d).eventually (gt_mem_nhds ha)] with
    i h₁ h₂ h₃ h₄
  exact ⟨⟨n,R.size i,d,_,_,hd,hn,h₁,h₂,h₃⟩,rfl,rfl,rfl,rfl,rfl,h₄.le⟩

lemma main_load : R.mid.Rate
    (fun i => sizeLog (R.size i)^64 * 17^groups (R.size i)) (log 17*32) :=
  ((tiny_log R R.origin).power _).grow' (Rate.powers (by norm_num) R.main_j)

end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateLayer
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


namespace Meter
variable {R S : Meter l}

lemma Slope.mass (hf : R.Slope f a) (ha : 0 < a) :
    R.logs.Rate f 1 := by
  have ha₀ : 0 < a/2 := by positivity
  apply Rate.squeeze (R.unit.scale ha₀) (R.unit.scale (show 0 < a+1 by positivity))
  have ho := (R.self.scale (a/2)).lt hf (by linarith)
  have hu := hf.lt (R.self.scale (a+1)) (by linarith)
  exact (ho.and hu).mono fun _ h => ⟨h.1.le,h.2.le⟩

lemma Slope.finite (hf : R.Slope f a) (ha : 0 < a) : R.Rate f 0 :=
  (hf.mass ha).lift R.slower

lemma Slope.compare {x : ℝ} (hf : R.Slope f a) (ha : 0 < a)
    (hg : S.Rate R.size x) : S.Rate f x := by
  have ha₀ : 0 < a/2 := by positivity
  apply Rate.squeeze (hg.scale ha₀) (hg.scale (show 0 < a+1 by positivity))
  have ho := (R.self.scale (a/2)).lt hf (by linarith)
  have hu := hf.lt (R.self.scale (a+1)) (by linarith)
  exact (ho.and hu).mono fun _ h => ⟨h.1.le,h.2.le⟩

lemma Slope.product (hf : R.Slope f a) (hg : S.Slope g b) {T : Meter l}
    (he : ∀ᶠ i in l, R.size i * S.size i = T.size i) :
    T.Slope (fun i => f i * g i) (a*b) := by
  apply (Tendsto.mul hf hg).congr'
  filter_upwards [he] with i hi
  rw [div_mul_div_comm,hi]

lemma cost_strip (R : Meter l) :
    R.cut.Rate (fun i => (1+(places (R.size i):ℝ))^odds (R.size i)) 0 := by
  have h := R.strip_j.compare (by norm_num) (R.rise 100)
  have e := ((R.logs.fixed zero_lt_one).add h).cast (show max (0:ℝ) 100 = 100 by norm_num)
  apply at_varying_power e.pos
  have h₁ : (R.logs.pow 3).Slope
      (fun i => (odds (R.size i):ℝ)*log (1+(places (R.size i):ℝ))) (2*100) := by
    apply R.order_strip.product e.slope
    filter_upwards with i
    change _^2 * _ = _^3
    ring
  exact h₁.lift (R.logs.step (by decide : 3 < 5))

lemma strip_load (R : Meter l) : R.cut.Rate
    (fun i => Strip.limit (places (R.size i)) (odds (R.size i)) (sizeLog (R.size i))) 0 :=
  R.cost_strip.double ((tiny_log R R.start).power 6)

lemma discount (R : Meter l) : R.logs.Rate (fun i => 1/R.size i^2000) (-2000) :=
  ((R.logs.fixed zero_lt_one).div (R.unit.pow 2000)).cast (by norm_num)

lemma bill (R : Meter l) : R.logs.Rate (fun i => 1/R.size i^3000) (-3000) :=
  ((R.logs.fixed zero_lt_one).div (R.unit.pow 3000)).cast (by norm_num)

lemma recover_main (R : Meter l) (h : 0 < a) :
    ∀ᶠ i in l, 4*(sizeLog (R.size i)^64*17^groups (R.size i))*a^2*
      (1/4:ℝ)^stepK (R.size i) ≤ 1/R.size i^3000 := by
  apply (((R.main_load.scale (by norm_num : 0 < (4:ℝ))).right
    (show 0 < a^2 by positivity)).mul R.error_K).le (R.bill.lift R.origin)
  linarith [log_seventeen,log_cut]

lemma recover_strip (R : Meter l) (h : 0 < a) :
    ∀ᶠ i in l, 4*Strip.limit (places (R.size i)) (odds (R.size i)) (sizeLog (R.size i))*a^2*
      (1/4:ℝ)^stepH (R.size i) ≤ 1/R.size i^3000 := by
  apply (((R.strip_load.scale (by norm_num : 0 < (4:ℝ))).right
    (show 0 < a^2 by positivity)).mul R.error_H).le (R.bill.lift R.start)
  linarith [log_cut]

lemma buy (R : Meter l) : ∀ᶠ i in l, 100*(1/R.size i^3000) ≤ 1/R.size i^2000 :=
  (R.bill.scale (by norm_num : 0 < (100:ℝ))).le R.discount (by norm_num)

end Meter

end
end Sixteen.Front.Bridge.Rates

end
