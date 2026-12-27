import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup081

-- SPDX-License-Identifier: Apache-2.0

section
-- RateZoom
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


def blur (s : Zoom) := ⌈100/s.δ⌉₊
def edge (s : Zoom) (t : ℝ) := ⌊pwr (s.time t) (495/1000/2)⌋₊
def place (s : Zoom) (t : ℝ) := ⌊exp (s.time t)⌋₊
def width (s : Zoom) (t : ℝ) := ⌈s.width 2 t⌉₊

namespace Meter
variable (R : Meter l) (s : Zoom)
def zoom : Meter l := ⟨fun i => s.time (R.size i),s.limit.comp R.large⟩

lemma zoom_slope : (R.zoom s).Slope R.bulk.size (1+14*s.δ) := by
  apply (((R.zoom s).self.scale _).cast (mul_one _)).congr
  exact Eventually.of_forall fun i => s.clock (R.size i)

lemma zoom_back : R.bulk.Slope (R.zoom s).size (1/(1+14*s.δ)) := R.bulk.self.divConst _

lemma zoom_log : (R.zoom s).Slope R.logs.size 0 := (R.origin.lift R.age).shrink (R.zoom_slope s)

lemma zoom_mid : (R.zoom s).Slope R.mid.size 0 := R.age.shrink (R.zoom_slope s)

lemma pwr_zoom (a : ℝ) : (R.zoom s).Rate (fun i => pwr (s.time (R.size i)) a) (8*a) :=
  (((((R.zoom s).self.scale 8).right a).cast (by ring : 8*(1:ℝ)*a=8*a))).exp

lemma zoom_width (a : ℝ) : (R.zoom s).Rate (fun i => s.width a (R.size i)) (1+a*s.δ) :=
  (((R.zoom s).self.scale _).cast (mul_one _)).exp

lemma height : (R.zoom s).Rate (fun i => (s.H (R.size i):ℝ)) (1+10*s.δ) := by
  have := s.dp
  exact (R.zoom_width s _).ceil (by positivity)

lemma band : (R.zoom s).Rate (fun i => (s.B (R.size i):ℝ)) (1+11*s.δ) := by
  have := s.dp
  exact (R.zoom_width s _).ceil (by positivity)

lemma cutoff : (R.zoom s).Rate (fun i => (edge s (R.size i):ℝ)) (8*(495/1000/2)) :=
  (R.pwr_zoom s _).floor (by norm_num)

lemma main_scale : (R.zoom s).Rate (fun i => (scaleT (R.size i):ℝ)) (1+14*s.δ) :=
  (R.floor_scale.chain (R.zoom_slope s)).cast (one_mul _)

lemma place_low : (R.zoom s).Rate (fun i => (place s (R.size i):ℝ)) 1 := (R.zoom s).natural

lemma place_high : (R.zoom s).Rate (fun i => (width s (R.size i):ℝ)) (1+2*s.δ) := by
  have := s.dp
  exact (R.zoom_width s _).ceil (by positivity)

lemma grid_card {n : ι → ℕ} [∀ i, Fintype (Γ (n i))]
    (h : R.Rate (fun i => (n i:ℝ)) a) :
    R.Rate (fun i => (Fintype.card (Γ (n i)):ℝ)) (8*a) := by
  simpa only [torus_card,Nat.cast_pow,Nat.cast_ofNat] using h.pow 8

lemma fast_blur : (R.zoom s).Rate
    (fun i => decay (s.H (R.size i)) (s.B (R.size i)) (blur s)) (-(blur s:ℝ)*s.δ) := by
  exact (((R.height s).scale (by norm_num : 0 < (1024:ℝ))).div
    (R.band s) |>.pow (blur s)).cast (by ring)
end Meter

lemma blur_saves (s : Zoom) : 100 ≤ (blur s:ℝ)*s.δ :=
  (div_le_iff₀ s.dp).mp (Nat.le_ceil _)

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateQuotient
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


def order (a t : ℝ) := ⌈a*t^40/log t⌉₊
def radiator (a t : ℝ) := exp (log t/a)
def widthA (D : ℝ) := 10000*(D+1)

namespace Meter
variable {R S : Meter l} {k : ι → ℕ}

lemma Slope.balance (hf : R.Slope (fun i => (k i:ℝ)*S.size i) a)
    (hg : S.Rate g b) : R.Rate (fun i => g i ^ k i) (a*b) := by
  apply at_varying_power hg.pos
  apply (Tendsto.mul hf hg.slope).congr'
  filter_upwards [S.pos] with i hi
  rw [div_mul_div_comm, mul_assoc, mul_comm (S.size i), ← mul_assoc, mul_div_mul_right _ _ hi.ne']

lemma Slope.trim (hf : R.Slope (fun i => f i * S.size i) a) : R.Slope f 0 := by
  have h : Tendsto (fun i => (S.size i)⁻¹) l (𝓝 0) := S.large.inv_tendsto_atTop
  apply ((hf.mul h).cast (mul_zero _)).congr
  filter_upwards [S.pos] with i hi
  rw [mul_inv_cancel_right₀ hi.ne']

lemma Slope.ceiling_ratio (hs : R.Slope S.size 0) (ha : 0 < a) :
    R.Slope (fun i => (⌈a*R.size i/S.size i⌉₊:ℝ) * S.size i) a := by
  have hf := (R.self.scale a).cast (mul_one _)
  apply hf.squeeze ((hf.add hs).cast (add_zero _))
  filter_upwards [R.pos,S.pos] with i hr hp
  refine ⟨(div_le_iff₀ hp).mp (Nat.le_ceil _),?_⟩
  have hh := mul_le_mul_of_nonneg_right
    (Nat.ceil_lt_add_one (show 0 ≤ a * R.size i / S.size i by positivity)).le hp.le
  rw [add_mul,div_mul_cancel₀ _ hp.ne',one_mul] at hh
  exact hh

lemma Slope.by_clock (hf : R.Slope f a)
    (hg : Tendsto (fun i => g i / S.size i) l (𝓝 b)) {T : Meter l}
    (he : ∀ᶠ i in l, R.size i * S.size i = T.size i) :
    T.Slope (fun i => f i*g i) (a*b) := hf.product hg he

variable (R)

lemma tens : ∀ᶠ i in l, R.mid.size i * R.spread.size i = R.bulk.size i := by
  filter_upwards with i
  exact (pow_add (R.size i) 40 60).symm

lemma split_order (ha : 0 < a) :
    R.mid.Slope (fun i => (order a (R.size i):ℝ)*R.logs.size i) a :=
  by simpa only [order, mid, pow, logs] using (Slope.ceiling_ratio R.origin ha)

lemma amount (ha : 0 < a) : R.mid.Slope (fun i => (order a (R.size i):ℝ)) 0 :=
  (R.split_order ha).trim

lemma fuel (a : ℝ) : R.logs.Rate (fun i => radiator a (R.size i)) (1/a) :=
  (R.logs.self.divConst a).exp

lemma force (ha : 0 < a) :
    R.mid.Rate (fun i => radiator a (R.size i)^order a (R.size i)) 1 :=
  ((R.split_order ha).balance (R.fuel a)).cast (mul_div_cancel₀ _ ha.ne')

lemma heat (ha : 0 < a) :
    R.mid.Rate (fun i => (R.size i^20)^order a (R.size i)) (a*20) :=
  (R.split_order ha).balance (R.rise 20)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 500000 in
lemma slow_fee (ha : 0 < a) :
    R.bulk.Slope (fun i => (order a (R.size i):ℝ)*2^octave (R.size i)) 0 := by
  have hh : ∀ᶠ i in l, (2:ℝ)^octave (R.size i) ≤ 2*R.spread.size i := by
    filter_upwards [R.logs.pos,R.pos] with i hi hj
    have hp : 0 < log 2 := log_pos (by norm_num)
    change (2:ℝ)^octave (R.size i) ≤ 2*(R.size i)^60
    rw [← Real.exp_log (show (0:ℝ)<2^octave (R.size i) by positivity),log_pow]
    conv_rhs => rw [← Real.exp_log (show 0 < (2:ℝ) by norm_num),← Real.exp_log (pow_pos hj 60),← Real.exp_add,log_pow]
    rw [Real.exp_le_exp]
    unfold octave
    push_cast
    have hx : 0 ≤ 60*log (R.size i)/log 2 :=
      div_nonneg (mul_nonneg (by norm_num) hi.le) hp.le
    have hd := (div_mul_cancel₀ (60*log (R.size i)) hp.ne')
    linarith only [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one hx).le hp.le,hd]
  have hu := (R.amount ha).product (R.spread.self.scale 2) R.tens
  apply (R.bulk.const 0).squeeze (hu.cast (zero_mul _))
  filter_upwards [hh] with i hi using
    ⟨by positivity,mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)⟩
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateFee
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


namespace Meter
variable {R S : Meter l}

variable (R)

lemma shade_fee (ha : 0 < a) :
    R.bulk.Slope (fun i => shadeFee (sizeLog (R.size i)) (radiator a (R.size i))
      (octave (R.size i))) 0 := by
  have hp : 0 < 60/log 2 := div_pos (by norm_num) (log_pos (by norm_num))
  have ho := (R.oct.finite hp).double (R.logs.fixed zero_lt_one)
  have hg := ((R.book.scale (by norm_num : 0 < (2:ℝ))).div (R.fuel a)).add R.oct_bound
  apply (ho.grow' hg).vanish (R.rise 100) _ rfl
  push_cast
  exact max_lt (sub_lt_self _ (by positivity)) (by norm_num)

lemma whole_fee (ha : 0 < a) : R.bulk.Slope (fun i =>
    fee (sizeLog (R.size i)) (radiator a (R.size i)) (octave (R.size i))
      (order a (R.size i))) 0 :=
  ((R.shade_fee ha).add (R.slow_fee ha)).cast (zero_add _)

lemma free (s : Zoom) (C : ℝ) (ha : 0 < a) : (R.zoom s).Rate (fun i =>
    screenFee C (sizeLog (R.size i)) (radiator a (R.size i)) (octave (R.size i))
      (order a (R.size i))) 0 :=
  ((((R.whole_fee ha).shrink (R.zoom_slope s)).scale C).cast (mul_zero _)).exp

lemma screen_norm (s : Zoom) (ha : 0 < a) : ∀ᶠ i in l,
    exp ((order a (R.size i):ℝ)*(2:ℝ)^octave (R.size i)) < (place s (R.size i):ℝ)^8 :=
  ((R.slow_fee ha).shrink (R.zoom_slope s)).exp.lt ((R.place_low s).pow 8) (by norm_num)

lemma radiator_one (ha : 0 < a) : ∀ᶠ i in l, 1 ≤ radiator a (R.size i) :=
  (R.logs.fixed zero_lt_one).le (R.fuel a) (by positivity)

lemma setup_screen {n : ι → ℕ} (s : Zoom)
    (hn : R.bulk.Rate (fun i => (n i:ℝ)) 1) : ∀ᶠ i in l,
      geoConst K * place s (R.size i) ≤ width s (R.size i) ∧
      32*(width s (R.size i):ℝ) ≤ n i := by
  have hh := (R.place_low s).scale (geoConst_pos K)
  have hh' := (R.place_high s).scale (by norm_num : (0:ℝ)<32)
  exact (hh.le (R.place_high s) (by linarith [s.dp])).and
    (hh'.le (hn.chain (R.zoom_slope s)) (by linarith [s.dp]))

lemma tiny_heat :
    R.mid.Slope (fun i => 2*R.size i^20*log (sizeLog (R.size i))) 0 := by
  have h := R.book.slope.finite (by norm_num)
  have hh := ((R.rise 20).scale (by norm_num : (0:ℝ)<2)).grow h
  exact hh.vanish (R.rise 40) (by norm_num) rfl

end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateTrunc
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


def grant (t : ℝ) := 1/t^3000
def loss (t : ℝ) := 1/t^5000
def fudge (t : ℝ) := exp (-100*t^40)
def liftCost (t : ℝ) := exp (500*t^40)
def coarseCap (t : ℝ) := sizeLog t^64*17^groups t
def fineCap (t : ℝ) := Strip.limit (places t) (odds t) (sizeLog t)
def ink (D t : ℝ) := exp (D*stepK t)
def thinInk (D t : ℝ) := exp (D*stepH t)

lemma width_pos (hd : 0 < d) : 0 < widthA d := by unfold widthA; positivity

namespace Meter
variable (R : Meter l)
lemma loss_rate : R.logs.Rate (fun i => loss (R.size i)) (-5000) :=
  ((R.logs.fixed zero_lt_one).div (R.unit.pow 5000)).cast (by norm_num)

lemma loss_price : ∀ᶠ i in l, 100*(loss (R.size i)*R.size i^1000) ≤ grant (R.size i) :=
  ((R.loss_rate.mul (R.unit.pow 1000)).scale (by norm_num : 0 < (100:ℝ))).le R.bill (by norm_num)

lemma loss_tiny : ∀ᶠ i in l, 100*loss (R.size i) ≤ grant (R.size i) :=
  (R.loss_rate.scale (by norm_num : 0 < (100:ℝ))).le R.bill (by norm_num)

lemma fudge_rate : R.mid.Rate (fun i => fudge (R.size i)) (-100) :=
  ((R.mid.self.scale _).cast (mul_one _)).exp

lemma lift_rate : R.mid.Rate (fun i => liftCost (R.size i)) 500 :=
  ((R.mid.self.scale _).cast (mul_one _)).exp

lemma ink_rate (D : ℝ) : R.mid.Rate (fun i => ink D (R.size i)) (D*10000) :=
  (R.step_main.scale D).exp

lemma thin_rate (D : ℝ) : R.cut.Rate (fun i => thinInk D (R.size i)) D :=
  ((R.step_strip.scale D).cast (mul_one _)).exp

lemma trunc_error (hd : 0 < d) : ∀ᶠ i in l,
    2*(exp (2*(R.size i)^20*log (sizeLog (R.size i)))/
      ((R.size i)^20)^order (widthA d) (R.size i))*
    (coarseCap (R.size i) * ink d (R.size i)^2) ≤ loss (R.size i) := by
  have ht := (R.tiny_heat.exp.div (R.heat (width_pos hd))).scale (by norm_num : (0:ℝ)<2)
  apply (ht.mul (R.main_load.mul ((R.ink_rate d).pow 2))).le (R.loss_rate.lift R.origin)
  unfold widthA
  push_cast
  linarith only [log_seventeen,hd]

lemma feasible (ha : 0 < a) : ∀ᶠ i in l,
    (coarseCap (R.size i) * radiator a (R.size i)^order a (R.size i))^2 ≤
      liftCost (R.size i)*fudge (R.size i) := by
  apply ((R.main_load.mul (R.force ha)).pow 2).le (R.lift_rate.mul R.fudge_rate)
  push_cast
  linarith only [log_seventeen]

lemma cut_fudge (hd : 0 < d) : ∀ᶠ i in l,
    (fudge (R.size i)/2+fudge (R.size i))*(d^2+d^2) ≤ loss (R.size i) := by
  have hp := R.fudge_rate.shrink (R.mid.fixed (by norm_num : (0:ℝ)<2))
  exact ((hp.double R.fudge_rate).right (show 0 < d^2+d^2 by positivity)).le
    (R.loss_rate.lift R.origin) (by norm_num)

lemma cut_lift (hd : 0 < d) : ∀ᶠ i in l,
    liftCost (R.size i)*((d*(1/4:ℝ)^stepK (R.size i))^2+
      (d*(1/4:ℝ)^stepK (R.size i))^2) ≤ loss (R.size i) := by
  have hp := (R.error_K.scale hd).pow 2
  apply (R.lift_rate.mul (hp.double hp)).le (R.loss_rate.lift R.origin)
  push_cast
  linarith only [log_cut]
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateZones
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


lemma log_bound {Q : ℕ} (hy : 0 ≤ a) (h : (Q:ℝ) ≤ exp a) :
    (Nat.log 2 Q:ℝ) ≤ 2*a := by
  by_cases hn : Q = 0
  · simp [hn,hy]
  have ht : (2:ℝ)^Nat.log 2 Q ≤ Q := by exact_mod_cast Nat.pow_log_le_self 2 hn
  have hh := log_le_log (by positivity) (ht.trans h)
  rw [log_pow,log_exp] at hh
  have hp := Meter.log_four
  rw [show (4:ℝ) = 2^2 by norm_num,log_pow] at hp
  push_cast at hp
  linarith only [hh,mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 Q))]

lemma ceiling_squared (s : Zoom) (t : ℝ) : pwr (s.time t) 1 ^ 2 ≤ exp (sizeLog t) := by
  rw [pwr,← exp_nat_mul,exp_le_exp,sizeLog,← s.clock]
  push_cast
  nlinarith [s.tp t,s.dp]

lemma zones_direct (s : Zoom) (t : ℝ) {Q : ℕ} (hq : (Q:ℝ) ≤ pwr (s.time t) 1) :
    (Q:ℝ)^2 ≤ exp (sizeLog t) ∧ (depths Q:ℝ) ≤ 2*sizeLog t+2 ∧
      (Nat.log 2 Q:ℝ)+1 ≤ 2*sizeLog t+2 := by
  have hQ := (pow_le_pow_left₀ (Nat.cast_nonneg _) hq 2).trans (ceiling_squared s t)
  have hL : 0 ≤ sizeLog t := by unfold sizeLog; positivity
  have hz := log_bound (Q:=Q^2) hL (by rw [Nat.cast_pow]; exact hQ)
  have hu : (Q:ℝ) ≤ exp (sizeLog t) := by
    refine hq.trans (exp_le_exp.mpr ?_)
    rw [sizeLog,← s.clock]
    nlinarith [s.tp t,s.dp]
  refine ⟨hQ,?_,by linarith only [log_bound hL hu]⟩
  simpa only [depths,Nat.cast_add,Nat.cast_ofNat] using add_le_add_left hz 2

namespace Meter
variable (R : Meter l) (s : Zoom)

lemma zones_rate : (R.zoom s).Rate (fun i => 2*sizeLog (R.size i)+2) 0 :=
  ((tiny_log R (R.zoom_log s)).scale (by norm_num : (0:ℝ)<2)).double
    ((R.zoom s).fixed (by norm_num))

lemma zone_limit : ∀ᶠ i in l, 2*sizeLog (R.size i)+2 ≤ pwr (s.time (R.size i)) s.β :=
  (R.zones_rate s).le (R.pwr_zoom s s.β) (by have := s.pos; positivity)

lemma atoms_limit : ∀ᶠ i in l, (3:ℝ)^groups (R.size i) ≤ pwr (s.time (R.size i)) s.β :=
  ((Rate.powers (by norm_num : (0:ℝ)<3) R.main_j).lift (R.zoom_mid s)).le
    (R.pwr_zoom s s.β) (by have := s.pos; positivity)

lemma log_limit : ∀ᶠ i in l, sizeLog (R.size i)^32 ≤ pwr (s.time (R.size i)) s.β :=
  ((tiny_log R (R.zoom_log s)).power 32).le (R.pwr_zoom s s.β) (by have := s.pos; positivity)

lemma volume_level {n : ι → ℕ} (h : R.bulk.Rate (fun i => (n i:ℝ)) 1) :
    ∀ᶠ i in l, s.width 12 (R.size i) ≤ n i ∧ (n i:ℝ) ≤ s.width 16 (R.size i) := by
  have hn := h.chain (R.zoom_slope s)
  exact ((R.zoom_width s 12).le hn (by linarith [s.dp])).and
    (hn.le (R.zoom_width s 16) (by linarith [s.dp]))
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateMist
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}


def outlay (_s : Zoom) (C A t : ℝ) :=
  screenFee C (sizeLog t) (radiator A t) (octave t) (order A t)

def fog (s : Zoom) (t : ℝ) :=
  pwr (s.time t) 1 ^ 2 * sizeLog t^32 * decay (s.H t) (s.B t) (blur s) * s.width 16 t ^ 8

def overhang (s : Zoom) (C A t : ℝ) :=
  outlay s C A t * ((2*sizeLog t+2) *
    (sizeLog t^32 * 16^groups t * (2*pwr (s.time t) (-s.β)+fog s t)))

lemma fog_bound {n Q : ℕ} [Fintype (Γ n)] (s : Zoom) (t : ℝ)
    (hn : (n:ℝ) ≤ s.width 16 t) (hq : (Q:ℝ) ≤ pwr (s.time t) 1) :
    mist n (s.H t) (s.B t) (blur s) Q (sizeLog t) ≤ fog s t := by
  unfold mist fog
  rw [torus_card,Nat.cast_pow]
  have hp := s.positive 16 t
  have hm : 0 ≤ decay (s.H t) (s.B t) (blur s) := by unfold decay; positivity
  gcongr

lemma over_bound {n Q : ℕ} [Fintype (Γ n)] (s : Zoom) (C A t : ℝ)
    (hn : (n:ℝ) ≤ s.width 16 t) (hq : (Q:ℝ) ≤ pwr (s.time t) 1) :
    spectralError n (s.H t) (s.B t) (blur s) Q (groups t) (sizeLog t)
      (outlay s C A t) (pwr (s.time t) (-s.β)) ≤ overhang s C A t := by
  have hz := (zones_direct s t hq).2.2
  have hf := fog_bound s t hn hq
  have ho : 0 ≤ outlay s C A t := (exp_pos _).le
  have hp := (pwr_pos (s.time t) (-s.β)).le
  have h₁ := mist_nn n (s.H t) (s.B t) (blur s) Q (sizeLog t)
  have h₂ := h₁.trans hf
  unfold spectralError totalFee octaveFee overhang
  have hl : 0 ≤ sizeLog t := by unfold sizeLog; positivity
  have hn₁ : 0 ≤ (Nat.log 2 Q:ℝ)+1 := by positivity
  exact mul_le_mul_of_nonneg_left (mul_le_mul hz (mul_le_mul_of_nonneg_left
    (add_le_add_right hf _) (by positivity)) (by positivity) (hn₁.trans hz)) ho

namespace Meter
variable (R : Meter l) (s : Zoom)

lemma fog_rate : (R.zoom s).Rate (fun i => fog s (R.size i))
    (2*(8*1)+(-(blur s:ℝ)*s.δ)+8*(1+16*s.δ)) := by
  have h := ((R.pwr_zoom s 1).pow 2).grow ((tiny_log R (R.zoom_log s)).power 32)
  exact ((h.mul (R.fast_blur s)).mul ((R.zoom_width s 16).pow 8)).cast (by push_cast; rfl)

lemma limit_out (C : ℝ) (ha : 0 < a) :
    ∀ᶠ i in l, overhang s C a (R.size i) ≤ fudge (R.size i) := by
  have hm := ((R.pwr_zoom s (-s.β)).scale (by norm_num : (0:ℝ)<2)).add (R.fog_rate s)
  have hj := (Rate.powers (by norm_num : (0:ℝ)<16) R.main_j).lift (R.zoom_mid s)
  have hu := ((tiny_log R (R.zoom_log s)).power 32).grow hj
  have hx := (R.free s C ha).grow' ((R.zones_rate s).grow' (hu.grow' hm))
  apply hx.le (R.fudge_rate.lift (R.zoom_mid s))
  apply max_lt
  · linarith only [s.pos]
  linarith only [blur_saves s,s.dt]
end Meter

end
end Sixteen.Front.Bridge.Rates

end
