import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup084

-- SPDX-License-Identifier: Apache-2.0

section
-- LocalRatio
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


namespace Meter
variable {R S T : Meter l}

variable (R)

lemma tail_rate (b : Bool) (ha : 0 < a) (j k : ℕ) (x : ℝ) :
    (R.right b).Upper (fun i => (Fintype.card (VGrid b (R.size i)):ℝ)^k *
      (sizeLog (R.size i)^walkPower j * strongGap (sizeLog (R.size i)) j
        (length b (R.size i)) (repeatAt b (R.size i)) (pulse a (R.size i))
        (divisor b (R.size i)))) x := by
  have hh := (R.cost_power b (walkPower j)).upper.grow'
    (R.small_gap b ha j (x-k*8))
  exact (((R.hi_card b).pow k).upper.mul hh).cast (by ring)

lemma moment_rate (b : Bool) (ha : 0 < a) (e : ℕ) (r : ℝ) :
    (R.right b).Upper (fun i => momentPrice (Fintype.card (VGrid b (R.size i)))
      (rankCost r (rightSize b (R.size i))) (sizeLog (R.size i)) e
      (length b (R.size i)) (repeatAt b (R.size i)) (pulse a (R.size i))
      (divisor b (R.size i))) (advantage e r) :=
  (R.iid_rate b e r).upper.double (R.tail_rate b ha _ _ _)

lemma comparison_rate (b : Bool) (ha : 0 < a) (r : ℝ) :
    (R.right b).Upper (fun i => Beside.price (Fintype.card (VGrid b (R.size i)))
      (rankCost r (rightSize b (R.size i))) (sizeLog (R.size i))
      (length b (R.size i)) (repeatAt b (R.size i)) (pulse a (R.size i))
      (divisor b (R.size i))) (advantage 1 r) :=
  (R.flat_rate b r).upper.double (R.tail_rate b ha 2 4 _)

lemma ratio_rate (b : Bool) (ha : 0 < a) (e : ℕ) (r : ℝ) :
    (R.right b).Upper (fun i => Project.ratio (Fintype.card (VGrid b (R.size i)))
      (Fintype.card (EGrid b (R.size i))) (rankCost r (rightSize b (R.size i)))
      (sizeLog (R.size i)) e (length b (R.size i)) (repeatAt b (R.size i))
      (pulse a (R.size i)) (divisor b (R.size i)) (pivotTime b (R.size i))) (advantage e r) := by
  have hp := ((R.left b).exp_rate (-16)).lift (R.first_last b)
  exact (((R.lo_free b).power 2).upper.grow' (R.moment_rate b ha e r)).shrink (hp.power _)

lemma places_rate : R.logs.Rate (fun i => (places (R.size i):ℝ)) 100 :=
  R.strip_j.compare (by norm_num) (R.rise 100)

lemma combined_size (b : Bool) : (R.right b).Rate
    (fun i => (Fintype.card (VGrid b (R.size i) × EGrid b (R.size i)):ℝ)) 8 := by
  simp only [Fintype.card_prod,Nat.cast_mul]
  exact (R.hi_card b).grow (R.lo_free b)

lemma tiny_discard (b : Bool) {A : ι → Type} [∀ i, Fintype (A i)]
    (h : (R.right b).Rate (fun i => (Fintype.card (VGrid b (R.size i) × A i):ℝ)) 8)
    (x : ℝ) :
    (R.right b).Upper (fun i => discarded (VGrid b (R.size i)) (A i) (places (R.size i))
      (divisor b (R.size i))) x := by
  have hh := ((h.pow 2).scale (by norm_num : (0:ℝ)<48)).grow (R.places_rate.lift (R.log_right b))
  exact (hh.upper.mul (R.small_div b (x-2*8))).cast (by push_cast; ring)

lemma beside_size (b : Bool) : (R.right b).Rate
    (fun i => (Fintype.card (VGrid b (R.size i) × Unit):ℝ)) 8 := by
  simpa only [Fintype.card_prod,Fintype.card_unit,mul_one] using R.hi_card b
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalRidge
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


structure Ridge (R : Meter l) (n W : ι → ℕ) : Prop where
  grid : R.bulk.Rate (fun i => (n i:ℝ)) 1
  reach : ∃ a < 1, R.bulk.Rate (fun i => (W i:ℝ)) a

namespace Ridge
variable {R : Meter l} {n W : ι → ℕ}

lemma double (h : Ridge R n W) : Ridge R n (fun i => 2*W i) := by
  obtain ⟨a,ha,hr⟩ := h.reach
  refine ⟨h.grid,a,ha,?_⟩
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  exact hr.scale (by norm_num)

lemma height (h : Ridge R n W) :
    ∀ᶠ i in l, (geoConst K * (4*(W i:ℝ)))^8 ≤ 2^places (R.size i) := by
  obtain ⟨a,ha,hr⟩ := h.reach
  have hh := (hr.scale (by norm_num : (0:ℝ)<4)).scale (geoConst_pos K)
  have hh' := (hh.pow 8).le R.bulk_log.exp (by push_cast; linarith only [ha])
  exact (hh'.and R.j_simple).mono fun _ u => u.1.trans u.2

lemma boundary (h : Ridge R n W) (b : Bool) (x : ℝ) :
    (R.right b).Upper (fun i => 64*(W i:ℝ)/n i) x := by
  obtain ⟨a,ha,hr⟩ := h.reach
  exact ((hr.scale (by norm_num : (0:ℝ)<64)).div h.grid).upper.escape
    (by linarith only [ha]) (R.last_bulk b) x

lemma fractional (h : Ridge R n W) (b : Bool) (ha : 0 < a) (e : ℕ) (r : ℝ) :
    (R.right b).Upper (fun i =>
      fracError (VGrid b (R.size i)) (EGrid b (R.size i)) (n i) (W i)
        (rankCost r (rightSize b (R.size i))) (sizeLog (R.size i)) e
        (length b (R.size i)) (repeatAt b (R.size i)) (pulse a (R.size i))
        (divisor b (R.size i)) (pivotTime b (R.size i)) (places (R.size i))) (advantage e r) :=
  ((h.boundary b _).double (R.ratio_rate b ha e r)).double
    (R.tiny_discard b (A:=fun i => EGrid b (R.size i)) (R.combined_size b) _)

lemma slip (h : Ridge R n W) (b : Bool) (ha : 0 < a) (r : ℝ) :
    (R.right b).Upper (fun i =>
      Beside.slip (VGrid b (R.size i)) (n i) (W i)
        (rankCost r (rightSize b (R.size i))) (sizeLog (R.size i))
        (length b (R.size i)) (repeatAt b (R.size i)) (pulse a (R.size i))
        (divisor b (R.size i)) (allow b (R.size i)) (places (R.size i))) (advantage 1 r) := by
  have hp := ((R.core b).exp_rate (-rate b)).lift (R.core_last b)
  have hs := (R.comparison_rate b ha r).shrink (hp.power 4)
  exact ((h.boundary b _).double hs).double
    (R.tiny_discard b (A:=fun _ => Unit) (R.beside_size b) _)
end Ridge

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalStrip
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


namespace Meter
variable (R : Meter l)

lemma strip_loss (x : ℝ) :
    R.part.Upper (fun i => Strip.lossRate (places (R.size i)) (odds (R.size i))
      (sizeLog (R.size i)) ((Fintype.card (VGrid false (R.size i) × EGrid false (R.size i)):ℝ)^2*
        places (R.size i)*divisor false (R.size i))) x := by
  have h₁ := ((R.combined_size false).pow 2).grow (R.places_rate.lift (R.log_right false))
  have h₂ := (h₁.upper.mul (R.small_div false (x-16))).cast
    (show (↑(2:ℕ):ℝ)*8+(x-16)=x by push_cast; ring)
  have h₃ := ((R.cost_strip.scale (by norm_num : 0 < (2:ℝ))).lift R.thin)
  exact (h₃.upper.grow' ((R.part.bounded 48).grow' h₂)).double
    ((R.cost_power false 2).upper.grow' h₂)

lemma ink_small (d : ℝ) : R.part.Rate (fun i => thinInk d (R.size i)^2) 0 :=
  ((R.thin_rate d).lift R.thin).power 2

lemma ink_main (d : ℝ) : (R.right true).Rate
    (fun i => ink d (R.size i)^2 * coarseCap (R.size i)) 0 :=
  (((R.ink_rate d).pow 2).mul R.main_load).lift (R.core_last true)

lemma loss_last (b : Bool) : (R.right b).Rate (fun i => loss (R.size i)) 0 :=
  R.loss_rate.lift (R.log_right b)
end Meter

namespace Ridge
variable {R : Meter l} {n W : ι → ℕ}

lemma strip (h : Ridge R n W) (ha : 0 < a) (e : ℕ) (r : ℝ) :
    R.part.Upper (fun i =>
      Strip.cost (VGrid false (R.size i)) (EGrid false (R.size i)) (n i) (W i)
        (rankCost r (rightSize false (R.size i))) (sizeLog (R.size i)) e
        (length false (R.size i)) (repeatAt false (R.size i)) (pulse a (R.size i))
        (divisor false (R.size i)) (pivotTime false (R.size i)) (places (R.size i))
        (odds (R.size i)) (places (R.size i))) (advantage e r) :=
  (((h.boundary false _).double (R.ratio_rate false ha e r)).grow
    (R.strip_load.lift R.thin).upper).double (R.strip_loss _)

lemma strip_loss (h : Ridge R n W) (ha : 0 < a) (hr : 1 < ((e:ℝ)+2)*r) (d : ℝ) :
    ∀ᶠ i in l, Strip.cost (VGrid false (R.size i)) (EGrid false (R.size i)) (n i) (2*W i)
        (rankCost r (rightSize false (R.size i))) (sizeLog (R.size i)) e
        (length false (R.size i)) (repeatAt false (R.size i)) (pulse a (R.size i))
        (divisor false (R.size i)) (pivotTime false (R.size i)) (places (R.size i))
        (odds (R.size i)) (places (R.size i))*thinInk d (R.size i)^2 ≤ loss (R.size i) :=
  ((h.double.strip ha e r).grow (R.ink_small d).upper).le (R.loss_last false) (saved hr)

lemma main_loss (h : Ridge R n W) (ha : 0 < a) (hr : 1 < ((e:ℝ)+2)*r) (d : ℝ) :
    ∀ᶠ i in l, fracError (VGrid true (R.size i)) (EGrid true (R.size i)) (n i) (2*W i)
        (rankCost r (rightSize true (R.size i))) (sizeLog (R.size i)) e
        (length true (R.size i)) (repeatAt true (R.size i)) (pulse a (R.size i))
        (divisor true (R.size i)) (pivotTime true (R.size i)) (places (R.size i)) *
        (ink d (R.size i)^2 * coarseCap (R.size i)) ≤ loss (R.size i) :=
  ((h.double.fractional true ha e r).grow (R.ink_main d).upper).le (R.loss_last true) (saved hr)

lemma single_loss (h : Ridge R n W) (ha : 0 < a) (hr : 1 < 3*r) (d : ℝ) :
    ∀ᶠ i in l, Beside.slip (VGrid true (R.size i)) (n i) (W i)
        (rankCost r (rightSize true (R.size i))) (sizeLog (R.size i))
        (length true (R.size i)) (repeatAt true (R.size i)) (pulse a (R.size i))
        (divisor true (R.size i)) (allow true (R.size i)) (places (R.size i)) *
        (ink d (R.size i)^2 * coarseCap (R.size i)) ≤ loss (R.size i) :=
  ((h.slip true ha r).grow (R.ink_main d).upper).le (R.loss_last true)
    (saved (by push_cast; linarith only [hr]))
end Ridge

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalTerms
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


def degree (b : Bool) (t : ℝ) := if b then stepK t else stepH t
def residual (b : Bool) (t : ℝ) := (1/4:ℝ)^degree b t
def viewBound (b : Bool) (t : ℝ) := if b then coarseCap t else fineCap t
def sizeInk (b : Bool) (D t : ℝ) := exp (D*degree b t)
def portion (b : Bool) (t : ℝ) := allow b t/2+allow b t+factor b t*bleed b t
def excess (b : Bool) (D t : ℝ) := (D*residual b t)^2
def loose (b : Bool) (D t : ℝ) := factor b t*(excess b D t+excess b D t)

namespace Meter
variable (R : Meter l)

lemma allow_rate (b : Bool) : (R.core b).Rate (fun i => allow b (R.size i)) (-rate b) :=
  (R.core b).exp_rate _

lemma factor_rate (b : Bool) : (R.core b).Rate (fun i => factor b (R.size i)) (5*rate b) :=
  (R.core b).exp_rate _

lemma bleed_rate (b : Bool) : (R.core b).Rate (fun i => bleed b (R.size i)) (-10*rate b) :=
  (R.core b).exp_rate _

lemma portion_rate (b : Bool) : (R.core b).Rate (fun i => portion b (R.size i)) (-rate b) := by
  have hu := R.allow_rate b
  have hv := hu.shrink ((R.core b).fixed (by norm_num : 0 < (2:ℝ)))
  exact ((hv.double hu).add ((R.factor_rate b).mul (R.bleed_rate b))).cast
    (max_eq_left (by linarith only [rate_pos b]))

lemma portion_bound (b : Bool) (hd : 0 < D) :
    ∀ᶠ i in l, portion b (R.size i)*(D^2+D^2) ≤ loss (R.size i) :=
  ((R.portion_rate b).right (show 0 < D^2+D^2 by positivity)).le
    (R.loss_rate.lift (R.log_core b)) (neg_neg_of_pos (rate_pos b))

lemma remains (b : Bool) :
    (R.core b).Upper (fun i => residual b (R.size i)) (-10*rate b) := by
  cases b
  · exact R.error_H.upper.weaken (by norm_num [rate]; linarith [log_cut])
  exact R.error_K.upper.weaken (by norm_num [rate]; linarith [log_cut])

lemma loose_bound (b : Bool) (D : ℝ) : ∀ᶠ i in l, loose b D (R.size i) ≤ loss (R.size i) := by
  have hh := (((R.core b).bounded D).grow' (R.remains b)).pow 2
  apply ((R.factor_rate b).upper.mul (hh.double hh)).le (R.loss_rate.lift (R.log_core b))
  push_cast
  linarith only [rate_pos b]

lemma local_cap (b : Bool) :
    ∀ᶠ i in l, viewBound b (R.size i)^2 ≤ factor b (R.size i)*allow b (R.size i) := by
  have hh := (R.factor_rate b).mul (R.allow_rate b)
  cases b
  · exact (R.strip_load.power 2).le hh (by norm_num [rate])
  exact (R.main_load.pow 2).le hh (by norm_num [rate]; linarith only [log_seventeen])

lemma pivot_growth (b : Bool) (hr : 0 < r) :
    ∀ᶠ i in l, (Fintype.card (EGrid b (R.size i)):ℝ)*pivotTime b (R.size i) +
      rankCost r (leftSize b (R.size i))*sizeLog (R.size i)^67 ≤ allow b (R.size i)^2 := by
  have h₁ := (R.lo_card b).mul ((R.left b).exp_rate (-16))
  have h₂ := ((R.left b).rank_rate r).grow ((tiny_log R (R.log_left b)).power 67)
  apply (h₁.add h₂).le (((R.allow_rate b).pow 2).lift (R.core_first b))
  exact max_lt (by norm_num) (by linarith only [hr])
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalPrice
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


structure Ticket (b : Bool) (D t : ℝ) (W : ℕ) : Prop where
  credit : Credit t
  cap : viewBound b t^2 ≤ factor b t*allow b t
  pay : portion b t*(D^2+D^2) ≤ loss t
  residuals : loose b D t ≤ loss t
  height : (geoConst K * (4*(W:ℝ)))^8 ≤ 2^places t
  spaced : 18*log (1+geoConst K*((capHi b t:ℝ)+capLo b t)) ≤ t^41
  turns : 1 ≤ repeatAt b t

namespace Meter
variable (R : Meter l)

lemma right_41 (b : Bool) : (R.pow 41).Slope (R.right b).size 0 := by
  cases b
  · exact (R.drop 7).lift (R.base 41 (by decide))
  exact (R.branch_value 2).vanish (R.rise 41) (by norm_num) rfl

lemma spaces (b : Bool) : ∀ᶠ i in l, 18*log (1+geoConst K*
    ((capHi b (R.size i):ℝ)+capLo b (R.size i))) ≤ R.size i^41 := by
  have hh := ((R.right b).cap_rate).add ((R.left b).cap_rate.lift (R.first_last b))
  have he := ((R.right b).fixed zero_lt_one).add (hh.scale (geoConst_pos K))
  have hs := (he.slope.scale 18).lift (R.right_41 b)
  exact (hs.lt (R.pow 41).self zero_lt_one).mono fun _ h => h.le

lemma ticket {n H : ι → ℕ} (b : Bool) (hr : Ridge R n H) (hd : 0 < D) :
    ∀ᶠ i in l, Ticket b D (R.size i) (H i) := by
  filter_upwards [R.credit,R.local_cap b,R.portion_bound b hd,R.loose_bound b D,
    hr.height,R.spaces b,R.one_repeat b] with i ht hc hp hl hh hs ho using
      ⟨ht,hc,hp,hl,hh,hs,ho⟩
end Meter

namespace Ticket
variable {n H : ℕ} [Fintype (Γ n)] {F : Γ n → ℂ}

lemma budget (h : Ticket b D t H) (hf : Rich t F) {x y : ℝ} (hx : x*y ≤ loss t) :
    (allow b t/2+allow b t+factor b t*bleed b t)*(D^2*sqVol F+D^2*sqVol F)+
    factor b t*((D*residual b t)^2*sqVol F+(D*residual b t)^2*sqVol F)+
      Fintype.card (Γ n)*x*y ≤ grant t*sqVol F := by
  rw [← add_mul,← add_mul,← mul_assoc (allow b t/2+allow b t+factor b t*bleed b t),
    ← mul_assoc (factor b t),mul_assoc (Fintype.card (Γ n):ℝ)]
  exact h.credit.combine (h.credit.mass_cost h.pay F) (h.credit.mass_cost h.residuals F)
    (h.credit.grid_cost hx hf) (sqVol_nonneg F)
end Ticket

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalCeiling
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


def topLevel (b : Bool) (w t : ℝ) : ℕ :=
  if b then wall w t else (upper t)^odds t

def expo (b : Bool) (w : ℝ) : ℝ := if b then w else 0

def upperRow (b : Bool) (p : ProductData) (u : Page) :=
  if b then u.top p else u.middle

def lowerRow (b : Bool) (u : Page) := if b then u.small ∪ u.middle else u.small

structure Span (b : Bool) (w : ℝ) (j : ℕ) (a : ℝ) : Prop where
  weight : 0 < w
  gap : 0 < a
  bound : a ≤ 1/8
  room : j * expo b w < 1-2*a

lemma span_exists (hw : 0 < w) (h : (j:ℝ)*expo b w < 1) :
    ∃ a, Span b w j a := by
  have he : 0 ≤ expo b w := by cases b <;> simp [expo,hw.le]
  refine ⟨(1-j*expo b w)/8,hw,by linarith only [h],?_,?_⟩
  · linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) j) he]
  linarith only [h]

lemma span_cross (h : ProductData.CrossOrder w r e) :
    ∃ a, Span true w (2*(e+1)) a := by
  apply span_exists h.pos
  simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,expo,ite_true] using h.room

lemma span_strip (e : ℕ) : ∃ a, Span false 1 (2*(e+1)) a :=
  span_exists zero_lt_one (by simp [expo])

namespace Meter
variable (R : Meter l)

lemma minor_degree : R.spread.Slope (fun i => log (upper (R.size i):ℝ)) 1 := R.upper_rate.slope

lemma strip_level : R.bulk.Rate (fun i => ((upper (R.size i):ℝ)^odds (R.size i))) 0 := by
  apply at_varying_power R.upper_rate.pos
  have h₁ := R.order_strip.lift ((R.drop 2).lift (R.base 40 (by decide)))
  exact (h₁.product R.minor_degree R.tens).cast (zero_mul _)

lemma top_rate (b : Bool) (hw : 0 < w) :
    R.bulk.Rate (fun i => (topLevel b w (R.size i):ℝ)) (4*expo b w) := by
  cases b
  · simpa [topLevel,expo] using R.strip_level
  exact (R.bulk.exp_rate (4*w)).floor (by positivity)

lemma inner_H (h : a ≤ 1/8) :
    R.bulk.Rate (fun i => (localH a (R.size i):ℝ)) (1-2*a) :=
  (R.bulk.exp_rate _).ceil (by linarith only [h])

lemma inner_B (h : a ≤ 1/8) :
    R.bulk.Rate (fun i => (localB a (R.size i):ℝ)) (1-a) :=
  (R.bulk.exp_rate _).ceil (by linarith only [h])

lemma capacity (hs : Span b w j a) :
    ∀ᶠ i in l, ((topLevel b w (R.size i)^2)^j)*levelBound b (R.size i)^length b (R.size i) <
      localH a (R.size i)^8 := by
  have h₀ := (((R.top_rate b hs.weight).pow 2).pow j).grow (R.level_loss b)
  have hh := h₀.lt ((R.inner_H hs.bound).pow 8)
    (by push_cast; linarith only [hs.room])
  filter_upwards [hh] with i hi
  exact_mod_cast hi

lemma room_prime (ha : a ≤ 1/8) : ∀ᶠ i in l,
    exp (5*(R.size i)^100) < (localH a (R.size i):ℝ)^8 :=
  (R.bulk.exp_rate 5).lt ((R.inner_H ha).pow 8) (by push_cast; linarith only [ha])

lemma local_room {n : ι → ℕ} (hn : R.bulk.Rate (fun i => (n i:ℝ)) 1)
    (ha : 0 < a) (hb : a ≤ 1/8) :
    ∀ᶠ i in l, geoConst K * localH a (R.size i) ≤ localB a (R.size i) ∧
      32*(localB a (R.size i):ℝ) ≤ pulse a (R.size i)*n i := by
  exact (((R.inner_H hb).scale (geoConst_pos K)).le (R.inner_B hb) (by linarith only [ha])).and
    (((R.inner_B hb).scale (by norm_num : (0:ℝ)<32)).le
      ((R.quiet a).mul hn) (by linarith only [ha]))
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalRanges
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


variable {p : ProductData} {v : Page} {P : Ideal O}

structure Intervals (p : ProductData) (v : Page) : Prop where
  small : v.N = lower v.t
  middle : v.M = upper v.t
  steps : v.h = odds v.t
  few : 2 ≤ v.N
  extend : v.N ≤ v.M
  scale : SelScale (sizeLog v.t)
  top : (p.last v.t:ℝ) ≤ exp (5*v.t^100)
  short : (v.M:ℝ) ≤ exp (5*v.t^100)
  length : exp (sizeLog v.t) ≤ (v.M:ℝ)^groups v.t
  depth : (2:ℝ)^octave v.t ≤ sizeLog v.t
  base : (v.M:ℝ) ≤ exp (2^octave v.t)
  rare : exp (sizeLog v.t) ≤ (2:ℝ)^places v.t

lemma Meter.intervals (R : Meter l) (p : ProductData) (Y : ℕ) :
    ∀ᶠ i in l, Intervals p (passage Y (R.size i)) := by
  have h₁ := (R.lower_rate.big zero_lt_one).eventually (eventually_ge_atTop 2)
  have h₂ := (R.lower_rate.lift ((R.drop 40).lift (R.base 60 (by decide)))).le
    R.upper_rate zero_lt_one
  have h₃ := (R.bulk_log.big (by norm_num)).eventually selScale_eventually
  have h₄ := (R.depth_rate p.margin zero_lt_one).le (R.bulk.exp_rate 5)
    (by linarith only [p.margin.pos])
  have h₅ := (R.upper_rate.lift R.age').le (R.bulk.exp_rate 5) (by norm_num)
  filter_upwards [h₁,h₂,h₃,h₄,h₅,R.j_enough,R.oct_small,R.oct_large,R.j_simple]
    with i ha hb hc hd he hf hg hh hi
  refine ⟨rfl,rfl,rfl,?_,?_,hc,hd,he,hf,hg,hh,hi⟩
  · change 2 ≤ lower (R.size i)
    exact_mod_cast ha
  change lower (R.size i) ≤ upper (R.size i)
  exact_mod_cast hb

namespace Intervals
variable (h : Intervals p v)
include h

lemma bound (b : Bool) : levelBound b v.t = if b then v.M else v.N := by
  rw [h.small,h.middle]; rfl

lemma size (b : Bool) : 2 ≤ levelBound b v.t := by
  rw [h.bound]; split
  · exact h.few.trans h.extend
  exact h.few

lemma hi (b : Bool) (hp : P ∈ upperRow b p v) :
    Prime P ∧ levelBound b v.t < P.absNorm ∧ (P.absNorm:ℝ) ≤ exp (5*v.t^100) := by
  rw [h.bound]
  cases b
  · have ha := selUpper_mem.mp (show P ∈ selUpper v.N v.M from hp)
    exact ⟨ha.1,ha.2.1,(Nat.cast_le.mpr ha.2.2).trans h.short⟩
  have ha := selUpper_mem.mp (show P ∈ selUpper v.M (p.last v.t) from hp)
  exact ⟨ha.1,ha.2.1,(Nat.cast_le.mpr ha.2.2).trans h.top⟩

lemma lo (b : Bool) (hp : P ∈ lowerRow b v) :
    Prime P ∧ P.absNorm ≤ levelBound b v.t ∧ (P.absNorm:ℝ) ≤ exp (5*v.t^100) := by
  rw [h.bound]
  cases b
  · have ha := first_fact (show P ∈ micro v.Y v.N from hp)
    exact ⟨ha.1,ha.2.2.1,(Nat.cast_le.mpr (ha.2.2.1.trans h.extend)).trans h.short⟩
  have ha := selPrimes_mem.mp (ProductData.part_row v.Y h.extend hp)
  exact ⟨ha.1,ha.2,(Nat.cast_le.mpr ha.2).trans h.short⟩

lemma apart (b : Bool) : Disjoint (upperRow b p v) (lowerRow b v) :=
  disjoint_left.mpr fun _ h₁ h₂ => (h.hi b h₁).2.1.not_ge (h.lo b h₂).2.1

lemma main (b : Bool) : RangeInfo (upperRow b p v) (sizeLog v.t) :=
  ⟨fun _ hp => (h.hi b hp).1, fun _ hp => (h.hi b hp).2.2.trans
    (exp_le_exp.mpr (by unfold sizeLog; linarith only [show 0 ≤ v.t^100 by positivity])),h.scale⟩

lemma rear (b : Bool) : RangeInfo (lowerRow b v) (sizeLog v.t) :=
  ⟨fun _ hp => (h.lo b hp).1, fun _ hp => (h.lo b hp).2.2.trans
    (exp_le_exp.mpr (by unfold sizeLog; linarith only [show 0 ≤ v.t^100 by positivity])),h.scale⟩

lemma in_range : InRange (v.top p) (v.small ∪ v.middle) v.t := by
  refine ⟨h.main true,h.rear true,fun P hp => (h.hi true hp).2.1.le,
    h.size true,?_,h.depth,?_⟩
  · rw [← h.middle]
    exact h.length
  intro P hp
  exact (Nat.cast_le.mpr (h.lo true hp).2.1).trans (by rw [h.bound]; exact h.base)
end Intervals

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalRegime
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {p : ProductData} {v : Page} {P : Ideal O}
  {n H M B₀ : ℕ} [Fintype (Γ n)] {o z : O} {F f₁ f₂ : Γ n → ℂ}


structure Track (b : Bool) (w : ℝ) (j : ℕ) (a t : ℝ) (n : ℕ) : Prop where
  gap : 0 < a
  bound : a ≤ 1/8
  power : ((topLevel b w t^2)^j)*levelBound b t^length b t < localH a t^8
  height : geoConst K * localH a t ≤ localB a t
  slack : 32*(localB a t:ℝ) ≤ pulse a t*n
  small : exp (5*t^100) < (localH a t:ℝ)^8

lemma Meter.track (R : Meter l) {n : ι → ℕ} (hn : R.bulk.Rate (fun i => (n i:ℝ)) 1)
    (hs : Span b w j a) : ∀ᶠ i in l, Track b w j a (R.size i) (n i) := by
  filter_upwards [R.capacity hs,R.local_room hn hs.gap hs.bound,
    R.room_prime hs.bound] with i hp hh hm using ⟨hs.gap,hs.bound,hp,hh.1,hh.2,hm⟩

omit [Fintype (Γ n)] in
lemma Track.regime (h₀ : Track b w j a v.t n) (hi : Intervals p v) :
    Regime n (upperRow b p v) (lowerRow b v) (topLevel b w v.t) j (length b v.t)
      (localH a v.t) (localB a v.t) (levelBound b v.t) (sizeLog v.t) (pulse a v.t)
      (divisor b v.t) := by
  have hp : 1 ≤ levelBound b v.t := le_trans (by decide) (hi.size b)
  have hq : 0 < (levelBound b v.t:ℝ) := by exact_mod_cast (show 0 < levelBound b v.t from hp)
  refine ⟨hi.main b,hi.rear b,hi.apart b,fun _ h => (hi.lo b h).2.1,?_,hp,
    (one_div_pos.mpr hq).le,(exp_pos _).le,?_,h₀.power,h₀.height,h₀.slack⟩
  · exact fun _ h => one_div_le_one_div_of_le hq (Nat.cast_le.mpr (hi.hi b h).2.1.le)
  exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr h₀.gap.le) (by norm_num)) (by positivity))

omit [Fintype (Γ n)] in
lemma Track.primes (h₀ : Track b w j a v.t n) (hi : Intervals p v) :
    ∀ P ∈ upperRow b p v, Ideal.absNorm P < localH a v.t^8 := by
  intro P hp
  exact_mod_cast lt_of_le_of_lt (hi.hi b hp).2.2 h₀.small

lemma Intervals.fine (hi : Intervals p v) (hp : Padded n B₀ k o (sizeLog v.t)) :
    Few v.middle n o (places v.t) := by
  refine few_of_norm (Y:=2) (hi.main false).prime
    (fun _ h => (hi.size false).trans (hi.hi false h).2.1.le) (by decide)
    (fun i => (hp.plain i).1) (fun i => ?_)
  exact_mod_cast ((hp.plain i).2.trans hi.rare)

lemma Meter.provision (R : Meter l) (p : ProductData) (hc : 0 < D) :
    ∀ᶠ i in l, ∀ (u : Page) (G : Gauge) (n B k : ℕ) [Fintype (Γ n)] (o : O),
    u.t = R.size i → Intervals p u → G.K = stepK u.t → G.H = stepH u.t →
    Padded n B k o (sizeLog u.t) → Provision u p G D o n := by
  filter_upwards [R.credit,R.recover_main hc,R.recover_strip hc] with i ht hm hs
  intro u G n B k ft o he hi hk hh hp
  rw [← he] at ht hm hs
  exact ⟨ht,hk,hh,hi.steps,hi.main true,hi.main false,hi.in_range.few hp,hi.fine hp,hm,hs⟩

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalBills
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {p : ProductData} {v : Page} {P : Ideal O}
  {n H M B₀ : ℕ} [Fintype (Γ n)] {o z : O} {F f₁ f₂ : Γ n → ℂ}


def billMain (t : ℝ) (n H : ℕ) (a D r : ℝ) (e : ℕ) :=
  fracError (VGrid true t) (EGrid true t) n (2*H)
    (rankCost r (rightSize true t)) (sizeLog t) e (length true t) (repeatAt true t)
    (pulse a t) (divisor true t) (pivotTime true t) (places t) *
    (ink D t^2 * coarseCap t)

def billStrip (t : ℝ) (n H : ℕ) (a D r : ℝ) (e : ℕ) :=
  Strip.cost (VGrid false t) (EGrid false t) n (2*H)
    (rankCost r (rightSize false t)) (sizeLog t) e (length false t) (repeatAt false t)
    (pulse a t) (divisor false t) (pivotTime false t) (places t) (odds t) (places t) *
    thinInk D t^2

def billFocus (t : ℝ) (n H : ℕ) (a D r : ℝ) :=
  Beside.slip (VGrid true t) n H (rankCost r (rightSize true t)) (sizeLog t)
    (length true t) (repeatAt true t) (pulse a t) (divisor true t) (allow true t) (places t) *
    (ink D t^2 * coarseCap t)

def bill (b : Bool) (t : ℝ) (n H : ℕ) (a D r : ℝ) (e : ℕ) :=
  if b then billMain t n H a D r e else billStrip t n H a D r e

structure Invoice (b : Bool) (t : ℝ) (n H : ℕ) (a D u r w : ℝ) (e : ℕ) : Prop where
  ticket : Ticket b D t H
  track : Track b w (2*(e+1)) a t n
  comp : (Fintype.card (EGrid b t):ℝ)*pivotTime b t +
    rankCost u (leftSize b t)*sizeLog t^67 ≤ allow b t^2
  debt : bill b t n H a D r e ≤ loss t

structure FocusBill (t : ℝ) (n H : ℕ) (a D r : ℝ) : Prop where
  ticket : Ticket true D t H
  track : Track true (495/1000) 2 a t n
  debt : billFocus t n H a D r ≤ loss t

namespace Ridge
variable {R : Meter l} {n H : ι → ℕ}

lemma bill_le (hh : Ridge R n H) (b : Bool) (ha : 0 < a) (hr : 1 < ((e:ℝ)+2)*r) (D : ℝ) :
    ∀ᶠ i in l, bill b (R.size i) (n i) (H i) a D r e ≤ loss (R.size i) := by
  cases b
  · exact hh.strip_loss ha hr D
  exact hh.main_loss ha hr D

lemma invoice (hh : Ridge R n H) (hs : Span b w (2*(e+1)) a)
    (hr : 1 < ((e:ℝ)+2)*r) (hu : 0 < u) (hd : 0 < D) :
    ∀ᶠ i in l, Invoice b (R.size i) (n i) (H i) a D u r w e := by
  filter_upwards [R.ticket b hh hd,R.track hh.grid hs,R.pivot_growth b hu,hh.bill_le b hs.gap hr D]
    with i ht hh hp hb using ⟨ht,hh,hp,hb⟩

lemma focus (hh : Ridge R n H) (hr : 1 < 3*r) (hd : 0 < D) :
    ∃ a, ∀ᶠ i in l, FocusBill (R.size i) (n i) (H i) a D r := by
  obtain ⟨a,hs⟩ := span_exists (w:=495/1000) (j:=2) (b:=true) (by norm_num) (by norm_num [expo])
  refine ⟨a,?_⟩
  filter_upwards [R.ticket true hh hd,R.track hh.grid hs,hh.single_loss hs.gap hr D]
    with i ht hh hb using ⟨ht,hh,hb⟩
end Ridge

end
end Sixteen.Front.Bridge.Rates

end
