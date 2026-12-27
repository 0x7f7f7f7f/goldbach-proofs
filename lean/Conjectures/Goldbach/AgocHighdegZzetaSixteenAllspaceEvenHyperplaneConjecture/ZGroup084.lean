import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup083

-- SPDX-License-Identifier: Apache-2.0

section
-- LocalScales
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


def leaf (j : ℕ) (t : ℝ) := t^40*(log (log t))^j

def basis (b : Bool) (t : ℝ) : ℝ := if b then t^40 else (log t)^5
def leftSize (b : Bool) (t : ℝ) : ℝ := if b then leaf 1 t else (log t)^6
def rightSize (b : Bool) (t : ℝ) : ℝ := if b then leaf 2 t else (log t)^7
def rate (b : Bool) : ℝ := if b then 100 else 1/10
def length (b : Bool) (t : ℝ) := if b then ⌈leaf 3 t/log t⌉₊ else ⌈(log t)^10⌉₊
def repeatAt (b : Bool) (t : ℝ) := if b then ⌈t^10⌉₊ else ⌈(log t)^5⌉₊
def levelBound (b : Bool) (t : ℝ) := if b then upper t else lower t

def allow (b : Bool) (t : ℝ) := exp (-rate b*basis b t)
def factor (b : Bool) (t : ℝ) := exp (5*rate b*basis b t)
def bleed (b : Bool) (t : ℝ) := exp (-10*rate b*basis b t)
def pivotTime (b : Bool) (t : ℝ) := exp (-16*leftSize b t)
def divisor (b : Bool) (t : ℝ) := 1/(levelBound b t:ℝ)
def pulse (a t : ℝ) := exp (-a/2*t^100)
def cap (t : ℝ) := ⌈exp t⌉₊
def rankCost (r x : ℝ) := exp (-8*r*x)
def localH (a t : ℝ) := cap ((1-2*a)*t^100)
def localB (a t : ℝ) := cap ((1-a)*t^100)
def localW (a t : ℝ) := cap ((1-a)*t^100)
def capLo (b : Bool) (t : ℝ) := cap (leftSize b t)
def capHi (b : Bool) (t : ℝ) := cap (rightSize b t)

lemma rate_pos (b : Bool) : 0 < rate b := by cases b <;> norm_num [rate]
lemma cap_pos (x : ℝ) : 0 < cap x := Nat.ceil_pos.mpr (exp_pos _)
lemma cap_lb (x : ℝ) : exp x ≤ cap x := Nat.le_ceil _
lemma cap_ub (h : 0 ≤ t) : (cap t:ℝ) ≤ 2*exp t :=
  (Nat.ceil_lt_add_one (exp_pos _).le).le.trans (by linarith only [one_le_exp_iff.mpr h])

namespace Meter

def together (R S : Meter l) : Meter l where
  size i := R.size i * S.size i
  large := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [R.pos,R.large.eventually (eventually_ge_atTop b),
      S.large.eventually (eventually_ge_atTop 1)] with i hp h₁ h₂
    exact h₁.trans (le_mul_of_one_le_right hp.le h₂)

abbrev branch (R : Meter l) (j : ℕ) [NeZero j] := R.mid.together (R.logs.logs.pow j)

def core (R : Meter l) (b : Bool) : Meter l where
  size i := basis b (R.size i)
  large := by cases b; exact R.cut.large; exact R.mid.large

def left (R : Meter l) (b : Bool) : Meter l where
  size i := leftSize b (R.size i)
  large := by cases b; exact (R.logs.pow 6).large; exact (R.branch 1).large

def right (R : Meter l) (b : Bool) : Meter l where
  size i := rightSize b (R.size i)
  large := by cases b; exact R.part.large; exact (R.branch 2).large

def span (R : Meter l) (b : Bool) : Meter l := if b then R.spread else R.trim

lemma level (R : Meter l) (b : Bool) :
    (R.span b).Rate (fun i => (levelBound b (R.size i):ℝ)) 1 := by
  cases b; exact R.lower_rate; exact R.upper_rate

lemma div_level (R : Meter l) (b : Bool) :
    (R.span b).Rate (fun i => divisor b (R.size i)) (-1) :=
  ((R.span b).fixed zero_lt_one).shrink' (R.level b)

lemma branch_value (R : Meter l) (j : ℕ) [NeZero j] :
    R.logs.Rate (R.branch j).size 40 :=
  (R.rise 40).grow ((R.logs.logs.weak.lift R.logs.slower).power j)

end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalOrder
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

lemma behind (R S : Meter l) : (R.together S).Slope R.size 0 := by
  apply (Tendsto.div_atTop (tendsto_const_nhds (x:=(1:ℝ))) S.large).congr'
  filter_upwards [R.pos] with i hi
  exact (mul_div_mul_left (1:ℝ) (S.size i) hi.ne').symm.trans (by rw [mul_one]; rfl)

lemma Slope.pad (h : T.Slope S.size 0) (R : Meter l) :
    (R.together T).Slope (R.together S).size 0 := by
  apply Tendsto.congr' _ h
  filter_upwards [R.pos] with i hi
  exact (mul_div_mul_left (S.size i) (T.size i) hi.ne').symm

lemma core_first (R : Meter l) (b : Bool) :
    (R.left b).Slope (R.core b).size 0 := by
  cases b
  · exact R.logs.step (by decide : 5 < 6)
  exact R.mid.behind (R.logs.logs.pow 1)

lemma first_last (R : Meter l) (b : Bool) :
    (R.right b).Slope (R.left b).size 0 := by
  cases b
  · exact R.logs.step (by decide : 6 < 7)
  exact (R.logs.logs.step (by decide : 1 < 2)).pad R.mid

lemma last_span (R : Meter l) (b : Bool) :
    (R.span b).Slope (R.right b).size 0 := by
  cases b
  · exact R.small
  exact (R.branch_value 2).vanish (R.rise 60) (by norm_num) rfl

lemma span_bulk (R : Meter l) (b : Bool) :
    R.bulk.Slope (R.span b).size 0 := by
  cases b
  · exact (R.drop 40).lift (R.base 100 (by decide))
  exact R.age'

lemma core_last (R : Meter l) (b : Bool) :
    (R.right b).Slope (R.core b).size 0 :=
  (R.core_first b).lift (R.first_last b)

lemma last_bulk (R : Meter l) (b : Bool) : R.bulk.Slope (R.right b).size 0 :=
  (R.last_span b).lift (R.span_bulk b)

lemma first_bulk (R : Meter l) (b : Bool) : R.bulk.Slope (R.left b).size 0 :=
  (R.first_last b).lift (R.last_bulk b)

lemma log_core (R : Meter l) (b : Bool) :
    (R.core b).Slope R.logs.size 0 := by
  cases b
  · exact R.start
  exact R.origin

lemma log_left (R : Meter l) (b : Bool) :
    (R.left b).Slope R.logs.size 0 := (R.log_core b).lift (R.core_first b)

lemma log_right (R : Meter l) (b : Bool) :
    (R.right b).Slope R.logs.size 0 := (R.log_core b).lift (R.core_last b)

lemma exp_rate (R : Meter l) (a : ℝ) : R.Rate (fun i => exp (a*R.size i)) a :=
  ((R.self.scale a).cast (mul_one _)).exp

lemma cap_rate (R : Meter l) : R.Rate (fun i => (cap (R.size i):ℝ)) 1 :=
  R.self.exp.ceil zero_lt_one

lemma quiet (R : Meter l) (a : ℝ) :
    R.bulk.Rate (fun i => pulse a (R.size i)) (-a/2) := R.bulk.exp_rate _

lemma small_div (R : Meter l) (b : Bool) (w : ℝ) :
    (R.right b).Upper (fun i => divisor b (R.size i)) w :=
  (R.div_level b).upper.escape (by norm_num) (R.last_span b) w

lemma small_pulse (R : Meter l) (b : Bool) (ha : 0 < a) (w : ℝ) :
    (R.right b).Upper (fun i => pulse a (R.size i)) w :=
  (R.quiet a).upper.escape (by linarith) (R.last_bulk b) w
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalLength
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

lemma repeat_main : R.logs.Rate (fun i => (repeatAt true (R.size i):ℝ)) 10 :=
  (R.rise 10).ceil (by norm_num)

lemma repeat_strip : R.logs.logs.Rate (fun i => (repeatAt false (R.size i):ℝ)) 5 :=
  (R.logs.rise 5).ceil (by norm_num)

lemma one_repeat (b : Bool) : ∀ᶠ i in l, 1 ≤ repeatAt b (R.size i) := by
  have hh : Tendsto (fun i => (repeatAt b (R.size i):ℝ)) l atTop := by
    cases b
    · exact R.repeat_strip.big (by norm_num)
    exact R.repeat_main.big (by norm_num)
  filter_upwards [hh.eventually (eventually_ge_atTop 1)] with i hi
  exact_mod_cast hi

lemma len_main : (R.branch 3).Slope
    (fun i => (length true (R.size i):ℝ) * R.logs.size i) 1 := by
  have hs : (R.branch 3).Slope R.logs.size 0 :=
    R.origin.lift (R.mid.behind (R.logs.logs.pow 3))
  have h := Slope.ceiling_ratio hs zero_lt_one
  simp only [one_mul] at h
  exact h

lemma len_strip : (R.logs.pow 10).Slope (fun i => (length false (R.size i):ℝ)) 1 :=
  (R.logs.pow 10).self.ceil ((R.logs.pow 10).pos.mono fun _ h => h.le)

lemma repeat_loss (b : Bool) (x : ℝ) : (R.right b).Upper
    (fun i => 1/(repeatAt b (R.size i):ℝ)^length b (R.size i)) x := by
  cases b
  · have hs := R.len_strip.product R.repeat_strip.slope
      (T:=(R.logs.pow 10).together R.logs.logs) (Eventually.of_forall fun _ => rfl)
    have hf := (at_varying_power R.repeat_strip.pos hs)
    have hz := ((R.logs.pow 10).together R.logs.logs).fixed zero_lt_one
    exact (hz.div hf).upper.escape (by norm_num)
      ((R.logs.step (by decide : 7 < 10)).lift ((R.logs.pow 10).behind R.logs.logs)) _
  have hp : (R.branch 3).Slope (R.branch 2).size 0 :=
    (R.logs.logs.step (by decide : 2 < 3)).pad R.mid
  exact (((R.branch 3).fixed zero_lt_one).div
    (R.len_main.balance R.repeat_main)).upper.escape (by norm_num) hp _

lemma len_mid : R.mid.Slope (fun i => (length true (R.size i):ℝ)) 0 := by
  have h : R.mid.Slope (fun i => (R.branch 3).size i / R.logs.size i) 0 := by
    apply Tendsto.congr' _ (R.logs.drop 3)
    filter_upwards [R.mid.pos] with i hi
    change _ = R.mid.size i * _ / _ / R.mid.size i
    rw [mul_div_assoc,mul_div_cancel_left₀ _ hi.ne']
  exact h.ceil ((R.logs.pos.and (R.branch 3).pos).mono fun _ p => (div_pos p.2 p.1).le)

lemma level_loss (b : Bool) :
    R.bulk.Rate (fun i => (levelBound b (R.size i):ℝ)^length b (R.size i)) 0 := by
  apply at_varying_power (R.level b).pos
  cases b
  · have h : (R.logs.pow 50).Slope (fun i =>
        (length false (R.size i):ℝ) * log (lower (R.size i))) (1*1) := by
      apply R.len_strip.product R.lower_rate.slope
      exact Eventually.of_forall fun _ => (pow_add _ 10 40).symm
    exact h.lift ((R.drop 50).lift (R.base 100 (by decide)))
  exact (R.len_mid.product R.upper_rate.slope R.tens).cast (zero_mul _)
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalGap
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

lemma Upper.double (hf : R.Upper f a) (hg : R.Upper g a) :
    R.Upper (fun i => f i+g i) a := (hf.add hg).cast (max_self _)

lemma Upper.grow (hf : R.Upper f a) (hg : R.Upper g 0) :
    R.Upper (fun i => f i*g i) a := (hf.mul hg).cast (add_zero _)

lemma Upper.grow' (hf : R.Upper f 0) (hg : R.Upper g a) :
    R.Upper (fun i => f i*g i) a := (hf.mul hg).cast (zero_add _)

lemma Upper.shrink (hf : R.Upper f a) (hg : R.Rate g 0) :
    R.Upper (fun i => f i/g i) a := (hf.div hg).cast (sub_zero _)

lemma Upper.weaken {b : ℝ} (hf : R.Upper f a) (h : a ≤ b) : R.Upper f b := by
  rcases eq_or_lt_of_le h with e|e
  · exact hf.cast e
  obtain ⟨g,hg,hh⟩ := hf
  have hb := R.exp_rate b
  exact ⟨_,hb,(hh.and (hg.le hb e)).mono fun _ he => he.1.trans he.2⟩

variable (R)
lemma rep_log (b : Bool) : (R.right b).Slope
    (fun i => (repeatAt b (R.size i):ℝ)*log (sizeLog (R.size i))) 0 := by
  cases b
  · exact (R.repeat_strip.mul (R.book.slope.mass (by norm_num))).vanish
      (R.logs.rise 7) (by norm_num) rfl
  exact (R.repeat_main.grow (R.book.log (by norm_num))).vanish
    (R.branch_value 2) (by norm_num) rfl

lemma gap_factor (b : Bool) (j : ℕ) : (R.right b).Rate
    (fun i => sizeLog (R.size i)^(4*repeatAt b (R.size i)*j)) 0 := by
  apply at_varying_power R.book.pos
  apply ((((R.rep_log b).scale 4).right (j:ℝ)).cast (by ring : 4*(0:ℝ)*j=0)).congr
  filter_upwards with i
  push_cast
  ring

lemma small_gap (b : Bool) (ha : 0 < a) (j : ℕ) (x : ℝ) :
    (R.right b).Upper (fun i => strongGap (sizeLog (R.size i)) j
      (length b (R.size i)) (repeatAt b (R.size i))
      (pulse a (R.size i)) (divisor b (R.size i))) x :=
  (((R.small_pulse b ha x).double (R.repeat_loss b x)).grow (R.gap_factor b j).upper).double
    (R.small_div b x)

lemma cost_power (b : Bool) (j : ℕ) : (R.right b).Rate
    (fun i => sizeLog (R.size i)^j) 0 := (tiny_log R (R.log_right b)).power j
end Meter

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalMoment
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


scoped instance capType (t : ℝ) : Fintype (Γ (cap t)) := by
  have h := principal_grid_norm (cap t)
  rw [Ideal.absNorm_apply,Submodule.cardQuot_apply] at h
  have hi : Finite (Γ (cap t)) := Nat.finite_of_card_ne_zero (h.trans_ne (pow_pos (cap_pos t) 8).ne')
  exact Fintype.ofFinite _

abbrev EGrid (b : Bool) (t : ℝ) := Γ (cap (leftSize b t))
abbrev VGrid (b : Bool) (t : ℝ) := Γ (cap (rightSize b t))

def advantage (e : ℕ) (r : ℝ) := 8 + -8*r*((e:ℝ)+2)

lemma saved {e : ℕ} (h : 1 < ((e:ℝ)+2)*r) : advantage e r < 0 := by
  unfold advantage
  linarith only [h]

namespace Meter
variable (R : Meter l)

lemma cap_card : R.Rate (fun i => (Fintype.card (Γ (cap (R.size i))):ℝ)) 8 :=
  (R.grid_card R.cap_rate).cast (by norm_num)

lemma hi_card (b : Bool) : (R.right b).Rate (fun i => (Fintype.card (VGrid b (R.size i)):ℝ)) 8 :=
  (R.right b).cap_card

lemma lo_card (b : Bool) : (R.left b).Rate (fun i => (Fintype.card (EGrid b (R.size i)):ℝ)) 8 :=
  (R.left b).cap_card

lemma lo_free (b : Bool) : (R.right b).Rate
    (fun i => (Fintype.card (EGrid b (R.size i)):ℝ)) 0 :=
  (R.lo_card b).lift (R.first_last b)

lemma rank_rate (r : ℝ) : R.Rate (fun i => rankCost r (R.size i)) (-8*r) :=
  R.exp_rate _

lemma penalty_rate (e : ℕ) (r : ℝ) :
    R.Rate (fun i => penalty e (rankCost r (R.size i))) (-8*r*((e:ℝ)+2)) := by
  have h := R.rank_rate r
  exact (((h.scale (show 0 < 2*((2*e+1:ℕ):ℝ) by positivity)).pow (e+1)).mul h).cast
    (by push_cast; ring)

lemma extra_factor (b : Bool) (j k : ℕ) : (R.right b).Rate
    (fun i => 2^k*(2*sizeLog (R.size i)^walkPower j)) 0 :=
  ((R.cost_power b _).scale (by norm_num : 0<(2:ℝ))).scale (by positivity)

lemma iid_rate (b : Bool) (e : ℕ) (r : ℝ) : (R.right b).Rate
    (fun i => iidPrice (Fintype.card (VGrid b (R.size i)))
      (rankCost r (rightSize b (R.size i))) (sizeLog (R.size i)) e) (advantage e r) :=
  (R.hi_card b).mul (((R.right b).penalty_rate e r).grow (R.extra_factor b _ _))

lemma flat_rate (b : Bool) (r : ℝ) : (R.right b).Rate
    (fun i => Beside.flatPrice (Fintype.card (VGrid b (R.size i)))
      (rankCost r (rightSize b (R.size i))) (sizeLog (R.size i))) (advantage 1 r) :=
  (R.hi_card b).mul (((R.right b).penalty_rate 1 r).grow (R.extra_factor b _ _))
end Meter

end
end Sixteen.Front.Bridge.Rates

end
