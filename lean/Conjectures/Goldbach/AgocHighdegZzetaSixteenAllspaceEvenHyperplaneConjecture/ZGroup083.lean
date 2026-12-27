import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup082

-- SPDX-License-Identifier: Apache-2.0

section
-- RateFunds
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}


structure Credit (t : ℝ) : Prop where
  pos : 0 < t
  grid : 100*(loss t*t^1000) ≤ grant t
  term : 100*loss t ≤ grant t
  total : 100*grant t ≤ 1/t^2000

lemma Meter.credit (R : Meter l) : ∀ᶠ i in l, Credit (R.size i) := by
  filter_upwards [R.pos,R.loss_price,R.loss_tiny,R.buy] with i ht hg hu hb using ⟨ht,hg,hu,hb⟩

def Rich (t : ℝ) (F : Γ n → ℂ) := (Fintype.card (Γ n):ℝ) ≤ t^1000*sqVol F

lemma Credit.grid_cost (ht : Credit t) (h : X ≤ loss t) (hr : Rich t F) :
    100*(Fintype.card (Γ n)*X) ≤ grant t * sqVol F := by
  have hm : 0 ≤ sqVol F := by unfold sqVol; positivity
  have hh := mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (Fintype.card (Γ n)))
  have hp : 0 ≤ loss t := by have := ht.pos; unfold loss; positivity
  linarith only [hh,mul_le_mul_of_nonneg_right hr hp,mul_le_mul_of_nonneg_right ht.grid hm]

lemma Credit.mass_cost (ht : Credit t) (h : X ≤ loss t) (F : Γ n → ℂ) :
    100*(X*sqVol F) ≤ grant t * sqVol F := by
  have hm : 0 ≤ sqVol F := by unfold sqVol; positivity
  linarith only [mul_le_mul_of_nonneg_right h hm,mul_le_mul_of_nonneg_right ht.term hm]

lemma grant_nn (ht : 0 < t) : 0 ≤ grant t := by unfold grant; positivity

lemma Credit.combine (ht : Credit t) {x y z : ℝ}
    (h₁ : 100*x ≤ grant t*E) (h₂ : 100*y ≤ grant t*E) (h₃ : 100*z ≤ grant t*E)
    (he : 0 ≤ E) : x+y+z ≤ grant t * E := by
  linarith only [h₁,h₂,h₃,mul_nonneg (grant_nn ht.pos) he]

def spots (n : ℕ) [Fintype (Γ n)] (U : Front.Batch) (z : O) (a : ℝ) :=
  univ.filter (fun ξ => a ≤ U.intensity (gridMap n) z ξ)

lemma painted_spots (n : ℕ) [Fintype (Γ n)] (U : Front.Batch) (z : O) (a : ℝ) :
    Painted (spots n U z a) U z a :=
  fun _ h => (mem_filter.mp h).2

lemma shed_spots (h : Weak F U (gridMap n) z a E) : shed (spots n U z a) F ≤ E := by
  rw [shed,approx_error]
  apply le_trans _ h
  apply expect_le_expect
  intro ξ _
  by_cases hh : a ≤ U.intensity (gridMap n) z ξ
  · simp [spots,hh,not_lt.mpr hh]
  simp [spots,hh,lt_of_not_ge hh]

def mainInk (F : Γ n → ℂ) (v : Ink (Γ n)) := through (v (some .main)) F

def stripInk (F : Γ n → ℂ) (v : Ink (Γ n)) := through (v (some .strip)) F

structure Backed (t D : ℝ) (U : Front.Batch) (z : O) (x : ℝ) (F f₁ : Γ n → ℂ) : Prop where
  cost : Bounded f₁ (ink D t)
  energy : sqVol f₁ ≤ D^2*sqVol F
  miss : shed (spots n U z x) f₁ ≤ (D*(1/4:ℝ)^stepK t)^2*sqVol F

lemma backed (h : Registered G (gridMap n) Δ B C S U z k x y v)
    (hk : G.K = stepK t) (hd : C ≤ D) (hf : Bounded F 1) :
    Backed t D U z x F (mainInk F v) := by
  have h₁ := h.mono hd
  refine ⟨?_,h₁.tame.mass _ F,?_⟩
  · rw [ink,← hk]
    exact h₁.tame.weight (l:=.main) trivial hf
  rw [← hk]
  exact shed_spots (h₁.weak (l:=.main) (Or.inl rfl) F)

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateDocket
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}


structure Docket (s : Zoom) (C D t : ℝ) (n : ℕ) : Prop where
  credit : Credit t
  ceiling : (n:ℝ) ≤ s.width 16 t
  floor : s.width 12 t ≤ n
  count : 1 ≤ C
  census : Census C
  price : 0 < D
  only : 1 ≤ radiator (widthA D) t
  range : geoConst K * place s t ≤ width s t
  close : 32*(width s t:ℝ) ≤ n
  norm : exp ((order (widthA D) t:ℝ)*(2:ℝ)^octave t) < (place s t:ℝ)^8
  band : 0 < s.B t
  curve : (coarseCap t * radiator (widthA D) t^order (widthA D) t)^2 ≤ liftCost t*fudge t
  outside : overhang s C (widthA D) t ≤ fudge t
  output : (fudge t/2+fudge t)*(D^2+D^2) ≤ loss t
  spill : liftCost t*((D*(1/4:ℝ)^stepK t)^2+(D*(1/4:ℝ)^stepK t)^2) ≤ loss t
  endcut : 2*(exp (2*t^20*log (sizeLog t))/(t^20)^order (widthA D) t)*
    (coarseCap t * ink D t^2) ≤ loss t
  atoms : (3:ℝ)^groups t ≤ pwr (s.time t) s.β
  logCost : sizeLog t^32 ≤ pwr (s.time t) s.β
  zones : 2*sizeLog t+2 ≤ pwr (s.time t) s.β

lemma Meter.docket (R : Meter l) (s : Zoom) {n : ι → ℕ}
    (hn : R.bulk.Rate (fun i => (n i:ℝ)) 1) (hc : 1 ≤ C) (hC : Census C) (hd : 0 < D) :
    ∀ᶠ i in l, Docket s C D (R.size i) (n i) := by
  have ha := width_pos hd
  filter_upwards [R.credit,R.volume_level s hn,R.radiator_one ha,R.setup_screen s hn,
    R.screen_norm s ha,(R.band s).pos,R.feasible ha,R.limit_out s C ha,R.cut_fudge hd,
    R.cut_lift hd,R.trunc_error hd,R.atoms_limit s,R.log_limit s,R.zone_limit s] with
    i h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄
  exact ⟨h₁,h₂.2,h₂.1,hc,hC,hd,h₃,h₄.1,h₄.2,h₅,by exact_mod_cast h₆,h₇,h₈,h₉,h₁₀,
    h₁₁,h₁₂,h₁₃,h₁₄⟩

abbrev InRange (A J : Row) (t : ℝ) :=
  High.Range A J (sizeLog t) (sizeLog t) (groups t) (octave t) (upper t)

lemma Docket.charges (hd : Docket s C D t n) (hr : InRange A J t)
    (hs : Spread (gridMap n) 1 (s.H t) (pwr (s.time t) s.β))
    (hq : (Q:ℝ) ≤ pwr (s.time t) 1) :
    Charges n (s.H t) A Q (groups t) (sizeLog t) s.β (s.time t) := by
  have h := zones_direct s t hq
  refine ⟨hs,hr.large,hr.used_small (Q:=Q^2) ?_,hd.atoms,hd.logCost,h.2.1.trans hd.zones⟩
  rw [Nat.cast_pow]
  exact h.1

lemma Docket.truncated (hd : Docket s C D t n) (hf : Rich t F) :
    100*(truncLoss n (t^20) (sizeLog t) (order (widthA D) t) *
      (coarseCap t * ink D t^2)) ≤ grant t * sqVol F := by
  rw [truncLoss,mul_assoc]
  exact hd.credit.grid_cost hd.endcut hf

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateOutside
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}


def outdoors (s : Zoom) (f₁ : Γ n → ℂ) (t : ℝ) :=
  ∀ v, f₁ v ≠ 0 → Inner n (s.B t) (blur s) v

lemma Docket.principal (hd : Docket s C D t n)
    (h₁ : Backed t D U z x F f₁) (h₂ : Backed t D U z y F f₂)
    (h : M ≤ fudge t) :
    100*((M/2+fudge t)*(sqVol f₁+sqVol f₂)) ≤ grant t * sqVol F := by
  have hh := hd.credit.mass_cost hd.output F
  rw [mul_assoc,add_mul (D^2) (D^2) (sqVol F)] at hh
  refine le_trans ?_ hh
  have hp : 0 < fudge t := exp_pos _
  have hm := sqVol_nonneg f₁
  have hm' := sqVol_nonneg f₂
  exact mul_le_mul_of_nonneg_left (mul_le_mul
    (add_le_add_left (div_le_div_of_nonneg_right h (by norm_num)) _)
    (add_le_add h₁.energy h₂.energy) (add_nonneg hm hm') (by positivity)) (by norm_num)

lemma Docket.escaped (hd : Docket s C D t n)
    (h₁ : Backed t D U z x F f₁) (h₂ : Backed t D U z y F f₂) :
    100*(liftCost t*(shed (spots n U z x) f₁ + shed (spots n U z y) f₂)) ≤ grant t * sqVol F := by
  have hh := hd.credit.mass_cost hd.spill F
  rw [mul_assoc,add_mul] at hh
  exact le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add h₁.miss h₂.miss) (exp_pos _).le)
    (by norm_num : (0:ℝ) ≤ 100)) hh

set_option maxHeartbeats 700000 in
lemma Docket.exterior (hd : Docket s C D t n)
    (h₁ : Backed t D U z x F f₁) (h₂ : Backed t D U z y F f₂) (hf : Rich t F)
    (hr : InRange A J t) (hp : Padded n (s.B t) (blur s) o (sizeLog t))
    (hi : outdoors s f₁ t) (hq : (Q:ℝ) ≤ pwr (s.time t) 1)
    (hl : LevelBound A (s.H t) k Q (spots n U z x) (spots n U z y) (pwr (s.time t) (-s.β))) :
    LargePart n A J o k Q (sizeLog t) f₁ f₂ (grant t*sqVol F) := by
  have hu : (Q:ℝ) ≤ exp (sizeLog t) := by
    refine hq.trans (exp_le_exp.mpr ?_)
    rw [sizeLog,← s.clock]
    nlinarith [s.tp t,s.dp]
  have he := (over_bound s C (widthA D) t hd.ceiling hq).trans hd.outside
  have ht := hd.credit.pos
  exact hr.large_part hp hd.census (zero_le_one.trans hd.count) hd.only hu
    (pow_pos ht 20) hd.range hd.close hd.norm hd.band (pwr_pos _ _) hl hi
    (show 0 ≤ liftCost t from (exp_pos _).le) (show 0 < fudge t from exp_pos _) hd.curve
    h₁.cost h₂.cost (exp_pos _).le
    (hd.credit.combine (hd.principal h₁ h₂ he) (hd.escaped h₁ h₂)
      (hd.truncated hf) (sqVol_nonneg F))

lemma Large_flip {L : ℝ} (h : LargePart n A J o k Q L f₁ f₂ E) :
    LargePart n A J o k Q L f₂ f₁ E := by
  intro a h₁ h₂
  rw [form_swap]
  exact h a h₁ h₂

lemma Small_flip {L : ℝ} (h : SmallPart n A J o k L f₁ f₂ E) :
    SmallPart n A J o k L f₂ f₁ E := by
  intro a h₁ h₂
  rw [form_swap]
  exact h a h₁ h₂

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateLabels
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}
variable {p : ProductData} {q : ProductData.Tariff p} {r : ℝ}
open High.Flex


def Sized (p : ProductData) (s : Zoom) := 100000000*s.β ≤ p.margin.u*p.feeMin

lemma sized (p : ProductData) : ∃ s : Zoom, Sized p s := by
  let b := min (p.margin.u*p.feeMin/100000000) (1/10000000000)
  have hb : 0 < b := by
    have := p.margin.pos
    have := p.mp
    unfold b
    positivity
  refine ⟨⟨b,hb,min_le_right _ _⟩,?_⟩
  change 100000000*b ≤ _
  linarith only [show b ≤ p.margin.u*p.feeMin/100000000 from min_le_left _ _]

lemma Sized.min (hs : Sized p s) : 100000000*s.β ≤ p.feeMin :=
  hs.trans (mul_le_of_le_one_left p.mp.le (by linarith only [p.margin.small]))

lemma Sized.gap (hs : Sized p s) : 14*s.δ < p.margin.u := by
  have h := (show 100000000*s.β ≤ p.margin.u*p.feeMin from hs).trans
    (mul_le_of_le_one_right p.margin.pos.le (by linarith only [p.ms]))
  linarith only [h,s.delta,s.pos]

structure Fits (p : ProductData) (s : Zoom) (t : ℝ) : Prop where
  sized : Sized p s
  scale : selLog t ≤ 8*(1+p.margin.u)*s.time t

set_option maxRecDepth 4096 in
lemma Meter.fit (R : Meter l) (hs : Sized p s) : ∀ᶠ i in l, Fits p s (R.size i) := by
  have ht := (R.selection.chain (R.zoom_slope s)).lt ((R.zoom s).self.scale (8*(1+p.margin.u)))
    (by linarith only [hs.gap])
  exact ht.mono fun _ e => ⟨hs,e.le⟩

def wall (w t : ℝ) := ⌊exp (4*w*t^100)⌋₊

lemma wall_pos (ha : 0 < a) (t : ℝ) : 1 ≤ wall a t :=
  Nat.le_floor (by rw [Nat.cast_one,one_le_exp_iff]; positivity)

lemma wall_edge (s : Zoom) (t : ℝ) : pwr (s.time t) (495/1000/2) ≤ (wall (495/1000) t:ℝ)+1 := by
  refine le_trans ?_ (Nat.lt_floor_add_one _).le
  apply exp_le_exp.mpr
  rw [← s.clock]
  nlinarith [s.tp t,s.dp]

lemma depth_pos (p : ProductData) (ha : 0 < a) (t : ℝ) :
    1 ≤ Synthesis.depth p.margin a t := by
  have hs : 0 ≤ selLog t := log_natCast_nonneg _
  have hu : 0 ≤ 1/4-2*p.margin.u := by linarith only [p.margin.small]
  exact Nat.le_floor (by rw [Nat.cast_one,one_le_exp_iff]; positivity)

lemma Fits.depth_raw (hf : Fits p s t) (ha : 0 < a) :
    (Synthesis.depth p.margin a t:ℝ) ≤ exp (4*(a-a*p.margin.u)*s.time t) := by
  refine (Nat.floor_le (exp_pos _).le).trans (exp_le_exp.mpr ?_)
  have hu : 0 < 1/4-2*p.margin.u := by linarith only [p.margin.small]
  have he := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf.scale
    (show 0 ≤ 2*a by positivity)) hu.le
  apply he.trans
  have hm : 2*a*(8*(1+p.margin.u))*(1/4-2*p.margin.u) ≤ 4*(a-a*p.margin.u) := by
    linarith only [mul_nonneg ha.le p.margin.pos.le,mul_nonneg ha.le (sq_nonneg p.margin.u)]
  linarith only [mul_le_mul_of_nonneg_right hm (s.tp t)]

lemma Fits.depth_wall (hf : Fits p s t) (ha : 0 < a) :
    (Synthesis.depth p.margin a t:ℝ) ≤ exp (4*a*t^100) := by
  refine (hf.depth_raw ha).trans (exp_le_exp.mpr ?_)
  rw [← s.clock]
  have ht := s.tp t
  linarith only [mul_nonneg (mul_nonneg ha.le p.margin.pos.le) ht,
    mul_nonneg (mul_nonneg ha.le s.dp.le) ht]

lemma Fits.pair (hf : Fits p s t) (ha : 0 < a) (hb : 0 < b) (hr : a+b ≤ r) :
    Synthesis.depth p.margin a t * Synthesis.depth p.margin b t ≤ wall r t := by
  apply Nat.le_floor
  rw [Nat.cast_mul]
  apply (mul_le_mul (hf.depth_wall ha) (hf.depth_wall hb) (Nat.cast_nonneg _) (exp_pos _).le).trans
  rw [← exp_add,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_right hr (by positivity : 0 ≤ t^100)]

end
end Sixteen.Front.Bridge.Rates

end

section
-- RatePair
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}
variable {p : ProductData} {q : ProductData.Tariff p} {r : ℝ}
open High.Flex


lemma Fits.value (hf : Fits p s t) (hx : x ∈ tops q) (ha : ladder p x a) :
    (Synthesis.depth p.margin a t:ℝ) ≤ pwr (s.time t) ((boost x-100000000*s.β)/2) := by
  obtain ⟨hm,ht⟩ := top_props hx
  have hh := p.mp.trans_le hm
  have hu : a ≤ boost x := ha.2.trans (p.label_bounds hh.le ht).2
  have h₁ := (show 100000000*s.β ≤ p.margin.u*p.feeMin from hf.sized).trans
    (mul_le_mul_of_nonneg_left (hm.trans ha.1) p.margin.pos.le)
  refine (hf.depth_raw (hh.trans_le ha.1)).trans (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_right hu (s.tp t),
    mul_le_mul_of_nonneg_right h₁ (s.tp t)]

def quota (p : ProductData) (a b t : ℝ) :=
  Synthesis.depth p.margin a t * Synthesis.depth p.margin b t

lemma Fits.dual (hf : Fits p s t) (hx : x ∈ tops q) (hy : y ∈ tops q)
    (ha : ladder p x a) (hb : ladder p y b) :
    (quota p a b t:ℝ) ≤ pwr (s.time t) ((boost x+boost y-100000000*s.β)/2) := by
  rw [quota,Nat.cast_mul]
  refine (mul_le_mul (hf.value hx ha) (hf.value hy hb) (Nat.cast_nonneg _)
    (pwr_pos _ _).le).trans ?_
  rw [pwr_mul]
  exact pwr_mono (s.tp t) (by linarith only [s.pos])

lemma Fits.quota (hf : Fits p s t) (hx : x ∈ tops q) (hy : y ∈ tops q)
    (ha : ladder p x a) (hb : ladder p y b) :
    (Rates.quota p a b t:ℝ) ≤ pwr (s.time t) 1 :=
  (hf.dual hx hy ha hb).trans (pwr_mono (s.tp t)
    (by linarith only [boost_le (top_props hx).2,boost_le (top_props hy).2,s.pos]))

structure Stage (s : Zoom) (C D t : ℝ) (n : ℕ) [Fintype (Γ n)]
    (p : ProductData) (A J : Row) (z o : O) (U : Front.Batch) (m : ℕ) (r : ℝ) : Prop where
  doc : Docket s C D t n
  fit : Fits p s t
  atlas : Atlas U n (s.H t) z m s.β s.δ s.γ r (s.time t)
  spread : Spread (gridMap n) 1 (s.H t) (pwr (s.time t) s.β)
  data : InRange A J t
  pad : Padded n (s.B t) (blur s) o (sizeLog t)

set_option maxHeartbeats 500000 in
lemma Stage.levels (h : Stage s C D t n p A J z o U m r)
    (hx : x ∈ tops q) (hy : y ∈ tops q) (hxy : x ≤ y)
    (ha : ladder p x a) (hb : ladder p y b) :
    LevelBound A (s.H t) (wall (495/1000) t) (quota p a b t) (spots n U z y) (spots n U z x)
      (pwr (s.time t) (-s.β)) :=
  flex_pairs h.atlas (painted_spots n U z x) (painted_spots n U z y)
    (h.fit.sized.min.trans (top_props hx).1) hxy (top_props hy).2 (wall_edge s t)
    (h.fit.dual hx hy ha hb) (h.doc.charges h.data h.spread (h.fit.quota hx hy ha hb))

lemma Stage.upper_part (h : Stage s C D t n p A J z o U m r)
    (hx : x ∈ tops q) (hy : y ∈ tops q) (hxy : x ≤ y)
    (ha : ladder p x a) (hb : ladder p y b) (h₁ : Backed t D U z x F f₁)
    (h₂ : Backed t D U z y F f₂) (hf : Rich t F) (hi : outdoors s f₂ t) :
    LargePart n A J o (wall (495/1000) t) (quota p a b t) (sizeLog t) f₁ f₂ (grant t*sqVol F) :=
  Large_flip (h.doc.exterior h₂ h₁ hf h.data h.pad hi (h.fit.quota hx hy ha hb)
    (h.levels hx hy hxy ha hb))

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateMerge
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}
variable {p : ProductData} {q : ProductData.Tariff p} {r : ℝ}
open High.Flex
variable {u : Page} {e : ℝ}


lemma coarse_bound (ha : RangeInfo A (sizeLog t)) (hj : Few A n o (groups t))
    (h₁ : 1 ≤ k) (h₂ : 1 ≤ Q) (v : Γ n) :
    |tiled A J (selCentered A k Q) o v| ≤ coarseCap t := by
  obtain ⟨c,hc⟩ := expansion_exists ha h₁ h₂
  rw [hc.eq,tiled,weight,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (avoid_abs _ _)).trans
    (mix_sup ha hc.coeff (hj v))

structure Provision (u : Page) (p : ProductData) (G : Gauge) (C : ℝ) (o : O)
    (n : ℕ) [Fintype (Γ n)] : Prop where
  credit : Credit u.t
  step : G.K = stepK u.t
  order : G.H = stepH u.t
  degree : u.h = odds u.t
  main : RangeInfo (u.top p) (sizeLog u.t)
  strip : RangeInfo u.middle (sizeLog u.t)
  coarse : Few (u.top p) n o (groups u.t)
  fine : Few u.middle n o (places u.t)
  thick : 4*coarseCap u.t*C^2*(1/4:ℝ)^stepK u.t ≤ grant u.t
  thin : 4*fineCap u.t*C^2*(1/4:ℝ)^stepH u.t ≤ grant u.t

abbrev localPart (u : Page) (p : ProductData) (o : O) (r : ℝ)
    (F f₁ f₂ : Γ n → ℂ) :=
  SmallPart n (u.top p) (u.small ∪ u.middle) o (wall r u.t) (sizeLog u.t) f₁ f₂
    (grant u.t*sqVol F)

abbrev fourParts (u : Page) (p : ProductData) (o : O) (r : ℝ)
    (F f₁ f₂ : Γ n → ℂ) :=
  SmallPart n (u.top p) (u.small ∪ u.middle) o (wall r u.t) (sizeLog u.t) f₁ f₂
    (4*(grant u.t*sqVol F))

abbrev remote (u : Page) (p : ProductData) (o : O) (r a b : ℝ)
    (F f₁ f₂ : Γ n → ℂ) :=
  LargePart n (u.top p) (u.small ∪ u.middle) o (wall r u.t) (quota p a b u.t)
    (sizeLog u.t) f₁ f₂ (grant u.t*sqVol F)

lemma four_of_one (ht : 0 < u.t) (h : localPart u p o r F f₁ f₂) :
    fourParts u p o r F f₁ f₂ := by
  intro c hc he
  exact (h c hc he).trans (le_mul_of_one_le_left
    (mul_nonneg (grant_nn ht) (sqVol_nonneg F)) (by norm_num))

lemma Fits.empty (h : Fits p s u.t) (ht : 0 < u.t)
    (ha : 0 < a) (hb : 0 < b) (hr : a+b ≤ r) :
    remote u p o r a b F f₁ f₂ :=
  large_nil (h.pair ha hb hr) (mul_nonneg (grant_nn ht) (sqVol_nonneg F))

lemma Credit.sum (h : Credit t) (h₁ : M ≤ 5*(grant t*sqVol F)) (h₂ : X ≤ grant t) :
    M + X*sqVol F ≤ 1/t^2000*sqVol F := by
  have hp := sqVol_nonneg F
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ hp,
    mul_le_mul_of_nonneg_right h.total hp,mul_nonneg (grant_nn h.pos) hp]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma Provision.join (h : Provision u p G C o n) (ha : 0 < a) (hb : 0 < b) (hr : 0 < r)
    (h₁ : Tame G (gridMap n) Δ B C v) (h₂ : Tame G (gridMap n) Δ B C w)
    (hl : fourParts u p o r F (mainInk F v) (mainInk F w))
    (hu : remote u p o r a b F (mainInk F v) (mainInk F w)) :
    u.main p o a b F (through (v none) F) (through (w none) F) := by
  have ha' := depth_pos p ha u.t
  have hb' := depth_pos p hb u.t
  have hh := joined h.main (wall_pos hr u.t) ha' hb' hl hu
  have hc : 0 < coarseCap u.t := by
    have := h.credit.pos
    unfold coarseCap sizeLog
    positivity
  apply le_trans (h₁.recover h₂ (Or.inl rfl : Trial .main)
    (coarse_bound h.main h.coarse ha' hb') hc hh)
  apply h.credit.sum (by linarith only)
  rw [Gauge.error,h.step]
  exact h.thick

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma Provision.middle (h : Provision u p G C o n)
    (h₁ : Tame G (gridMap n) Δ B C v) (h₂ : Tame G (gridMap n) Δ B C w)
    (hl : ‖form (u.fine o) (stripInk F v) (stripInk F w)‖ ≤ grant u.t*sqVol F) :
    u.minor o F (through (v none) F) (through (w none) F) := by
  have hc : 0 < Strip.limit (places u.t) u.h (sizeLog u.t) := by unfold Strip.limit; positivity
  apply le_trans (h₁.recover h₂ (Or.inr rfl : Trial .strip)
    (fun x => Strip.centered_bound h.strip h.fine x u.h u.small) hc hl)
  apply h.credit.sum (le_mul_of_one_le_left (mul_nonneg (grant_nn h.credit.pos)
    (sqVol_nonneg _)) (by norm_num))
  rw [Gauge.error,h.order,h.degree]
  exact h.thin

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateThree
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}
variable {p : ProductData} {q : ProductData.Tariff p} {r : ℝ}
open High.Flex
variable {u : Page} {e : ℝ}


variable {j₀ : Center S} {v₁ v₂ w₁ w₂ : Ink (Γ n)}

lemma split_ink (h : ∀ l ξ, v l ξ = v₁ l ξ+v₂ l ξ) (F : Γ n → ℂ) :
    mainInk F v - mainInk F v₂ = mainInk F v₁ := by
  rw [sub_eq_iff_eq_add]
  funext i
  simp only [mainInk,through,wedgeInv,Pi.add_apply,h,Complex.ofReal_add, add_mul,expect_add_distrib]

lemma local_three (ht : 0 < u.t)
    (hv : ∀ l ξ, v l ξ = v₁ l ξ+v₂ l ξ) (hw : ∀ l ξ, w l ξ = w₁ l ξ+w₂ l ξ)
    (ha : localPart u p o r F (mainInk F v₁) (mainInk F w))
    (hb : localPart u p o r F (mainInk F w₁) (mainInk F v₂))
    (hc : localPart u p o r F (mainInk F v₂) (mainInk F w₂)) :
    fourParts u p o r F (mainInk F v) (mainInk F w) := by
  intro c h₁ h₂
  rw [form_split _ _ _ (mainInk F v₂) (mainInk F w₂),split_ink hv,split_ink hw]
  apply le_trans (norm_add_le _ _)
  apply le_trans (add_le_add (le_trans (norm_add_le _ _) (add_le_add
    (hc c h₁ h₂) (ha c h₁ h₂))) (Small_flip hb c h₁ h₂))
  linarith only [mul_nonneg (grant_nn ht) (sqVol_nonneg F)]

def Raised (u : Page) (p : ProductData) (x : ℝ) (F : Γ n → ℂ) (o z : O)
    (S : Suite) (G : Gauge) (k : ℕ) (Δ : AddSubgroup O) (B C : ℝ) :=
  ∀ v w, Carries G (gridMap n) Δ B C (tower S) (raisedAt p) z k v →
    Carries G (gridMap n) Δ B C (S (true,false)) (x-6*G.d) z k w →
    localPart u p o (495/1000) F (mainInk F v) (mainInk F w)

def Single (u : Page) (p : ProductData) (F : Γ n → ℂ) (o z : O)
    (S : Suite) (G : Gauge) (Δ : AddSubgroup O) (B C : ℝ) :=
  ∀ (j₀ : Center S) (v w : Ink (Γ n)),
    let h := z * ((tower S).scale j₀.1 j₀.2 : O)
    Focus G (gridMap n) Δ B C (tower S).V h sideAt v →
    Focus G (gridMap n) Δ B C (tower S).V h sideAt w →
    localPart u p o (495/1000) F (mainInk F v) (mainInk F w)

lemma critical_pair (ht : 0 < u.t) (hx : p.critical x) (hy : p.critical y)
    (hr : Raised u p x F o z S G k Δ B C) (hs : Raised u p y F o z S G k Δ B C)
    (h₀ : Single u p F o z S G Δ B C)
    (hv : Marked G (gridMap n) Δ B C p S U z k j₀ x v)
    (hw : Marked G (gridMap n) Δ B C p S U z k j₀ y w) :
    fourParts u p o (495/1000) F (mainInk F v) (mainInk F w) := by
  obtain ⟨v₁,v₂,he,h₁,h₂,h₃⟩ := hv.cross hx
  obtain ⟨w₁,w₂,hf,h₄,_,h₅⟩ := hw.cross hy
  exact local_three ht he hf (hs _ _ h₁ (hw.reg.lanes _))
    (hr _ _ h₄ (h₂.lanes _)) (h₀ j₀ _ _ h₃ h₅)

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateNear
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}
variable {p : ProductData} {q : ProductData.Tariff p} {r : ℝ}
open High.Flex
variable {u : Page} {e : ℝ}
variable {lo : ProductData.Low p} {V : Front.Batch} {j₀ : Center S} {θ : ℝ}


def LanePair (u : Page) (p : ProductData) (F : Γ n → ℂ) (o z z' : O)
    (S : Suite) (G : Gauge) (k : ℕ) (Δ : AddSubgroup O) (B C x y r : ℝ) :=
  ∀ v w, Carries G (gridMap n) Δ B C (S (true,false)) (x-6*G.d) z k v →
    Carries G (gridMap n) Δ B C (tower S) (y-6*G.d) z' k w →
    localPart u p o r F (mainInk F v) (mainInk F w)

def StripPair (u : Page) (F : Γ n → ℂ) (o z z' : O)
    (S : Suite) (G : Gauge) (k : ℕ) (Δ : AddSubgroup O) (B C x y : ℝ) :=
  ∀ (v w : Ink (Γ n)), Carries G (gridMap n) Δ B C (S (false,false)) (x-6*G.d) z k v →
    Carries G (gridMap n) Δ B C (S (false,true)) (y-6*G.d) z' k w →
    ‖form (u.fine o) (stripInk F v) (stripInk F w)‖ ≤ grant u.t*sqVol F

def LocalTop (u : Page) (q : p.Tariff) (F : Γ n → ℂ) (o z : O)
    (S : Suite) (G : Gauge) (k : ℕ) (Δ : AddSubgroup O) (B C : ℝ) :=
  ∀ x ∈ tops q, ∀ y ∈ tops q, x ≤ y → (∃ r, 0 < r ∧
    (p.label x+p.label y ≤ r ∨ r = 495/1000) ∧
    LanePair u p F o z z S G k Δ B C x y r) ∨
    p.critical x ∧ p.critical y ∧ Raised u p x F o z S G k Δ B C ∧
      Raised u p y F o z S G k Δ B C ∧ Single u p F o z S G Δ B C

structure LocalTests (u : Page) (q : p.Tariff) (lo : p.Low) (F : Γ n → ℂ) (o z : O)
    (S : Suite) (G : Gauge) (k : ℕ) (Δ : AddSubgroup O) (B C : ℝ) : Prop where
  high : LocalTop u q F o z S G k Δ B C
  medium : ∀ a ∈ lo.list,
    LanePair u p F o z z S G k Δ B C ((a/2)^2) ((a/2)^2) (9/4*a)
  strip : ∀ x ∈ rows q lo, ∀ y ∈ rows q lo, StripPair u F o z z S G k Δ B C x y

structure Border (u : Page) (lo : p.Low) (F : Γ n → ℂ) (o z : O) (V : Front.Batch)
    (S : Suite) (G : Gauge) (k : ℕ) (Δ : AddSubgroup O) (B C x : ℝ) : Prop where
  pair : ∀ i j, LanePair u p F o (z*V.raw i) (z*V.raw j) S G k Δ B C x x (3*lo.s)
  strip : ∀ i j, StripPair u F o (z*V.raw i) (z*V.raw j) S G k Δ B C x x

lemma LocalTests.select (h : LocalTests u q lo F o z S G k Δ B C) (ht : 0 < u.t)
    (hx : x ∈ tops q) (hy : y ∈ tops q) (hxy : x ≤ y)
    (hv : Marked G (gridMap n) Δ B C p S U z k j₀ x v)
    (hw : Marked G (gridMap n) Δ B C p S U z k j₀ y w) :
    ∃ r, 0 < r ∧ (p.label x+p.label y ≤ r ∨ r = 495/1000) ∧
      fourParts u p o r F (mainInk F v) (mainInk F w) := by
  rcases h.high x hx y hy hxy with ⟨r,hr,hc,h₁⟩|⟨hp,hq,h₁,h₂,h₃⟩
  · exact ⟨r,hr,hc,four_of_one ht (h₁ _ _ (hv.reg.lanes _) (hw.reg.lanes _))⟩
  exact ⟨495/1000,by norm_num,Or.inr rfl,critical_pair ht hp hq h₁ h₂ h₃ hv hw⟩

end
end Sixteen.Front.Bridge.Rates

end

section
-- RateFull
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {n k m Q : ℕ} [Fintype (Γ n)] {s : Zoom} {t C D L E M X P B : ℝ}
  {F f₁ f₂ : Γ n → ℂ} {z o : O} {A J : Row} {G : Gauge} {U : Front.Batch}
  {Δ : AddSubgroup O} {v w : Ink (Γ n)} {S : Suite} {x y : ℝ}
variable {p : ProductData} {q : ProductData.Tariff p} {r : ℝ}
open High.Flex
variable {u : Page} {e : ℝ}
variable {lo : ProductData.Low p} {V : Front.Batch} {j₀ : Center S} {θ : ℝ}


structure Wide (u : Page) (p : ProductData) (F : Γ n → ℂ) (o z : O) (U : Front.Batch)
    (s : Zoom) (G : Gauge) (Δ : AddSubgroup O) (B C : ℝ) : Prop where
  provision : Provision u p G C o n
  fit : Fits p s u.t
  rich : Rich u.t F
  weight : Bounded F 1
  room : ∀ v, Tame G (gridMap n) Δ B C v → outdoors s (mainInk F v) u.t
  level : ∃ (L D r : ℝ) (m : ℕ), C ≤ D ∧
    Stage s L D u.t n p (u.top p) (u.small ∪ u.middle) z o U m r

set_option maxRecDepth 4096 in
lemma Wide.remote (h : Wide u p F o z U s G Δ B C)
    (hx : x ∈ tops q) (hy : y ∈ tops q) (hxy : x ≤ y)
    (ha : ladder p x a) (hb : ladder p y b)
    (hv : Marked G (gridMap n) Δ B C p S U z k j₀ x v)
    (hw : Marked G (gridMap n) Δ B C p S U z k j₀ y w)
    (hr : p.label x+p.label y ≤ r ∨ r = 495/1000) :
    Rates.remote u p o r a b F (mainInk F v) (mainInk F w) := by
  rcases hr with he|rfl
  · exact h.fit.empty h.provision.credit.pos
      ((p.mp.trans_le (top_props hx).1).trans_le ha.1)
      ((p.mp.trans_le (top_props hy).1).trans_le hb.1) ((add_le_add ha.2 hb.2).trans he)
  obtain ⟨L,D,r,m,hc,hs⟩ := h.level
  exact hs.upper_part hx hy hxy ha hb (backed hv.reg h.provision.step hc h.weight)
    (backed hw.reg h.provision.step hc h.weight) h.rich (h.room _ hw.reg.tame)

set_option maxRecDepth 4096 in
theorem Wide.tests (h : Wide u p F o z U s G Δ B C) (hl : LocalTests u q lo F o z S G k Δ B C) :
    MainTests u q lo G C S U z k Δ B o F := by
  have ht := h.provision.credit.pos
  constructor
  · intro x hx y hy hxy a b ha hb j v w hv hw
    obtain ⟨r,hr,he,h₀⟩ := hl.select ht hx hy hxy hv hw
    have hp := (p.mp.trans_le (top_props hx).1).trans_le ha.1
    have hp' := (p.mp.trans_le (top_props hy).1).trans_le hb.1
    exact h.provision.join hp hp' hr hv.reg.tame hw.reg.tame h₀
      (h.remote hx hy hxy ha hb hv hw he)
  · intro a ha v hv
    have hp := (lo.each ha).1
    have hh := hl.medium a ha _ _ (hv.lanes _) (hv.lanes _)
    exact h.provision.join hp hp (by positivity : 0 < 9/4*a) hv.tame hv.tame
      (four_of_one ht hh) (h.fit.empty ht hp hp (by linarith only [hp]))
  intro x hx y hy a b v w hv hw
  exact h.provision.middle hv.tame hw.tame (hl.strip x hx y hy _ _ (hv.lanes _) (hw.lanes _))

set_option maxRecDepth 4096 in
theorem Wide.side (h : Wide u p F o z U s G Δ B C) (hl : Border u lo F o z V S G k Δ B C x)
    (W : Front.Batch) : SideTests u p G C S W V z k Δ B lo.s x o F := by
  intro i j v w hv hw
  have ht := h.provision.credit.pos
  have hp := lo.pos
  have hh := hl.pair i j _ _ (hv.lanes _) (hw.lanes _)
  exact ⟨h.provision.join hp hp (by positivity : 0 < 3*lo.s) hv.tame hw.tame
      (four_of_one ht hh) (h.fit.empty ht hp hp (by linarith only [hp])),
    h.provision.middle hv.tame hw.tame (hl.strip i j _ _ (hv.lanes _) (hw.lanes _))⟩

end
end Sixteen.Front.Bridge.Rates

end
