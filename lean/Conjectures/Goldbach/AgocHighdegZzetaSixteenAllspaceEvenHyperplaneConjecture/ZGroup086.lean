import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup085

-- SPDX-License-Identifier: Apache-2.0

section
-- LocalRoute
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


def Sent (b : Bool) (t : ℝ) (H : ℕ) (D : ℝ) (z : O)
    {N : ℕ} [Fintype (Γ N)] (P : Matrix (Γ N) (Γ N) ℂ) (F f₁ : Γ n → ℂ) :=
  Routed f₁ H z P (t^41) (bleed b t) ((D*residual b t)^2*sqVol F)
    (D^2*sqVol F) (sizeInk b D t)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma Invoice.main (hb : Invoice true v.t n H a D u r w e)
    (hi : Intervals p v) (hf : Rich v.t F) (hz : z ≠ 0) (hj : Few (v.top p) n o (groups v.t))
    {P₁ : Matrix (EGrid true v.t) (EGrid true v.t) ℂ}
    {P₂ : Matrix (VGrid true v.t) (VGrid true v.t) ℂ}
    (hl : Compression P₁ (rankCost u (leftSize true v.t)))
    (hp : Compression P₂ (rankCost r (rightSize true v.t)))
    (h₁ : Sent true v.t H D z P₁ F f₁) (h₂ : Sent true v.t H D z P₂ F f₂) :
    localPart v p o w F f₁ f₂ := by
  have ht := hb.ticket
  have ha : 0 < allow true v.t := exp_pos _
  have he : 0 ≤ bleed true v.t := (exp_pos _).le
  have hr : 0 ≤ factor true v.t := (exp_pos _).le
  have hh := hb.debt
  change billMain v.t n H a D r e ≤ _ at hh
  unfold billMain at hh
  exact High.small_part (N:=cap (leftSize true v.t)) (V:=cap (rightSize true v.t))
    (hb.track.regime hi) hz ht.spaced ht.height ht.turns hl hp
    ha.le (show 0 < pivotTime true v.t from exp_pos _) hb.comp (hb.track.primes hi) hj
    hr ha he ht.cap h₁ h₂ (mul_nonneg (grant_nn ht.credit.pos) (sqVol_nonneg F))
    (ht.budget hf hh)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma Invoice.strip (hb : Invoice false v.t n H a D u r w e)
    (hi : Intervals p v) (hf : Rich v.t F) (hz : z ≠ 0) (hj : Few v.middle n o (places v.t))
    {P₁ : Matrix (EGrid false v.t) (EGrid false v.t) ℂ}
    {P₂ : Matrix (VGrid false v.t) (VGrid false v.t) ℂ}
    (hl : Compression P₁ (rankCost u (leftSize false v.t)))
    (hp : Compression P₂ (rankCost r (rightSize false v.t)))
    (h₁ : Sent false v.t H D z P₁ F f₁) (h₂ : Sent false v.t H D z P₂ F f₂) :
    ‖form (v.fine o) f₁ f₂‖ ≤ grant v.t*sqVol F := by
  have ht := hb.ticket
  have ha : 0 < allow false v.t := exp_pos _
  have he : 0 ≤ bleed false v.t := (exp_pos _).le
  have hr : 0 ≤ factor false v.t := (exp_pos _).le
  have hh := hb.debt
  change billStrip v.t n H a D r e ≤ _ at hh
  unfold billStrip at hh
  have hI : 1 ≤ upper v.t := le_trans (by decide) (hi.size true)
  have hu : ∀ P ∈ v.middle, Ideal.absNorm P ≤ upper v.t := by
    intro P hP
    rw [← hi.middle]
    exact (selUpper_mem.mp hP).2.2
  rw [Page.fine,hi.steps]
  exact Strip.local_estimate (N:=cap (leftSize false v.t)) (T:=cap (rightSize false v.t))
    (I:=upper v.t) (a':=odds v.t) (hb.track.regime hi) hz
    ht.spaced ht.height ht.turns hI hu hl hp ha.le (show 0 < pivotTime false v.t from exp_pos _)
    hb.comp (hb.track.primes hi) hj hr ha he ht.cap h₁ h₂
    (mul_nonneg (grant_nn ht.credit.pos) (sqVol_nonneg F)) (ht.budget hf hh)

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalDress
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
variable {G : Gauge} {S : Suite} {U : Front.Batch} {Δ : AddSubgroup O} {B C x y : ℝ}
  {α β : Ink (Γ n)} {P₀ : Deck} {i i' : Oˣ} {c₀ : Bool}


def tier (b : Bool) : Tier := if b then .main else .strip
def logRadius (b c : Bool) (t : ℝ) := if c then rightSize b t else leftSize b t
def radius (b c : Bool) (t : ℝ) := cap (logRadius b c t)

def realInk (b : Bool) (F : Γ n → ℂ) (α : Ink (Γ n)) := through (α (some (tier b))) F

lemma trial_tier (b : Bool) : Trial (tier b) := by cases b <;> simp [Trial,tier]

structure OnTime (G : Gauge) (k : ℕ) (t C D : ℝ) : Prop where
  main : G.K = stepK t
  strip : G.H = stepH t
  cost : C ≤ D
  lens : 2*lensPrice G.n G.d k*C ≤ D

lemma OnTime.deg (h₀ : OnTime G k t C D) (b : Bool) :
    G.cost (tier b) = degree b t := by
  cases b <;> simp only [tier,Gauge.cost,h₀.main,h₀.strip,degree,ite_true,Bool.false_eq_true,ite_false]

lemma OnTime.left (h₀ : OnTime G k t C D) (b : Bool) :
    G.error (tier b) = residual b t := by
  cases b <;> simp only [tier,Gauge.error,h₀.main,h₀.strip,residual,degree,
    ite_true,Bool.false_eq_true,ite_false]

structure SizedFor (G : Gauge) (b c : Bool) (t : ℝ) (U : Front.Batch) : Prop where
  range : ∃ f : ℕ, sizeFits U 1 f ∧ 64*(f:ℝ)/radius b c t/G.d^2 ≤ bleed b t

def Handy (b c : Bool) (t : ℝ) (H : ℕ) (z : O) (i : Oˣ) (P : Deck) :=
  ∀ g h, Short (cap (logRadius b c t)) H z (i*P.scale g h)

structure Fitted (b c : Bool) (G : Gauge) (t : ℝ) (H : ℕ) (z : O) (i : Oˣ)
    (P : Deck) (Δ : AddSubgroup O) (B : ℝ) : Prop where
  sizing : SizedFor G b c t P.V
  space : Spaced P.S (t^41)
  read : P.Readable (z*(i:O)) Δ B
  near : Handy b c t H z i P

lemma Fitted.route (h₀ : Fitted b c₀ G t H z i P₀ Δ B)
    (h₁ : OnTime G k t C D) (hf : Bounded F 1)
    (hv : Carries G (gridMap n) Δ B C P₀ x (z*(i:O)) k α) :
    Sent b t H D z (frame (cap (logRadius b c₀ t)) P₀.V 1 x) F (realInk b F α) := by
  obtain ⟨f,he,ha⟩ := h₀.sizing.range
  have hh := hv.send (trial_tier b) h₀.read h₀.space h₀.near he ha hf h₁.lens
  rw [h₁.left b,h₁.deg b] at hh
  exact hh

lemma Fitted.plain (h₀ : Fitted b c₀ G t H z 1 P₀ Δ B)
    (h₁ : OnTime G k t C D) (hf : Bounded F 1)
    (hv : Carries G (gridMap n) Δ B C P₀ x z k α) :
    Sent b t H D z (frame (cap (logRadius b c₀ t)) P₀.V 1 x) F (realInk b F α) :=
  h₀.route h₁ hf (by simpa using hv)

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalReady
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
variable {G : Gauge} {S : Suite} {U : Front.Batch} {Δ : AddSubgroup O} {B C x y : ℝ}
  {α β : Ink (Γ n)} {P₀ : Deck} {i i' : Oˣ} {c₀ : Bool}


def RankAt (b c : Bool) (t : ℝ) (U : Front.Batch) (x r : ℝ) :=
  Compression (frame (cap (logRadius b c t)) U 1 x) (rankCost r (logRadius b c t))

structure Vivid (v : Page) (p : ProductData) (G : Gauge) (o z : O) (F : Γ n → ℂ)
    (k : ℕ) (C D : ℝ) : Prop where
  intervals : Intervals p v
  clock : OnTime G k v.t C D
  rich : Rich v.t F
  weight : Bounded F 1
  nonzero : z ≠ 0
  main : Few (v.top p) n o (groups v.t)
  strip : Few v.middle n o (places v.t)

def Near (v : Page) (G : Gauge) (S : Suite) (H : ℕ) (z : O) (i : Oˣ)
    (Δ : AddSubgroup O) (B : ℝ) :=
  ∀ b c, Fitted b c G v.t H z i (S (b,c)) Δ B

lemma Fitted.direct (h₀ : Fitted true true G v.t H z 1 P₀ Δ B)
    (h₁ : OnTime G k v.t C D) (g : P₀.W.I) (h : P₀.S.I)
    (hv : Focus G (gridMap n) Δ B C P₀.V (z*(P₀.scale g h:O)) sideAt α) :
    ReadyRay (mainInk F α) H z (frame (cap (rightSize true v.t)) P₀.V 1 sideAt)
      (bleed true v.t) ((D*residual true v.t)^2*sqVol F) (P₀.scale g h) := by
  obtain ⟨f,he,ha⟩ := h₀.sizing.range
  have hs := h₀.near g h
  rw [one_mul] at hs
  have hp := (hv.mono h₁.cost).route (trial_tier true) hs he ha F
  rw [h₁.left true] at hp
  exact hp

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
lemma Vivid.single (h₀ : Vivid v p G o z F k C D) (hb : FocusBill v.t n H a D r)
    (hu : Near v G S H z 1 Δ B)
    (hc : RankAt true true v.t (tower S).V sideAt r) :
    Single v p F o z S G Δ B C := by
  intro j₀ α β loc hα hβ
  have hu' : Fitted true true G v.t H z 1 (tower S) Δ B := hu _ _
  have hx := (hα.tame.mono h₀.clock.cost)
  have hy := (hβ.tame.mono h₀.clock.cost)
  have hx' := hx.weight ((trial_tier true).good G) h₀.weight
  have hy' := hy.weight ((trial_tier true).good G) h₀.weight
  rw [h₀.clock.deg] at hx' hy'
  have ht := hb.ticket
  have ha : 0 < allow true v.t := exp_pos _
  have he : 0 ≤ bleed true v.t := (exp_pos _).le
  have hr : 0 ≤ factor true v.t := (exp_pos _).le
  have hh := hb.debt
  unfold billFocus at hh
  exact Beside.same (N:=cap (rightSize true v.t)) (hb.track.regime h₀.intervals)
    h₀.nonzero ht.height ht.turns hc ha (hb.track.primes h₀.intervals) h₀.main
    hr ha he ht.cap (hu'.direct h₀.clock j₀.1 j₀.2 hα)
    (hu'.direct h₀.clock j₀.1 j₀.2 hβ) hx' hy' (hx.mass _ F) (hy.mass _ F)
    (ht.budget h₀.rich hh)

end
end Sixteen.Front.Bridge.Rates

end

section
-- LocalDual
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
variable {G : Gauge} {S : Suite} {U : Front.Batch} {Δ : AddSubgroup O} {B C x y : ℝ}
  {α β : Ink (Γ n)} {P₀ : Deck} {i i' : Oˣ} {c₀ : Bool}


def Reading (S : Suite) (b c : Bool) (t d x r : ℝ) :=
  RankAt b c t (S (b,c)).V (x-6*d) r

namespace Vivid
variable (h₀ : Vivid v p G o z F k C D)
include h₀

lemma translated (hb : Invoice true v.t n H a D u r w e)
    (h₁ : Near v G S H z i Δ B) (h₂ : Near v G S H z i' Δ B)
    (hx : Reading S true false v.t G.d x u) (hy : Reading S true true v.t G.d y r) :
    LanePair v p F o (z*(i:O)) (z*(i':O)) S G k Δ B C x y w := by
  intro α β hα hβ
  exact hb.main h₀.intervals h₀.rich h₀.nonzero h₀.main hx hy
    ((h₁ true false).route h₀.clock h₀.weight hα)
    ((h₂ true true).route h₀.clock h₀.weight hβ)

lemma pair (hb : Invoice true v.t n H a D u r w e)
    (h₁ : Near v G S H z 1 Δ B)
    (hx : Reading S true false v.t G.d x u) (hy : Reading S true true v.t G.d y r) :
    LanePair v p F o z z S G k Δ B C x y w := by
  simpa using h₀.translated hb h₁ h₁ hx hy

lemma raised (hb : Invoice true v.t n H a D u r (495/1000) e)
    (h₁ : Near v G S H z 1 Δ B)
    (hx : Reading S true false v.t G.d x u) (hy : RankAt true true v.t (tower S).V (raisedAt p) r) :
    Raised v p x F o z S G k Δ B C := by
  intro α β hα hβ
  exact Small_flip (hb.main h₀.intervals h₀.rich h₀.nonzero h₀.main hx hy
    ((h₁ true false).plain h₀.clock h₀.weight hβ)
    ((h₁ true true).plain h₀.clock h₀.weight hα))

lemma border (hb : Invoice false v.t n H a D u r w e)
    (h₁ : Near v G S H z i Δ B) (h₂ : Near v G S H z i' Δ B)
    (hx : Reading S false false v.t G.d x u) (hy : Reading S false true v.t G.d y r) :
    StripPair v F o (z*(i:O)) (z*(i':O)) S G k Δ B C x y := by
  intro α β hα hβ
  exact hb.strip h₀.intervals h₀.rich h₀.nonzero h₀.strip hx hy
    ((h₁ false false).route h₀.clock h₀.weight hα)
    ((h₂ false true).route h₀.clock h₀.weight hβ)

lemma slice (hb : Invoice false v.t n H a D u r w e)
    (h₁ : Near v G S H z 1 Δ B)
    (hx : Reading S false false v.t G.d x u) (hy : Reading S false true v.t G.d y r) :
    StripPair v F o z z S G k Δ B C x y := by
  simpa using h₀.border hb h₁ h₁ hx hy
end Vivid

end
end Sixteen.Front.Bridge.Rates

end

section
-- TierRoom
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}


variable {x y : ℝ} {p : ProductData} {q : ProductData.Tariff p} {lo : ProductData.Low p}

def RoomFor (d x r : ℝ) :=
  ∃ y : ℝ, 0 < y ∧ d+y^3+d ≤ x-6*d ∧ exponent d y-1 < -r*(1+4*d)

lemma room_for (hr : 0 < r) (hx : r^3 < x) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, RoomFor d x r := by
  have hm : Tendsto (fun y : ℝ => y^3) (𝓝[>] r) (𝓝 (r^3)) :=
    (tendsto_nhdsWithin_of_tendsto_nhds (continuousAt_id.pow 3))
  obtain ⟨y,h₁,h₂⟩ := ((hm.eventually (gt_mem_nhds hx)).and self_mem_nhdsWithin).exists
  have hy : r < y := h₂
  have h₃ : ContinuousAt (fun d : ℝ => 8*d+y^3) 0 := by fun_prop
  have h₄ : ContinuousAt (fun d : ℝ => exponent d y-1+r*(1+4*d)) 0 := by
    unfold exponent
    fun_prop (disch := norm_num)
  have he := h₃.eventually (gt_mem_nhds (show 8*0+y^3 < x by linarith only [h₁]))
  have hu := h₄.eventually (gt_mem_nhds
    (show exponent 0 y-1+r*(1+4*0) < 0 by unfold exponent; linarith only [hy]))
  apply eventually_nhdsWithin_of_eventually_nhds
  filter_upwards [he,hu] with d hd₁ hd₂
  exact ⟨y,hr.trans hy,by linarith only [hd₁],by linarith only [hd₂]⟩

def Allowed (d x w : ℝ) :=
  ∃ (e : ℕ) (r : ℝ), ProductData.CrossOrder w r e ∧ 0 < r ∧ RoomFor d x r

lemma allowed (h₀ : ProductData.Budget x w) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Allowed d x w := by
  obtain ⟨e,r,he,hr,hx⟩ := h₀
  exact (room_for hr hx).mono fun _ h => ⟨e,r,he,hr,h⟩

lemma basic_room (hx : 0 < x) (hx' : x ≤ 1) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, RoomFor d x (x/2) := by
  have hp : 0 < x/2 := by positivity
  apply room_for hp
  have hh : (x/2)^3 ≤ (x/2)^1 := pow_le_pow_of_le_one hp.le
    (by linarith only [hx']) (by decide)
  rw [pow_one] at hh
  linarith only [hh,hx]

def Thresholds (p : ProductData) (d x y : ℝ) :=
  (∃ w, Allowed d y w ∧ (p.label x+p.label y < w ∨ w = 495/1000)) ∨
    p.critical x ∧ p.critical y

lemma eligible (p : ProductData) (hx : 0 < x) (hy : x ≤ y) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, Thresholds p d x y := by
  rcases p.order_cases hx hy with ⟨w,hw,h₁⟩|e'
  · exact (allowed hw).mono fun _ h => Or.inl ⟨_,h,h₁⟩
  exact Eventually.of_forall fun _ => Or.inr e'

structure RegularLevels (q : p.Tariff) (lo : p.Low) (d : ℝ) : Prop where
  pos : 0 < d
  row : ∀ x ∈ rows q lo, RoomFor d x (x/2)
  high : ∀ x ∈ tops q, ∀ y ∈ tops q, x ≤ y → Thresholds p d x y
  medium : ∀ x ∈ lo.list, Allowed d ((x/2)^2) (9/4*x)
  raised : Allowed d (raisedAt p) (495/1000)
  focus : RoomFor d sideAt (37/100)

end
end Sixteen.Front.Bridge.Rates

end

section
-- TierChoose
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {x y θ : ℝ} {p : ProductData} {q : ProductData.Tariff p} {lo : ProductData.Low p}


lemma regular_levels (q : p.Tariff) (lo : p.Low) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, RegularLevels q lo d := by
  have h₁ : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ rows q lo, RoomFor d x (x/2) :=
    (eventually_all_finset _).2 fun _ hx => basic_room (row_props hx).1 (row_props hx).2
  have h₂ : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ tops q, ∀ y ∈ tops q,
      x ≤ y → Thresholds p d x y := by
    apply (eventually_all_finset _).2
    intro x hx
    apply (eventually_all_finset _).2
    intro y _
    by_cases h : x ≤ y
    · exact (eligible p (p.mp.trans_le (top_props hx).1) h).mono fun _ t _ => t
    exact Eventually.of_forall fun _ t => (h t).elim
  have h₃ : ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ x ∈ lo.list, Allowed d ((x/2)^2) (9/4*x) :=
    (eventually_all_finset _).2 fun _ hx => allowed
      (ProductData.medium_order (lo.each hx).1 (lo.each hx).2.1)
  have h₄ := allowed (ProductData.later_order (a:=raisedAt p) (p:=p)
    (by unfold raisedAt; linarith only [p.gain]))
  have h₅ := room_for (x:=sideAt) (r:=37/100) (by norm_num) (by norm_num [sideAt])
  filter_upwards [self_mem_nhdsWithin,h₁,h₂,h₃,h₄,h₅] with d hd ha hb hc he hf using
    ⟨hd,ha,hb,hc,he,hf⟩

lemma choose_order (hr : 0 < r) : ∃ e : ℕ, 1 < ((e:ℝ)+2)*r := by
  obtain ⟨e,he⟩ := exists_nat_gt (1/r)
  exact ⟨e,by linarith only [(div_lt_iff₀ hr).mp he,hr]⟩

def visitRank (θ : ℝ) := θ/1000000

structure LowRoom (lo : p.Low) (θ : ℝ) : Prop where
  pos : 0 < θ
  cap : θ ≤ 1
  order : ∃ e : ℕ, ProductData.CrossOrder (3*lo.s) (visitRank θ) e

lemma choose_low (p : ProductData) (hθ : 0 < θ) (ht : θ ≤ 1) :
    ∃ lo : p.Low, LowRoom lo θ := by
  have hr : 0 < visitRank θ := by unfold visitRank; positivity
  obtain ⟨e,he⟩ := choose_order hr
  let s := min (1/100) (1/(12*((e:ℝ)+1)))
  have hp : 0 < s := by unfold s; positivity
  obtain ⟨lo,hlo⟩ := ProductData.low (p:=p) hp (min_le_left _ _)
  refine ⟨lo,hθ,ht,e,by rw [hlo]; positivity,?_,he⟩
  have hh := (le_div_iff₀ (show 0 < 12*((e:ℝ)+1) by positivity)).mp
    (show s ≤ 1/(12*((e:ℝ)+1)) from min_le_right _ _)
  rw [hlo]
  linarith only [hh]

end
end Sixteen.Front.Bridge.Rates

end

section
-- TierCount
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {x y θ : ℝ} {p : ProductData} {q : ProductData.Tariff p} {lo : ProductData.Low p}


variable {m : ℕ} {U : Front.Batch}

def tick (d t : ℝ) := t / (1+4*d)
def reach (d t : ℝ) := (1+d)*tick d t

structure Dense (m : ℕ) (d t : ℝ) (U : Front.Batch) : Prop where
  safe : U.safe m (reach d t)
  damped : Damped U.u d d (tick d t)

lemma tick_multiply (hd : 0 < d) (t : ℝ) : (1+4*d)*tick d t = t :=
  mul_div_cancel₀ _ (by positivity)

lemma tick_large (hd : 0 < d) : Tendsto (tick d) atTop atTop :=
  tendsto_id.atTop_div_const (by positivity)

lemma dense (hm : 0 < m) (hd : 0 < d) :
    ∀ᶠ t : ℝ in atTop, ∃ U : Front.Batch, Dense m d t U := by
  filter_upwards [(tick_large hd).eventually (sample_at_scale hm hd hd)] with t h₀
  obtain ⟨U,hu,hv⟩ := h₀
  exact ⟨U,hu,hv⟩

lemma Dense.compress (h₀ : Dense m d t U) (hd : 0 < d)
    (hg : geoConst K * ht (1:O) * horizon (tick d t) < cap t)
    (hy : 0 ≤ y) (hz : d+y^3+d ≤ x)
    (h : 4*exp (8*tick d t*(exponent d y-1)) ≤ rankCost r t*d) :
    Compression (frame (cap t) U 1 x) (rankCost r t) := by
  have ht := Batch.Layer.single m h₀.damped
  let S := spectrum U.u x (gridMap (cap t)) 1
  have hs : S ⊆ spectrum U.u (d+y^3+d) (gridMap (cap t)) 1 := by
    intro ξ hξ
    exact mem_filter.mpr ⟨mem_univ _,hz.trans (mem_filter.mp hξ).2⟩
  have hm := ht.global_count (n:=cap t) (d:=d) one_ne_zero hg hd.le hy hs
  apply mask_compress (show 0 < rankCost r t from exp_pos _)
  apply le_of_mul_le_mul_right _ hd
  have hc := mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card (AddChar (Γ (cap t)) ℂ)))
  apply hm.trans
  change _ ≤ rankCost r t * (Fintype.card (AddChar (Γ (cap t)) ℂ):ℝ) * d
  linarith only [hc]

lemma room_exp (hd : 0 < d) (hr : exponent d y-1 < -r*(1+4*d)) :
    ∀ᶠ t : ℝ in atTop, 4*exp (8*tick d t*(exponent d y-1)) ≤ rankCost r t*d := by
  let R : Meter (atTop : Filter ℝ) := ⟨tick d,tick_large hd⟩
  have ha := ((R.self.scale 8).right (exponent d y-1)).exp.scale (by norm_num : (0:ℝ)<4)
  have hb := (((R.self.scale (1+4*d)).scale (-8*r)).exp.right hd)
  have he := ha.le hb (by linarith only [hr])
  filter_upwards [he] with t h₁
  change 4*exp (8*tick d t*(exponent d y-1)) ≤ exp (-8*r*((1+4*d)*tick d t))*d at h₁
  rw [tick_multiply hd] at h₁
  exact h₁

lemma room_compress (hd : 0 < d) (hr : RoomFor d x r) :
    ∀ᶠ t : ℝ in atTop, ∀ (m : ℕ) (U : Front.Batch), Dense m d t U →
      ∀ a, x-6*d ≤ a → Compression (frame (cap t) U 1 a) (rankCost r t) := by
  obtain ⟨y,hy,hz,he⟩ := hr
  have h₁ := (tick_large hd).eventually (grid_room (by positivity : 0 < 4*d) 1)
  filter_upwards [h₁,room_exp hd he] with t h₀ hh m U hu a ha
  have h₂ : exp ((1+4*d)*tick d t) ≤ cap t := by rw [tick_multiply hd]; exact cap_lb _
  exact hu.compress hd (h₀ _ h₂) hy.le (hz.trans ha) hh

end
end Sixteen.Front.Bridge.Rates

end

section
-- TierRead
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {x y θ : ℝ} {p : ProductData} {q : ProductData.Tariff p} {lo : ProductData.Low p}


variable {S : Suite} {m : ℕ} {b₁ : Bool}

def Densities (S : Suite) (d t : ℝ) :=
  ∀ b c, ∃ m, Dense m d (logRadius b c t) (S (b,c)).V

def Lights (S : Suite) (d t θ : ℝ) :=
  ∀ b c, Reading S b c t d (θ/16) (visitRank θ)

def Meter.ray (R : Meter l) (b c : Bool) : Meter l where
  size i := logRadius b c (R.size i)
  large := by cases c; exact (R.left b).large; exact (R.right b).large

lemma Meter.rank_at (R : Meter l) (b c : Bool) (hd : 0 < d) (hr : RoomFor d x r) :
    ∀ᶠ i in l, ∀ S, Densities S d (R.size i) → ∀ z, x-6*d ≤ z →
      RankAt b c (R.size i) (S (b,c)).V z r := by
  filter_upwards [(R.ray b c).large.eventually (room_compress hd hr)] with i hi S hs z hz
  obtain ⟨m,hm⟩ := hs b c
  exact hi m _ hm _ hz

lemma Meter.reading (R : Meter l) (b c : Bool) (hd : 0 < d) (hr : RoomFor d x r) :
    ∀ᶠ i in l, ∀ S, Densities S d (R.size i) → Reading S b c (R.size i) d x r :=
  (R.rank_at b c hd hr).mono fun _ hh S hs => hh S hs _ le_rfl

def Match (b : Bool) (S : Suite) (t d D x y w : ℝ) (n H : ℕ) :=
  ∃ (e : ℕ) (a u r : ℝ), Invoice b t n H a D u r w e ∧
    Reading S b false t d x u ∧ Reading S b true t d y r

def RaisedMatch (S : Suite) (p : ProductData) (t d D x : ℝ) (n H : ℕ) :=
  ∃ (e : ℕ) (a u r : ℝ), Invoice true t n H a D u r (495/1000) e ∧
    Reading S true false t d x u ∧ RankAt true true t (tower S).V (raisedAt p) r

def SingleMatch (S : Suite) (t D : ℝ) (n H : ℕ) :=
  ∃ (a r : ℝ), FocusBill t n H a D r ∧ RankAt true true t (tower S).V sideAt r

def TopMatch (S : Suite) (p : ProductData) (t d D x y : ℝ) (n H : ℕ) :=
  (∃ w, 0 < w ∧ (p.label x+p.label y ≤ w ∨ w = 495/1000) ∧
    Match true S t d D x y w n H) ∨
  p.critical x ∧ p.critical y ∧ RaisedMatch S p t d D x n H ∧
    RaisedMatch S p t d D y n H ∧ SingleMatch S t D n H

structure Marks (S : Suite) (q : p.Tariff) (lo : p.Low) (t d D : ℝ) (n H : ℕ) : Prop where
  high : ∀ x ∈ tops q, ∀ y ∈ tops q, x ≤ y → TopMatch S p t d D x y n H
  medium : ∀ a ∈ lo.list, Match true S t d D ((a/2)^2) ((a/2)^2) (9/4*a) n H
  strip : ∀ x ∈ rows q lo, ∀ y ∈ rows q lo, Match false S t d D x y 1 n H

structure VisitMarks (S : Suite) (lo : p.Low) (t d D θ : ℝ) (n H : ℕ) : Prop where
  pair : Match true S t d D (θ/16) (θ/16) (3*lo.s) n H
  strip : Match false S t d D (θ/16) (θ/16) 1 n H

end
end Sixteen.Front.Bridge.Rates

end

section
-- TierMatch
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {x y θ : ℝ} {p : ProductData} {q : ProductData.Tariff p} {lo : ProductData.Low p}


namespace Ridge
variable {R : Meter l} {n H : ι → ℕ}
  (hh : Ridge R n H) (hD : 0 < D) (hd : 0 < d)
include hh hD hd

lemma cross (hx : 0 < x) (hx' : RoomFor d x (x/2)) (hy : Allowed d y w) :
    ∀ᶠ i in l, ∀ S, Densities S d (R.size i) → Match true S (R.size i) d D x y w (n i) (H i) := by
  obtain ⟨e,r,he,_,hr⟩ := hy
  obtain ⟨a,ha⟩ := span_cross he
  filter_upwards [hh.invoice ha he.saving (by positivity : 0 < x/2) hD,
    R.reading true false hd hx',R.reading true true hd hr] with i hb hl hu S hs
  exact ⟨e,a,x/2,r,hb,hl _ hs,hu _ hs⟩

lemma minor (hx : 0 < x) (hx' : RoomFor d x (x/2)) (hy : 0 < y) (hy' : RoomFor d y (y/2)) :
    ∀ᶠ i in l, ∀ S, Densities S d (R.size i) → Match false S (R.size i) d D x y 1 (n i) (H i) := by
  obtain ⟨e,he⟩ := choose_order (show 0 < y/2 by positivity)
  obtain ⟨a,ha⟩ := span_strip e
  filter_upwards [hh.invoice ha he (by positivity : 0 < x/2) hD,
    R.reading false false hd hx',R.reading false true hd hy'] with i hb hl hu S hs
  exact ⟨e,a,x/2,y/2,hb,hl _ hs,hu _ hs⟩

lemma pivot (hx : 0 < x) (hx' : RoomFor d x (x/2)) (hy : Allowed d (raisedAt p) (495/1000)) :
    ∀ᶠ i in l, ∀ S, Densities S d (R.size i) → RaisedMatch S p (R.size i) d D x (n i) (H i) := by
  obtain ⟨e,r,he,_,hr⟩ := hy
  obtain ⟨a,ha⟩ := span_cross he
  filter_upwards [hh.invoice ha he.saving (by positivity : 0 < x/2) hD,
    R.reading true false hd hx',R.rank_at true true hd hr] with i hb hl hu S hs
  exact ⟨e,a,x/2,r,hb,hl _ hs,hu _ hs _ (sub_le_self _ (by positivity))⟩

lemma same (hx : RoomFor d sideAt (37/100)) :
    ∀ᶠ i in l, ∀ S, Densities S d (R.size i) → SingleMatch S (R.size i) D (n i) (H i) := by
  obtain ⟨a,ha⟩ := hh.focus (r:=37/100) (by norm_num) hD
  filter_upwards [ha,R.rank_at true true hd hx] with i hb hu S hs
  exact ⟨a,37/100,hb,hu _ hs _ (sub_le_self _ (by positivity))⟩

lemma high (hg : RegularLevels q lo d) (hx : x ∈ tops q) (hy : y ∈ tops q) (hxy : x ≤ y) :
    ∀ᶠ i in l, ∀ S, Densities S d (R.size i) →
      TopMatch S p (R.size i) d D x y (n i) (H i) := by
  have hp := p.mp.trans_le (top_props hx).1
  have h₁ := hg.row x (mem_union_left _ hx)
  have h₂ := hg.row y (mem_union_left _ hy)
  rcases hg.high x hx y hy hxy with ⟨w,hw,hw'⟩|⟨hx',hy'⟩
  · have he := hh.cross hD hd hp h₁ hw
    obtain ⟨_,_,h₀,_⟩ := hw
    exact he.mono fun _ h S hs => Or.inl ⟨w,h₀.pos,hw'.imp_left le_of_lt,h S hs⟩
  filter_upwards [hh.pivot hD hd hp h₁ hg.raised,hh.pivot hD hd (hp.trans_le hxy) h₂ hg.raised,
    hh.same hD hd hg.focus] with i h₃ h₄ h₅ S hs
  exact Or.inr ⟨hx',hy',h₃ _ hs,h₄ _ hs,h₅ _ hs⟩
end Ridge

end
end Sixteen.Front.Bridge.Rates

end

section
-- TierAll
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {x y θ : ℝ} {p : ProductData} {q : ProductData.Tariff p} {lo : ProductData.Low p}


namespace Ridge
variable {R : Meter l} {n H : ι → ℕ}
  (hh : Ridge R n H) (hD : 0 < D) (hd : 0 < d)
include hh hD hd

theorem marks (hg : RegularLevels q lo d) :
    ∀ᶠ i in l, ∀ S, Densities S d (R.size i) → Marks S q lo (R.size i) d D (n i) (H i) := by
  have hh₁ : ∀ᶠ i in l, ∀ x ∈ tops q, ∀ y ∈ tops q, x ≤ y → ∀ S,
      Densities S d (R.size i) → TopMatch S p (R.size i) d D x y (n i) (H i) := by
    refine (eventually_all_finset _).2 fun x hx => (eventually_all_finset _).2 fun y hy => ?_
    by_cases hxy : x ≤ y
    · exact (hh.high hD hd hg hx hy hxy).mono fun _ he _ => he
    exact Eventually.of_forall fun _ h => (hxy h).elim
  have hh₂ : ∀ᶠ i in l, ∀ a ∈ lo.list, ∀ S, Densities S d (R.size i) →
      Match true S (R.size i) d D ((a/2)^2) ((a/2)^2) (9/4*a) (n i) (H i) := by
    refine (eventually_all_finset _).2 fun a ha => ?_
    have hm := mid_mem q ha
    exact hh.cross hD hd (row_props hm).1 (hg.row _ hm) (hg.medium _ ha)
  have hh₃ : ∀ᶠ i in l, ∀ x ∈ rows q lo, ∀ y ∈ rows q lo, ∀ S,
      Densities S d (R.size i) → Match false S (R.size i) d D x y 1 (n i) (H i) :=
    (eventually_all_finset _).2 fun x hx => (eventually_all_finset _).2 fun y hy =>
      hh.minor hD hd (row_props hx).1 (hg.row x hx) (row_props hy).1 (hg.row y hy)
  filter_upwards [hh₁,hh₂,hh₃] with i he hm hs S h
  exact ⟨fun x hx y hy hxy => he x hx y hy hxy S h,fun a ha => hm a ha S h,
    fun x hx y hy => hs x hx y hy S h⟩

omit hd in
lemma visits (ho : LowRoom lo θ) :
    ∀ᶠ i in l, ∀ S d, Lights S d (R.size i) θ → VisitMarks S lo (R.size i) d D θ (n i) (H i) := by
  obtain ⟨e,he⟩ := ho.order
  obtain ⟨a,ha⟩ := span_cross he
  obtain ⟨a',ha'⟩ := span_strip e
  have hp : 0 < visitRank θ := by have := ho.pos; unfold visitRank; positivity
  filter_upwards [hh.invoice ha he.saving hp hD,hh.invoice ha' he.saving hp hD]
    with i h₁ h₂ S d hs
  exact ⟨⟨e,a,_,_,h₁,hs true false,hs true true⟩,⟨e,a',_,_,h₂,hs false false,hs false true⟩⟩
end Ridge

end
end Sixteen.Front.Bridge.Rates

end

section
-- TierApply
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
variable {G : Gauge} {S : Suite} {U : Front.Batch} {Δ : AddSubgroup O} {B C x y : ℝ}
  {α β : Ink (Γ n)} {P₀ : Deck} {i i' : Oˣ} {c₀ : Bool}
variable {q₀ : ProductData.Tariff p} {lo : p.Low} {θ : ℝ} {Z : Front.Batch}

namespace Vivid
variable (h₀ : Vivid v p G o z F k C D)
include h₀

lemma crossing (hm : Match true S v.t G.d D x y w n H) (hf : Near v G S H z 1 Δ B) :
    LanePair v p F o z z S G k Δ B C x y w := by
  obtain ⟨_,_,_,_,hb,h₁,h₂⟩ := hm
  exact h₀.pair hb hf h₁ h₂

lemma rise (hm : RaisedMatch S p v.t G.d D x n H) (hf : Near v G S H z 1 Δ B) :
    Raised v p x F o z S G k Δ B C := by
  obtain ⟨_,_,_,_,hb,h₁,h₂⟩ := hm
  exact h₀.raised hb hf h₁ h₂

theorem local_tests (hm : Marks S q₀ lo v.t G.d D n H) (hf : Near v G S H z 1 Δ B) :
    LocalTests v q₀ lo F o z S G k Δ B C := by
  constructor
  · intro x hx y hy he
    rcases hm.high _ hx _ hy he with ⟨w,hw,hc,hb⟩|⟨h₁,h₂,h₃,h₄,a,r,h₅,h₆⟩
    · exact Or.inl ⟨w,hw,hc,h₀.crossing hb hf⟩
    exact Or.inr ⟨h₁,h₂,h₀.rise h₃ hf,h₀.rise h₄ hf,h₀.single h₅ hf h₆⟩
  · exact fun a ha => h₀.crossing (hm.medium a ha) hf
  intro x hx y hy
  obtain ⟨_,_,_,_,hb,h₁,h₂⟩ := hm.strip x hx y hy
  exact h₀.slice hb hf h₁ h₂

theorem border_tests (hm : VisitMarks S lo v.t G.d D θ n H)
    (hf : ∀ i, Near v G S H z (Z.u i) Δ B) :
    Border v lo F o z Z S G k Δ B C (θ/16) := by
  obtain ⟨_,_,_,_,hb,h₁,h₂⟩ := hm.pair
  obtain ⟨_,_,_,_,hb',h₃,h₄⟩ := hm.strip
  exact ⟨fun i j => h₀.translated hb (hf i) (hf j) h₁ h₂,
    fun i j => h₀.border hb' (hf i) (hf j) h₃ h₄⟩
end Vivid

lemma Wide.vivid {s : Zoom} (h₀ : Wide v p F o z U s G Δ B C)
    (hi : Intervals p v) (ht : OnTime G k v.t C D) (hz : z ≠ 0) :
    Vivid v p G o z F k C D :=
  ⟨hi,ht,h₀.rich,h₀.weight,hz,h₀.provision.coarse,h₀.provision.fine⟩

theorem Wide.full {s : Zoom} (h₀ : Wide v p F o z U s G Δ B C)
    (hi : Intervals p v) (ht : OnTime G k v.t C D) (hz : z ≠ 0)
    (hm : Marks S q₀ lo v.t G.d D n H) (hf : Near v G S H z 1 Δ B) :
    MainTests v q₀ lo G C S U z k Δ B o F :=
  h₀.tests ((h₀.vivid hi ht hz).local_tests hm hf)

theorem Wide.visit {s : Zoom} (h₀ : Wide v p F o z U s G Δ B C)
    (hi : Intervals p v) (ht : OnTime G k v.t C D) (hz : z ≠ 0)
    (hm : VisitMarks S lo v.t G.d D θ n H)
    (hf : ∀ i, Near v G S H z (Z.u i) Δ B) (U' : Front.Batch) :
    SideTests v p G C S U' Z z k Δ B lo.s (θ/16) o F :=
  h₀.side ((h₀.vivid hi ht hz).border_tests hm hf) U'

end
end Sixteen.Front.Bridge.Rates

end

section
-- UnitPack
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology ComplexConjugate
namespace Sixteen.Front.Bridge.Rates
noncomputable section

open Sixteen Sixteen.WedgeGrid Project High Sieve Strict Synthesis Palette Close
variable {ι : Type} {l : Filter ι} {a b c d : ℝ} {f g h : ι → ℝ}
variable {b : Bool} {w r u D L W Y t : ℝ} {j e k q l₀ N V : ℕ}
variable {m n H : ℕ} {s : Zoom} {z : O} {ρ x y θ : ℝ}
  {U V Z A : Front.Batch} {Δ : AddSubgroup O} {B C : ℝ} {G : Gauge} {S : Suite}



abbrev Parts := Lane → Front.Batch

def halves (F : Parts) (b : Bool) := (F (b,false)).pair (F (b,true))
def gather (F : Parts) := (halves F true).pair (halves F false)

variable {F : Parts}

lemma safe_halves (hF : ∀ i, (F i).safe m t) (b : Bool) :
    (halves F b).safe m (2*t) :=
  ((hF (b,false)).pair (hF (b,true))).mono (by linarith)

lemma safe_gather (hF : ∀ i, (F i).safe m t) : (gather F).safe m (4*t) :=
  ((safe_halves hF true).pair (safe_halves hF false)).mono (by linarith)

lemma flat_halves (hF : ∀ i, FlatMoves (F i) m t) (b : Bool) :
    FlatMoves (halves F b) m (2*t) :=
  ((hF (b,false)).pair (hF (b,true))).mono (by linarith)

lemma flat_gather (hF : ∀ i, FlatMoves (F i) m t) : FlatMoves (gather F) m (4*t) :=
  ((flat_halves hF true).pair (flat_halves hF false)).mono (by linarith)

lemma covers_halves (hF : ∀ i, (F i).safe m t) (i : Lane) :
    (halves F i.1).Covers (F i) m t := by
  rcases i with ⟨b,_|_⟩
  · exact Front.Batch.Covers.left _ (hF (b,true))
  exact Front.Batch.Covers.right _ (hF (b,false))

lemma covers_gather (hF : ∀ i, (F i).safe m t) (i : Lane) :
    (gather F).Covers (F i) m (3*t) := by
  have hc : (gather F).Covers (halves F i.1) m (2*t) := by
    rcases i with ⟨_|_,_⟩
    · exact Front.Batch.Covers.right _ (safe_halves hF true)
    exact Front.Batch.Covers.left _ (safe_halves hF false)
  exact (hc.trans (covers_halves hF i)).mono (by linarith)

lemma samples_extend (hc : U.Covers V m t) (ha : A.safe m x) (Z : Front.Batch) :
    ∃ W : Front.Batch, W.safe m (x+t) ∧ Samples (A.pair (U.pair Z)) V W Z := by
  obtain ⟨W,hw,h⟩ := samples_pair hc Z
  refine ⟨A.pair W,ha.pair hw,?_⟩
  intro T hT ht φ z ξ
  rw [Front.Batch.pair_swap]
  refine (Front.Batch.score_pair _ _ φ z ξ).trans ?_
  change _ ≤ 𝔼 i : A.I × W.I, 𝔼 j : Z.I,
    V.intensity φ (z*(A.raw i.1*W.raw i.2)*Z.raw j) ξ
  rw [← univ_product_univ,expect_product]
  refine expect_le_expect fun i _ => ?_
  simp_rw [← mul_assoc]
  exact h φ (z*A.raw i) ξ

lemma keep (hZ : Z.safe m x) (hF : ∀ i, (F i).safe m t) :
    ((U.pair (gather F)).pair Z).Covers U m (x+4*t) :=
  (Front.Batch.Covers.left _ hZ).trans (Front.Batch.Covers.left _ (safe_gather hF))

lemma keep_part (hU : U.safe m x) (hF : ∀ i, (F i).safe m t) (i : Lane) :
    (U.pair (gather F)).Covers (F i) m (x+3*t) :=
  (Front.Batch.Covers.right _ hU).trans (covers_gather hF i)

end
end Sixteen.Front.Bridge.Rates

end
