import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_GWidth
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_Transcendence_Shared_GaussianAbsolute
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase06
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Topology

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_DeskTheory_Roll -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

/-- A clock-driven configuration together with a visible symbol
(the port alphabet). -/
structure Reel (C : Costs S K) (Ω α : Type) where
  shot : Clock → Shot C Ω
  port : Ω → α

theorem Reel.ext {x y : Reel C Ω α}
    (h1 : x.shot = y.shot) (h2 : x.port = y.port) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

omit [NumberField K] in
lemma Push.good {T U V : Config S K α}
    (p : Push T U V) (hT : T.Good) (hU : U.Good) : V.Good :=
  (p (1/2) ⟨by norm_num, by norm_num⟩).good ⟨by norm_num, by norm_num⟩
    (hT.scale (by norm_num)) (hU.scale (by norm_num))

namespace Reel

variable {x y : Reel C Ω α} {T : Config S K α} {s : Clock}

/-- Extend by a test with the same charge. -/
def trial (x : Reel C Ω α) (T : Config S K α) (s : Clock) : Shot C Ω :=
  ⟨(x.shot s).cfg + pull x.port T, (x.shot s).q⟩

@[simp] lemma trial_cfg : (x.trial T s).cfg = (x.shot s).cfg + pull x.port T := rfl
@[simp] lemma trial_q : (x.trial T s).q = (x.shot s).q := rfl
@[simp] lemma trial_zero : x.trial 0 s = x.shot s := by apply Shot.ext <;> simp

/-- Port readable at zero. -/
def Ported (x : Reel C Ω α) : Prop :=
  ∀ ⦃s⦄, 0 ≤ s → (x.shot s).cfg.Holds 0 x.port

/-- Compatibility of components in adding times. -/
structure Joined (x y z : Reel C Ω α) : Prop where
  left : x.port = z.port
  right : y.port = z.port
  adv {s t : Clock} : 0 ≤ s → 0 ≤ t → (x.shot s).Adv (y.shot t) (z.shot (s+t))

def Hom (x : Reel C Ω α) : Prop :=
  ∀ ⦃r : ℝ⦄, 0 ≤ r → ∀ ⦃s⦄, 0 ≤ s → x.shot (r • s) = Shot.scale r (x.shot s)

lemma Joined.trial {z : Reel C Ω α} (h : Joined x y z)
    {s t : Clock} (hs : 0 ≤ s) (ht : 0 ≤ t)
    {U V : Config S K α} (p : Push T U V) :
    (x.trial T s).Adv (y.trial U t) (z.trial V (s+t)) := by
  refine ⟨?_,(h.adv hs ht).q⟩
  rw [trial_cfg, trial_cfg, trial_cfg, h.left, h.right]
  exact (h.adv hs ht).push.add (p.pull _)

/-- Like `trial`, but testing a particular shot (e.g., quote). -/
def test (x : Reel C Ω α) (T : Config S K α) (u : Shot C Ω) : Shot C Ω :=
  ⟨u.cfg + pull x.port T,u.q⟩

@[simp] lemma test_zero (x : Reel C Ω α) (u : Shot C Ω) : x.test 0 u = u := by simp [test]

variable [Finite Ω] [Nonempty Ω]

/-- A reel capturing cold costs. -/
structure Pulse (x : Reel C Ω α) : Prop where
  light : Light x.shot
  valid {s : Clock} : 0 ≤ s → (x.shot s).cfg.Valid
  capture (a : Clock) :
    Tendsto (fun s => (x.shot (s-a)).bill .cold) horizon (𝓝 0)

/-- The second reel is accessible from the first by a capturing push. -/
def Reaches (x z : Reel C Ω α) : Prop :=
  ∃ y : Reel C Ω α, y.Pulse ∧ y.Ported ∧ Joined x y z

structure Roll (x : Reel C Ω α) : Prop extends Pulse x where
  reaches : x.Reaches x

/-- A stock is a conic ported roll. -/
structure Stock (x : Reel C Ω α) : Prop extends Pulse x where
  onto : Function.Surjective x.port
  ported : x.Ported
  joined : Joined x x x
  hom : Hom x

lemma Stock.roll (hx : x.Stock) : x.Roll :=
  ⟨hx.toPulse,x,hx.toPulse,hx.ported,hx.joined⟩

lemma Pulse.capture_zero (hx : x.Pulse) :
    Tendsto (fun s => (x.shot s).bill .cold) horizon (𝓝 0) := by
  simpa using hx.capture 0

lemma Pulse.trial_valid (hx : x.Pulse) (hT : T.Good) (hs : 0 ≤ s) :
    (x.trial T s).cfg.Valid :=
  (hx.valid hs).add ((good_pull _).mpr hT)

/-- A trial quote (possibly off the reel), e.g., out-of-sync components.
Later we'll see arbitrary independent evaluations on factor reels yield
such quotes for the product reel. -/
structure Quote (x : Reel C Ω α) (u : Shot C Ω) : Prop where
  valid : u.cfg.Valid
  complete_to (a : Clock) :
    ∃ d : Clock → Shot C Ω,
      Tendsto (fun t => (d t).bill .cold) horizon (𝓝 0) ∧
      ∀ᶠ t in horizon, (d t).cfg.Valid ∧ (d t).cfg.Holds 0 x.port ∧
        u.Adv (d t) (x.shot (t-a))

lemma Reaches.port (h : x.Reaches y) : x.port = y.port := h.choose_spec.2.2.left

lemma Reaches.quote (h : x.Reaches y) (hx : x.Pulse) (hs : 0 ≤ s) :
    y.Quote (x.shot s) := by
  obtain ⟨z,hz,hp,g⟩ := h
  refine ⟨hx.valid hs, fun a => ⟨fun t => z.shot (t-(a+s)), hz.capture _, ?_⟩⟩
  filter_upwards [eventually_ge (a+s)] with t ht
  rw [show t-a = s+(t-(a+s)) by abel, ← g.right]
  have k := sub_nonneg.mpr ht
  exact ⟨hz.valid k,hp k,g.adv hs k⟩

lemma Roll.quote (hx : x.Roll) (hs : 0 ≤ s) : x.Quote (x.shot s) :=
  hx.reaches.quote hx.toPulse hs

variable {u : Shot C Ω}

lemma Quote.eventually_lt (h : x.Quote u) (hT : T.Good) {v : Flavor K} {b : ℝ}
    (hb : (x.test T u).bill v < b) (a : Clock) :
    ∀ᶠ t in horizon, (x.trial T (t-a)).bill v < b := by
  obtain ⟨d,lim,ev⟩ := h.complete_to a
  filter_upwards [ev,lim.eventually (gt_mem_nhds (sub_pos.mpr hb))]
    with t ⟨hd,hh,g⟩ ht
  have j : (x.test T u).Adv (x.test (scale 0 T) (d t)) (x.trial T (t-a)) :=
    ⟨g.push.add ((Push.stationary T).pull _),g.q⟩
  refine (j.bill v
    (h.valid.add ((good_pull _).mpr hT))
    (hd.add ((good_pull _).mpr (good_collapse T)))).trans_lt ?_
  rw [show (x.test (scale 0 T) (d t)).bill .cold = (d t).bill .cold by
    exact congrArg (· - (d t).q) (cost_collapse C hd hh T)]
  exact lt_sub_iff_add_lt'.mp ht

lemma Quote.nonneg (h : x.Quote u) (hx : x.Pulse) : 0 ≤ u.bill .cold := by
  by_contra! hu
  obtain ⟨b,hb,b0⟩ := exists_between hu
  have e := h.eventually_lt good_zero (v := .cold) (b := b) (by simpa using hb) 0
  simp only [trial_zero, sub_zero] at e
  exact b0.not_ge (le_of_tendsto hx.capture_zero (e.mono fun _ g => g.le))

lemma Quote.fees (h : x.Quote u) {w : Shot C Ω} (k : x.Quote w) (f : Fees K) :
    f.total u.cfg = f.total w.cfg := by
  obtain ⟨_,_,a⟩ := h.complete_to 0
  obtain ⟨_,_,b⟩ := k.complete_to 0
  obtain ⟨_,⟨_,_,i⟩,_,_,j⟩ := (a.and b).exists
  exact (i.push.fees f).2.trans (j.push.fees f).2.symm

/-- Price after a test (already stripped of the charge).
This equals both a synchronized reel limit and an infimum searched
over a more generous class of quotes. -/
def price (x : Reel C Ω α) (v : Flavor K) (T : Config S K α) : ℝ :=
  ⨅ w : {w // x.Quote w}, (x.test T w.1).bill v

namespace Roll

variable (hx : x.Roll)
include hx

lemma price_quote (h : x.Quote u) (v : Flavor K) (hT : T.Good) :
    x.price v T ≤ (x.test T u).bill v := by
  refine ciInf_le (f := fun w : {w // x.Quote w} => (x.test T w.1).bill v) ?_ ⟨u,h⟩
  refine ⟨-(Fintype.card (Arch K) * C.fees.total u.cfg), ?_⟩
  rintro _ ⟨⟨w,k⟩,rfl⟩
  rw [h.fees k]
  refine le_trans (b := w.bill v)
    (neg_le_iff_add_nonneg.mpr ((k.nonneg hx.toPulse).trans (Shot.lower v k.valid))) ?_
  exact sub_le_sub_right (C.mono _ k.valid ((good_pull _).mpr hT)) _

lemma price_le (v : Flavor K) (hT : T.Good) (hs : 0 ≤ s) :
    x.price v T ≤ (x.trial T s).bill v :=
  hx.price_quote (hx.quote hs) v hT

lemma tendsto_sub (v : Flavor K) (hT : T.Good) (a : Clock) :
    Tendsto (fun t => (x.trial T (t-a)).bill v) horizon (𝓝 (x.price v T)) := by
  refine tendsto_order.2 ⟨fun _ hb => ?_, fun b hb => ?_⟩
  · exact (eventually_ge a).mono fun _ ht => hb.trans_le (hx.price_le v hT (sub_nonneg.mpr ht))
  · have : Nonempty {w // x.Quote w} := ⟨⟨_,hx.quote le_rfl⟩⟩
    obtain ⟨⟨_,h⟩,k⟩ := exists_lt_of_ciInf_lt hb
    exact h.eventually_lt hT k a

lemma tendsto (v : Flavor K) (hT : T.Good) :
    Tendsto (fun t => (x.trial T t).bill v) horizon (𝓝 (x.price v T)) := by
  simpa using hx.tendsto_sub v hT 0

lemma tendsto_base (v : Flavor K) :
    Tendsto (fun t => (x.shot t).bill v) horizon (𝓝 (x.price v 0)) := by
  simpa using hx.tendsto v good_zero

lemma cold_zero : x.price .cold 0 = 0 :=
  tendsto_nhds_unique (hx.tendsto_base _) hx.capture_zero

lemma reaches_le (hy : y.Roll) (h : x.Reaches y) (v : Flavor K) (hT : T.Good) :
    y.price v T ≤ x.price v T := by
  apply ge_of_tendsto (hx.tendsto v hT)
  filter_upwards [eventually_ge 0] with t ht
  rw [trial,h.port]
  exact hy.price_quote (h.quote hx.toPulse ht) v hT

lemma compare_raw {U : Config S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good)
    (h : ∀ᶠ s in horizon, C.cost v (x.trial T s).cfg ≤ C.cost v (x.trial U s).cfg) :
    x.price v T ≤ x.price v U :=
  le_of_tendsto_of_tendsto (hx.tendsto _ hT) (hx.tendsto _ hU)
    (h.mono fun _ g => sub_le_sub_right g _)

lemma eq_raw {U : Config S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good)
    (h : ∀ᶠ s in horizon, C.cost v (x.trial T s).cfg = C.cost v (x.trial U s).cfg) :
    x.price v T = x.price v U :=
  le_antisymm
    (hx.compare_raw v hT hU (h.mono fun _ g => g.le))
    (hx.compare_raw v hU hT (h.mono fun _ g => g.ge))

lemma mono {U : Config S K α} (v : Flavor K) (hT : T.Good) (hU : U.Good) :
    x.price v T ≤ x.price v (T+U) := by
  apply hx.compare_raw v hT (hT.add hU)
  filter_upwards [eventually_ge 0] with s hs
  rw [trial_cfg (T := T+U),map_add,← add_assoc]
  exact C.mono _ (hx.trial_valid hT hs) ((good_pull _).mpr hU)

lemma base_le (v : Flavor K) (hT : T.Good) : x.price v 0 ≤ x.price v T := by
  simpa using hx.mono v good_zero hT

lemma nonneg (hT : T.Good) : 0 ≤ x.price .cold T :=
  hx.cold_zero ▸ hx.base_le .cold hT

lemma fin_le (v : FinPlace K) (hT : T.Good) :
    x.price (.fin v) T ≤ x.price .cold T := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) (hx.tendsto _ hT)
  exact (eventually_ge 0).mono fun _ hs =>
    sub_le_sub_right (C.fin_le (hx.trial_valid hT hs) _) _

lemma fees_trial (T : Config S K α) (hs : 0 ≤ s) (f : Fees K) :
    f.total (x.trial T s).cfg = f.total (x.trial T 0).cfg := by
  rw [trial_cfg,trial_cfg, fees_add,fees_add, (hx.quote hs).fees (hx.quote le_rfl)]

lemma upper (v : Flavor K) (hT : T.Good) :
    x.price v T ≤ x.price .cold T + C.fees.total (x.trial T 0).cfg := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) ((hx.tendsto _ hT).add_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← hx.fees_trial T hs]
  exact Shot.upper v (hx.trial_valid hT hs)

lemma lower (v : Flavor K) (hT : T.Good) :
    x.price .cold T ≤ x.price v T +
      Fintype.card (Arch K) * C.fees.total (x.trial T 0).cfg := by
  apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) ((hx.tendsto _ hT).add_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← hx.fees_trial T hs]
  exact Shot.lower v (hx.trial_valid hT hs)

lemma pf (hT : T.Good) (p : Finset (FinPlace K)) :
    ∑ v ∈ p, (x.price .cold T - x.price (.fin v) T) ≤
    ∑ σ, (x.price (.arch σ) T - x.price .cold T) := by
  apply le_of_tendsto_of_tendsto
    (tendsto_finsetSum _ fun _ _ => (hx.tendsto _ hT).sub (hx.tendsto _ hT))
    (tendsto_finsetSum _ fun _ _ => (hx.tendsto _ hT).sub (hx.tendsto _ hT))
  filter_upwards [eventually_ge 0] with s hs
  simp only [Shot.bill, sub_sub_sub_cancel_right]
  exact C.pf (hx.trial_valid hT hs) p

lemma collapse (hp : x.Ported) (hT : T.Good) (U : Config S K α) :
    x.price .cold (T + scale 0 U) = x.price .cold T := by
  apply hx.eq_raw _ (hT.add (good_collapse U)) hT
  filter_upwards [eventually_ge 0] with s hs
  rw [trial_cfg,map_add,← add_assoc]
  exact cost_collapse C (hx.trial_valid hT hs) (hp hs).add U

end Roll

lemma Joined.price_le {z : Reel C Ω α} (j : Joined x y z)
    (hx : x.Roll) (hy : y.Roll) (hz : z.Roll)
    (v : Flavor K) {U V : Config S K α} (hT : T.Good) (hU : U.Good)
    (p : Push T U V) :
    z.price v V ≤ x.price v T + y.price .cold U := by
  apply ge_of_tendsto ((hx.tendsto _ hT).add (hy.tendsto _ hU))
  filter_upwards [eventually_ge 0] with s hs
  exact (hz.price_le v (p.good hT hU) (add_nonneg hs hs)).trans
    ((j.trial hs hs p).bill v (hx.trial_valid hT hs) (hy.trial_valid hU hs))

lemma Stock.price_push (hx : x.Stock) (v : Flavor K)
    {U V : Config S K α} (hT : T.Good) (hU : U.Good) (p : Push T U V) :
    x.price v V ≤ x.price v T + x.price .cold U :=
  hx.joined.price_le hx.roll hx.roll hx.roll v hT hU p

/-- Reel homogeneity generalized to a relation between two different reels. -/
structure Scaled (x y : Reel C Ω α) (r : ℝ) : Prop where
  port : y.port = x.port
  eq {s : Clock} : 0 ≤ s → y.shot (r • s) = Shot.scale r (x.shot s)

variable {r : ℝ}

omit [Finite Ω] [Nonempty Ω] in
lemma Hom.scaled (h : x.Hom) (hr : 0 ≤ r) : Scaled x x r := ⟨rfl, fun hs => h hr hs⟩

omit [Finite Ω] [Nonempty Ω] in
lemma Scaled.trial (h : Scaled x y r) (T : Config S K α) (hs : 0 ≤ s) :
    y.trial (scale r T) (r • s) = Shot.scale r (x.trial T s) := by
  apply Shot.ext <;> simp [h.port, h.eq hs, pull_scale]

lemma Scaled.cold (h : Scaled x y r) (hr : 0 ≤ r) (hx : x.Roll) (hy : y.Roll)
    (hT : T.Good) :
    y.price .cold (scale r T) = r * x.price .cold T := by
  apply le_antisymm
  · apply ge_of_tendsto ((hx.tendsto _ hT).const_mul r)
    filter_upwards [eventually_ge 0] with s hs
    rw [← Shot.scale_bill (hx.trial_valid hT hs) hr, ← h.trial T hs]
    exact hy.price_le _ (hT.scale hr) (smul_nonneg hr hs)
  rcases hr.eq_or_lt with rfl|hp
  · rw [zero_mul]; exact hy.nonneg (hT.scale hr)
  apply ge_of_tendsto (hy.tendsto _ (hT.scale hr))
  filter_upwards [eventually_ge 0] with s hs
  have ht := smul_nonneg (inv_pos.mpr hp).le hs
  refine (mul_le_mul_of_nonneg_left (hx.price_le _ hT ht) hr).trans_eq ?_
  rw [← Shot.scale_bill (hx.trial_valid hT ht) hr, ← h.trial T ht, smul_inv_smul₀ hp.ne']

lemma Scaled.fees (h : Scaled x y r) (T : Config S K α) (f : Fees K) :
    f.total (y.trial (scale r T) 0).cfg = f.total (x.trial T 0).cfg := by
  have t := h.trial T le_rfl
  rw [smul_zero] at t
  rw [t,Shot.cfg_scale,fees_scale]

lemma Stock.scale (hx : x.Stock) (hT : T.Good) (hr : 0 ≤ r) :
    x.price .cold (scale r T) = r * x.price .cold T :=
  (hx.hom.scaled hr).cold hr hx.roll hx.roll hT

lemma Stock.expansion (hx : x.Stock) (v : Flavor K)
    {r t : ℝ} (hr : 0 ≤ r) (ht : r ≤ t) (hT : T.Good) :
    x.price v (Config.scale t T) ≤
      x.price v (Config.scale r T) + (t-r) * x.price .cold T := by
  have hh := sub_nonneg.mpr ht
  simpa only [add_sub_cancel, hx.scale hT hh]
    using hx.price_push v (hT.scale hr) (hT.scale hh) (Push.along T hr hh)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Attach -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- Install one more (slowest) scale. -/
def install (x : Reel C Ω α) (D : ℝ → Shot C α) : Reel C Ω α where
  shot s := x.shot s.rest + Shot.pull x.port (D s.now)
  port := x.port

variable {x y z : Reel C Ω α} {D : ℝ → Shot C α} {s : Clock}

@[simp] lemma install_shot :
    (x.install D).shot s = x.shot s.rest + Shot.pull x.port (D s.now) := rfl
@[simp] lemma install_port : (x.install D).port = x.port := rfl

lemma Ported.install (hx : x.Ported) (D : ℝ → Shot C α) : (x.install D).Ported :=
  fun s hs => (hx ((s.parts_nonneg).mp hs).2).add

lemma Joined.install (j : Joined x y z) {E F : ℝ → Shot C α}
    (h : ∀ a b, 0 ≤ a → 0 ≤ b → (D a).Adv (E b) (F (a+b))) :
    Joined (x.install D) (y.install E) (z.install F) := by
  refine ⟨j.left,j.right,?_⟩
  intro s t hs ht
  rw [parts_nonneg] at hs ht
  simp only [install_shot,now_add,rest_add,j.left,j.right]
  exact (j.adv hs.2 ht.2).add ((h _ _ hs.1 ht.1).pull _)

lemma Scaled.install {r : ℝ} (j : Scaled x y r) {E : ℝ → Shot C α}
    (h : ∀ a, 0 ≤ a → E (r*a) = Shot.scale r (D a)) :
    Scaled (x.install D) (y.install E) r := by
  refine ⟨j.port,?_⟩
  intro s hs
  rw [parts_nonneg] at hs
  rw [install_shot,install_shot,now_smul,rest_smul,j.port,j.eq hs.2,
    h _ hs.1, Shot.pull_scale,map_add]

variable [Finite Ω] [Nonempty Ω]

lemma install_bill (v : Flavor K) (T : Config S K α) :
    ((x.install D).trial T s).bill v =
      (x.trial ((D s.now).cfg + T) s.rest).bill v - (D s.now).q := by
  simp [Shot.bill,add_assoc,sub_add_eq_sub_sub]

lemma Roll.install_pulse (hx : x.Roll)
    (hg : ∀ t, 0 ≤ t → (D t).cfg.Good)
    (hd : ∀ᶠ t in atTop, x.price .cold (D t).cfg = (D t).q) :
    (x.install D).Pulse where
  light := .step fun t => hx.light.map (fun u => u + Shot.pull x.port (D t))
  valid := by
    intro s hs
    rw [parts_nonneg] at hs
    exact (hx.valid hs.2).add ((good_pull _).mpr (hg _ hs.1))
  capture a := by
    refine tendsto_cons (g := fun _ => 0) ?_ tendsto_const_nhds
    apply Eventually.filter_mono slow_le
    have h := (tendsto_atTop_add_const_right atTop (-a.now) tendsto_id).eventually hd
    simp only [id_eq, ← sub_eq_add_neg] at h
    filter_upwards [h,eventually_ge_atTop a.now] with t ht tt
    have m := hx.tendsto_sub .cold (hg _ (sub_nonneg.mpr tt)) a.rest
    rw [ht] at m
    have n := m.sub_const (D (t-a.now)).q
    rw [sub_self] at n
    exact n.congr (fun s => by
      rw [← trial_zero (x := x.install D), install_bill, add_zero,
        now_sub,rest_sub,now_cons,rest_cons])

def tariff (x : Reel C Ω α) (T : Config S K α) : Shot C α :=
  ⟨T,x.price .cold T⟩

/-- Attach a test and pay its asymptotic cold price. -/
def attach (x : Reel C Ω α) (T : Config S K α) : Reel C Ω α :=
  x.install (fun t => Shot.scale t (x.tariff T))

variable {T U : Config S K α}

lemma attach_shot :
    (x.attach T).shot s =
      x.shot s.rest + Shot.pull x.port (Shot.scale s.now (x.tariff T)) := rfl

@[simp] lemma attach_cfg :
    ((x.attach T).shot s).cfg =
      (x.shot s.rest).cfg + pull x.port (scale s.now T) := rfl

@[simp] lemma attach_q :
    ((x.attach T).shot s).q = (x.shot s.rest).q + s.now * x.price .cold T := rfl

@[simp] lemma attach_port : (x.attach T).port = x.port := rfl

lemma Stock.attach (hx : x.Stock) (hT : T.Good) : (x.attach T).Stock where
  toPulse := hx.roll.install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht => hx.scale hT ht)
  onto := hx.onto
  ported := hx.ported.install _
  joined := hx.joined.install fun _ _ ha hb => Shot.Adv.along _ ha hb
  hom := fun _ hr _ hs =>
    ((hx.hom.scaled hr).install (D := fun t => Shot.scale t (x.tariff T))
      (fun _ ht => (Shot.scale_scale hr ht).symm)).eq hs

lemma attach_bill (v : Flavor K) (T U : Config S K α) (t : ℝ) (s : Clock) :
    ((x.attach T).trial U (cons t s)).bill v =
      (x.trial (scale t T + U) s).bill v - t * x.price .cold T :=
  install_bill ..

namespace Stock

lemma attach_upper (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good)
    {t : ℝ} (ht : 0 ≤ t) :
    (x.attach T).price v U ≤
      x.price v (Config.scale t T + U) - t * x.price .cold T := by
  apply ge_of_tendsto ((hx.roll.tendsto v ((hT.scale ht).add hU)).sub_const _)
  filter_upwards [eventually_ge 0] with s hs
  rw [← attach_bill]
  exact (hx.attach hT).roll.price_le v hU ((parts_nonneg _).mpr ⟨ht,hs⟩)

lemma attach_tendsto (hx : x.Stock) (v : Flavor K) (hT : T.Good) (hU : U.Good) :
    Tendsto (fun t => x.price v (Config.scale t T + U) - t * x.price .cold T)
      atTop (𝓝 ((x.attach T).price v U)) := by
  refine tendsto_order.mpr ⟨fun b hb => (eventually_ge_atTop 0).mono fun _ ht =>
    hb.trans_le (hx.attach_upper v hT hU ht), fun b hb => ?_⟩
  obtain ⟨s,hs,hs'⟩ := ((eventually_ge 0).and
    (((hx.attach hT).roll.tendsto v hU).eventually (gt_mem_nhds hb))).exists
  rw [parts_nonneg] at hs
  rw [← cons_eta s,attach_bill] at hs'
  have g := (hT.scale hs.1).add hU
  have a := (sub_le_sub_right (hx.roll.price_le v g hs.2) _).trans_lt hs'
  filter_upwards [eventually_ge_atTop s.now] with t ht
  have hp := sub_nonneg.mpr ht
  have k := hx.price_push v g ((hT.scale hp).add (good_collapse U))
    ((Push.along T hs.1 hp).add (Push.stationary U))
  rw [add_sub_cancel, hx.roll.collapse hx.ported (hT.scale hp), hx.scale hT hp, sub_mul] at k
  linarith only [a,k]

lemma attach_base (hx : x.Stock) (v : Flavor K) (hT : T.Good) :
    (x.attach T).price v 0 ≤ x.price v T - x.price .cold T := by
  simpa using hx.attach_upper v hT good_zero zero_le_one

end Stock
end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_ReelIso -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- Reindex both labels and visible alphabet. -/
def rename (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') : Reel C Ω α where
  shot s := Shot.pull E (y.shot s)
  port := e.symm ∘ y.port ∘ E

structure Iso (x : Reel C Ω α) (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') : Prop where
  shot (s) : x.shot s = Shot.pull E (y.shot s)
  port : e ∘ x.port = y.port ∘ E

variable {x : Reel C Ω α} {y : Reel C Ω' β} {e : α ≃ β} {E : Ω ≃ Ω'}

lemma Iso.comm (h : x.Iso y e E) (i) : e (x.port i) = y.port (E i) :=
  congrFun h.port i

lemma rename_iso (y : Reel C Ω' β) (e : α ≃ β) (E : Ω ≃ Ω') :
    (y.rename e E).Iso y e E :=
  ⟨fun _ => rfl, funext fun _ => Equiv.apply_symm_apply ..⟩

lemma Iso.eq_rename (h : x.Iso y e E) : x = y.rename e E :=
  Reel.ext (funext h.shot) (funext fun i => e.eq_symm_apply.mpr (h.comm i))

lemma Iso.refl (x : Reel C Ω α) : x.Iso x (.refl _) (.refl _) :=
  ⟨fun _ => Eq.symm Shot.pull_id, rfl⟩

lemma Iso.symm (h : x.Iso y e E) : y.Iso x e.symm E.symm := by
  refine ⟨fun s => ?_, funext fun j => ?_⟩
  · rw [h.shot,Shot.pull_pull]; simp
  · apply e.injective; simp [h.comm]

lemma Iso.trans {Ω'' γ : Type} {z : Reel C Ω'' γ} {d : β ≃ γ} {D : Ω' ≃ Ω''}
    (h : x.Iso y e E) (g : y.Iso z d D) :
    x.Iso z (e.trans d) (E.trans D) := by
  refine ⟨fun s => ?_, funext fun i => ?_⟩
  · rw [h.shot,g.shot,Shot.pull_pull]; rfl
  · simp [h.comm,g.comm]

lemma Iso.onto (h : x.Iso y e E) (hy : Function.Surjective y.port) :
    Function.Surjective x.port := by
  intro a
  obtain ⟨i,hi⟩ := (hy.comp E.surjective) (e a)
  exact ⟨i,e.injective ((h.comm i).trans hi)⟩

lemma Iso.trial (h : x.Iso y e E) (T : Config S K β) (s : Clock) :
    x.trial (pull e T) s = Shot.pull E (y.trial T s) := by
  apply Shot.ext <;> simp [h.shot,pull_pull,h.port]

lemma Iso.ported (h : x.Iso y e E) (hy : y.Ported) : x.Ported := by
  rw [h.eq_rename]
  exact fun _ hs => ((hy hs).pull E).comp _

lemma Iso.port_eq {a : Reel C Ω α} {b : Reel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E) (p : y.port = b.port) :
    x.port = a.port :=
  e.injective.comp_left (by simp only [h.port,g.port,p])

lemma Iso.joined {x₂ x₃ : Reel C Ω α} {y₂ y₃ : Reel C Ω' β}
    (i : x.Iso y e E) (j : x₂.Iso y₂ e E) (k : x₃.Iso y₃ e E)
    (h : Joined y y₂ y₃) : Joined x x₂ x₃ :=
  ⟨i.port_eq k h.left,j.port_eq k h.right,fun hs ht => by
    rw [i.shot,j.shot,k.shot]
    exact (h.adv hs ht).pull _⟩

lemma Iso.scaled {a : Reel C Ω α} {b : Reel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E)
    {r : ℝ} (p : Scaled y b r) :
    Scaled x a r :=
  ⟨g.port_eq h p.port,fun hs => by rw [g.shot,h.shot,p.eq hs,Shot.pull_scale]⟩

lemma Iso.hom (h : x.Iso y e E) (hy : y.Hom) : x.Hom :=
  fun _ hr _ hs => (h.scaled h (hy.scaled hr)).eq hs

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Iso.pulse (h : x.Iso y e E) (hy : y.Pulse) : x.Pulse := by
  constructor
  · rw [funext h.shot]
    exact hy.light.map _
  · intro s hs
    rw [h.shot]
    exact (hy.valid hs).pull E.injective
  · intro a
    refine (hy.capture a).congr' ?_
    filter_upwards [eventually_ge a] with s hs
    rw [h.shot,Shot.pull_bill _ (hy.valid (sub_nonneg.mpr hs))]

lemma Iso.reaches {a : Reel C Ω α} {b : Reel C Ω' β}
    (h : x.Iso y e E) (g : a.Iso b e E)
    (p : y.Reaches b) : x.Reaches a := by
  obtain ⟨u,m,n,j⟩ := p
  have k := rename_iso u e E
  exact ⟨_,k.pulse m,k.ported n,h.joined k g j⟩

lemma Iso.roll (h : x.Iso y e E) (hy : y.Roll) : x.Roll :=
  ⟨h.pulse hy.toPulse,h.reaches h hy.reaches⟩

lemma Iso.stock (h : x.Iso y e E) (hy : y.Stock) : x.Stock :=
  ⟨h.pulse hy.toPulse,h.onto hy.onto,h.ported hy.ported,
      h.joined h h hy.joined,h.hom hy.hom⟩

lemma Iso.price (h : x.Iso y e E) (hy : y.Roll) (v : Flavor K)
    {T : Config S K β} (hT : T.Good) :
    x.price v (pull e T) = y.price v T := by
  apply tendsto_nhds_unique ((h.roll hy).tendsto v ((good_pull _).mpr hT))
  refine (hy.tendsto v hT).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [h.trial, Shot.pull_bill _ (hy.trial_valid hT hs)]

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_ReelProduct -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

def unit (C : Costs S K) : Reel C Unit Unit :=
  ⟨fun _ => 0,id⟩

@[simp] lemma unit_shot (s) : (unit C).shot s = 0 := rfl
@[simp] lemma unit_port : (unit C).port = id := rfl

lemma stock_unit : (unit C).Stock where
  light := Light.const _
  valid _ := valid_zero
  capture _ := by
    have h : (0 : Shot C Unit).bill .cold = 0 := by
      simpa using Shot.scale_bill (x := (0 : Shot C Unit)) valid_zero le_rfl
    simp [h]
  onto := Function.surjective_id
  ported := fun _ _ _ _ _ => Subsingleton.elim ..
  joined := ⟨rfl,rfl,fun _ _ => Shot.Adv.zero⟩
  hom := fun _ _ _ _ => (map_zero _).symm

def prod (x : Reel C Ω α) (y : Reel C Ω' β) : Reel C (Ω × Ω') (α × β) where
  shot s := (x.shot s).prod (y.shot s)
  port := Prod.map x.port y.port

variable {x x' x'' : Reel C Ω α} {y y' y'' : Reel C Ω' β}

@[simp] lemma prod_shot {s} : (x.prod y).shot s = (x.shot s).prod (y.shot s) := rfl
@[simp] lemma prod_port : (x.prod y).port = Prod.map x.port y.port := rfl

lemma prod_trial (T : Config S K α) (U : Config S K β) (s : Clock) :
    (x.prod y).trial (T.prod U) s = (x.trial T s).prod (y.trial U s) := by
  apply Shot.ext
  · simp only [trial_cfg, prod_shot, Shot.cfg_prod, prod_port, Config.prod,
      map_add,pull_pull]
    abel
  · rfl

lemma prod_comm_iso (x : Reel C Ω α) (y : Reel C Ω' β) :
    (x.prod y).Iso (y.prod x) (Equiv.prodComm ..) (Equiv.prodComm ..) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot,Shot.prod,map_add,Shot.pull_pull]
  exact add_comm ..

lemma prod_assoc_iso {Ω'' γ : Type} (x : Reel C Ω α) (y : Reel C Ω' β) (z : Reel C Ω'' γ) :
    ((x.prod y).prod z).Iso (x.prod (y.prod z)) (Equiv.prodAssoc ..) (Equiv.prodAssoc ..) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot, Shot.prod, map_add, Shot.pull_pull]
  exact add_assoc ..

lemma prod_unit_iso (x : Reel C Ω α) :
    (x.prod (unit C)).Iso x (Equiv.prodPUnit _) (Equiv.prodPUnit _) := by
  refine ⟨fun s => ?_,rfl⟩
  simp only [prod_shot, unit_shot, Shot.prod, map_zero, add_zero]; rfl

lemma Iso.prod {A B α' β' : Type} {u : Reel C A α'} {v : Reel C B β'}
    {e E d D} (h : x.Iso u e E) (k : y.Iso v d D) :
    (x.prod y).Iso (u.prod v) (e.prodCongr d) (E.prodCongr D) := by
  constructor
  · intro s
    simp only [prod_shot,h.shot,k.shot,Shot.prod,map_add,Shot.pull_pull]
    rfl
  · funext ⟨i,j⟩; exact Prod.ext (h.comm i) (k.comm j)

omit [NumberField K] in
lemma prod_holds {X : Config S K Ω} {Y : Config S K Ω'} {p : S.Site}
    {f : Ω → α} {g : Ω' → β} (h : X.Holds p f) (k : Y.Holds p g) :
    (X.prod Y).Holds p (Prod.map f g) :=
  fun _ _ a => Prod.ext ((h.pull Prod.fst).add a) ((k.pull Prod.snd).add_left a)

lemma Ported.prod (hx : Ported x) (hy : Ported y) : Ported (x.prod y) :=
  fun _ hs => prod_holds (hx hs) (hy hs)

lemma Joined.prod (hx : Joined x x' x'') (hy : Joined y y' y'') :
    Joined (x.prod y) (x'.prod y') (x''.prod y'') :=
  ⟨congrArg₂ Prod.map hx.left hy.left,congrArg₂ Prod.map hx.right hy.right,
    fun hs ht => (hx.adv hs ht).prod (hy.adv hs ht)⟩

lemma Scaled.prod {r : ℝ} (hx : Scaled x x' r) (hy : Scaled y y' r) :
    Scaled (x.prod y) (x'.prod y') r :=
  ⟨congrArg₂ Prod.map hx.port hy.port,fun hs => by
    rw [prod_shot,prod_shot,hx.eq hs,hy.eq hs,Shot.scale_prod]⟩

lemma Hom.prod (hx : x.Hom) (hy : y.Hom) : (x.prod y).Hom :=
  fun _ hr _ hs => ((hx.scaled hr).prod (hy.scaled hr)).eq hs

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']

lemma Pulse.prod (hx : x.Pulse) (hy : y.Pulse) : (x.prod y).Pulse where
  light := hx.light.combine hy.light Shot.prod
  valid hs := (hx.valid hs).prod (hy.valid hs)
  capture a := by
    have h := (hx.capture a).add (hy.capture a)
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge a] with s hs
    exact (Shot.prod_bill _ (hx.valid (sub_nonneg.mpr hs)) (hy.valid (sub_nonneg.mpr hs))).symm

lemma Reaches.prod (hx : x.Reaches x') (hy : y.Reaches y') :
    (x.prod y).Reaches (x'.prod y') := by
  obtain ⟨_,a,b,c⟩ := hx
  obtain ⟨_,u,v,w⟩ := hy
  exact ⟨_,a.prod u,b.prod v,c.prod w⟩

lemma Roll.prod (hx : x.Roll) (hy : y.Roll) : (x.prod y).Roll :=
  ⟨hx.toPulse.prod hy.toPulse,hx.reaches.prod hy.reaches⟩

lemma Stock.prod (hx : x.Stock) (hy : y.Stock) : (x.prod y).Stock :=
  ⟨hx.toPulse.prod hy.toPulse,hx.onto.prodMap hy.onto,hx.ported.prod hy.ported,
    hx.joined.prod hy.joined,hx.hom.prod hy.hom⟩

lemma Quote.prod {u : Shot C Ω} {v : Shot C Ω'}
    (hx : x.Quote u) (hy : y.Quote v) : (x.prod y).Quote (u.prod v) := by
  refine ⟨hx.valid.prod hy.valid, fun a => ?_⟩
  obtain ⟨d,l,e⟩ := hx.complete_to a
  obtain ⟨d',l',e'⟩ := hy.complete_to a
  refine ⟨fun t => (d t).prod (d' t), ?_, ?_⟩
  · have h := l.add l'
    rw [add_zero] at h
    refine h.congr' ?_
    filter_upwards [e,e'] with t i j
    exact (Shot.prod_bill _ i.1 j.1).symm
  · filter_upwards [e,e'] with t ⟨i,h,k⟩ ⟨j,h',k'⟩
    exact ⟨i.prod j,prod_holds h h',k.prod k'⟩

lemma Roll.price_prod (hx : x.Roll) (hy : y.Roll) (v : Flavor K)
    {T : Config S K α} {U : Config S K β} (hT : T.Good) (hU : U.Good) :
    (x.prod y).price v (T.prod U) = x.price v T + y.price v U := by
  have hp : (T.prod U).Good := by simp [Config.prod,hT,hU]
  apply tendsto_nhds_unique ((hx.prod hy).tendsto v hp)
  refine ((hx.tendsto v hT).add (hy.tendsto v hU)).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [prod_trial,Shot.prod_bill v (hx.trial_valid hT hs) (hy.trial_valid hU hs)]

lemma Roll.base_prod (hx : x.Roll) (hy : y.Roll) (v : Flavor K) :
    (x.prod y).price v 0 = x.price v 0 + y.price v 0 := by
  simpa [Config.prod] using hx.price_prod hy v good_zero good_zero

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Pi -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}

variable {I : Type} [Fintype I] {Ω α : I → Type}
variable {x y z : ∀ i, Reel C (Ω i) (α i)}


abbrev proj {I : Type} {α : I → Type} (i : I) (x : ∀ i, α i) := x i

namespace Reel

/-- Family product. -/
def pi (x : ∀ i, Reel C (Ω i) (α i)) : Reel C (∀ i, Ω i) (∀ i, α i) where
  shot s := ∑ i, Shot.pull (proj i) ((x i).shot s)
  port u i := (x i).port (u i)

lemma pi_shot (s) : (pi x).shot s = ∑ i, Shot.pull (proj i) ((x i).shot s) := rfl

@[simp] lemma pi_port (u i) : (pi x).port u i = (x i).port (u i) := rfl

lemma pi_empty [IsEmpty I] (e : (∀ i, α i) ≃ Unit) (E : (∀ i, Ω i) ≃ Unit) :
    (pi x).Iso (unit C) e E :=
  ⟨by simp [pi_shot], funext (fun _ => rfl)⟩

lemma pi_split [DecidableEq I] (i : I) :
    (pi x).Iso ((x i).prod (pi (fun j : {j // j ≠ i} => x j)))
      (Equiv.piSplitAt i α) (Equiv.piSplitAt i Ω) where
  shot s := by
    rw [pi_shot, Fintype.sum_eq_add_sum_subtype_ne _ i]
    simp only [prod_shot, Shot.prod, pi_shot, map_add, map_sum, Shot.pull_pull]
    rfl
  port := rfl

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma pi_fold {M : Type*} [AddCommMonoid M]
    (P : ∀ {X A : Type} [Finite X] [Nonempty X], Reel C X A → M → Prop)
    (base : P (unit C) 0)
    (step : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {a b}, P u a → P v b → P (u.prod v) (a+b))
    (congr : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {e E a}, u.Iso v e E → P v a → P u a)
    (a : I → M) (hx : ∀ i, P (x i) (a i)) :
    P (pi x) (∑ i, a i) := by
  classical
  induction h : Fintype.card I using Nat.strong_induction_on generalizing I with
  | _ n ih =>
    rcases isEmpty_or_nonempty I with hem|hne
    · let e (A : I → Type) : (∀ i, A i) ≃ Unit :=
        ⟨fun _ => (), fun _ i => isEmptyElim i, fun _ => funext (fun i => isEmptyElim i), fun _ => rfl⟩
      rw [Fintype.sum_empty]
      exact congr (pi_empty (e _) (e _)) base
    obtain ⟨i⟩ := hne
    rw [Fintype.sum_eq_add_sum_subtype_ne _ i]
    exact congr (pi_split i)
      (step (hx i) (ih _ (h ▸ Fintype.card_subtype_lt (not_not.mpr (rfl : i = i))) _ (fun j => hx j) rfl))

lemma pi_of
    (P : ∀ {X A : Type} [Finite X] [Nonempty X], Reel C X A → Prop)
    (base : P (unit C))
    (step : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B}, P u → P v → P (u.prod v))
    (congr : ∀ {X Y A B : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
      {u : Reel C X A} {v : Reel C Y B} {e E}, u.Iso v e E → P v → P u)
    (hx : ∀ i, P (x i)) : P (pi x) :=
  pi_fold (fun u (_ : ℕ) => P u) base (fun h k => step h k)
    (fun i h => congr i h) (fun _ => 0) hx

lemma Pulse.pi (hx : ∀ i, (x i).Pulse) : (pi x).Pulse :=
  pi_of Pulse stock_unit.toPulse Pulse.prod Iso.pulse hx

lemma Roll.pi (hx : ∀ i, (x i).Roll) : (pi x).Roll :=
  pi_of Roll stock_unit.roll Roll.prod Iso.roll hx

lemma Ported.pi (hx : ∀ i, (x i).Ported) : (pi x).Ported :=
  pi_of (fun x => x.Ported) stock_unit.ported (fun h k => h.prod k)
    (fun i h => i.ported h) hx

lemma unit_bill (v : Flavor K) : (0 : Shot C Unit).bill v = 0 := by
  have a := Shot.prod_bill (x := (0 : Shot C Unit)) (y := (0 : Shot C Unit)) v valid_zero valid_zero
  have b := Shot.pull_bill (x := (0 : Shot C Unit)) v valid_zero (Equiv.prodPUnit Unit)
  simp only [Shot.prod,map_zero,add_zero] at a b
  rw [b] at a
  exact add_left_cancel (a.symm.trans (add_zero _).symm)

lemma unit_price (v : Flavor K) : (unit C).price v 0 = 0 := by
  refine tendsto_nhds_unique (stock_unit.roll.tendsto_base v) ?_
  simp [unit_bill]

lemma pi_bill (s) (v : Flavor K) (hx : ∀ i, ((x i).shot s).cfg.Valid) :
    ((pi x).shot s).bill v = ∑ i, ((x i).shot s).bill v := by
  refine (pi_fold (x := x)
    (fun u a => (u.shot s).cfg.Valid ∧ (u.shot s).bill v = a)
    ⟨valid_zero, unit_bill v⟩ ?_ ?_ _ (fun i => ⟨hx i, rfl⟩)).2
  · intro _ _ _ _ _ _ _ _ _ _ _ _ h k
    exact ⟨h.1.prod k.1, (Shot.prod_bill v h.1 k.1).trans (congrArg₂ _ h.2 k.2)⟩
  · intro _ _ _ _ _ _ _ _ _ _ _ E _ i h
    rw [i.shot]
    exact ⟨h.1.pull E.injective, (Shot.pull_bill v h.1 E).trans h.2⟩

end Reel

namespace Shot

variable {X : Type} {w : I → Shot C X} {s : Finset I}

omit [Fintype I] in
lemma cfg_sum : (∑ i ∈ s, w i).cfg = ∑ i ∈ s, (w i).cfg :=
  map_sum (⟨⟨cfg, rfl⟩, fun _ _ => rfl⟩ : Shot C X →+ Config S K X) _ _

omit [Fintype I] in
lemma q_sum : (∑ i ∈ s, w i).q = ∑ i ∈ s, (w i).q :=
  map_sum (⟨⟨q, rfl⟩, fun _ _ => rfl⟩ : Shot C X →+ ℝ) _ _

omit [Fintype I] in
lemma Adv.sum {x y z : I → Shot C X} (h : ∀ i ∈ s, Adv (x i) (y i) (z i)) :
    Adv (∑ i ∈ s, x i) (∑ i ∈ s, y i) (∑ i ∈ s, z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (Adv.zero (C := C) (Ω := X))
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end Shot

namespace Reel

lemma pi_cfg (s) : ((pi x).shot s).cfg = ∑ i, pull (proj i) ((x i).shot s).cfg :=
  Shot.cfg_sum

lemma pi_q (s) : ((pi x).shot s).q = ∑ i, ((x i).shot s).q :=
  Shot.q_sum

lemma pi_trial (T : ∀ i, Config S K (α i)) (s) :
    (pi x).trial (∑ i, pull (proj i) (T i)) s =
      ∑ i, Shot.pull (proj i) ((x i).trial (T i) s) := by
  apply Shot.ext
  · simp only [trial_cfg, pi_cfg, map_sum, Shot.cfg_sum, Shot.cfg_pull, map_add, pull_pull,
      Finset.sum_add_distrib]
    rfl
  · rw [trial_q, pi_q, Shot.q_sum]
    rfl

lemma pi_port_congr (h : ∀ i, (x i).port = (y i).port) : (pi x).port = (pi y).port :=
  funext fun _ => funext fun i => congrFun (h i) _

lemma Joined.pi (h : ∀ i, Joined (x i) (y i) (z i)) : Joined (pi x) (pi y) (pi z) where
  left := pi_port_congr (fun i => (h i).left)
  right := pi_port_congr (fun i => (h i).right)
  adv hs ht := Shot.Adv.sum (fun i _ => ((h i).adv hs ht).pull _)

lemma Scaled.pi {r} (h : ∀ i, Scaled (x i) (y i) r) : Scaled (pi x) (pi y) r where
  port := pi_port_congr (fun i => (h i).port)
  eq hs := by
    rw [pi_shot, pi_shot, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).eq hs, Shot.pull_scale]

variable [∀ i, Finite (Ω i)] [∀ i, Nonempty (Ω i)]

lemma Reaches.pi (h : ∀ i, (x i).Reaches (y i)) : (pi x).Reaches (pi y) := by
  choose d pulse port join using h
  exact ⟨_, Pulse.pi pulse, Ported.pi port, Joined.pi join⟩

lemma price_pi (hx : ∀ i, (x i).Roll) (v : Flavor K) {T : ∀ i, Config S K (α i)}
    (hT : ∀ i, (T i).Good) :
    (pi x).price v (∑ i, pull (proj i) (T i)) = ∑ i, (x i).price v (T i) := by
  refine tendsto_nhds_unique ((Roll.pi hx).tendsto v (by simp [hT])) ?_
  refine (tendsto_finsetSum _ (fun i _ => (hx i).tendsto v (hT i))).congr' ?_
  filter_upwards [Clock.eventually_ge 0] with s hs
  rw [pi_trial]
  exact (pi_bill (x := fun i => ⟨(x i).trial (T i), (x i).port⟩) s v
    (fun i => (hx i).trial_valid (hT i) hs)).symm

lemma base_pi (hx : ∀ i, (x i).Roll) (v : Flavor K) :
    (pi x).price v 0 = ∑ i, (x i).price v 0 := by
  simpa using price_pi hx v (fun _ => good_zero)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Rebase -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

def rebase (x : Reel C Ω α) (f : α → β) (d : Clock → ℝ) : Reel C Ω β where
  shot s := Shot.shift (d s) (x.shot s)
  port := f ∘ x.port

variable {x y z : Reel C Ω α} {f : α → β} {d : Clock → ℝ} {s : Clock}

@[simp] lemma rebase_shot :
    (x.rebase f d).shot s = Shot.shift (d s) (x.shot s) := rfl
@[simp] lemma rebase_port : (x.rebase f d).port = f ∘ x.port := rfl

lemma Joined.rebase (j : Joined x y z) (f : α → β) {d e g : Clock → ℝ}
    (h : ∀ s t, g (s+t) = d s + e t) :
    Joined (x.rebase f d) (y.rebase f e) (z.rebase f g) :=
  ⟨by simp [j.left],by simp [j.right],fun hs ht => by
    simp only [rebase_shot,h]; exact (j.adv hs ht).shift ..⟩

lemma Scaled.rebase {r : ℝ} (j : Scaled x y r) (f : α → β) {d e : Clock → ℝ}
    (h : ∀ s, e (r • s) = r * d s) :
    Scaled (x.rebase f d) (y.rebase f e) r :=
  ⟨by simp [j.port],fun hs => by rw [rebase_shot,rebase_shot,h,j.eq hs,Shot.scale_shift]⟩

def placeAt (x : Reel C Ω α) (t : ℝ) : Reel C Ω α := x.rebase id (fun _ => t)

variable {a b : ℝ}

@[simp] lemma placeAt_shot : (x.placeAt a).shot s = Shot.shift a (x.shot s) := rfl
@[simp] lemma placeAt_port : (x.placeAt a).port = x.port := rfl

@[simp] lemma placeAt_zero : x.placeAt 0 = x :=
  Reel.ext (funext fun _ => Shot.shift_zero) rfl

lemma placeAt_placeAt : (x.placeAt a).placeAt b = x.placeAt (a+b) :=
  Reel.ext (funext fun _ => Shot.shift_shift) rfl

lemma placeAt_prod {y : Reel C Ω' β} :
    (x.prod y).placeAt a = (x.placeAt a).prod (y.placeAt a) :=
  Reel.ext (funext fun _ => Shot.shift_prod) rfl

lemma Joined.placeAt (j : Joined x y z) (a b : ℝ) :
    Joined (x.placeAt a) (y.placeAt b) (z.placeAt (a+b)) :=
  j.rebase id fun _ _ => rfl

lemma Scaled.placeAt {r : ℝ} (j : Scaled x y r) (a : ℝ) :
    Scaled (x.placeAt a) (y.placeAt (r*a)) r :=
  j.rebase id fun _ => rfl

lemma Iso.placeAt {y : Reel C Ω' β} {e E} (h : x.Iso y e E) (a : ℝ) :
    (x.placeAt a).Iso (y.placeAt a) e E :=
  ⟨fun _ => by rw [placeAt_shot,placeAt_shot,h.shot,Shot.pull_shift],h.port⟩

lemma placeAt_trial {T : Config S K α} :
    (x.placeAt a).trial (shift a T) s = Shot.shift a (x.trial T s) := by
  apply Shot.ext
  · simp [pull_shift]
  · rfl

variable [Finite Ω] [Nonempty Ω]

lemma Pulse.rebase (hx : x.Pulse) (f : α → β) (hd : Light d) :
    (x.rebase f d).Pulse where
  light := hd.combine hx.light (fun t u => Shot.shift t u)
  valid hs := (valid_shift _).mpr (hx.valid hs)
  capture a := by
    refine (hx.capture a).congr' ?_
    filter_upwards [eventually_ge a] with s hs
    exact (Shot.shift_bill _ (hx.valid (sub_nonneg.mpr hs)) _).symm

lemma Stock.rebase (hx : x.Stock) (hf : Function.Surjective f)
    (hd : Light d) (hp : (x.rebase f d).Ported)
    (ha : ∀ s t, d (s+t) = d s + d t)
    (hh : ∀ (r : ℝ) s, d (r • s) = r * d s) :
    (x.rebase f d).Stock :=
  ⟨hx.toPulse.rebase _ hd,hf.comp hx.onto,hp,hx.joined.rebase _ ha,
    fun r hr _ hs => ((hx.hom.scaled hr).rebase f (hh r)).eq hs⟩

lemma Roll.rebase_base (hx : x.Roll) (hy : (x.rebase f d).Roll) (v : Flavor K) :
    (x.rebase f d).price v 0 = x.price v 0 := by
  apply tendsto_nhds_unique (hy.tendsto_base v)
  refine (hx.tendsto_base v).congr' ?_
  exact (eventually_ge 0).mono fun _ hs => (Shot.shift_bill _ (hx.valid hs) _).symm

lemma Pulse.placeAt (hx : x.Pulse) (a : ℝ) : (x.placeAt a).Pulse :=
  hx.rebase _ (.const _)

lemma Reaches.placeAt (h : x.Reaches z) (a : ℝ) :
    (x.placeAt a).Reaches (z.placeAt a) := by
  obtain ⟨y,hp,ho,j⟩ := h
  exact ⟨y,hp,ho,by simpa using j.placeAt a 0⟩

lemma Roll.placeAt (hx : x.Roll) (a : ℝ) : (x.placeAt a).Roll :=
  ⟨hx.toPulse.placeAt _,hx.reaches.placeAt _⟩

lemma Roll.placeAt_price (hx : x.Roll) (a : ℝ) (v : Flavor K)
    {T : Config S K α} (hT : T.Good) :
    (x.placeAt a).price v (shift a T) = x.price v T := by
  apply tendsto_nhds_unique ((hx.placeAt a).tendsto v ((good_shift _).mpr hT))
  refine (hx.tendsto v hT).congr' ?_
  filter_upwards [eventually_ge 0] with s hs
  rw [placeAt_trial,Shot.shift_bill _ (hx.trial_valid hT hs)]

lemma Roll.placeAt_base (hx : x.Roll) (a : ℝ) (v : Flavor K) :
    (x.placeAt a).price v 0 = x.price v 0 := by
  simpa using hx.placeAt_price a v good_zero

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Behind -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

/-- This bit of the port can be recovered arbitrarily far behind. The
record may be different for each bit. -/
def Trail (x : Reel C Ω α) (f : α → Bool) :=
  ∀ a : ℝ, ∀ᶠ s in horizon, ∃ d ≤ a, (x.shot s).cfg.Holds (S.core d) (f ∘ x.port)

/-- The bits recovered behind separate the alphabet. -/
def Behind (x : Reel C Ω α) :=
  ∀ ⦃i j : α⦄, i ≠ j → ∃ f : α → Bool, x.Trail f ∧ f i ≠ f j

variable {x : Reel C Ω α} {y : Reel C Ω' β}

lemma Iso.trail {e E} (h : x.Iso y e E) {f : β → Bool} (hy : y.Trail f) :
    x.Trail (f ∘ e) := by
  intro a
  filter_upwards [hy a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  refine ⟨d,hd,?_⟩
  rw [h.shot,Function.comp_assoc,h.port]
  exact u.pull E

lemma Iso.behind {e E} (h : x.Iso y e E) (hy : y.Behind) : x.Behind := by
  intro i j hij
  obtain ⟨f,t,n⟩ := hy (e.injective.ne hij)
  exact ⟨_,h.trail t,n⟩

lemma Trail.prod_fst {f} (t : x.Trail f) :
    (x.prod y).Trail (f ∘ Prod.fst) := by
  intro a
  filter_upwards [t a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,(u.pull Prod.fst).add⟩

lemma Trail.prod_snd {f} (t : y.Trail f) :
    (x.prod y).Trail (f ∘ Prod.snd) :=
  (prod_comm_iso ..).trail t.prod_fst

lemma Behind.prod (hx : x.Behind) (hy : y.Behind) :
    (x.prod y).Behind := by
  intro i j hij
  by_cases h : i.1 = j.1
  · obtain ⟨_,t,n⟩ := hy (show i.2 ≠ j.2 from fun e => hij (Prod.ext h e))
    exact ⟨_,t.prod_snd,n⟩
  · obtain ⟨_,t,n⟩ := hx h
    exact ⟨_,t.prod_fst,n⟩

lemma behind_unit : (unit C).Behind :=
  fun _ _ h => (h (Subsingleton.elim ..)).elim

lemma Trail.install {f} (t : x.Trail f) (D : ℝ → Shot C α) :
    (x.install D).Trail f := by
  intro a
  filter_upwards [rest_tendsto.eventually (t a)] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,u.add⟩

lemma Behind.install (h : x.Behind) (D : ℝ → Shot C α) :
    (x.install D).Behind := by
  intro i j hij
  obtain ⟨_,t,n⟩ := h hij
  exact ⟨_,t.install D,n⟩

lemma Trail.placeAt {f} (t : x.Trail f) (b : ℝ) : (x.placeAt b).Trail f := by
  intro a
  filter_upwards [t (a-b)] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d+b,le_sub_iff_add_le.mp hd,u.shift b⟩

lemma Behind.placeAt (h : x.Behind) (b : ℝ) : (x.placeAt b).Behind := by
  intro i j hij
  obtain ⟨_,t,n⟩ := h hij
  exact ⟨_,t.placeAt b,n⟩

lemma behind_of_full
    (h : ∀ a : ℝ, ∀ᶠ s in horizon, ∃ d ≤ a,
      (x.shot s).cfg.Holds (S.core d) x.port) :
    x.Behind := by
  classical
  intro i j hij
  refine ⟨fun u => decide (u = j),fun a => ?_,by simp [hij]⟩
  filter_upwards [h a] with s hs
  obtain ⟨d,hd,u⟩ := hs
  exact ⟨d,hd,u.comp _⟩

lemma Trail.recover {f} (t : x.Trail f) (hp : x.Ported) {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core a) (f ∘ x.port) := by
  filter_upwards [t a,eventually_ge 0] with s hs s0
  obtain ⟨_,hl,u⟩ := hs
  exact (RD.holds u).between (RD.holds ((hp s0).comp f)) hl ha

lemma Behind.recover [Finite Ω] (h : x.Behind) (hp : x.Ported)
    {a : ℝ} (ha : a ≤ 0) :
    ∀ᶠ s in horizon, RD (x.shot s).cfg (S.core a) x.port := by
  have g : ∀ᶠ s in horizon, ∀ i j, x.port i ≠ x.port j →
      ∃ (B : Type) (f : Ω → B), RD (x.shot s).cfg (S.core a) f ∧ f i ≠ f j := by
    rw [eventually_all]
    intro i
    rw [eventually_all]
    intro j
    by_cases e : x.port i = x.port j
    · exact Eventually.of_forall fun _ k => (k e).elim
    obtain ⟨_,t,n⟩ := h e
    exact (t.recover hp ha).mono fun _ r _ => ⟨_,_,r,n⟩
  exact g.mono fun _ => RD.separated

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Chase -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

abbrev send (d : ℝ) (f : α → β) : Config S K α := record (S.core d) f

omit [NumberField K] in
lemma good_send {d : ℝ} {f : α → β} : (send d f : Config S K α).Good := good_record

omit [NumberField K] in
lemma pull_send (g : Ω → α) (d : ℝ) (f : α → β) :
    pull g (send d f : Config S K α) = send d (f ∘ g) := pull_record _

omit [NumberField K] in
lemma pull_full (g : Ω → α) (d : ℝ) :
    pull g (send d id : Config S K α) = send d g := pull_send g d id

omit [NumberField K] in
lemma shift_send (t d : ℝ) (f : α → β) :
    shift t (send d f : Config S K α) = send (d+t) f := shift_record _

omit [NumberField K] in
lemma scale_send {t : ℝ} (ht : 0 ≤ t) (d : ℝ) (f : α → β) :
    scale t (send d f : Config S K α) = send (t*d) f := by
  rw [send,scale_record,Scene.smul_core ht]

-- A tuple read is equivalent to reading components.
omit [NumberField K] in
lemma match_pair (d : ℝ) (f : Ω → α) (g : Ω → β) :
    Match (send d f + send d g : Config S K Ω) (send d (fun i => (f i,g i))) := by
  have u : RD (send d (fun i => (f i,g i)) : Config S K Ω) (S.core d)
      (fun i => (f i,g i)) := .record_self
  have h : RD _ _ f := u.comp Prod.fst
  have k : RD _ _ g := u.comp Prod.snd
  refine ((RD.record_self.add.pair RD.record_self.add_left).cert).trans ?_
  rw [add_comm (_+_) _, ← add_assoc]
  exact (h.cert_two k).symm

omit [NumberField K] in
lemma match_prod {A B : Type} (d : ℝ) (f : α → A) (g : β → B) :
    Match ((send d f : Config S K α).prod (send d g)) (send d (Prod.map f g)) := by
  rw [Config.prod,pull_send,pull_send]
  exact match_pair ..

namespace Reel

/-- The second reel is up to recovery the first reel with a test
(and fee adjusted by a scalar). -/
structure Chase (x y : Reel C Ω α) (T : Config S K α) (d : ℝ) : Prop where
  port : y.port = x.port
  recover : ∀ᶠ s in horizon, Match (y.shot s).cfg (x.trial T s).cfg
  fee : ∀ᶠ s in horizon, (y.shot s).q = (x.shot s).q + d

variable {x y : Reel C Ω α} {T : Config S K α} {d : ℝ}

lemma Chase.refl (x : Reel C Ω α) : Chase x x 0 0 :=
  ⟨rfl, Eventually.of_forall fun _ => by rw [trial_zero]; exact .refl _,
    Eventually.of_forall fun _ => (add_zero _).symm⟩

lemma Chase.change (h : Chase x y T d) {U : Config S K α} (m : Match T U) :
    Chase x y U d :=
  ⟨h.port,h.recover.mono (fun _ n => n.trans ((m.pull _).add_left _)),h.fee⟩

lemma Chase.recover_trial (h : Chase x y T d) (U : Config S K α) :
    ∀ᶠ s in horizon, Match (y.trial U s).cfg (x.trial (T+U) s).cfg :=
  h.recover.mono fun _ n => by
    rw [trial_cfg,trial_cfg,h.port,map_add,← add_assoc]
    exact n.add_right _

lemma Chase.placeAt (h : Chase x y T d) (t : ℝ) :
    Chase (x.placeAt t) (y.placeAt t) (shift t T) d := by
  refine ⟨h.port,?_,h.fee⟩
  filter_upwards [h.recover] with s n
  rw [placeAt_trial]
  exact n.shift t

lemma Chase.prod (h : Chase x y T d) {u v : Reel C Ω' β} {U d'} (k : Chase u v U d') :
    Chase (x.prod u) (y.prod v) (T.prod U) (d+d') := by
  refine ⟨congrArg₂ Prod.map h.port k.port,?_,?_⟩
  · filter_upwards [h.recover,k.recover] with s a b
    rw [prod_trial]
    exact a.prod b
  · filter_upwards [h.fee,k.fee] with s a b
    simp only [prod_shot,Shot.q_prod,a,b]; abel

lemma Iso.chase {u v : Reel C Ω' β} {e E} (i : x.Iso u e E) (j : y.Iso v e E)
    {U : Config S K β} (h : Chase u v U d) :
    Chase x y (pull e U) d := by
  refine ⟨j.port_eq i h.port,?_,?_⟩
  · filter_upwards [h.recover] with s m
    rw [j.shot,i.trial]
    exact m.pull E
  · filter_upwards [h.fee] with s m
    rw [i.shot,j.shot]
    exact m

variable [Finite Ω] [Nonempty Ω]

lemma Chase.price (h : Chase x y T d) (hx : x.Roll) (hy : y.Roll)
    (v : Flavor K) {U : Config S K α} (hT : T.Good) (hU : U.Good) :
    x.price v (T+U) = y.price v U + d := by
  apply tendsto_nhds_unique (hx.tendsto v (hT.add hU))
  refine ((hy.tendsto v hU).add_const d).congr' ?_
  filter_upwards [h.recover_trial U,h.fee,eventually_ge 0] with s m f hs
  unfold Shot.bill
  rw [m.cost C v (hy.trial_valid hU hs) (hx.trial_valid (hT.add hU) hs),trial_q,trial_q,f]
  abel

lemma Roll.price_match (hx : x.Roll) (v : Flavor K) {U : Config S K α}
    (hT : T.Good) (hU : U.Good) (m : Match T U) :
    x.price v T = x.price v U := by
  apply hx.eq_raw v hT hU
  filter_upwards [eventually_ge 0] with s hs
  exact ((m.pull x.port).add_left _).cost C v (hx.trial_valid hT hs) (hx.trial_valid hU hs)

/-- Cold unit transmission price. -/
def H (x : Reel C Ω α) (f : α → β) : ℝ :=
  x.price .cold (send 1 f)

abbrev e (x : Reel C Ω α) := x.H id

lemma Roll.H_nonneg (hx : x.Roll) (f : α → β) : 0 ≤ x.H f :=
  hx.nonneg good_send

lemma Stock.send_price (hx : x.Stock) (f : α → β) (hd : 0 ≤ d) :
    x.price .cold (send d f) = d * x.H f := by
  rw [H,← hx.scale good_send hd,scale_send hd,mul_one]

variable [Finite Ω'] [Nonempty Ω']

lemma Roll.H_prod (hx : x.Roll) {y : Reel C Ω' β} (hy : y.Roll)
    {A B : Type} (f : α → A) (g : β → B) :
    (x.prod y).H (Prod.map f g) = x.H f + y.H g := by
  rw [H,H,H,← hx.price_prod hy .cold good_send good_send]
  exact (hx.prod hy).price_match .cold good_send
    (by simp [Config.prod,send]) (match_prod ..).symm

lemma Roll.e_prod (hx : x.Roll) {y : Reel C Ω' β} (hy : y.Roll) :
    (x.prod y).e = x.e + y.e :=
  hx.H_prod hy id id

lemma Iso.H {y : Reel C Ω' β} {e E} (i : x.Iso y e E) (hy : y.Roll)
    {A : Type} (f : β → A) :
    x.H (f ∘ e) = y.H f := by
  rw [Reel.H,← pull_send]
  exact i.price hy .cold good_send

end Reel

omit [NumberField K] in
lemma send_inj {f : α → β} (hf : Function.Injective f) (d : ℝ) :
    send d f = (send d id : Config S K α) :=
  record_congr _ fun _ _ => hf.eq_iff

lemma Reel.Iso.e [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
    {x : Reel C Ω α} {y : Reel C Ω' β} {e E} (i : x.Iso y e E) (hy : y.Roll) :
    x.e = y.e := by
  rw [Reel.e, Reel.H, ← send_inj e.injective]
  exact i.H hy id

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Ready -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω]

/-- Line through a reel, forming a cone with the clock variables.
We record the slope of the charge along that line. -/
structure Rail (x : Reel C Ω α) (M : ℝ → Reel C Ω α) (r : ℝ) : Prop where
  zero : M 0 = x
  onto : Function.Surjective x.port
  pulse (a) : (M a).Pulse
  ported (a) : (M a).Ported
  joined (a b) : Joined (M a) (M b) (M (a+b))
  scaled {t : ℝ} (ht : 0 ≤ t) (a) : Scaled (M a) (M (t*a)) t
  q (a s) : ((M a).shot s).q = (x.shot s).q + a*r

/-- A line such that positive displacement implements a slide: move
the base configuration left, with an added read at zero. -/
structure Mobile (x : Reel C Ω α) (M : ℝ → Reel C Ω α) (r : ℝ) : Prop
    extends Rail x M r where
  slide {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ s in horizon, Match ((M a).shot s).cfg
      (shift (-a) (x.shot s).cfg + send 0 x.port)

/-- A stock ready for movement, with arbitrarily far behind trails.
These will be the desks. -/
structure Ready (x : Reel C Ω α) : Prop extends Stock x where
  behind : x.Behind
  mobile : ∃ M, Mobile x M x.e

variable {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r a : ℝ}

namespace Rail

variable (h : Rail x M r)
include h

lemma port (a) : (M a).port = x.port := by
  rw [← h.zero]
  exact (h.joined a 0).left.trans (h.joined a 0).right.symm

lemma stock : x.Stock where
  toPulse := h.zero ▸ h.pulse 0
  onto := h.onto
  ported := h.zero ▸ h.ported 0
  joined := by simpa [h.zero] using h.joined 0 0
  hom := by
    intro t ht s hs
    simpa [h.zero] using (h.scaled ht 0).eq hs

lemma reaches (a b) : (M a).Reaches (M b) :=
  ⟨_,h.pulse (b-a),h.ported _,by simpa using h.joined a (b-a)⟩

lemma roll (a) : (M a).Roll :=
  ⟨h.pulse a,h.reaches ..⟩

lemma out (a) : x.Reaches (M a) := h.zero ▸ h.reaches 0 a

lemma back (a) : (M a).Reaches x := h.zero ▸ h.reaches a 0

lemma price (a) (v : Flavor K) {T : Config S K α} (hT : T.Good) :
    (M a).price v T = x.price v T :=
  le_antisymm
    (h.stock.roll.reaches_le (h.roll a) (h.out a) v hT)
    ((h.roll a).reaches_le h.stock.roll (h.back a) v hT)

end Rail

namespace Mobile

variable (h : Mobile x M r)
include h

lemma chase (ha : 0 ≤ a) : Chase (x.placeAt (-a)) (M a) (send 0 id) (a*r) where
  port := h.port _
  recover := by simpa only [trial_cfg,placeAt_port,pull_full] using! h.slide ha
  fee := Eventually.of_forall (h.q _)

lemma chase_right (ha : 0 ≤ a) : Chase x ((M a).placeAt a) (send a id) (a*r) := by
  simpa only [placeAt_placeAt,neg_add_cancel,placeAt_zero,shift_send,zero_add]
    using (h.chase ha).placeAt a

lemma move (ha : 0 ≤ a) (v : Flavor K) {T : Config S K α} (hT : T.Good) :
    x.price v (send a id + shift a T) = x.price v T + a*r := by
  rw [(h.chase_right ha).price h.stock.roll ((h.roll a).placeAt a)
    v good_send ((good_shift _).mpr hT),
    (h.roll a).placeAt_price _ _ hT,h.price _ _ hT]

lemma entropy : x.e = r := by
  simpa [h.stock.roll.cold_zero] using! h.move zero_le_one .cold good_zero

lemma ready (b : x.Behind) : x.Ready :=
  ⟨h.stock,b,M,h.entropy.symm ▸ h⟩

end Mobile

lemma Ready.move (hx : x.Ready) (ha : 0 ≤ a) (v : Flavor K)
    {T : Config S K α} (hT : T.Good) :
    x.price v (send a id + shift a T) = x.price v T + a*x.e :=
  hx.mobile.choose_spec.move ha v hT

lemma Rail.mobile (h : Rail x M r)
    (g : ∀ a, 0 ≤ a → Chase (x.placeAt (-a)) (M a) (send 0 id) (a*r)) :
    Mobile x M r :=
  ⟨h,fun ha => by simpa only [trial_cfg,placeAt_port,pull_full] using! (g _ ha).recover⟩

lemma Stock.rail (hx : x.Stock) : Rail x (fun _ => x) 0 :=
  ⟨rfl,hx.onto,fun _ => hx.toPulse,fun _ => hx.ported,fun _ _ => hx.joined,
   fun ht _ => hx.hom.scaled ht, by simp⟩

lemma mobile_unit : Mobile (unit C) (fun _ => unit C) 0 := by
  refine ⟨stock_unit.rail, fun ha => Eventually.of_forall fun s => ?_⟩
  simp only [unit_shot,Shot.cfg_zero,map_zero]
  exact (RD.holds (fun _ _ _ => Subsingleton.elim ..)).cert

lemma ready_unit : (unit C).Ready :=
  mobile_unit.ready behind_unit

variable [Finite Ω'] [Nonempty Ω']
variable {y : Reel C Ω' β} {N : ℝ → Reel C Ω' β} {r' : ℝ}

lemma Iso.rail {e E} (i : x.Iso y e E) (j : ∀ a, (M a).Iso (N a) e E)
    (h : Rail y N r) :
    Rail x M r where
  zero := by rw [(j 0).eq_rename,h.zero]; exact i.eq_rename.symm
  onto := i.onto h.onto
  pulse a := (j a).pulse (h.pulse a)
  ported a := (j a).ported (h.ported a)
  joined a b := (j a).joined (j b) (j _) (h.joined a b)
  scaled ht a := (j a).scaled (j _) (h.scaled ht a)
  q a s := by rw [(j a).shot,i.shot]; exact h.q a s

lemma Iso.mobile {e E} (i : x.Iso y e E) (j : ∀ a, (M a).Iso (N a) e E)
    (h : Mobile y N r) :
    Mobile x M r := by
  refine (i.rail j h.toRail).mobile fun a ha => ?_
  have t := (i.placeAt _).chase (j a) (h.chase ha)
  rwa [pull_full, send_inj e.injective] at t

lemma Iso.ready {e E} (i : x.Iso y e E) (hy : y.Ready) : x.Ready := by
  obtain ⟨L,h⟩ := hy.mobile
  exact (i.mobile (fun _ => rename_iso _ e E) h).ready (i.behind hy.behind)

lemma Rail.prod (h : Rail x M r) (k : Rail y N r') :
    Rail (x.prod y) (fun a => (M a).prod (N a)) (r+r') where
  zero := by rw [h.zero,k.zero]
  onto := h.onto.prodMap k.onto
  pulse a := (h.pulse a).prod (k.pulse a)
  ported a := (h.ported a).prod (k.ported a)
  joined a b := (h.joined a b).prod (k.joined a b)
  scaled ht a := (h.scaled ht a).prod (k.scaled ht a)
  q a s := by simp only [prod_shot,Shot.q_prod,h.q,k.q,mul_add]; abel

lemma Mobile.prod (h : Mobile x M r) (k : Mobile y N r') :
    Mobile (x.prod y) (fun a => (M a).prod (N a)) (r+r') := by
  refine (h.toRail.prod k.toRail).mobile fun a ha => ?_
  rw [placeAt_prod,mul_add]
  exact ((h.chase ha).prod (k.chase ha)).change (match_prod ..)

lemma Ready.prod (hx : x.Ready) (hy : y.Ready) : (x.prod y).Ready :=
  (hx.mobile.choose_spec.prod hy.mobile.choose_spec).ready (hx.behind.prod hy.behind)

/-- Movement of second component, in presence of arbitrary spectator. -/
lemma Roll.move_snd (hx : x.Roll) (hy : y.Ready)
    (ha : 0 ≤ a) (v : Flavor K)
    {T : Config S K (α × β)} (hT : T.Good) :
    (x.prod y).price v (send a Prod.snd + T) =
      (x.prod (y.placeAt a)).price v T + a*y.e := by
  obtain ⟨L,h⟩ := hy.mobile
  have k := (Chase.refl x).prod (h.chase_right ha)
  rw [Config.prod,map_zero,zero_add,pull_full,zero_add] at k
  have r := hx.prod ((h.roll a).placeAt a)
  have p := hx.prod (hy.roll.placeAt a)
  rw [k.price (hx.prod hy.roll) r v good_send hT]
  congr 1
  exact le_antisymm
    (p.reaches_le r (hx.reaches.prod ((h.out a).placeAt a)) _ hT)
    (r.reaches_le p (hx.reaches.prod ((h.back a).placeAt a)) _ hT)

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Edge -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

namespace Reel

variable [Finite Ω] [Nonempty Ω] {x : Reel C Ω α} {M : ℝ → Reel C Ω α} {r : ℝ}

lemma Rail.suffix (h : Rail x M r) {T : Config S K α} (hT : T.Good) :
    Rail (x.attach T)
      (fun a => (M a).install (fun t => Shot.scale t (x.tariff T))) r where
  zero := by rw [h.zero]; rfl
  onto := h.onto
  pulse a := (h.roll a).install_pulse (fun _ ht => hT.scale ht)
    ((eventually_ge_atTop 0).mono fun _ ht =>
      (h.price a _ (hT.scale ht)).trans (h.stock.scale hT ht))
  ported a := (h.ported a).install _
  joined a b := (h.joined a b).install fun _ _ hs ht => Shot.Adv.along _ hs ht
  scaled hp a := (h.scaled hp a).install fun _ ht => (Shot.scale_scale hp ht).symm
  q a s := by
    rw [install_shot,attach_shot,Shot.q_add,Shot.q_add,Shot.q_pull,Shot.q_pull,h.q,add_right_comm]

lemma Rail.rebase (h : Rail x M r) {f : α → β} (hf : Function.Surjective f)
    (d : ℝ → Clock → ℝ) (hl : ∀ a, Light (d a))
    (hp : ∀ a, ((M a).rebase f (d a)).Ported)
    (ha : ∀ a b s t, d (a+b) (s+t) = d a s + d b t)
    (hh : ∀ p a s, d (p*a) (p • s) = p * d a s) :
    Rail (x.rebase f (d 0)) (fun a => (M a).rebase f (d a)) r where
  zero := by rw [h.zero]
  onto := hf.comp h.onto
  pulse a := (h.pulse a).rebase _ (hl a)
  ported := hp
  joined a b := (h.joined a b).rebase _ (ha a b)
  scaled ht a := (h.scaled ht a).rebase _ (hh _ _)
  q := h.q

/-- Residual reel: attach a record in the far positive direction. -/
def residual (x : Reel C Ω α) (f : α → β) :=
  x.attach (send 1 f)

lemma Stock.residual (hx : x.Stock) (f : α → β) :
    (x.residual f).Stock :=
  hx.attach good_send

@[simp] lemma residual_port {f : α → β} :
    (x.residual f).port = x.port := rfl

lemma residual_cfg (f : α → β) {s : Clock} (hs : 0 ≤ s.now) :
    ((x.residual f).shot s).cfg =
      (x.shot s.rest).cfg + send s.now (f ∘ x.port) := by
  rw [residual,attach_cfg,scale_send hs,mul_one,pull_send]

section Line

private def script (x : Reel C Ω α) (f : α → β) (b t : ℝ) : Shot C α :=
  ⟨shift b (scale t (send 1 f)), (t+b)*x.H f⟩

variable (f : α → β)

private lemma script_cfg (b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    (script x f b t).cfg = send (t+b) f := by
  rw [script]
  dsimp
  rw [scale_send ht,mul_one,shift_send]

private lemma script_zero (t : ℝ) :
    script x f 0 t = Shot.scale t (x.tariff (send 1 f)) := by
  apply Shot.ext
  · exact shift_zero
  · exact congrArg (· * x.H f) (add_zero t)

private lemma Rail.edge (h : Rail x M r) (k : ℝ) :
    Rail (x.residual f)
      (fun a => (M a).install (script x f (k*a))) (r + k*x.H f) := by
  refine ⟨?_,h.onto,?_,fun a => (h.ported a).install _,?_,?_,?_⟩
  · rw [h.zero,mul_zero,funext (script_zero (x := x) f)]
    rfl
  · intro a
    apply (h.roll a).install_pulse
    · intro t ht
      rw [script_cfg _ _ ht]
      exact good_send
    · filter_upwards [eventually_ge_atTop 0,eventually_ge_atTop (-(k*a))] with t ht ht'
      rw [script_cfg _ _ ht,h.price _ _ good_send]
      exact h.stock.send_price _ (neg_le_iff_add_nonneg.mp ht')
  · intro a b
    rw [mul_add]
    refine (h.joined a b).install fun s t hs ht => ?_
    exact ⟨(Push.along _ hs ht).shift _ _, by simp only [script]; ring⟩
  · intro p hp a
    refine (h.scaled hp a).install fun t ht => ?_
    apply Shot.ext
    · simp only [script,Shot.cfg_scale]
      rw [mul_left_comm k p,scale_shift,scale_scale hp ht]
    · simp only [script,Shot.q_scale]; ring
  · intro a s
    simp only [install_shot,script,Shot.q_add,Shot.q_pull,h.q,residual,attach_q,H]
    ring

lemma Ready.residual_result (hx : x.Ready) :
    (x.residual f).Ready ∧ (x.residual f).e = x.e - x.H f := by
  obtain ⟨L,h⟩ := hx.mobile
  have b : (x.residual f).Behind := by
    unfold residual attach
    apply hx.behind.install
  have rail := h.toRail.edge f (-1)
  have m : Mobile (x.residual f)
      (fun a => (L a).install (script x f ((-1)*a))) (x.e - x.H f) := by
    refine ⟨by simpa only [sub_eq_add_neg,neg_one_mul] using rail,?_⟩
    intro a ha
    filter_upwards [rest_tendsto.eventually (h.slide ha)] with s hs
    rw [install_shot,Shot.cfg_add,Shot.cfg_pull,residual_port,
      residual,attach_cfg,h.port,map_add,add_right_comm _ _ (send _ _)]
    rw [← pull_shift, neg_one_mul]
    exact hs.add_right _
  exact ⟨m.ready b,m.entropy⟩

end Line

/-- Extend by a suffix at the old port, then fly to the far end of the
edge (rebasing the coordinate system). -/
def flight (x : Reel C Ω α) (f : α → β) (T : Config S K α) :=
  ((x.residual f).attach T).rebase f (fun s => -s.rest.now)

variable {T : Config S K α} {f : α → β}

@[simp] lemma flight_port : (x.flight f T).port = f ∘ x.port := rfl

lemma flight_shot (s : Clock) :
    (x.flight f T).shot s =
      Shot.shift (-s.rest.now) (((x.residual f).attach T).shot s) := rfl

lemma flight_cfg {s : Clock} (hs : 0 ≤ s.rest.now) :
    ((x.flight f T).shot s).cfg =
      shift (-s.rest.now)
        ((x.shot s.rest.rest).cfg + pull x.port (scale s.now T))
      + send 0 (f ∘ x.port) := by
  rw [flight_shot,Shot.cfg_shift,attach_cfg,residual_cfg f hs,residual_port, add_right_comm,map_add,shift_send,add_neg_cancel]

lemma Stock.flight_behind (hx : x.Stock) (f : α → β) (T : Config S K α) :
    (x.flight f T).Behind := by
  apply behind_of_full
  intro a
  filter_upwards [rest_tendsto.eventually (eventually_ge (cons (-a) 0))] with s hs
  rw [Clock.le_iff,now_cons,rest_cons] at hs
  refine ⟨-s.rest.now,by linarith only [hs.1],?_⟩
  rw [flight_port,flight_shot,Shot.cfg_shift,attach_cfg,Reel.residual,attach_cfg]
  have k := (hx.ported hs.2).comp f
  rw [show S.core (-s.rest.now) = Scene.shift (-s.rest.now) 0 by
    rw [← Scene.core_zero,Scene.shift_core,zero_add]]
  exact k.add.add.shift _

section

private def extending (x : Reel C Ω α) (f : α → β) (T : Config S K α)
    (a : ℝ) : Reel C Ω α :=
  (x.install (script x f a)).install
    (fun t => Shot.scale t ((x.residual f).tariff T))

private def rear (a : ℝ) (s : Clock) := -(s.rest.now+a)

private def soaring (x : Reel C Ω α) (f : α → β) (T : Config S K α)
    (a : ℝ) : Reel C Ω β :=
  (extending x f T a).rebase f (rear a)

private lemma soaring_cfg (a : ℝ) {s : Clock} (hs : 0 ≤ s.rest.now) :
    ((soaring x f T a).shot s).cfg =
      shift (-(s.rest.now+a))
        ((x.shot s.rest.rest).cfg + pull x.port (scale s.now T))
      + send 0 (f ∘ x.port) := by
  simp only [soaring,rear,extending,rebase_shot,install_shot,install_port,
    Shot.cfg_shift,Shot.cfg_add,Shot.cfg_pull,Shot.cfg_scale,tariff]
  rw [script_cfg _ _ hs, pull_send, add_right_comm, map_add, shift_send, add_neg_cancel]

lemma Stock.flight_result (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good) :
    (x.flight f T).Ready ∧ (x.flight f T).e = x.H f := by
  have line : Rail ((x.residual f).attach T) (extending x f T) (x.H f) := by
    unfold extending
    simpa only [one_mul,zero_add] using (hx.rail.edge f 1).suffix hT
  have ported (a : ℝ) : (soaring x f T a).Ported := by
    intro s hs
    rw [parts_nonneg,parts_nonneg (x := s.rest)] at hs
    rw [soaring_cfg _ hs.2.1]
    exact holds_record.add_left
  have rail : Rail (x.flight f T) (soaring x f T) (x.H f) := by
    rw [flight,← show rear 0 = (fun s => -s.rest.now) by ext; simp [rear]]
    exact line.rebase hf rear (fun a => .step fun _ => .step fun t => .const (-(t+a))) ported
      (by intros; simp only [rear,rest_add,now_add]; ring)
      (by intros; simp only [rear,rest_smul,now_smul]; ring)
  suffices m : Mobile (x.flight f T) (soaring x f T) (x.H f) from
    ⟨m.ready (hx.flight_behind f T),m.entropy⟩
  refine ⟨rail,?_⟩
  intro a ha
  filter_upwards [rest_tendsto.eventually (eventually_ge 0)] with s hs
  rw [parts_nonneg] at hs
  rw [soaring_cfg _ hs.1,flight_cfg hs.1,flight_port,map_add (shift (-a)),
    shift_shift, ← neg_add, shift_send, zero_add, add_right_comm _ (send (-a) _) (send 0 _)]
  apply RD.cert
  apply RD.between (a := -(s.rest.now+a)) (b := 0)
  · rw [show S.core (-(s.rest.now+a)) = Scene.shift (-(s.rest.now+a)) 0 by
      rw [← Scene.core_zero,Scene.shift_core,zero_add]]
    exact ((RD.holds ((hx.ported hs.2).comp f)).add.shift _).add
  · exact RD.record_self.add_left
  · exact neg_le_neg (le_add_of_nonneg_left hs.1)
  · exact neg_nonpos.mpr ha

end

lemma Stock.flight_base (hx : x.Stock) (hf : Function.Surjective f) (hT : T.Good)
    (v : Flavor K) :
    (x.flight f T).price v 0 = ((x.residual f).attach T).price v 0 := by
  unfold flight
  apply ((hx.residual f).attach hT).roll.rebase_base
  exact (hx.flight_result hf hT).1.roll

end Reel

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Tuple -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config

variable {S : Scene} {K X A I : Type} [Field K]

lemma Match.sum {x y : I → Config S K X} {s : Finset I}
    (h : ∀ i ∈ s, Match (x i) (y i)) :
    Match (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Match.refl _
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, Finset.sum_insert ni]
    exact (h i (by simp)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

variable {x : Config S K X}

lemma Match.omit_sum {y : I → Config S K X} {s : Finset I} (h : ∀ i ∈ s, Match x (x + y i)) :
    Match x (x + ∑ i ∈ s, y i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty,add_zero]
    exact Match.refl _
  | insert i s ni ih =>
    rw [Finset.sum_insert ni, ← add_assoc]
    exact (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
      ((h i (by simp)).add_right _)

lemma Match.of_both {y : Config S K X} (h : Match x (x + y)) (k : Match y (y + x)) :
    Match x y :=
  h.trans (add_comm y x ▸ k.symm)

lemma RD.of_sum {y : I → Config S K X} {s : Finset I} {i : I} (hi : i ∈ s)
    {p : S.Site} {f : X → A} (h : RD (y i) p f) :
    RD (∑ j ∈ s, y j) p f := by
  classical
  rw [← Finset.add_sum_erase _ _ hi]
  exact h.add

variable [Fintype I] {B : I → Type}

lemma Match.tuple (p : S.Site) (f : X → ∀ i, B i) :
    Match (∑ i, record p (fun a => f a i) : Config S K X) (record p f) := by
  apply Match.of_both
  · apply RD.holds
    intro a b h
    funext i
    exact (holds_sum (Finset.mem_univ i) holds_record) h
  · exact Match.omit_sum (fun i _ => ((RD.record_self (f := f)).comp (fun g => g i)).cert)

lemma RD.tuple {p : S.Site} {f : X → ∀ i, B i} (h : ∀ i, RD x p (fun a => f a i)) :
    RD x p f :=
  (Match.omit_sum (fun i _ => (h i).cert)).trans ((Match.tuple p f).add_left x)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Gaussian -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- This code adapts `OAI.NumberTheory.Transcendence.Tensor.Flat.Geometry`.
Credit goes to its authors and the Euclidean tensor references cited there,
particularly Spectral Books. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian


open MeasureTheory ProbabilityTheory Filter Topology OAI.NumberTheory.Transcendence
open scoped RealInnerProductSpace Classical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def perim3 (a b c : E) := (dist a b + dist b c + dist c a) / 2

lemma integ (x : E) : Integrable (fun g => ⟪x, g⟫) ((stdGaussian E)) :=
  IsGaussian.integrable_dual ((stdGaussian E)) (InnerProductSpace.toDual ℝ _ x)

lemma marginal (x : E) :
    (((stdGaussian E))).map (fun g => ⟪x, g⟫) = gaussianReal 0 (‖x‖^2).toNNReal := by
  simpa only [LinearIsometryEquiv.norm_map, variance_dual_stdGaussian, integral_strongDual_stdGaussian] using!
    (IsGaussian.map_eq_gaussianReal (μ := stdGaussian E)
      (InnerProductSpace.toDual ℝ _ x))

lemma abs_projection (x : E) :
    √(2 * Real.pi) * (∫ g, |⟪x, g⟫| ∂((stdGaussian E))) = 2 * ‖x‖ := by
  have h : (((stdGaussian E))).map (fun g => ⟪x, g⟫) = (gaussianReal 0 1).map (fun t => ‖x‖ * t) := by
    rw [marginal, gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    ext
    exact Real.coe_toNNReal _ (by positivity)
  rw [← integral_map (φ := fun g => ⟪x, g⟫) (f := fun t => |t|) (by fun_prop) (by fun_prop), h,
    integral_map (by fun_prop) (by fun_prop)]
  simp only [abs_mul, abs_norm, integral_const_mul]
  rw [mul_left_comm, normalized_integral_abs_gaussianReal, mul_comm]

lemma projection_ae {x : E} (hx : x ≠ 0) : ∀ᵐ g ∂((stdGaussian E)), ⟪x, g⟫ ≠ 0 := by
  have h : (‖x‖^2).toNNReal ≠ 0 := by positivity
  have := nullSingletonClass_gaussianReal (μ := 0) h
  refine (ae_map_iff (f := fun g => ⟪x, g⟫) (p := (· ≠ 0))
    (by fun_prop) (measurableSet_singleton _).compl).mp ?_
  rw [marginal, ae_iff]
  simp

variable {s : Finset E}

def support (s : Finset E) (g : E) :=
  if h : s.Nonempty then s.sup' h (fun x => ⟪x, g⟫) else 0

omit [BorelSpace E] in
lemma width_eq (s : Finset E) :
    gwidth s = √(2 * Real.pi) * ∫ g, support s g ∂((stdGaussian E)) := by
  unfold gwidth
  refine congrArg (_ * ·) (integral_congr_ae (.of_forall fun g => ?_))
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp [support]
  have := h.to_subtype
  rw [support,dite_eq_left h]
  apply le_antisymm
  · exact ciSup_le fun x => Finset.le_sup' (fun y => ⟪y,g⟫) x.2
  · exact Finset.sup'_le _ _ (fun x hx =>
      le_ciSup (Set.finite_range (fun y : s => ⟪(y:E),g⟫)).bddAbove ⟨x,hx⟩)

section
omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma support_one (x g : E) : support {x} g = ⟪x, g⟫ := by simp [support]

lemma ins [DecidableEq E] (hs : s.Nonempty) (x g : E) :
    support (insert x s) g = max ⟪x, g⟫ (support s g) := by
  rw [support, dite_eq_left (Finset.insert_nonempty ..), Finset.sup'_insert hs,
    support, dite_eq_left hs]

lemma le_support {x : E} (hx : x ∈ s) (g : E) : ⟪x, g⟫ ≤ support s g := by
  rw [support, dite_eq_left ⟨x, hx⟩]
  exact Finset.le_sup' (fun x => ⟪x, g⟫) hx

end

lemma integrable (s : Finset E) : Integrable (support s) ((stdGaussian E)) := by
  rcases s.eq_empty_or_nonempty with rfl|hs
  · rw [show support ∅ = (fun _ => 0) from funext (fun _ => by simp [support])]
    exact integrable_zero ..
  induction hs using Finset.Nonempty.cons_induction with
  | singleton x => simp_rw [show support {x} = _ from funext (support_one x)]; exact integ x
  | cons x s h hs ih =>
    rw [Finset.cons_eq_insert, funext (ins hs x)]
    exact (integ x).sup ih

lemma range_three (a b c : ℝ) :
    max a (max b c) + max (-a) (max (-b) (-c)) =
      (|a-b|+|b-c|+|c-a|) / 2 := by
  grind [abs_eq_max_neg]

lemma width_triangle [DecidableEq E] (a b c : E) :
    gwidth {a, b, c} = perim3 a b c := by
  let s : Finset E := {a, b, c}
  have eq (g : E) : support s g + support s (-g) =
      (|⟪a-b, g⟫| + |⟪b-c, g⟫| + |⟪c-a, g⟫|) / 2 := by
    simp [s, ins (Finset.insert_nonempty ..), ins (Finset.singleton_nonempty _),
      support_one, inner_sub_left, range_three]
  have sym : MeasurePreserving (fun g => -g) ((stdGaussian E)) ((stdGaussian E)) :=
    ⟨by fun_prop, stdGaussian_map (LinearIsometryEquiv.neg ℝ)⟩
  have hi := (integrable s).aestronglyMeasurable
  have hn : Integrable (fun g => support s (-g)) ((stdGaussian E)) :=
    (sym.integrable_comp hi).mpr (integrable s)
  have hm : (∫ g, support s (-g) ∂((stdGaussian E))) = ∫ g, support s g ∂((stdGaussian E)) := by
    rw [← integral_map sym.measurable.aemeasurable (f := support s)
      (by rwa [sym.map_eq]), sym.map_eq]
  have heq := integral_congr_ae (μ := ((stdGaussian E))) (.of_forall eq)
  have hab : Integrable (fun g => |⟪a-b, g⟫| + |⟪b-c, g⟫|) ((stdGaussian E)) :=
    (integ _).abs.add (integ _).abs
  rw [integral_add (integrable _) hn, hm, integral_div,
    integral_add hab (integ _).abs,
    integral_add (integ _).abs (integ _).abs] at heq

  have hlin := congrArg (√(2 * Real.pi) * ·) heq
  change gwidth s = _
  rw [width_eq, perim3, dist_eq_norm, dist_eq_norm, dist_eq_norm]
  linarith only [hlin, abs_projection (a-b), abs_projection (b-c), abs_projection (c-a)]

lemma width_pair [DecidableEq E] (a b : E) : gwidth {a, b} = dist a b := by
  simpa [perim3, dist_comm b a] using width_triangle a b b


omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma support_le (hs : s.Nonempty) (g : E) (b : ℝ) :
    support s g ≤ b ↔ ∀ x ∈ s, ⟪x,g⟫ ≤ b := by
  rw [support, dite_eq_left hs, Finset.sup'_le_iff]

lemma attains (hs : s.Nonempty) (g : E) :
    ∃ x ∈ s, support s g = ⟪x,g⟫ := by
  rw [support,dite_eq_left hs]
  exact Finset.exists_mem_eq_sup' hs _

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof.Gaussian
end
end
end

/- OAI_NumberTheory_RankCircuits_DeskTheory_Marginal -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum.Frame


open MeasureTheory Momentum Set
open scoped RealInnerProductSpace

variable {S : Scene} (F : Frame S)

private theorem meas : Measurable (fun q : F.M => q.fst) := by
  simp_rw [← F.inner_H]
  fun_prop

theorem marginal_pos :
    ((Λ F.M).map (fun q => q.fst)).restrict (Ioi 0) =
      (volume.restrict (Ioi 0)).map (fun t : ℝ => t⁻¹) := by
  have unit : ‖F.H‖ = 1 := by
    have sq : ‖F.H‖ ^ 2 = 1 := (real_inner_self_eq_norm_sq _).symm.trans (F.inner_H _)
    nlinarith only [sq,norm_nonneg F.H]
  have tail (s : ℝ) (hs : 0 < s) :
      ((Λ F.M).map (fun q => q.fst)).restrict (Ioi 0) (Ioi s) = ENNReal.ofReal s⁻¹ := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_eq_self_of_subset_left
      (Ioi_subset_Ioi hs.le), Measure.map_apply F.meas measurableSet_Ioi]
    simp_rw [← F.inner_H]
    exact (Λ_halfspace F.H hs).trans (by rw [unit,one_div])
  apply Momentum.eq_of_tail
  · exact ae_restrict_mem measurableSet_Ioi
  · exact (ae_map_iff measurable_inv.aemeasurable measurableSet_Ioi).mpr
      ((ae_restrict_mem measurableSet_Ioi).mono fun _ h => inv_pos.mpr h)
  · intro s hs
    rw [tail s hs]
    exact ENNReal.ofReal_lt_top
  · intro s hs
    have e : (fun t : ℝ => t⁻¹) ⁻¹' Ioi s ∩ Ioi 0 = Ioo 0 s⁻¹ := by
      ext t
      constructor
      · rintro ⟨h,g⟩
        exact ⟨g,(lt_inv_comm₀ hs g).mp h⟩
      · rintro ⟨g,h⟩
        exact ⟨(lt_inv_comm₀ hs g).mpr h,g⟩
    rw [tail s hs, Measure.map_apply measurable_inv measurableSet_Ioi,
      Measure.restrict_apply (measurableSet_Ioi.preimage measurable_inv),
      e, Real.volume_Ioo, sub_zero]

theorem marginal_slab (b : Band) :
    ((Λ F.M).restrict (F.slab b)).map (fun q => q.fst) =
      (volume.restrict (Ioo b.b⁻¹ b.a⁻¹)).map (fun t => t⁻¹) := by
  have g := congrArg (fun m => Measure.restrict m (Ioo b.a b.b)) F.marginal_pos
  have z := b.pos.trans b.lt
  have e : (fun t : ℝ => t⁻¹) ⁻¹' Ioo b.a b.b ∩ Ioi 0 = Ioo b.b⁻¹ b.a⁻¹ := by
    ext t
    constructor
    · rintro ⟨⟨l,r⟩,p⟩
      exact ⟨(inv_lt_comm₀ z p).mpr r,(lt_inv_comm₀ p b.pos).mpr l⟩
    · rintro ⟨r,l⟩
      have p := (inv_pos.mpr z).trans r
      exact ⟨⟨(lt_inv_comm₀ b.pos p).mpr l,(inv_lt_comm₀ p z).mpr r⟩,p⟩
  rw [Measure.restrict_restrict measurableSet_Ioo,
    inter_eq_self_of_subset_left (show Ioo b.a b.b ⊆ Ioi 0 from fun _ h => b.pos.trans h.1),
    Measure.restrict_map F.meas measurableSet_Ioo,
    Measure.restrict_map measurable_inv measurableSet_Ioo,
    Measure.restrict_restrict (measurableSet_Ioo.preimage measurable_inv), e] at g
  exact g

theorem measure_slab (b : Band) : Λ F.M (F.slab b) = ENNReal.ofReal b.mu := by
  have g := congrArg (fun m : Measure ℝ => m univ) (F.marginal_slab b)
  simpa only [Measure.map_apply F.meas MeasurableSet.univ,
    Measure.map_apply measurable_inv MeasurableSet.univ,
    preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioo, Band.mu] using g

theorem mass_slab (b : Band) : F.mass (F.slab b) = b.mu := by
  rw [mass, Measure.real, measure_slab, ENNReal.toReal_ofReal b.mu_pos.le]

theorem moment_slab (b : Band) : F.moment (F.slab b) = b.ell := by
  have le : b.b⁻¹ ≤ b.a⁻¹ := sub_nonneg.mp b.mu_pos.le
  have pos : 0 < b.b⁻¹ := inv_pos.mpr (b.pos.trans b.lt)
  rw [moment, ← integral_map (f := fun s : ℝ => s)
    F.meas.aemeasurable measurable_id'.aestronglyMeasurable,
    marginal_slab, integral_map measurable_inv.aemeasurable measurable_id'.aestronglyMeasurable,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le le, integral_inv,
    Band.ell, div_eq_mul_inv, inv_inv, div_eq_mul_inv, mul_comm]
  rw [uIcc_of_le le]
  exact fun h => pos.not_ge h.1

end OAI.NumberTheory.RankCircuits.Spectrum.Frame
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Weave_Glass -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace

variable {S : Scene} {C : Frame S} {U V W : Set C.M}

open MeasureTheory Momentum

/-- Spectral subdivision of U: track probes, mass bound, and projection identity. -/
structure Glass (U : Set C.M) where
  I : Type
  [finite : Fintype I]
  cell : I → Set C.M
  win (i) : C.Window (cell i)
  sub (i) : cell i ⊆ U
  pt : I → C.M
  mem (i) : pt i ∈ cell i
  mass : (∑ i, C.mass (cell i)) ≤ C.mass U
  view {K A : Type} [CommRing K] [CommRing A] [Algebra K A] (p : Action S K A) (x : A) :
    p.e C U x = ∑ i, p.e C (cell i) x

instance (x : Glass U) : Fintype x.I := x.finite

namespace Glass

def single (h : C.Window U) {x} (hx : x ∈ U) : Glass U where
  I := Unit
  cell _ := U
  win _ := h
  sub _ := Subset.rfl
  pt _ := x
  mem _ := hx
  mass := by simp
  view _ _ := by simp

def empty : Glass (∅ : Set C.M) where
  I := Empty
  cell := Empty.elim
  win i := i.elim
  sub i := i.elim
  pt := Empty.elim
  mem i := i.elim
  mass := by simp [Frame.mass]
  view p _ := by simp [p.empty]

lemma finite_mass (h : C.Window U) : Λ C.M U < ⊤ := by
  obtain ⟨b,e⟩ := h.bounded
  refine (measure_mono e).trans_lt ?_
  rw [C.measure_slab]
  exact ENNReal.ofReal_lt_top

variable {v : C.M} {b : ℝ}

lemma divide_mass (h : C.Window U) (c : IsCut U v b) :
    C.mass (U ∩ half v b) + C.mass (U ∩ half (-v) (-b)) ≤ C.mass U := by
  let μ : Measure C.M := Λ C.M
  have disjoint : Disjoint (U ∩ half v b) (U ∩ half (-v) (-b)) := by
    rw [disjoint_left]
    simp; exact fun _ _ a _ => a.le
  have f : μ U < ⊤ := finite_mass h
  have finite {V} : μ (U ∩ V) ≠ ⊤ := ((measure_mono inter_subset_left).trans_lt f).ne
  unfold Frame.mass Measure.real
  rw [←ENNReal.toReal_add finite finite,
    ←measure_union disjoint c.flip.left.isOpen.measurableSet]
  exact ENNReal.toReal_mono f.ne (measure_mono (union_subset inter_subset_left inter_subset_left))

def join (h : C.Window U) (c : IsCut U v b)
    (L : Glass (U ∩ half v b)) (R : Glass (U ∩ half (-v) (-b))) :
    Glass U where
  I := L.I ⊕ R.I
  cell := Sum.elim L.cell R.cell
  win := Sum.rec L.win R.win
  sub := Sum.rec (fun i => (L.sub i).trans inter_subset_left)
    (fun i => (R.sub i).trans inter_subset_left)
  pt := Sum.elim L.pt R.pt
  mem := Sum.rec L.mem R.mem
  mass := by rw [Fintype.sum_sum_type]; exact (add_le_add L.mass R.mass).trans (divide_mass h c)
  view p _ := by rw [Fintype.sum_sum_type,←p.cut C c,L.view,R.view]; rfl

structure Blade (C : Frame S) where
  v : C.M
  b : ℝ
  ne : v ≠ 0

namespace Blade

def separates (f : Blade C) : Set (C.M × C.M) :=
  {p | p.1 ∈ half f.v f.b ∧ p.2 ∈ half (-f.v) (-f.b)}

lemma sep_open (f : Blade C) : IsOpen f.separates :=
  (isOpen_lt (show Continuous (fun p : C.M × C.M => ⟪f.v,p.1⟫) by fun_prop)
    continuous_const).inter
      (isOpen_lt (show Continuous (fun p : C.M × C.M => ⟪-f.v,p.2⟫) by fun_prop)
        continuous_const)

lemma sep {x y : C.M} (ne : x ≠ y) : ∃ f : Blade C, (x,y) ∈ f.separates := by
  have nz : y-x ≠ 0 := sub_ne_zero.mpr ne.symm
  obtain ⟨b,l,r⟩ := exists_between (show ⟪y-x,x⟫ < ⟪y-x,y⟫ by
    rw [←sub_pos,←inner_sub_right]; exact real_inner_self_pos.mpr nz)
  exact ⟨⟨_,b,nz⟩,l,by rwa [mem_half,inner_neg_left,neg_lt_neg_iff]⟩

end Blade

lemma subwindow (h : C.Window U) (l : V ⊆ U) (c : IsCell V) : C.Window V :=
  ⟨c,h.bounded.imp fun _ b => l.trans b⟩

lemma zero_out (h : C.Window U) : 0 ∉ U :=
  let ⟨i,l⟩ := h.bounded
  fun m => i.pos.le.not_gt (l m).1

lemma refine_window (h : C.Window U) (s : Finset (Blade C)) :
    ∃ g : Glass U, ∀ i, ∀ x ∈ g.cell i, ∀ y ∈ g.cell i, ∀ f ∈ s, (x,y) ∉ f.separates := by
  induction s using Finset.cons_induction generalizing U with
  | empty =>
    rcases U.eq_empty_or_nonempty with rfl|⟨x,hx⟩
    · exact ⟨empty, by simp⟩
    · exact ⟨single h hx, by simp⟩
  | cons f _ _ ih =>
    let c : IsCut U f.v f.b := ⟨h.cell,f.ne,fun m => (zero_out h m).elim⟩
    obtain ⟨L,l⟩ := ih (subwindow h inter_subset_left c.left)
    obtain ⟨R,r⟩ := ih (subwindow h inter_subset_left c.flip.left)
    refine ⟨join h c L R, ?_⟩
    rintro (i|i) x hx y hy j hj <;> rcases Finset.mem_cons.mp hj with e|m
    · subst j; rintro ⟨-,miss⟩
      rw [mem_half,inner_neg_left,neg_lt_neg_iff] at miss
      exact miss.not_gt (L.sub i hy).2
    · exact l _ _ hx _ hy _ m
    · subst j; rintro ⟨miss,-⟩
      have p := (R.sub i hx).2
      rw [mem_half,inner_neg_left,neg_lt_neg_iff] at p
      exact p.not_gt miss
    · exact r _ _ hx _ hy _ m

/-- Subdivide window finely by hyperplane cuts: compactness, separate pairs. -/
lemma mesh (h : C.Window U) (compact : IsCompact (closure U))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ g : Glass U, ∀ i, g.cell i ⊆ Metric.ball (g.pt i) ε := by
  have cmp : IsCompact ((closure U ×ˢ closure U) ∩ {p | ε ≤ dist p.1 p.2}) :=
    (compact.prod compact).inter_right (isClosed_le continuous_const (by fun_prop))
  obtain ⟨s,hs⟩ := cmp.elim_finite_subcover Blade.separates Blade.sep_open
    (fun _ m => mem_iUnion.mpr (Blade.sep (dist_pos.mp (pos.trans_le m.2))))
  obtain ⟨g,r⟩ := refine_window h s
  refine ⟨g, fun i x hx => Metric.mem_ball.mpr (lt_of_not_ge fun high => ?_)⟩
  obtain ⟨f,hf,bad⟩ := mem_iUnion₂.mp (hs (a := (x,g.pt i))
    ⟨⟨subset_closure (g.sub i hx),subset_closure (g.sub i (g.mem i))⟩,high⟩)
  exact r _ _ hx _ (g.mem i) _ hf bad

/-- Glass compatible with an open cover and sampling scores to within ε. -/
lemma focus (h : C.Window U) (compact : IsCompact (closure U))
    {s : C.M → ℝ} (hs : ContinuousOn s (closure U)) {ε : ℝ} (pos : 0 < ε)
    {I : Sort*} {H : I → Set C.M} (op : ∀ i, IsOpen (H i))
    (cover : closure U ⊆ ⋃ i, H i) :
    ∃ g : Glass U, (∀ i, ∀ x ∈ g.cell i, |s x - s (g.pt i)| ≤ ε) ∧
      ∀ i, ∃ j, g.cell i ⊆ H j := by

  obtain ⟨δ,dp,osc⟩ := Metric.uniformContinuousOn_iff.mp (compact.uniformContinuousOn_of_continuous hs) ε pos
  obtain ⟨r,rp,near⟩ := lebesgue_number_lemma_of_metric compact op cover
  obtain ⟨g,b⟩ := mesh h compact (lt_min dp rp)
  have m i := subset_closure (g.sub i (g.mem i))
  refine ⟨g,fun i x hx => ?_,fun i => (near _ (m i)).imp fun _ l =>
    (b i).trans ((Metric.ball_subset_ball (min_le_right ..)).trans l)⟩
  rw [←Real.dist_eq]
  exact (osc x (subset_closure (g.sub i hx)) _ (m i)
    ((Metric.mem_ball.mp (b i hx)).trans_le (min_le_left ..))).le

end Glass
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Burke_Paint -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Apex

namespace Burke
open Finset

variable {l m n : ℕ} {x : Fin l → Fin n → ℕ} {y : Fin l → Fin m → ℕ}

/-- Heights before and after the midpoint. -/
structure Colors (x : Fin l → Fin n → ℕ) (y : Fin l → Fin m → ℕ) where
  before : Fin (m+1) → Fin (l+1) → ℤ
  after : Fin (n+1) → Fin (l+1) → ℤ
  mid i : before (Fin.last m) i = after 0 i
  origin : before 0 0 = 0
  bDown k : Antitone (before k)
  aDown j : Antitone (after j)
  bNext i : Monotone (fun k => before k i)
  aNext i : Antitone (fun j => after j i)
  bStep (i : Fin l) (k : Fin m) :
    before k.succ i.succ =
      min (before k.castSucc i.castSucc) (before k.castSucc i.succ + y i k)
  aStep (i : Fin l) (j : Fin n) :
    after j.succ i.succ =
      min (after j.succ i.castSucc) (after j.castSucc i.succ) - x i j

namespace Colors

variable (c : Colors x y)

def top := c.after 0 0
def bot := c.after (Fin.last n) (Fin.last l)

/-- Color all x capacity units by levels immediately above the height. -/
def mark (i : Fin l) (j : Fin n) (u : ℤ) :=
  c.after j.succ i.succ < u ∧ u ≤ c.after j.succ i.succ + x i j

/-- Level first reached here on this grid row. -/
def node (i : Fin l) (k : Fin m) (u : ℤ) :=
  c.before k.castSucc i.succ < u ∧ u ≤ c.before k.succ i.succ
variable {i i' : Fin l} {j j' : Fin n} {k k' : Fin m} {u : ℤ}

theorem mark_row (h : c.mark i j u) : u ≤ c.after j.castSucc i.succ := by
  have := c.aStep i j; exact h.2.trans (by omega)

theorem mark_col (h : c.mark i j u) : u ≤ c.after j.succ i.castSucc := by
  have := c.aStep i j; exact h.2.trans (by omega)

/-- Marks of one color form a decreasing chain. -/
theorem xchain (h : c.mark i j u) (h' : c.mark i' j' u)
    (ir : i ≤ i') (jr : j ≤ j') : i=i' ∧ j=j' := by
  constructor
  · refine ir.eq_or_lt.resolve_right fun hi => h.1.not_ge ((c.mark_col h').trans ?_)
    exact (c.aDown _ (show i.succ ≤ i'.castSucc from hi)).trans
      (c.aNext _ (Nat.succ_le_succ jr))
  · refine jr.eq_or_lt.resolve_right fun hj => h.1.not_ge ((c.mark_row h').trans ?_)
    exact (c.aDown _ (show i.succ ≤ i'.succ from Nat.succ_le_succ ir)).trans
      (c.aNext _ hj)

theorem ychain (h : c.node i k u) (h' : c.node i' k' u)
    (ir : i ≤ i') (kr : k' ≤ k) : i=i' ∧ k=k' := by
  have e : k' = k := by
    refine kr.eq_or_lt.resolve_right fun hk => h.1.not_ge (h'.2.trans ?_)
    exact (c.bDown _ (show i.succ ≤ i'.succ from Nat.succ_le_succ ir)).trans
      (c.bNext _ hk)
  subst k'
  refine ⟨ir.eq_or_lt.resolve_right (fun hi => h.1.not_ge (h'.2.trans ?_)),rfl⟩
  rw [c.bStep]
  exact (min_le_left ..).trans (c.bDown _ hi)

/-- Positive color reached ⇒ there was a node. -/
theorem hit (hs : 0 < u) {a} (h : u ≤ c.before a i.succ) :
    ∃ k, c.node i k u := by
  induction a using Fin.induction with
  | zero =>
    rw [←c.origin] at hs
    exact absurd (h.trans (c.bDown _ (Fin.zero_le _))) hs.not_ge
  | succ k ih =>
    rcases lt_or_ge (c.before k.castSucc i.succ) u with hu|hu
    · exact ⟨k,hu,h⟩
    · exact ih hu

/-- Each positive color gives a route. -/
def route (hs : 0 < u) : Route l m n where
  x i j := c.mark i j u
  y i k := c.node i k u
  xchain := c.xchain
  ychain := c.ychain
  closed h le := c.hit hs (h.2.trans (c.bDown _ (Nat.succ_le_succ le)))
  link h := c.hit hs (a := Fin.last m) (by
    rw [c.mid]; exact (c.mark_row h).trans (c.aNext _ (Fin.zero_le _)))

def count (u : ℤ) : ℕ := ∑ i, ∑ j, if c.mark i j u then 1 else 0

/-- These routes respect capacities. -/
theorem win_count (s : Finset ℤ) (hs : ∀ u ∈ s, 0 < u) :
    ∑ u ∈ s, c.count u ≤ bonus x y := by
  refine Packs.wins ⟨↥s,inferInstance,fun u => c.route (hs u u.2),?_,?_,?_⟩
  · intro i j
    rw [sum_boole, Nat.cast_id]
    refine (card_le_card_of_injOn Subtype.val (t :=
      Ioc (c.after j.succ i.succ) (c.after j.succ i.succ + x i j))
      (fun _ h => by have hu := (mem_filter.mp h).2; exact mem_Ioc.mpr hu)
      Subtype.val_injective.injOn).trans ?_
    simp
  · intro i k
    rw [sum_boole, Nat.cast_id]
    refine (card_le_card_of_injOn Subtype.val (t :=
      Ioc (c.before k.castSucc i.succ) (c.before k.succ i.succ))
      (fun _ h => by have hu := (mem_filter.mp h).2; exact mem_Ioc.mpr hu)
      Subtype.val_injective.injOn).trans ?_
    rw [Int.card_Ioc, c.bStep]
    omega
  · rw [←sum_attach]
    refine sum_congr (by simp) ?_
    intro u _
    unfold count Route.marks route
    congr!

theorem count_le (u) : c.count u ≤ n := by
  unfold count; rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin n, 1 := by
      refine sum_le_sum fun j _ => ?_
      rw [sum_boole,Nat.cast_id,card_le_one]
      intro i hi r hr
      rcases le_total i r with h|h
      · exact (c.xchain (mem_filter.mp hi).2 (mem_filter.mp hr).2 h le_rfl).1
      · exact (c.xchain (mem_filter.mp hr).2 (mem_filter.mp hi).2 h le_rfl).1.symm
    _ = _ := by simp

theorem tally : ∑ u ∈ Ioc c.bot c.top, c.count u = ∑ i, ∑ j, x i j := by
  unfold count
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  have e : {u ∈ Ioc c.bot c.top | c.mark i j u} =
      Ioc (c.after j.succ i.succ) (c.after j.succ i.succ + x i j) := by
    ext u
    rw [mem_filter,mem_Ioc,mem_Ioc]
    change (_ ∧ c.mark i j u) ↔ c.mark i j u
    refine and_iff_right_of_imp (fun h => ⟨lt_of_le_of_lt ?_ h.1,
      (c.mark_row h).trans ?_⟩)
    · exact (c.aNext _ (Fin.le_last _)).trans (c.aDown _ (Fin.le_last _))
    · exact (c.aNext _ (Fin.zero_le _)).trans (c.aDown _ (Fin.zero_le _))
  rw [sum_boole,e]
  simp

/-- Count all x except at most n marks per nonpositive level
above bottom-right height. -/
theorem earned : ∑ i, ∑ j, x i j ≤ bonus x y + (-c.bot).toNat * n := by
  rw [←c.tally,←sum_filter_add_sum_filter_not _ (0 < ·)]
  refine add_le_add (c.win_count _ (by simp)) ?_
  calc
    _ ≤ ∑ _ ∈ Ioc c.bot 0, n := by
      refine (sum_le_sum (fun _ _ => c.count_le _)).trans ?_
      gcongr
      intro u hu; simp at hu ⊢; omega
    _ = _ := by simp

end Colors
end Burke
end OAI.NumberTheory.EllipticRank.Apex
end
end
end

/- OAI_NumberTheory_EllipticRank_Apex_Wind_Sector -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
open scoped Classical

namespace OAI.NumberTheory.EllipticRank.Wind

open Set
open scoped Topology

abbrev Mom (ι : Type) := Option ι → ℝ
abbrev Slope (ι : Type) := ι → ℝ
abbrev Face (ι : Type) [Fintype ι] := Mom ι →L[ℝ] ℝ

variable {ι : Type}

/-- Unit-vertical momentum at a slope. -/
def dir (x : Slope ι) : Mom ι
| none => 1
| some i => x i

@[simp] theorem dir_none (x : Slope ι) : dir x none = 1 := rfl
@[simp] theorem dir_some (x : Slope ι) (i : ι) : dir x (some i) = x i := rfl

def slope (p : Mom ι) : Slope ι := fun i => p (some i) / p none

@[simp] theorem slope_dir (x : Slope ι) : slope (dir x) = x := by ext; simp [slope]

theorem smul_dir_slope {p : Mom ι} (h : p none ≠ 0) :
    p none • dir (slope p) = p := by
  ext (_|i) <;> simp [slope, mul_div_cancel₀ _ h]

theorem slope_smul (p : Mom ι) {a : ℝ} (ha : a ≠ 0) :
    slope (a • p) = slope p := by ext; simp [slope, mul_div_mul_left _ _ ha]

theorem dir_mix {a b : ℝ} (h : a + b = 1) (x y : Slope ι) :
    dir (a • x + b • y) = a • dir x + b • dir y := by ext (_|i) <;> simp [h]

theorem continuous_dir : Continuous (dir (ι := ι)) :=
  continuous_pi fun
    | none => continuous_const
    | some i => continuous_apply i

theorem continuousAt_slope {p : Mom ι} (hp : p none ≠ 0) :
    ContinuousAt slope p :=
  continuousAt_pi.mpr fun _ => (continuous_apply _).continuousAt.div
    (continuous_apply _).continuousAt hp

variable [Fintype ι]

def coord (i : Option ι) : Face ι := ContinuousLinearMap.proj i

@[simp] theorem coord_apply (i) (p : Mom ι) : coord i p = p i := rfl

def side (a : Face ι) : Set (Slope ι) := {x | a (dir x) ≤ 0}

/-- Polyhedral region in slope space. -/
def Poly (s : Set (Slope ι)) : Prop :=
  ∃ cuts : Finset (Face ι), ∀ x, x ∈ s ↔ ∀ a ∈ cuts, a (dir x) ≤ 0

namespace Poly

variable {s t : Set (Slope ι)}

theorem univ : Poly (Set.univ : Set (Slope ι)) := ⟨∅, by simp⟩

theorem side (a : Face ι) : Poly (Wind.side a) := ⟨{a}, by simp [Wind.side]⟩

theorem inter (hs : Poly s) (ht : Poly t) : Poly (s ∩ t) := by
  obtain ⟨A,hA⟩ := hs
  obtain ⟨B,hB⟩ := ht
  exact ⟨A∪B, by simp [hA, hB, or_imp, forall_and]⟩

theorem empty : Poly (∅ : Set (Slope ι)) := ⟨{coord none}, by simp⟩

theorem convex (h : Poly s) : Convex ℝ s := by
  obtain ⟨A,hA⟩ := h
  intro x hx y hy a b ha hb hab
  rw [hA] at hx hy ⊢
  intro f hf
  rw [dir_mix hab, map_add, map_smul, map_smul]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx _ hf))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy _ hf))

theorem isClosed (h : Poly s) : IsClosed s := by
  obtain ⟨A,hA⟩ := h
  rw [show s = ⋂ a ∈ A, {x | a (dir x) ≤ 0} by ext; simp [hA]]
  exact isClosed_iInter fun a => isClosed_iInter fun _ => isClosed_le (a.continuous.comp continuous_dir)
    continuous_const

theorem iInter {I : Sort*} [Finite I] {s : I → Set (Slope ι)} (h : ∀ i, Poly (s i)) :
    Poly (⋂ i, s i) := by
  let := Fintype.ofFinite (PLift I)
  choose A hA using h
  refine ⟨Finset.univ.biUnion fun i : PLift I => A i.down, ?_⟩
  simp [hA]
  exact fun _ => forall_comm

theorem Icc (x y : Slope ι) : Poly (Set.Icc x y) := by
  have h : Set.Icc x y = ⋂ i : ι,
      Wind.side (x i • coord none - coord (some i)) ∩
      Wind.side (coord (some i) - y i • coord none) := by
    ext
    simp [Pi.le_def, Wind.side, forall_and]
  rw [h]
  exact iInter fun _ => inter (side _) (side _)

end Poly

/-- Sector of slopes: polytope with nonempty interior. -/
structure Sector (ι : Type) [Fintype ι] where
  carrier : Set (Slope ι)
  poly : Poly carrier
  compact : IsCompact carrier
  solid : (interior carrier).Nonempty

theorem Sector.ext {ι : Type} [Fintype ι] {x y : Sector ι}
    (h1 : x.carrier = y.carrier) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

namespace Sector

instance : SetLike (Sector ι) (Slope ι) where
  coe := carrier
  coe_injective _ _ h := Sector.ext h

instance : PartialOrder (Sector ι) := .ofSetLike (Sector ι)

theorem nonempty (K : Sector ι) : (K : Set (Slope ι)).Nonempty :=
  K.solid.mono interior_subset

theorem convex (K : Sector ι) : Convex ℝ (K : Set (Slope ι)) := K.poly.convex

/-- Closed cone extending a sector. -/
def cone (K : Sector ι) : Set (Mom ι) :=
  {p | ∃ r : ℝ, 0 ≤ r ∧ ∃ s ∈ K, p = r • dir s}

variable {K : Sector ι} {p : Mom ι}

theorem nonneg (h : p ∈ K.cone) : 0 ≤ p none := by
  obtain ⟨r,hr,s,_,rfl⟩ := h
  simpa

theorem eq_zero (h : p ∈ K.cone) (e : p none = 0) : p = 0 := by
  obtain ⟨r,hr,s,_,rfl⟩ := h
  simp at e
  simp [e]

theorem cone_iff (h : 0 < p none) : p ∈ K.cone ↔ slope p ∈ K := by
  constructor
  · rintro ⟨r,hr,s,hs,rfl⟩
    simp at h
    rwa [slope_smul _ h.ne', slope_dir]
  · exact fun hs => ⟨_, h.le, _, hs, (smul_dir_slope h.ne').symm⟩

@[simp] theorem zero_mem_cone (K : Sector ι) : 0 ∈ K.cone := by
  obtain ⟨s,hs⟩ := K.nonempty
  exact ⟨0, le_rfl, _, hs, by simp⟩

@[simp] theorem dir_mem_cone (s) : dir s ∈ K.cone ↔ s ∈ K := by
  rw [cone_iff (by simp), slope_dir]

theorem smul {r : ℝ} (hr : 0 ≤ r) (hp : p ∈ K.cone) : r • p ∈ K.cone := by
  obtain ⟨t,ht,s,hs,rfl⟩ := hp
  exact ⟨_, mul_nonneg hr ht, _, hs, (mul_smul ..).symm⟩

theorem cone_mono {L : Sector ι} (h : K ≤ L) : K.cone ⊆ L.cone := by
  rintro _ ⟨r,hr,s,hs,rfl⟩
  exact ⟨r,hr,s,h hs,rfl⟩

def box (x y : Slope ι) (h : ∀ i, x i < y i) : Sector ι where
  carrier := Icc x y
  poly := .Icc _ _
  compact := isCompact_Icc
  solid := by
    rw [← pi_univ_Icc, interior_pi_set (by simp)]
    refine ⟨fun i => (x i + y i)/2, ?_⟩
    intro i _
    simp only [interior_Icc]
    exact ⟨by linarith only [h i], by linarith only [h i]⟩

@[simp] theorem coe_box (x y : Slope ι) (h) :
    (box x y h : Set (Slope ι)) = Icc x y := rfl

instance : Nonempty (Sector ι) := ⟨box 0 1 (fun _ => zero_lt_one)⟩

end Sector
end OAI.NumberTheory.EllipticRank.Wind
end
end
end

/- OAI_NumberTheory_EllipticRank_ANG_Slice -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section

noncomputable section
namespace OAI.NumberTheory.EllipticRank.ANG

open Wind Set
variable {ι : Type} [Fintype ι]

/-- A proper split of k by a face. -/
structure Split (k : Sector ι) (f : Face ι) where
  l : Sector ι
  r : Sector ι
  ne : f ≠ 0
  left : (l : Set (Slope ι)) = k.carrier ∩ side f
  right : (r : Set (Slope ι)) = k.carrier ∩ side (-f)

/-- Splitting alternatives. -/
inductive Slice (k : Sector ι) (f : Face ι) where
  | all (h : k.carrier ⊆ side f)
  | none (ne : f ≠ 0) (h : k.carrier ⊆ side (-f))
  | split (s : Split k f)

variable {k : Sector ι} {f : Face ι}

lemma mem_side_neg (s : Slope ι) : s ∈ side (-f) ↔ 0 ≤ f (dir s) := by simp [side]

lemma reg (k : Sector ι) : closure (interior k.carrier) = k.carrier := by
  exact (k.convex.closure_interior_eq_closure_of_nonempty_interior k.solid).trans
    k.compact.isClosed.closure_eq

lemma thick (h : ¬ k.carrier ⊆ side (-f)) :
    ∃ l : Sector ι, l.carrier = k.carrier ∩ side f := by
  refine ⟨⟨_,k.poly.inter (.side f), k.compact.inter_right (Poly.side f).isClosed, ?_⟩, rfl⟩
  have : ¬ interior k.carrier ⊆ side (-f) :=
    fun s => h (reg k ▸ closure_minimal s (Poly.side _).isClosed)
  obtain ⟨x,m,j⟩ := not_subset.mp this
  rw [interior_inter]
  exact ⟨x,m, interior_maximal (t := {z | f (dir z) < 0})
    (by simp +contextual [side]; exact fun _ h => le_of_lt h)
    (isOpen_lt (show Continuous (fun z => f (dir z)) from f.continuous.comp continuous_dir) continuous_const)
    (not_le.mp (mt (mem_side_neg _).mpr j))⟩

instance (k : Sector ι) (f : Face ι) : Nonempty (Slice k f) := by
  by_cases h : k.carrier ⊆ side f
  · exact ⟨.all h⟩
  have ne : f ≠ 0 := by
    rintro rfl
    exact h fun _ _ => by simp [side]
  by_cases j : k.carrier ⊆ side (-f)
  · exact ⟨.none ne j⟩
  obtain ⟨l,hl⟩ := thick j
  obtain ⟨r,hr⟩ := thick (k := k) (f := -f) (by simpa)
  exact ⟨.split ⟨l,r,ne,hl,hr⟩⟩

def slice (k : Sector ι) (f : Face ι) : Slice k f := Classical.ofNonempty

namespace Split
variable (s : Split k f)

lemma l_le : s.l ≤ k := fun _ h => (s.left.subset h).1
lemma r_le : s.r ≤ k := fun _ h => (s.right.subset h).1
lemma low : s.l.carrier ⊆ side f := fun _ h => (s.left.subset h).2
lemma high : s.r.carrier ⊆ side (-f) := fun _ h => (s.right.subset h).2

end Split
end OAI.NumberTheory.EllipticRank.ANG
end
end
end
