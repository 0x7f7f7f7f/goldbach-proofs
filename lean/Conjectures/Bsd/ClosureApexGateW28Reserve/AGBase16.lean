import Conjectures.Bsd.ClosureOaiPort01.OAI_NumberTheory_RankCircuits_Place
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase07
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase03
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase05
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase10
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_PF_Rep -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor

/-- Single state with price, at inverse temperature `k/t`. -/
structure State (S : Scene) {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (na : Bool) (k : ℝ) where
  t : ℕ
  pos : 0 < t
  price : QPrice S.Site v na (k / t)

/-- Convergence to the prescribed geometry. -/
structure Good {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ}
    {na : Bool} {k : ℝ} (f : Filter (State S v na k)) : Prop where
  temp : Tendsto State.t f atTop
  step {x y : S.Site} {d : ℝ} (h : Scene.Step x y d) :
    Tendsto (fun i => i.price.dist x y) f (𝓝 d)
  core (h : na = true) (R : ℝ) :
    ∀ᶠ i in f, ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      i.price.dist (S.core x) (S.core y) = dist x y
  core_fast (x y : ℝ) :
    Tendsto (fun i => (i.price.dist (S.core x) (S.core y) - dist x y) * Real.log i.t) f (𝓝 0)

/-- Ultralimit price, indexed over all states (so all such
representatives themselves form a fixed type). -/
structure Rep (S : Scene) {L : Type} [Field L] (v : AbsoluteValue L ℝ)
    (na : Bool) (k : ℝ) where
  u : Ultrafilter (State S v na k)
  good : Good u.toFilter

abbrev Cold (S : Scene) := Rep S (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
abbrev Hot (S : Scene) (p : Nat.Primes) := Rep S (NormedField.toAbsoluteValue (Cp p)) true
abbrev Warm (S : Scene) := Rep S (NormedField.toAbsoluteValue ℂ) false

variable {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}

/-- Convenient filter dot-writing. -/
abbrev Rep.f (P : Rep S v na k) := P.u.toFilter

section Flatten

variable {I : Type*} (u : Ultrafilter I) (p : I → Rep S v na k)

def Rep.bind : Rep S v na k where
  u := u.bind fun i => (p i).u
  good := by
    change Good (u.toFilter.bind fun i => (p i).f)
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.temp hs
    · intro x y d h s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.step h hs
    · intro h R
      exact eventually_bind.mpr (.of_forall fun i => (p i).good.core h R)
    · intro x y s hs
      rw [mem_map, mem_bind']
      exact Eventually.of_forall fun i => (p i).good.core_fast x y hs

lemma Rep.bind_eventually {q : State S v na k → Prop} :
    (∀ᶠ i in (Rep.bind u p).f, q i) ↔ ∀ᶠ j in u, ∀ᶠ i in (p j).f, q i :=
  eventually_bind

variable {X : Type*} [TopologicalSpace X] [RegularSpace X]
  {w : State S v na k → X} {f : Rep S v na k → X}

lemma Rep.tendsto_bind (h : ∀ r, Tendsto w r.f (𝓝 (f r))) :
    Tendsto (f ∘ p) u (𝓝 (f (Rep.bind u p))) := by
  intro s hs
  obtain ⟨t,ht,hc,sub⟩ := exists_mem_nhds_isClosed_subset hs
  have : ∀ᶠ j in u, ∀ᶠ i in (p j).f, w i ∈ t :=
    (Rep.bind_eventually u p).mp ((h _).eventually ht)
  exact this.mono fun j hj => sub (hc.mem_of_tendsto (h _) hj)

lemma Rep.range_compact (h : ∀ r, Tendsto w r.f (𝓝 (f r))) :
    IsCompact (range f) := by
  apply isCompact_iff_ultrafilter_le_nhds.mpr
  intro l hl
  have hh : ∀ᶠ x in l, ∃ y, f y = x := le_principal_iff.mp hl
  obtain ⟨x,y,_⟩ := hh.exists
  have : Nonempty (Rep S v na k) := ⟨y⟩
  choose! p hp using fun x (hx : ∃ y, f y = x) => hx
  exact ⟨_, mem_range_self _, tendsto_id'.mp
    ((Rep.tendsto_bind l p h).congr' (hh.mono hp))⟩

end Flatten

section Zoom

variable (c : ℝ) (hc : 0 < c) (k' : ℝ) (e : k' = k / c)

/-- Examine test inputs at c times their nominal locations;
divide prices by c. -/
def State.zoom (i : State S v na k) : State S v na k' where
  t := i.t
  pos := i.pos
  price :=
    have h : c⁻¹ * (k / i.t) = k' / i.t := by
      rw [e]; simp only [div_eq_mul_inv]; ring
    h ▸ ((i.price.pull (c • ·)).scale (inv_nonneg.mpr hc.le))

private lemma cast_price {a b : ℝ} (p : QPrice S.Site v na a) (h : a = b) :
    let p' : QPrice S.Site v na b := h ▸ p
    p'.dist = p.dist ∧ ∀ {X : Type} [Finite X] (L : Layout S.Site X) (t),
      p'.real L t = p.real L t := by
  subst b
  exact ⟨rfl, fun _ _ => rfl⟩

lemma State.zoom_dist (i : State S v na k) (x y) :
    (i.zoom c hc k' e).price.dist x y = c⁻¹ * i.price.dist (c • x) (c • y) := by
  dsimp only [State.zoom]
  rw [(cast_price _ _).1, QPrice.scale_dist, QPrice.pull_dist]

lemma State.zoom_real {X : Type} [Finite X] (i : State S v na k)
    (L : Layout S.Site X) (t) :
    (i.zoom c hc k' e).price.real L t = c⁻¹ * i.price.real (L.map (c • ·)) t := by
  dsimp only [State.zoom]
  rw [(cast_price _ _).2, QPrice.scale_real, QPrice.pull_real]

@[simp] lemma State.zoom_t (i : State S v na k) : (i.zoom c hc k' e).t = i.t := rfl

def Rep.zoom (P : Rep S v na k) : Rep S v na k' where
  u := P.u.map (State.zoom c hc k' e)
  good := by
    have d (x y : ℝ) : c⁻¹ * dist (c*x) (c*y) = dist x y := by
      rw [show dist (c*x) (c*y) = _ from dist_smul₀ c x y,
        Real.norm_of_nonneg hc.le, inv_mul_cancel_left₀ hc.ne']
    change Good (Filter.map (State.zoom c hc k' e) P.f)
    constructor
    · exact tendsto_map'_iff.mpr P.good.temp
    · intro x y r h
      rw [tendsto_map'_iff]
      cases h with
      | apt a p q =>
        simpa only [dist_smul₀, Scene.Apt.site_smul a hc.le,
          Real.norm_of_nonneg hc.le, inv_mul_cancel_left₀ hc.ne',
          Function.comp_def, State.zoom_dist] using
          (P.good.step (.apt a (c • p) (c • q))).const_mul c⁻¹
    · intro h R
      have f : MapsTo (c * ·) (Icc (-R) R) (Icc (-(c*R)) (c*R)) := by
        rw [← mul_neg]
        exact (monotone_id.const_mul hc.le).mapsTo_Icc
      rw [eventually_map]
      filter_upwards [P.good.core h (c*R)] with i hi
      intro x hx y hy
      rw [State.zoom_dist, Scene.smul_core hc.le, Scene.smul_core hc.le, hi _ (f hx) _ (f hy), d]
    · intro x y
      rw [tendsto_map'_iff]
      have h := (P.good.core_fast (c*x) (c*y)).const_mul c⁻¹
      rw [mul_zero] at h
      refine h.congr (fun i => ?_)
      rw [← mul_assoc, mul_sub, d, Function.comp_apply, State.zoom_dist,
        Scene.smul_core hc.le, Scene.smul_core hc.le, State.zoom_t]

lemma Rep.zoom_f (P : Rep S v na k) :
    (P.zoom c hc k' e).f = Filter.map (State.zoom c hc k' e) P.f := rfl

end Zoom

end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_PF_Menu -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.PF

open Set Filter Topology
open OAI.NumberTheory.Transcendence.Tensor

variable {S : Scene} {K : Type} [Field K]

/-- On which coefficients/temperatures we test. -/
inductive Mode : {L : Type} → [Field L] →
    (K →+* L) → AbsoluteValue L ℝ → Bool → ℝ → Prop where
| cold (σ : Arch K) : Mode σ (OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ) true 0
| arch (σ : Arch K) (k : ℝ) (hk : 0 < k) : Mode σ (NormedField.toAbsoluteValue ℂ) false k
| fin {p : Nat.Primes} (σ : FinEmb K p) (k : ℝ) (hk : 0 < k) :
    Mode σ (NormedField.toAbsoluteValue (Cp p)) true k

/-- One round: layout of fixed legs, nonzero tensor with
integral entries. -/
structure Round (D K : Type) [Field K] where
  X : Type
  [finite : Finite X]
  lay : Layout D X
  tensor : X → K
  nonzero : tensor ≠ 0
  integral : ∀ x, IsIntegral ℤ (tensor x)

instance {D : Type} (x : Round D K) : Finite x.X := x.finite

variable {D : Type}

def Round.cost {L : Type} [Field L] (σ : K →+* L) {v : AbsoluteValue L ℝ}
    {na : Bool} {k : ℝ} (r : Round D K) (x : D → S.Site) (i : State S v na k) : ℝ :=
  i.price.real (r.lay.map x) (σ ∘ r.tensor)

/-- A card of the menu. Rate, score (possibly temperature-dependent),
nonnegative bill, test tensors at fixed legs/sites. The bill bounds
scaled log magnitudes at infinity. Log formats have bounded growth,
with off-core legs bounded in size independently of temperature. -/
structure Card (S : Scene) (K : Type) [Field K] where
  D : Type
  [finite : Finite D]
  round : ℕ → Round D K
  site : D → S.Site
  rate : ℝ
  score : ℕ → ℝ
  bill : ℝ
  pos : 0 < rate
  nonneg : 0 ≤ bill
  arch : ∀ᶠ t in atTop, ∀ (σ : Arch K) (x),
    ‖σ ((round t).tensor x)‖ ≤ Real.exp (t * (bill / rate))
  format : ∃ C, ∀ᶠ t in atTop, Real.log (Nat.card (round t).X) ≤ C * Real.log t
  leg (d : D) (hd : site d ∉ range S.core) :
    ∃ C, ∀ᶠ t in atTop, Real.log (Nat.card ((round t).lay.Leg d)) ≤ C
  upper {L : Type} [Field L] (σ : K →+* L) {v : AbsoluteValue L ℝ}
    {na : Bool} {k} (h : Mode σ v na k) (P : Rep S v na k) :
    ∃ C, ∀ᶠ i in P.f, score i.t + rate * (round i.t).cost σ site i ≤ C

instance (x : Card S K) : Finite x.D := x.finite

variable {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}

def Card.play (c : Card S K) (σ : K →+* L) (i : State S v na k) : ℝ :=
  c.score i.t + c.rate * (c.round i.t).cost σ c.site i

/-- A menu with a fixed floor. -/
structure Menu (S : Scene) (K : Type) [Field K] where
  I : Type
  [finite : Finite I]
  floor : ℝ
  card : I → Card S K

instance (x : Menu S K) : Finite x.I := x.finite

namespace Menu

variable (m : Menu S K) (σ : K →+* L)

def action (i : State S v na k) : Option m.I → ℝ :=
  fun a => Option.elim a m.floor (fun a => (m.card a).play σ i)

def play (i : State S v na k) : ℝ :=
  ⨆ a, m.action σ i a

lemma le_play (i : State S v na k) (a) : m.action σ i a ≤ m.play σ i :=
  le_ciSup (finite_range _).bddAbove _

lemma floor_le (i : State S v na k) : m.floor ≤ m.play σ i :=
  m.le_play σ i none

lemma card_le (i : State S v na k) (a) : (m.card a).play σ i ≤ m.play σ i :=
  m.le_play σ i (some a)

lemma play_le (i : State S v na k) {b} (h : m.floor ≤ b)
    (ha : ∀ a, (m.card a).play σ i ≤ b) :
    m.play σ i ≤ b :=
  ciSup_le (by rintro (_|a); exact h; exact ha _)

/-- Representative value (at a valid mode). -/
def eval (P : Rep S v na k) : ℝ :=
  limUnder P.f (m.play σ)

lemma tendsto (P : Rep S v na k) (h : Mode σ v na k) :
    Tendsto (m.play σ) P.f (𝓝 (m.eval σ P)) := by
  choose C hC using fun a => (m.card a).upper σ h P
  obtain ⟨b,hb⟩ := (finite_range C).bddAbove
  have he : ∀ᶠ i in P.f, m.play σ i ∈ Icc m.floor (max m.floor b) := by
    filter_upwards [eventually_all.mpr hC] with i hi
    exact ⟨m.floor_le σ i, m.play_le σ i (le_max_left ..) fun a =>
      (hi a).trans ((hb (mem_range_self _)).trans (le_max_right ..))⟩
  obtain ⟨x,hx,hx'⟩ := isCompact_Icc.ultrafilter_le_nhds
    (P.u.map (m.play σ)) (le_principal_iff.mpr he)
  exact tendsto_nhds_limUnder ⟨x,hx'⟩

lemma bounded (h : Mode σ v na k) : Mean.Bounded (m.eval σ : Rep S v na k → ℝ) := by
  obtain ⟨b,hb⟩ := ((Rep.range_compact fun P => m.tendsto σ P h).image continuous_abs).bddAbove
  exact ⟨b, fun P => hb (mem_image_of_mem _ (mem_range_self P))⟩

end Menu

lemma Mode.zoom {σ : K →+* L} (h : Mode σ v na k) {r : ℝ} (hr : 0 < r) :
    Mode σ v na (k / r) := by
  cases h with
  | cold => rw [zero_div]; exact .cold _
  | arch _ _ hk => exact .arch _ _ (div_pos hk hr)
  | fin _ _ hk => exact .fin _ _ (div_pos hk hr)

lemma Round.zoom_cost (x : Round D K) (σ : K →+* L)
    (sites : D → S.Site) (i : State S v na k)
    (r : ℝ) (hr : 0 < r) (k' : ℝ) (e : k' = k / r) :
    x.cost σ sites (i.zoom r hr k' e) = r⁻¹ * x.cost σ (fun d => r • sites d) i := by
  rw [cost, State.zoom_real, cost, ← Layout.map_comp]; rfl

/-- Pay a multiple of the bill back to this card. -/
def Card.pay (r : ℝ) (c : Card S K) : Card S K :=
  { c with
    score := fun t => c.score t + r*c.bill
    upper := by
      intro L i σ v na k h P
      obtain ⟨b,hb⟩ := c.upper σ h P
      refine ⟨b+r*c.bill, ?_⟩
      filter_upwards [hb] with j hj
      rw [add_right_comm]
      exact add_le_add_left hj _ }

/-- Pay bills. -/
def Menu.pay (r : ℝ) (m : Menu S K) : Menu S K :=
  { m with card := fun a => (m.card a).pay r }

/-- Scale sites and adjust rates and bills. -/
def Card.scale (r : ℝ) (hr : 0 < r) (c : Card S K) : Card S K :=
  { c with
    site := fun d => r • c.site d
    rate := c.rate / r
    bill := c.bill / r
    pos := div_pos c.pos hr
    nonneg := div_nonneg c.nonneg hr.le
    arch := by
      simpa only [div_div_div_cancel_right₀ hr.ne'] using c.arch
    leg := fun d h => c.leg d (by
      rintro ⟨x,hx⟩
      exact h ⟨_, (hx ▸ Scene.smul_core hr.le x).symm⟩)
    upper := by
      intro L l σ v na k h P
      obtain ⟨b,hb⟩ := c.upper σ (h.zoom hr) (P.zoom r hr _ rfl)
      rw [Rep.zoom_f, eventually_map] at hb
      refine ⟨b, ?_⟩
      simpa only [State.zoom_t, Round.zoom_cost, ← mul_assoc, ← div_eq_mul_inv]
        using hb }

/-- Scale sites and adjust rates and bills. -/
def Menu.scale (r : ℝ) (hr : 0 < r) (m : Menu S K) : Menu S K :=
  { m with card := fun a => (m.card a).scale r hr }

/-- Product formula means. -/
structure Means (S : Scene) (K : Type) [Field K] where
  σ₀ : Arch K
  cold : Mean (Cold S)
  hot (v : FinPlace K) : Mean (Hot S v.1 1)
  warm (σ : Arch K) : Mean (Warm S 1)

def Means.c (M : Means S K) (m : Menu S K) := M.cold.avg (m.eval M.σ₀)
def Means.f (M : Means S K) (m : Menu S K) (v : FinPlace K) := (M.hot v).avg (m.eval v.2)
def Means.a (M : Means S K) (m : Menu S K) (σ : Arch K) := (M.warm σ).avg (m.eval σ)

/-- Low-pass menu product formula, with archimedean prices also.
* Finite expectations are no larger than cold.
* Archimedean expectations are no larger than cold after paying
  back the archimedean bill of each card.
* Summed expectations dominate cold (unmodified test).
* Homogeneous cold expectation under positive dilations. -/
structure Formula (S : Scene) (K : Type) [Field K] [NumberField K] extends Means S K where
  fin (m : Menu S K) (v : FinPlace K) : toMeans.f m v ≤ toMeans.c m
  arch (m : Menu S K) (σ : Arch K) : toMeans.a m σ ≤ toMeans.c (m.pay 1)
  pf (m : Menu S K) (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (toMeans.c m - toMeans.f m v) ≤ ∑ σ, (toMeans.a m σ - toMeans.c m)
  scale (m : Menu S K) (r : ℝ) (hr : 0 < r) :
    toMeans.c (m.scale r hr) = toMeans.c m

end OAI.NumberTheory.RankCircuits.PF
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Quote -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Two-level limits -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology PF

variable {S : Scene} {L : Type} [Field L] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}
  (m : Mean (Rep S v na k))

def resolve (f : State S v na k → ℝ) (p : Rep S v na k) : ℝ :=
  limUnder p.f f

def rate (f : State S v na k → ℝ) : ℝ := m.avg (resolve f)

def Stable (f : State S v na k → ℝ) : Prop :=
  ∀ p : Rep S v na k, Tendsto f p.f (𝓝 (resolve f p))

/-- Quote: averaging the limits. -/
structure Quote (f : State S v na k → ℝ) (a : ℝ) : Prop where
  stable : Stable f
  rate : rate m f = a

variable {f g : State S v na k → ℝ} {a b : ℝ}

lemma Stable.bounded (h : Stable f) : Mean.Bounded (resolve f) := by
  obtain ⟨c,hc⟩ := ((Rep.range_compact h).image continuous_abs).bddAbove
  exact ⟨c, fun p => hc ⟨_, Set.mem_range_self p, rfl⟩⟩

lemma stable_of_bounded (h : ∀ p : Rep S v na k, ∃ a b, ∀ᶠ i in p.f, f i ∈ Set.Icc a b) :
    Stable f := by
  intro p
  obtain ⟨a,b,h⟩ := h p
  obtain ⟨c,-,hc⟩ := isCompact_Icc.ultrafilter_le_nhds (p.u.map f) (le_principal_iff.mpr h)
  exact tendsto_nhds_limUnder ⟨c,hc⟩


lemma Stable.quote (h : Stable f) : Quote m f (rate m f) := ⟨h,rfl⟩

lemma give {r : Rep S v na k → ℝ}
    (h : ∀ p, Tendsto f p.f (𝓝 (r p))) (e : m.avg r = a) : Quote m f a := by
  have : resolve f = r := funext fun p => (h p).limUnder_eq
  subst r
  exact ⟨h,e⟩

lemma quote (h : ∀ p : Rep S v na k, Tendsto f p.f (𝓝 a)) : Quote m f a :=
  give m h (m.const _)

lemma quote_const (a : ℝ) : Quote m (fun _ => a) a := quote m fun _ => tendsto_const_nhds

lemma menu_quote {K : Type} [Field K] {σ : K →+* L} (h : Mode σ v na k) (M : Menu S K) :
    Quote m (M.play σ) (m.avg (M.eval σ)) := give m (fun p => M.tendsto σ p h) rfl

lemma step_quote {x y : S.Site} {d : ℝ} (h : Scene.Step x y d) :
    Quote m (fun i => i.price.dist x y) d := quote m fun p => p.good.step h

variable {m}

lemma Quote.congr' (hf : Quote m f a) (h : ∀ p : Rep S v na k, f =ᶠ[p.f] g) : Quote m g a :=
  give m (fun p => (hf.stable p).congr' (h p)) hf.rate

lemma Quote.congr (hf : Quote m f a) (h : ∀ i, f i = g i) : Quote m g a :=
  funext h ▸ hf

lemma Quote.add (hf : Quote m f a) (hg : Quote m g b) :
    Quote m (fun i => f i + g i) (a + b) :=
  give m (fun p => (hf.stable p).add (hg.stable p)) (by rw [m.add,←hf.rate,←hg.rate];rfl)


lemma Quote.const_mul (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => b * f i) (b * a) :=
  give m (fun p => (hf.stable p).const_mul b)
    ((m.const_mul ..).trans (congrArg _ hf.rate))

lemma Quote.mul_const (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => f i * b) (a * b) := by simpa only [mul_comm _ b] using hf.const_mul b

lemma Quote.neg (hf : Quote m f a) :
    Quote m (fun i => -f i) (-a) := by simpa using hf.const_mul (-1)

lemma Quote.sub (hf : Quote m f a) (hg : Quote m g b) :
    Quote m (fun i => f i - g i) (a - b) := by simpa only [sub_eq_add_neg] using hf.add hg.neg

lemma Quote.div_const (hf : Quote m f a) (b : ℝ) :
    Quote m (fun i => f i / b) (a / b) := by
  simpa only [div_eq_mul_inv] using hf.mul_const b⁻¹

lemma Quote.le' (hf : Quote m f a) (hg : Quote m g b)
    (h : ∀ p : Rep S v na k, f ≤ᶠ[p.f] g) : a ≤ b := by
  rw [← hf.rate,← hg.rate]
  exact m.mono hf.stable.bounded hg.stable.bounded fun p =>
    le_of_tendsto_of_tendsto (hf.stable p) (hg.stable p) (h p)

lemma Quote.le (hf : Quote m f a) (hg : Quote m g b) (h : ∀ i, f i ≤ g i) : a ≤ b :=
  hf.le' hg (fun _ => .of_forall h)

lemma Quote.eq (hf : Quote m f a) (hg : Quote m g b) (h : ∀ i, f i = g i) : a = b :=
  (hf.congr h).rate.symm.trans hg.rate
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Inner -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Inner price -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology NumberField PF

/-- Cold or finite. -/
structure Inner (K L : Type) [Field K] [Field L] where
  σ : K →+* L
  v : AbsoluteValue L ℝ
  k : ℝ
  mode : Mode σ v true k

namespace Inner

variable {S : Scene} {K L : Type} [Field K] [Field L]
variable (d : Inner K L)

def cold (σ : Arch K) : Inner K ℂ := ⟨σ,trivAV ℂ,0,.cold σ⟩
def fin {p} (v : FinEmb K p) : Inner K (Cp p) :=
  ⟨v,NormedField.toAbsoluteValue _,1,.fin v 1 zero_lt_one⟩

lemma k_nn : 0 ≤ d.k := by cases d with | mk _ _ _ h => cases h <;> first | exact le_rfl | exact le_of_lt ‹_›

include d in
lemma algClosed : IsAlgClosed L := by
  cases d with | mk _ _ _ h => cases h <;> infer_instance

lemma ultra : IsNonarchimedean d.v := by
  cases d with | mk _ _ _ h =>
  cases h
  · exact trivAV_ultra _
  · exact fun x y => IsUltrametricDist.norm_add_le_max x y

lemma small (x : 𝓞 K) : d.v (d.σ x) ≤ 1 := by
  cases d with | mk _ _ _ h =>
  cases h
  · rename_i σ
    by_cases h : σ x = 0 <;> simp [trivAV, h]
  · rename_i _ _ v _
    exact finEmb_norm_le_one v x

abbrev State (S : Scene) := PF.State S d.v true d.k
abbrev Rep (S : Scene) := PF.Rep S d.v true d.k

variable (i : d.State S)

lemma kt : 0 ≤ d.k / i.t := div_nonneg d.k_nn (by positivity)

def w := (QPrice.exists_target d.ultra (d.kt i)).choose

lemma w_spec : IsNonarchimedean (d.w i) ∧
    ∀ c, scaleBot (d.k/i.t) (logBot (d.v c)) = logBot (d.w i c) :=
  (QPrice.exists_target d.ultra (d.kt i)).choose_spec

def price := i.price.toPrice (w_spec d i).1 (w_spec d i).2


lemma log_w (x : L) :
    Real.log (d.w i x) = d.k * Real.log (d.v x) / i.t := by
  by_cases hx : x = 0
  · simp [hx]
  have h := (d.w_spec i).2 x
  rw [logBot_of_ne_zero (by simpa),logBot_of_ne_zero (by simpa),scaleBot_coe,
    WithBot.coe_eq_coe] at h
  rw [← h]
  ring

lemma integral (x : 𝓞 K) : d.w i (d.σ x) ≤ 1 := by
  rw [← logBot_le_logBot ((d.w i).nonneg _) zero_le_one, ← (d.w_spec i).2]
  simpa using scaleBot_mono (d.kt i) (logBot_mono (d.v.nonneg _) (d.small x))

abbrev market := sectorMarket (d.price i)

lemma width {s : Finset S.Site} (hs : s.Nonempty) : (d.market i).q.width s = i.price.width s :=
  sector_width _ hs

@[simp] lemma dist_market (p q : S.Site) : (d.market i).q.dist p q = i.price.dist p q := by
  unfold QPrice.dist
  exact d.width i (by simp)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Notes -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Held notes -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Config

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {P : Market S.Site L}

/-- Stamp assets of all records. -/
def notes (P : Market S.Site L) : Config S K α →+ Ledger P α where
  toFun x := (x.records.map fun r => stamp P r.site (Quotient.mk r.eqv)).sum
  map_zero' := by simp
  map_add' := by simp

@[simp] lemma notes_sensor (z : Sensor K α) : notes P (sensor z) = 0 := by
  change (Multiset.map (fun r => stamp P r.site (Quotient.mk r.eqv)) (sensor z).records).sum = 0
  simp

variable [Finite α] [Nonempty α] {x : Config S K α}

@[simp] lemma notes_record (p : S.Site) {B : Type} (f : α → B) :
    notes (K:=K) P (record p f) = stamp P p f := by
  change (Multiset.map (fun r => stamp P r.site (Quotient.mk r.eqv)) (record (K := K) p f).records).sum = stamp P p f
  simp
  exact stamp_congr _ (by simp [Quotient.eq])

@[simp] lemma notes_pull [Finite β] [Nonempty β] (g : β → α) (x : Config S K α) :
    notes P (pull g x) = pre g (notes P x) := by
  induction x using Config.induction_on
  all_goals simp [*, Config.mask]

/-- Record data agreement at a site. -/
def concurs (x : Config S K α) (p : S.Site) (a b : α) :=
  ∀ r ∈ x.records, r.site = p → r.eqv.r a b

lemma notes_labels (P : Market S.Site L) (x : Config S K α) :
    ∃ X : Type, Finite X ∧ ∃ (M : Layout S.Site X) (f : α → X),
      notes P x = labels P M f ∧ ∀ s a b, M.rel s (f a) (f b) ↔ concurs x s a b := by
  induction x using Config.induction_on with
  | zero =>
    exact ⟨_,inferInstance,_,_,(map_zero _).trans labels_zero.symm,by simp [concurs]⟩
  | record p f =>
    rw [notes_record]
    exact ⟨Set.range f, inferInstance,_,_, rfl, by simp [concurs, eq_comm,Subtype.ext_iff]⟩
  | mask =>
    exact ⟨_,inferInstance,_,_,(notes_sensor _).trans labels_zero.symm,by simp [concurs,Config.mask]⟩
  | add x y hx hy =>
    obtain ⟨X,_,M,f,e,h⟩ := hx
    obtain ⟨Y,_,N,g,e',h'⟩ := hy
    exact ⟨X × Y,inferInstance,_,_,by rw [map_add,e,e',labels_add],
      by simp [h,h',concurs,or_imp,forall_and]⟩

lemma stock_notes (x : Config S K α) : Stock (notes P x) := by
  obtain ⟨X,_,M,f,e,-⟩ := notes_labels P x
  rw [e]
  exact stock_labels ..

lemma held {B : Type} {p : S.Site} {f : α → B} (h : x.Holds p f) :
    stamp P p f ≤ notes P x := by
  obtain ⟨X,_,M,g,e,hg⟩ := notes_labels P x
  rw [e]
  exact labels_le (fun s a b he hs => Subtype.ext (h ((hg _ _ _).mp (hs ▸ he))))

lemma cost_notes (hx : x.Sep) : 0 ≤ cost (notes P x) := by
  obtain ⟨X,_,M,f,e,h⟩ := notes_labels P x
  rw [e]
  exact cost_labels_nonneg M (fun _ _ he => hx fun r hr =>
    (h _ _ _).mp (by rw [he]; exact M.refl ..) r hr rfl)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Hand -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Assets on hand -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {M : Type*} [AddCommMonoid M] {x y z : M}

/-- Given x, also have y on hand. -/
def Hand (x y : M) : Prop := x + y = x

lemma Hand.eq (h : Hand x y) : x + y = x := h

lemma hand_zero : Hand x 0 := add_zero _

lemma Hand.add (h : Hand x y) (g : Hand x z) : Hand x (y + z) := by rw [Hand, ← add_assoc,h.eq,g.eq]

lemma Hand.more (h : Hand x y) : Hand (x + z) y := by rw [Hand, add_right_comm,h.eq]

lemma Hand.before (h : Hand x y) : Hand (z + x) y := by rw [add_comm]; exact h.more

lemma Hand.trans (h : Hand x y) (g : Hand y z) : Hand x z := by
  rw [Hand,← h.eq,add_assoc,g.eq]

lemma Hand.map (h : Hand x y) {N F : Type*} [AddCommMonoid N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) : Hand (f x) (f y) := by
  rw [Hand,← map_add,h.eq]

lemma hand_sum {I : Type*} {s : Finset I} {f : I → M}
    (h : ∀ i ∈ s, Hand x (f i)) : Hand x (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact hand_zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

variable [PartialOrder M] [IsOrderedAddMonoid M]

lemma Hand.take (h : Hand x y) (g : z ≤ y) : x + z ≤ x :=
  (add_le_add le_rfl g).trans h.eq.le

lemma Hand.pay (h : Hand x y) {c} (g : z ≤ y + c) : x + z ≤ x + c :=
  (add_le_add le_rfl g).trans (by rw [← add_assoc,h.eq])

lemma Hand.free (h : Hand x y) (hz : 0 ≤ z) (g : z ≤ y) : Hand x z :=
  le_antisymm (h.take g) (le_add_of_nonneg_right hz)

lemma Hand.use (h : Hand x y) (hz : 0 ≤ x) : y ≤ x := by
  nth_rw 1 [← h.eq]
  exact le_add_of_nonneg_left hz

variable {S K A : Type} [Field K] {P : Market S K} [CommSemiring A] [Algebra K A]

lemma Stock.hand {x : Asset P A} (hx : Stock x) : Hand x x :=
  hx.free hx le_rfl
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Raw -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Raw scope ledgers -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


/-- Near (plus) end of sensor: power requests. -/
def front (S : Scene) (t : ℝ) (z : Sensor K α) : Chip.Pair S.Site :=
  ⟨S.core z.plus, -(z.size*z.band.a/t)⟩

/-- Far end of sensor: row location and score (pairing negates score). -/
def rear (S : Scene) (t : ℝ) (z : Sensor K α) : Chip.Pair S.Site :=
  ⟨S.core z.minus, z.size*z.band.b/t⟩

namespace Inner

variable (d : Inner K L) (i : d.State S)

def signal (z : Sensor K α) : α → L := fun a => d.σ (z.read a)

def openSensor (z : Sensor K α) :=
  scope (d.price i) (front S i.t z) (rear S i.t z) (d.signal z)

def trim (z : Sensor K α) := pulse (d.price i) (front S i.t z) (rear S i.t z)

def lens (z : Sensor K α) : Ledger (d.market i) α :=
  d.openSensor i z + coin (-d.trim i z)

/-- Raw portfolio. -/
def raw : Config S K α →+ Ledger (d.market i) α where
  toFun x := notes _ x + (x.sensors.map (d.lens i)).sum
  map_zero' := by simp
  map_add' := by intros; simp; abel


lemma tpos : (0:ℝ) < i.t := by exact_mod_cast i.pos

@[simp] lemma raw_sensor (z : Sensor K α) :
    d.raw i (sensor z) = d.lens i z := by simp [raw]

variable {z : Sensor K α}

lemma low (hz : 0 ≤ z.size) : Low (front S i.t z) (rear S i.t z) := by
  rcases hz.eq_or_lt with e|e
  · right; simp [front,rear,Sensor.plus,Sensor.minus,← e]
  exact .inl (lt_trans
    (neg_neg_of_pos (div_pos (mul_pos e z.band.pos) (d.tpos i)))
    (div_pos (mul_pos e z.band.pos') (d.tpos i)))

lemma low_front (hz : 0 ≤ z.size) : (front S i.t z).score ≤ 0 :=
  neg_nonpos.mpr (div_nonneg (mul_nonneg hz z.band.pos.le) (d.tpos i).le)

lemma lens_nn (hz : 0 ≤ z.size) : 0 ≤ d.lens i z := by
  rw [lens,← coin_move,zero_add]
  exact pulse_le_scope _ (d.low i hz) _

variable [Finite α] [Nonempty α] {x : Config S K α}

lemma lens_le (hz : 0 ≤ z.size) :
    d.lens i z ≤ stamp (d.market i) (S.core z.plus) z.read := by
  rw [lens,coin_move,neg_neg]
  exact (scope_via_stamp (z:=d.signal z) (d.price i) (d.low i hz) (d.low_front i hz)
    (fun _ => d.integral i _)).trans
    (add_le_add (stamp_mono _ (fun _ _ h => by simp [signal,h])) le_rfl)

@[simp] lemma raw_record {B : Type} (p : S.Site) (f : α → B) :
    d.raw i (record p f) = stamp (d.market i) p f := by simp [raw]


@[simp] lemma raw_pull [Finite β] [Nonempty β] (g : β → α) (x : Config S K α) :
    d.raw i (pull g x) = pre g (d.raw i x) := by
  induction x using Config.induction_on
  case mask =>
    rw [pull_mask, raw_sensor,raw_sensor,lens,lens,map_add,pre_coin]
    rw [openSensor,openSensor,pre_scope]
    rfl
  all_goals simp [*]

lemma notes_le (hx : x.Good) : notes (d.market i) x ≤ d.raw i x := by
  induction x using Config.induction_on with
  | mask => rw [notes_sensor, raw_sensor]; exact d.lens_nn i (good_mask.mp hx)
  | add x y a b =>
    rw [map_add,map_add]
    exact add_le_add (a (good_add.mp hx).1) (b (good_add.mp hx).2)
  | _ => simp

lemma raw_nn (hx : x.Good) : 0 ≤ d.raw i x :=
  (stock_notes _).pos.trans (d.notes_le i hx)

lemma raw_cost_nn (hx : x.Valid) : 0 ≤ cost (d.raw i x) :=
  (cost_notes hx.sep).trans (cost_mono (d.notes_le i hx.good))

lemma raw_hand {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    Hand (d.raw i x) (stamp (d.market i) p f) :=
  (stock_notes x).hand.more.free (stock_stamp ..).pos (held h)

lemma raw_held (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read) :
    Hand (d.raw i x) (d.lens i z) :=
  (d.raw_hand i h).free (d.lens_nn i hz) (d.lens_le i hz)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Hub -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Routing to shifted hub -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


lemma hub_step (p : S.Site) :
    ∃ b : ℝ, ∀ r, Scene.Step (S.core r) (Scene.shift r p) b := by
  obtain ⟨a,x,rfl⟩ := Scene.exists_site p
  exact ⟨dist 0 x,fun r => by
    simpa only [a.site_shift,a.site_zero,dist_add_right,show Scene.shift r (0:S.Site) = S.core r by simp [Scene.shift,Scene.core]]
      using Scene.Step.apt a (0 + r • Scene.up ℝ) (x + r • Scene.up ℝ)⟩

namespace Inner

variable [Finite α] [Nonempty α] (d : Inner K L)

private def Fed (w : ℝ → (i : d.State S) → Ledger (d.market i) α) : Prop :=
  ∃ C, ∀ r, ∃ fee,
    (∀ p : d.Rep S, Tendsto fee p.f (𝓝 C)) ∧
    ∀ i, w r i ≤ stamp (d.market i) (S.core r) (@id α) + coin (fee i)

private lemma fed_stamp (s : S.Site) {B : Type} (f : α → B) :
    d.Fed (fun r i => stamp (d.market i) (Scene.shift r s) f) := by
  obtain ⟨b,h⟩ := hub_step s
  refine ⟨b * rangeLog f, fun r => ⟨_,fun p => (p.good.step (h r)).mul_const _, fun i => ?_⟩⟩
  rw [← d.dist_market]
  exact (stamp_move (P := d.market i) (S.core r) (Scene.shift r s) f).trans (add_le_add (stamp_mono _ (fun _ _ => congrArg f)) le_rfl)


variable {x : Config S K α}

private lemma fed_shift (h : x.Good) :
    d.Fed (fun r i => d.raw i (shift r x)) := by
  induction x using Config.induction_on with
  | zero =>
    refine ⟨0,fun _ => ⟨_,fun _ => tendsto_const_nhds,fun i => ?_⟩⟩
    simp only [map_zero,add_zero]
    exact (stock_stamp ..).pos
  | add x y a b =>
    obtain ⟨cx,fx⟩ := a (good_add.mp h).1
    obtain ⟨cy,fy⟩ := b (good_add.mp h).2
    refine ⟨cx+cy,fun r => ?_⟩
    obtain ⟨f,tf,hf⟩ := fx r
    obtain ⟨g,tg,hg⟩ := fy r
    refine ⟨_,fun p => (tf p).add (tg p),fun i => ?_⟩
    beta_reduce
    rw [map_add,map_add]
    refine (add_le_add (hf i) (hg i)).trans ?_
    rw [add_add_add_comm,map_add]
    exact add_le_add (stock_stamp ..).clone le_rfl
  | record p f => simpa using d.fed_stamp p f
  | mask b f c s =>
    obtain ⟨C,g⟩ := d.fed_stamp (S.core (c+s)) f
    refine ⟨C,fun r => ?_⟩
    obtain ⟨fee,t,h'⟩ := g r
    refine ⟨fee,t,fun i => ?_⟩
    beta_reduce
    rw [shift_mask,raw_sensor]
    exact (d.lens_le i (good_mask.mp h)).trans
      (by simpa [Sensor.plus, add_right_comm c s r] using h' i)


lemma hub_cost (h : x.Good) :
    ∃ C, ∀ r, ∃ fee, (∀ p : d.Rep S, Tendsto fee p.f (𝓝 C)) ∧
      ∀ i, cost (d.raw i (shift r x)) ≤ (fee i : ℝ) := by
  obtain ⟨C,g⟩ := d.fed_shift h
  refine ⟨C,fun r => ?_⟩
  obtain ⟨fee,t,h'⟩ := g r
  refine ⟨fee,t,fun i => (cost_mono (h' i)).trans ?_⟩
  rw [cost_coin,cost_stamp,d.width i (by simp),i.price.width_singleton_na]
  simp

def spot (x : Config S K α) (i : d.State S) : ℝ := (cost (d.raw i x)).toReal

lemma spot_coe (hx : x.Valid) (i) : (d.spot x i : EReal) = cost (d.raw i x) := by
  obtain ⟨_,h⟩ := d.hub_cost hx.good
  obtain ⟨f,-,h⟩ := h 0
  simp only [shift_zero] at h
  exact EReal.coe_toReal ((h i).trans_lt (EReal.coe_lt_top _)).ne
    ((show (⊥ : EReal) < 0 by simp).trans_le (d.raw_cost_nn i hx)).ne'

lemma spot_nonneg (hx : x.Valid) (i) : 0 ≤ d.spot x i :=
  EReal.toReal_nonneg (d.raw_cost_nn i hx)


lemma stable_spot (hx : x.Valid) : Stable (d.spot x) := by
  obtain ⟨C,h⟩ := d.hub_cost hx.good
  obtain ⟨f,t,h⟩ := h 0
  simp only [shift_zero,← d.spot_coe hx,EReal.coe_le_coe_iff] at h
  apply stable_of_bounded
  intro p; refine ⟨0,C+1,?_⟩
  filter_upwards [(t p).eventually_le_const (show C < C+1 by simp)] with i hi
  exact ⟨d.spot_nonneg hx i,(h i).trans hi⟩

variable (m : Mean (d.Rep S))

/-- Inner costs. -/
def toll (x : Config S K α) := rate m (d.spot x)

lemma quote_spot (hx : x.Valid) : Quote m (d.spot x) (d.toll m x) :=
  (d.stable_spot hx).quote m

lemma toll_nonneg (hx : x.Valid) : 0 ≤ d.toll m x :=
  (quote_const m 0).le (d.quote_spot m hx) (d.spot_nonneg hx)

lemma toll_shift_le (hx : x.Valid) : ∃ C, ∀ r, d.toll m (shift r x) ≤ C := by
  obtain ⟨C,h⟩ := d.hub_cost hx.good
  refine ⟨C,fun r => ?_⟩
  obtain ⟨f,t,h⟩ := h r
  have hx' := (valid_shift r).mpr hx
  simp only [← d.spot_coe hx',EReal.coe_le_coe_iff] at h
  exact (d.quote_spot m hx').le (quote m t) h

lemma toll_pull [Finite β] [Nonempty β] (e : β ≃ α) (x : Config S K α) :
    d.toll m (pull e x) = d.toll m x := by unfold toll spot; simp


lemma toll_prod [Finite β] [Nonempty β] {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    d.toll m (x.prod y) = d.toll m x + d.toll m y := by
  apply (d.quote_spot m (hx.prod hy)).eq ((d.quote_spot m hx).add (d.quote_spot m hy))
  intro i
  rw [← EReal.coe_eq_coe_iff,EReal.coe_add,d.spot_coe (hx.prod hy),d.spot_coe hx,d.spot_coe hy,
    Config.prod,map_add,d.raw_pull,d.raw_pull,cost_prod]

variable {y : Config S K α}

lemma toll_mono (hx : x.Valid) (hy : y.Good) :
    d.toll m x ≤ d.toll m (x+y) := by
  apply (d.quote_spot m hx).le (d.quote_spot m (hx.add hy))
  intro
  rw [← EReal.coe_le_coe_iff,d.spot_coe hx,d.spot_coe (hx.add hy),map_add]
  exact cost_mono (le_add_of_nonneg_right (d.raw_nn _ hy))

omit [Nonempty α] in
lemma toll_congr (h : ∀ i, d.raw i x = d.raw i y) :
    d.toll m x = d.toll m y := by unfold toll spot; simp [h]

lemma toll_free {p : S.Site} {B : Type} {f : α → B} (h : x.Holds p f) :
    d.toll m (x + record p f) = d.toll m x :=
  d.toll_congr m (fun i => by simpa using (d.raw_hand i h).eq)

lemma toll_held {z : Sensor K α} (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read) :
    d.toll m (x + sensor z) = d.toll m x :=
  d.toll_congr m (fun i => by simpa using (d.raw_held i hz h).eq)


lemma toll_le_pay (hx : x.Valid) (hy : y.Valid) {fee b} (hb : Quote m fee b)
    (h : ∀ i, d.raw i x ≤ d.raw i y + coin (fee i)) :
    d.toll m x ≤ d.toll m y + b := by
  apply (d.quote_spot m hx).le ((d.quote_spot m hy).add hb)
  intro
  rw [← EReal.coe_le_coe_iff,EReal.coe_add,d.spot_coe hx,d.spot_coe hy,← cost_coin]
  exact cost_mono (h _)

lemma raw_move (i : d.State S) (x : Config S K α) {B : Type} (f : α → B) (p q : S.Site) :
    d.raw i (x + record q f) ≤ d.raw i (x + record p f) + coin (i.price.dist p q * rangeLog f) := by
  rw [map_add,map_add,raw_record,raw_record,add_assoc,← d.dist_market]
  exact add_le_add le_rfl (stamp_move (P := d.market i) p q f)

lemma toll_move {B : Type} {f : α → B} {p q : S.Site} {r : ℝ}
    (h : Scene.Step p q r) (hx : (x + record p f).Valid) :
    d.toll m (x + record q f) ≤ d.toll m (x + record p f) + r * rangeLog f :=
  d.toll_le_pay m ((valid_move_record _).mp hx) hx ((step_quote m h).mul_const _)
    (fun i => d.raw_move i x f p q)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Trim -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Isolated wire asymptotics -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


lemma space {z : Sensor K α} (h : 0 ≤ z.size) :
    dist z.plus z.minus = 2*z.size := by
  rw [Real.dist_eq,Sensor.plus,Sensor.minus,show z.center+_ -_ = 2*z.size by ring,
    abs_of_nonneg (by positivity)]

/-- Characteristic span per score gap. -/
def reach (b : Band) : ℝ := 2/(b.a+b.b)

lemma reach_pos (b) : 0 < reach b := div_pos zero_lt_two (add_pos b.pos b.pos')

/-- Linear nominal trim. -/
def ideal (t : ℝ) (z : Sensor K α) :=
  2*z.size * (Real.log t + Real.log (reach z.band))


lemma hinge_limit {ι : Type*} {u : Filter ι} {t D : ι → ℝ} {a c : ℝ}
    (ht : Tendsto t u atTop) (hd : Tendsto D u (𝓝 a)) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun i => hingeCost (D i) (c/t i) - D i * Real.log (t i)) u
      (𝓝 (a * Real.log (a / c))) := by
  have hz : Tendsto (fun i => -(c/t i)/D i) u (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · simpa using! ((tendsto_const_nhds (x:=c)).div_atTop ht).neg.div hd ha.ne'
    · filter_upwards [ht.eventually (eventually_gt_atTop 0),hd.eventually_const_lt ha] with i hi h
      exact ne_of_lt (div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hc hi)) h)
  have h1 := (Real.hasDerivAt_exp 0).tendsto_slope.comp hz
  rw [Real.exp_zero] at h1
  have h2 := hd.mul (((h1.mul ((tendsto_const_nhds (x:=c)).div hd ha.ne')).log (by positivity)).neg)
  rw [one_mul, ← Real.log_inv,inv_div] at h2
  refine h2.congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0),hd.eventually_const_lt ha] with i hi h
  rw [Function.comp_apply,slope_def_field,Real.exp_zero,sub_zero,hingeCost]
  have hn := sub_pos.mpr (Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos (neg_neg_of_pos (div_pos hc hi)) h))
  simp only [Pi.div_apply]
  rw [show (_ - 1) / _ * (_ / _) = (1 - Real.exp (-(c/t i)/D i)) * t i by field_simp; ring,
    Real.log_mul hn.ne' hi.ne']
  ring


lemma high {v : AbsoluteValue L ℝ} {na k} (p : PF.Rep S v na k) :
    Tendsto (fun i => (i.t:ℝ)) p.f atTop := tendsto_natCast_atTop_atTop.comp p.good.temp

lemma hinge_core {v : AbsoluteValue L ℝ} {na k} (p : PF.Rep S v na k) {x y a c : ℝ}
    (h : dist x y = a) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (fun i => hingeCost (i.price.dist (S.core x) (S.core y)) (c/i.t)
      - a * Real.log i.t) p.f (𝓝 (a * Real.log (a / c))) := by
  subst a
  have f := (hinge_limit (high p) (p.good.step (.core x y)) ha hc).add (p.good.core_fast x y)
  rw [add_zero] at f
  exact f.congr (fun _ => by ring)


lemma exact_core {v : AbsoluteValue L ℝ} {k} (p : PF.Rep S v true k) (x y : ℝ) :
    ∀ᶠ i in p.f, i.price.dist (S.core x) (S.core y) = dist x y := by
  filter_upwards [p.good.core rfl (max |x| |y|)] with i h
  exact h x (abs_le.mp (le_max_left ..)) y (abs_le.mp (le_max_right ..))

namespace Inner

variable (d : Inner K L) (p : d.Rep S) {z : Sensor K α}

lemma hinge_sensor (hz : 0 ≤ z.size) {c : ℝ} (hc : 0 < z.size → 0 < c) :
    Tendsto (fun i => hingeCost ((d.price i).d (S.core z.plus) (S.core z.minus)) (c/i.t)
      - 2*z.size * Real.log i.t)
      p.f (𝓝 (2*z.size * Real.log (2*z.size/c))) := by
  rcases hz.eq_or_lt with e|e
  · apply tendsto_const_nhds.congr'
    filter_upwards [exact_core p z.plus z.minus] with i h
    rw [space hz] at h
    rw [show (d.price i).d _ _ = _ from h]
    simp [hingeCost,← e]
  exact hinge_core p (space hz) (mul_pos zero_lt_two e) (hc e)

lemma trim_limit (hz : 0 ≤ z.size) :
    Tendsto (fun i => d.trim i z - 2*z.size * Real.log i.t)
      p.f (𝓝 (2*z.size * Real.log (reach z.band))) := by
  have e : 2*z.size * Real.log (reach z.band) =
      2*z.size * Real.log (2*z.size/(z.size*(z.band.a+z.band.b))) := by
    by_cases h : z.size = 0
    · simp [h]
    rw [mul_comm z.size, mul_div_mul_right _ _ h]; rfl
  rw [e]
  apply (d.hinge_sensor p hz (fun h => mul_pos h (add_pos z.band.pos z.band.pos'))).congr
  intro i
  simp only [trim,pulse,rear,front,mul_add,sub_neg_eq_add,add_div]
  rw [add_comm]

lemma trim_ideal (hz : 0 ≤ z.size) :
    Tendsto (fun i => d.trim i z - ideal i.t z) p.f (𝓝 0) := by
  simpa [ideal,mul_add,←sub_sub] using
    (d.trim_limit p hz).sub_const (2*z.size * Real.log (reach z.band))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Batch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Block requests -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Total request. -/
def weight (x : Fin n → ℕ) : ℝ := ∑ i, x i

@[simp] lemma weight_zero : weight (0 : Fin n → ℕ) = 0 := by simp [weight]

lemma weight_nn (x : Fin n → ℕ) : 0 ≤ weight x := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)

lemma le_weight (x : Fin n → ℕ) (i) : (x i : ℝ) ≤ weight x :=
  Finset.single_le_sum (f:=fun j => (x j:ℝ)) (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i)


/-- Sequence of requests within the total threshold. -/
abbrev Batch (n : ℕ) (m : ℝ) := {x : Fin n → ℕ // weight x ≤ max 0 m}

instance (m) : Zero (Batch n m) := ⟨0, by simp⟩

@[simp] lemma val_batch_zero (m) : (0 : Batch n m).val = 0 := rfl

lemma batch_le {m} (x : Batch n m) (hm : 0 ≤ m) : weight x.1 ≤ m :=
  x.property.trans (max_le hm le_rfl)


/-- Requests through threshold. -/
abbrev Segment (m : ℝ) := Fin (⌊m⌋₊+1)


lemma seg_le {m} (hm : 0 ≤ m) (i : Segment m) : (i.val : ℝ) ≤ m :=
  (Nat.le_floor_iff hm).mp (Nat.le_of_lt_succ i.isLt)

noncomputable def readBatch {m m' : ℝ} (h : max 0 m ≤ m') : Batch n m ↪ (Fin n → Segment m') where
  toFun x i := ⟨x.val i, Nat.lt_succ_iff.mpr (Nat.le_floor ((le_weight _ i).trans (x.property.trans h)))⟩
  inj' _ _ e := Subtype.ext (funext fun i => congrArg Fin.val (congrFun e i))

instance (m) : Finite (Batch n m) := Finite.of_injective _ (readBatch le_rfl).injective

instance : Unique (Batch n 0) := Unique.mk ⟨0⟩ (fun x => Subtype.ext (funext fun i => by
  simpa using (le_weight x.val i).trans (batch_le x le_rfl)))


/-- Logarithmic volume. -/
def mass (X : Type) := Real.log (Nat.card X)

lemma mass_nn (X) : 0 ≤ mass X := Real.log_natCast_nonneg _

@[simp] lemma mass_prod [Finite α] [Finite β] [Nonempty α] [Nonempty β] :
    mass (α × β) = mass α + mass β := by simp [mass,Real.log_mul, Nat.card_pos.ne']

@[simp] lemma mass_pi {I : Type} [Fintype I] (X : I → Type) [∀ i, Finite (X i)] [∀ i, Nonempty (X i)] :
    mass (∀ i, X i) = ∑ i, mass (X i) := by
  simp [mass,Nat.card_pi,Real.log_prod,Nat.card_pos.ne']


lemma mass_inj [Finite α] [Finite β] [Nonempty α] (e : α ↪ β) : mass α ≤ mass β :=
  Real.log_le_log (by exact_mod_cast Nat.card_pos)
    (by exact_mod_cast Nat.card_le_card_of_injective _ e.injective)

lemma mass_segment {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t) :
    mass (Segment (d*t)) ≤ Real.log t + Real.log (d+1) := by
  simp only [mass,Segment,Nat.card_fin,Nat.cast_add,Nat.cast_one]
  rw [← Real.log_mul (by positivity) (by positivity), mul_comm t,add_mul,one_mul]
  exact Real.log_le_log (by positivity) (add_le_add (Nat.floor_le (by positivity)) ht)

lemma mass_batch {d t : ℝ} (hd : 0 ≤ d) (ht : 1 ≤ t) :
    mass (Batch n (d*t)) ≤ n*(Real.log t + Real.log (d+1)) := by
  refine (mass_inj (readBatch (max_le (by positivity) le_rfl))).trans ?_
  simp only [mass_pi, Finset.sum_const, Finset.card_univ, Fintype.card_fin,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_left (mass_segment hd ht) (Nat.cast_nonneg _)

lemma mass_limit {a b : ℝ} {T : ℝ → Type}
    (h : ∀ t, 1 ≤ t → mass (T t) ≤ a * Real.log t + b) :
    Tendsto (fun t => mass (T t) / t) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ (g := fun t => (a * Real.log t + b) / t) ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with t ht using div_nonneg (mass_nn _) ht
  · filter_upwards [eventually_ge_atTop 1] with t ht using
      div_le_div_of_nonneg_right (h _ ht) (by positivity)
  · simpa [add_div,mul_div_assoc] using!
      (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul a).add
        ((tendsto_const_nhds (x:=b)).div_atTop tendsto_id)

lemma seg_limit {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun t : ℝ => mass (Segment (d*t)) / t) atTop (𝓝 0) :=
  mass_limit (a:=1) (b:=_) (fun _ h => by rw [one_mul]; exact mass_segment hd h)

lemma batch_limit (n) {d : ℝ} (hd : 0 ≤ d) :
    Tendsto (fun t : ℝ => mass (Batch n (d*t)) / t) atTop (𝓝 0) :=
  mass_limit (fun _ h => (mass_batch hd h).trans_eq (mul_add ..))
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Case -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # One sensor block -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Mesh spacing, depending on band and number of possible readings. -/
structure Mesh where
  gap : Band → ℕ → ℝ
  pos (b i) : 0 < gap b i

def Mesh.span (M : Mesh) (b : Band) (f : α → β) := M.gap b (Nat.card (Set.range f))

lemma Mesh.span_pos (M : Mesh) (b : Band) (f : α → β) : 0 < M.span b f := M.pos ..

def Mesh.step (M : Mesh) (z : Sensor K α) := M.span z.band z.read

lemma Mesh.step_pos (M : Mesh) (z : Sensor K α) : 0 < M.step z := M.pos ..


/-- Box selector for one sensor (plus index, minus index; or skip). -/
abbrev Pick (n : ℕ) := Option (Fin n × Fin n)

/-- Mesh point. -/
def cut (m : ℝ) (i : Fin n) : ℝ := m * (i.val + 1)

lemma cut_nn {m : ℝ} (h : 0 ≤ m) (i : Fin n) : 0 ≤ cut m i :=
  mul_nonneg h (by positivity)

lemma cut_le {m : ℝ} (h : 0 ≤ m) (i : Fin n) : cut m i ≤ m * n :=
  mul_le_mul_of_nonneg_left (by exact_mod_cast i.isLt) h


def cutP (m : ℝ) (o : Pick n) : ℝ := Option.elim o 0 (fun p => cut m p.1)

def cutM (m : ℝ) (o : Pick n) : ℝ := Option.elim o 0 (fun p => cut m p.2)


lemma cutP_nn {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ cutP m o := by
  cases o; exact le_rfl; exact cut_nn h _

lemma cutP_le {m : ℝ} (h : 0 ≤ m) (o : Pick n) : cutP m o ≤ m * n := by
  cases o; exact mul_nonneg h (Nat.cast_nonneg _); exact cut_le h _

lemma cutM_nn {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ cutM m o := by
  cases o; exact le_rfl; exact cut_nn h _

lemma cutM_le {m : ℝ} (h : 0 ≤ m) (o : Pick n) : cutM m o ≤ m * n := by
  cases o; exact mul_nonneg h (Nat.cast_nonneg _); exact cut_le h _

def units (o : Pick n) : ℝ := Option.elim o 0 (fun _ => n)

def tick (b : Band) (m : ℝ) (o : Pick n) : ℝ :=
  b.a * cutP m o + b.b * cutM m o

lemma tick_nn (b) {m : ℝ} (h : 0 ≤ m) (o : Pick n) : 0 ≤ tick b m o := add_nonneg (mul_nonneg b.pos.le (cutP_nn h o)) (mul_nonneg b.pos'.le (cutM_nn h o))

def drift (t : ℝ) (b : Band) (m : ℝ) (o : Pick n) : ℝ :=
  units o * (Real.log t + Real.log (reach b)) + tick b m o / 2


/-- Nominal debit. -/
def debit (M : Mesh) (t : ℝ) (z : Sensor K α) (o : Pick n) : ℝ :=
  (z.plus-z.minus) * drift t z.band (M.step z) o

lemma debit_eq (M : Mesh) (t : ℝ) (z : Sensor K α) (o : Pick n) :
    debit M t z o = units o * ideal t z + z.size * tick z.band (M.step z) o := by
  unfold debit drift ideal Sensor.plus Sensor.minus
  ring


abbrev pair {R X Y : Type} (p q : R) : Layout R (X × Y) :=
  (Layout.atom p X).prod (.atom q Y)

def cell {R : Type} [CommSemiring R] (x : R) (j k : ℕ) := (j.choose k : R) * x ^ (j-k)

def brick {R : Type} [CommSemiring R] (x : Fin n → R) (j k : Fin n → ℕ) :=
  ∏ i, cell (x i) (j i) (k i)

@[simp] lemma brick_zero {R : Type} [CommSemiring R] (x : Fin n → R) :
    brick x 0 0 = 1 := by simp [brick,cell]

lemma map_brick {R T : Type} [CommSemiring R] [CommSemiring T] (f : R →+* T)
    (x : Fin n → R) (j k) : f (brick x j k) = brick (f ∘ x) j k := by simp [brick,cell]

def wave {R : Type} (P : Market R L) (p q : R) (r s : ℝ) (x : α → L) :
    Ledger P (Fin n → α) :=
  post P (pair p q) (fun (e : Batch n r × Batch n s) a => brick (x ∘ a) e.1 e.2)

@[simp] lemma wave_nil {R : Type} (P : Market R L) (p q : R) (x : α → L) :
    wave (n:=n) P p q 0 0 x = 0 := by
  rw [wave,← post_zero]
  let : Unique (Batch n 0 × Batch n 0) := ⟨⟨0⟩,fun _ => Subsingleton.elim ..⟩
  refine post_eq (Equiv.ofUnique ..) (fun _ _ _ _ => trivial) ?_
  intro e
  rw [Subsingleton.elim e (0,0)]
  ext; simp


def packet (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (z : Sensor K α) (o : Pick n) : Ledger P (Fin n → α) :=
  wave P (S.core z.plus) (S.core z.minus)
    (cutP (M.step z) o * t) (cutM (M.step z) o * t) (fun a => σ (z.read a)) +
  coin (-debit M t z o)

@[simp] lemma packet_none (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (z : Sensor K α) :
    packet (n:=n) P σ M t z none = 0 := by
  simp [packet,debit_eq,units,tick,cutP,cutM]


/-- Box ledgers for a configuration. -/
def boxes (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (n : ℕ) (t : ℝ) :
    Config S K α →+ Set (Ledger P (Fin n → α)) where
  toFun x :=
    {repeatBy (Fin n) (notes P x)} +
      (x.sensors.map fun z => Set.range (packet P σ M t z)).sum
  map_zero' := by simp; rfl
  map_add' := by
    intros; simp only [map_add, sensors_add,Multiset.map_add,Multiset.sum_add]
    rw [add_add_add_comm,Set.singleton_add_singleton]


variable {P : Market S.Site L} {σ : K →+* L} {M : Mesh} {t : ℝ}

@[simp] lemma boxes_sensor (z : Sensor K α) :
    boxes P σ M n t (sensor z) = Set.range (packet P σ M t z) := by simp [boxes]

variable [Finite α] [Nonempty α]

@[simp] lemma boxes_record {B : Type} (p : S.Site) (f : α → B) :
    boxes P σ M n t (record p f) = {repeatBy (Fin n) (stamp P p f)} := by simp [boxes]

lemma boxes_finite (x : Config S K α) :
    (boxes P σ M n t x).Finite := by
  induction x using Config.induction_on
  case add h g => rw [map_add]; exact h.add g
  case zero => rw [map_zero]; exact Set.finite_singleton _
  case mask => rw [boxes_sensor]; exact Set.finite_range _
  case record => rw [boxes_record]; exact Set.finite_singleton _

lemma base_mem_boxes (x : Config S K α) :
    repeatBy (Fin n) (notes P x) ∈ boxes P σ M n t x := by
  induction x using Config.induction_on
  case add h g =>
    rw [map_add,map_add,map_add]
    exact Set.add_mem_add h g
  case mask => rw [notes_sensor,map_zero,boxes_sensor]; exact ⟨_,packet_none ..⟩
  all_goals simp
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Peak -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Highest box play -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


section replicate

variable {R I : Type} {P : Market R L} [Fintype I]

lemma repeatBy_le {x y : Ledger P α} (h : x ≤ y) :
    repeatBy I x ≤ repeatBy I y := (repeatBy I).monotone' h

lemma repeatBy_nn {x : Ledger P α} (h : 0 ≤ x) : 0 ≤ repeatBy I x :=
  by simpa using repeatBy_le (I:=I) h

@[simp] lemma repeatBy_coin (c : ℝ) :
    repeatBy I (coin c : Ledger P α) = coin (Fintype.card I * c) := by
  simp [repeatBy_apply, ← nsmul_eq_mul]

lemma pre_repeatBy (g : β → α) (x : Ledger P α) :
    pre (fun b => g ∘ b) (repeatBy I x) = repeatBy I (pre g x) := by
  simp [repeatBy_apply, pre_pre,Function.comp_def]

end replicate


variable {P : Market S.Site L} {σ : K →+* L} {M : Mesh} {t : ℝ}

private def Thin (x : Ledger P α) : Prop :=
  ∃ X : Type, Finite X ∧ ∃ L : Layout S.Site X, ∃ f c, x = post P L f + coin c

private lemma thin_add {x y : Ledger P α} (hx : Thin x) (hy : Thin y) : Thin (x+y) := by
  obtain ⟨_,_,_,_,_,rfl⟩ := hx
  obtain ⟨_,_,_,_,_,rfl⟩ := hy
  rw [add_add_add_comm,post_add,← map_add]
  exact ⟨_,inferInstance,_,_,_,rfl⟩


private lemma thin_post {X} [Finite X] (L : Layout S.Site X) (f) :
    Thin (post P L f : Ledger P α) := ⟨X,inferInstance,L,f,0,by simp⟩

variable [Finite α] [Nonempty α] {x : Config S K α}

private lemma thin_box {u} (hu : u ∈ boxes P σ M n t x) : Thin u := by
  induction x using Config.induction_on generalizing u
  case zero => simp at hu; rw [hu,← post_zero]; exact thin_post ..
  case record => simp at hu; rw [hu,repeatBy_stamp]; exact thin_post ..
  case add h g =>
    rw [map_add] at hu
    obtain ⟨_,ha,_,hb,rfl⟩ := hu
    exact thin_add (h ha) (g hb)
  case mask =>
    rw [boxes_sensor] at hu
    obtain ⟨_,rfl⟩ := hu
    unfold packet wave
    exact ⟨_, inferInstance,_,_,_, rfl⟩


/-- Highest play per copy. -/
def peak (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (n : ℕ) (t : ℝ)
    (x : Config S K α) : ℝ :=
  (⨆ u ∈ boxes P σ M n t x, cost u).toReal / n


lemma peak_max (hn : 0 < n) (hx : x.Sep) :
    IsGreatest (cost '' boxes P σ M n t x) (((n:ℝ) * peak P σ M n t x : ℝ) : EReal) := by
  obtain ⟨u,hu,high⟩ := Set.exists_max_image (boxes P σ M n t x) cost (boxes_finite _)
    ⟨_,base_mem_boxes x⟩
  have hlo : 0 ≤ cost u := by
    refine le_trans ?_ (high _ (base_mem_boxes x))
    rw [cost_repeatBy]
    exact nsmul_nonneg (cost_notes hx) _
  have hhi : cost u ≠ ⊤ := by
    let := Fintype.ofFinite α
    obtain ⟨X,_,L,f,c,rfl⟩ := thin_box hu
    rw [cost_coin,cost_post]
    exact EReal.add_ne_top (embedBot_ne_top _) (EReal.coe_ne_top _)
  rw [peak, mul_div_cancel₀ _ (by positivity),
    show (⨆ u ∈ boxes P σ M n t x, cost u) = cost u from
      le_antisymm (iSup₂_le high) (le_iSup₂_of_le u hu le_rfl), EReal.coe_toReal hhi
        (ne_of_gt (lt_of_lt_of_le (by simp) hlo))]
  exact ⟨⟨_,hu,rfl⟩, by rintro _ ⟨_,hv,rfl⟩; exact high _ hv⟩

lemma peak_witness (P : Market S.Site L) (σ : K →+* L) (M : Mesh) (t : ℝ)
    (hn : 0 < n) (hx : x.Sep) :
    ∃ u ∈ boxes P σ M n t x, cost u = ↑((n:ℝ) * peak P σ M n t x) :=
  (peak_max hn hx).1

lemma le_peak (hn : 0 < n) (hx : x.Sep) {u} (hu : u ∈ boxes P σ M n t x) :
    cost u ≤ ↑((n:ℝ) * peak P σ M n t x) :=
  (peak_max hn hx).2 ⟨_,hu,rfl⟩

lemma peak_le (hn : 0 < n) (hx : x.Sep) {c : ℝ}
    (h : ∀ u ∈ boxes P σ M n t x, cost u ≤ ↑((n:ℝ)*c)) :
    peak P σ M n t x ≤ c := by
  obtain ⟨u,hu,e⟩ := peak_witness P σ M t hn hx
  exact le_of_mul_le_mul_left
    (EReal.coe_le_coe_iff.mp (e.ge.trans (h _ hu))) (by positivity)


lemma peak_nn (hn : 0 < n) (hx : x.Sep) : 0 ≤ peak P σ M n t x := by
  have h := le_peak (P:=P) (σ:=σ) (M:=M) (t:=t) hn hx (base_mem_boxes x)
  rw [cost_repeatBy] at h
  exact nonneg_of_mul_nonneg_right
    (EReal.coe_le_coe_iff.mp ((nsmul_nonneg (cost_notes hx) _).trans h))
    (by positivity)


lemma peak_mono (hn : 0 < n) (hx : x.Sep) (y : Config S K α) :
    peak P σ M n t x ≤ peak P σ M n t (x+y) := by
  apply peak_le hn hx

  intro u hu
  exact (cost_mono (le_add_of_nonneg_right (repeatBy_nn (stock_notes y).pos))).trans
    (le_peak hn hx.add (by rw [map_add]; exact Set.add_mem_add hu (base_mem_boxes y)))


variable {B : Type} {f : α → B} {p q : S.Site}

lemma box_hand {u} (hu : u ∈ boxes P σ M n t x) (h : x.Holds p f) :
    Hand u (repeatBy (Fin n) (stamp P p f)) := by
  obtain ⟨_,he,_,_,rfl⟩ := hu
  rw [Set.mem_singleton_iff] at he
  rw [he]
  exact Hand.more (Hand.map ((stock_notes _).hand.free (stock_stamp ..).pos (held h)) _)


lemma peak_free (hn : 0 < n) (hx : x.Sep) (h : x.Holds p f) :
    peak P σ M n t (x + record p f) = peak P σ M n t x := by
  refine le_antisymm (peak_le hn hx.add ?_) (peak_mono hn hx _)
  rw [map_add,boxes_record]
  rintro _ ⟨_,hu,_,he,rfl⟩
  dsimp only
  rw [Set.mem_singleton_iff.mp he,(box_hand hu h).eq]
  exact le_peak hn hx hu


lemma peak_move (hn : 0 < n) (hx : (x + record p f).Sep) :
    peak P σ M n t (x + record q f) ≤ peak P σ M n t (x + record p f) +
      P.q.dist p q * rangeLog f := by
  apply peak_le hn (by simpa [sep_iff] using hx)
  rw [map_add,boxes_record,mul_add,EReal.coe_add]

  rintro _ ⟨_,hu,_,he,rfl⟩
  rw [Set.mem_singleton_iff.mp he]
  refine (cost_mono (add_le_add le_rfl (repeatBy_le (stamp_move p q f)))).trans ?_
  rw [map_add (repeatBy _),repeatBy_coin,Fintype.card_fin,← add_assoc,cost_coin]
  exact add_le_add (le_peak hn hx (by rw [map_add,boxes_record]; exact Set.add_mem_add hu rfl)) le_rfl


variable [Finite β] [Nonempty β]


lemma boxes_pull (x : Config S K α) {g : β → α} (hg : Function.Surjective g) :
    boxes P σ M n t (pull g x) = pre (fun a => g ∘ a) '' boxes P σ M n t x := by
  induction x using Config.induction_on
  case zero => simp; rfl
  case add h g => rw [map_add,map_add,map_add,h,g,Set.image_add]
  case record => simp [pre_repeatBy]
  case mask =>
    rw [pull_mask,boxes_sensor,boxes_sensor,← Set.range_comp]
    congr 1
    funext o
    simp [packet,debit,Mesh.step,Mesh.span,Set.range_comp,hg.range_eq]
    rw [wave,wave,pre_post]
    rfl


lemma peak_pull (x : Config S K α) (e : β ≃ α) :
    peak P σ M n t (pull e x) = peak P σ M n t x := by
  have hh (u : Ledger P (Fin n → α)) : cost (pre (fun a => e ∘ a) u) = cost u :=
    cost_equiv u (Equiv.arrowCongr (.refl _) e)
  rw [peak,peak, boxes_pull x e.surjective]
  simp_rw [iSup_image,hh]


lemma peak_prod (hn : 0 < n) {y : Config S K β} (hx : x.Valid) (hy : y.Valid) :
    peak P σ M n t (x.prod y) = peak P σ M n t x + peak P σ M n t y := by
  have ee := (hx.prod hy).sep
  have he (u : Ledger P (Fin n → α)) (v : Ledger P (Fin n → β)) :
      cost (pre (fun a => Prod.fst ∘ a) u + pre (fun a => Prod.snd ∘ a) v) =
        cost u + cost v := by
    rw [← cost_prod, ← cost_equiv (pre _ u + pre _ v) (Equiv.arrowProdEquivProdArrow ..),
        map_add (pre _), pre_pre, pre_pre]
    rfl
  apply le_antisymm
  · apply peak_le hn ee
    rw [Config.prod,map_add,boxes_pull x Prod.fst_surjective,boxes_pull y Prod.snd_surjective,
        mul_add,EReal.coe_add]
    rintro _ ⟨_,⟨_,hu,rfl⟩,_,⟨_,hv,rfl⟩,rfl⟩
    exact (he _ _).le.trans (add_le_add (le_peak hn hx.sep hu) (le_peak hn hy.sep hv))
  · apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
    obtain ⟨u,hu,eu⟩ := peak_witness P σ M t hn hx.sep
    obtain ⟨v,hv,ev⟩ := peak_witness P σ M t hn hy.sep
    rw [mul_add, ← EReal.coe_le_coe_iff, EReal.coe_add, ←eu,←ev,←he]
    refine le_peak hn ee ?_
    rw [Config.prod,map_add,boxes_pull x Prod.fst_surjective,boxes_pull y Prod.snd_surjective]
    exact Set.add_mem_add ⟨_,hu,rfl⟩ ⟨_,hv,rfl⟩
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Truss -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Configuration fixture with sliders -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Indexing, separating position-dependent data. -/
structure Truss (K α : Type) [Field K] where
  R : Type
  I : Type
  [finiteR : Fintype R]
  [finiteI : Fintype I]
  rel : R → Setoid α
  band : I → Band
  read : I → α → 𝓞 K

instance (x : Truss K α) : Fintype x.R := x.finiteR
instance (x : Truss K α) : Fintype x.I := x.finiteI

namespace Truss
variable (T : Truss K α)

/-- Sliders. -/
structure Pos (S : Scene) where
  point : T.R → S.Site
  plus : T.I → ℝ
  minus : T.I → ℝ

theorem Pos.ext {T : Truss K α} {S : Scene} {x y : Pos T S}
    (h1 : x.point = y.point) (h2 : x.plus = y.plus) (h3 : x.minus = y.minus) : x = y := by
  cases x
  cases y
  congr 1 <;> assumption

/-- Legs: records + (plus,minus). -/
abbrev Leg := T.R ⊕ (T.I ⊕ T.I)

def label (r : T.R) := Quotient.mk (T.rel r)

variable {T} (p : T.Pos S)

def seat : T.Leg → S.Site :=
  Sum.elim p.point (Sum.elim (S.core ∘ p.plus) (S.core ∘ p.minus))

def unit (i : T.I) : Sensor K α where
  band := T.band i
  read := T.read i
  center := (p.plus i + p.minus i) / 2
  size := (p.plus i - p.minus i) / 2

@[simp] lemma unit_plus (i) : (unit p i).plus = p.plus i := by
  simp [Sensor.plus,unit]; ring

@[simp] lemma unit_minus (i) : (unit p i).minus = p.minus i := by
  simp [Sensor.minus,unit]; ring


def showAt : Config S K α :=
  ∑ r, record (p.point r) (T.label r) + ∑ i, sensor (unit p i)


def Separates (T : Truss K α) : Prop :=
  ∀ a b, (∀ r, T.label r a = T.label r b) → a = b

lemma sep_iff : (showAt p).Sep ↔ T.Separates := by
  simp [Config.Sep,showAt,Separates,Multiset.mem_sum]

lemma good_iff : (showAt p).Good ↔ ∀ i, p.minus i ≤ p.plus i := by
  simp [showAt,unit, le_div_iff₀ (by norm_num : (0:ℝ)<2)]

lemma strict_iff : Strict (showAt p) ↔ ∀ i, p.minus i < p.plus i := by
  simp [showAt,Strict,unit,Multiset.mem_sum]


def magnify (r : ℝ) : T.Pos S where
  point x := r • p.point x
  plus i := r * p.plus i
  minus i := r * p.minus i

lemma seat_magnify {r : ℝ} (hr : 0 ≤ r) :
    seat (magnify p r) = fun d => r • seat p d := by
  funext d; rcases d with _ | _ | _ <;> simp [seat,magnify,Scene.smul_core hr]

lemma show_magnify (r : ℝ) :
    showAt (magnify p r) = Config.scale r (showAt p) := by
  simp [showAt,unit,magnify,← Config.mask.eq_def, ← mul_add,← mul_sub,mul_div_assoc]


variable {x y z : Config S K α} {t : ℝ}

structure Lerp (t : ℝ) (p q r : T.Pos S) : Prop where
  point (d) : Scene.Mix t (p.point d) (q.point d) (r.point d)
  plus (i) : r.plus i = (1-t)*p.plus i + t*q.plus i
  minus (i) : r.minus i = (1-t)*p.minus i + t*q.minus i


private def join (T U : Truss K α) : Truss K α where
  R := T.R ⊕ U.R
  I := T.I ⊕ U.I
  rel := Sum.elim T.rel U.rel
  band := Sum.elim T.band U.band
  read := Sum.elim T.read U.read

private def glue {U : Truss K α} (q : U.Pos S) : (T.join U).Pos S where
  point := Sum.elim p.point q.point
  plus := Sum.elim p.plus q.plus
  minus := Sum.elim p.minus q.minus

private lemma glue_show {U : Truss K α} (q : U.Pos S) :
    showAt (glue p q) = showAt p + showAt q := by
  dsimp [showAt,glue,join]
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type,add_add_add_comm]
  rfl



private def Handles (t : ℝ) (x y z : Config S K α) : Prop :=
  ∃ (T : Truss K α) (p q r : T.Pos S),
    showAt p = x ∧ showAt q = y ∧ showAt r = z ∧ Lerp t p q r


private lemma handles_add {x' y' z' : Config S K α}
    (h : Handles t x y z) (g : Handles t x' y' z') :
    Handles t (x+x') (y+y') (z+z') := by
  obtain ⟨_,_,_,_,rfl,rfl,rfl,h⟩ := h
  obtain ⟨_,_,_,_,rfl,rfl,rfl,g⟩ := g
  refine ⟨_,_,_,_,glue_show ..,glue_show ..,glue_show ..,?_⟩
  constructor
  · rintro (_|_); exact h.point _; exact g.point _
  · rintro (_|_); exact h.plus _; exact g.plus _
  · rintro (_|_); exact h.minus _; exact g.minus _


private lemma handles_record {p q r : S.Site} {B : Type} (f : α → B)
    (h : Scene.Mix t p q r) :
    Handles (K:=K) t (record p f) (record q f) (record r f) := by
  let T : Truss K α := {
    R := Unit, I := Empty, rel := fun _ => Setoid.ker f,
    band := Empty.elim, read := Empty.elim }
  let atPos (u) : T.Pos S := ⟨fun _ => u,Empty.elim,Empty.elim⟩
  have ha (u) : showAt (atPos u) = record u f := by
    simp [showAt,T,atPos,label]
    exact record_congr f (by simp [Quotient.eq])
  exact ⟨T,_,_,_,ha _,ha _,ha _,fun _ => h,by rintro ⟨⟩, by rintro ⟨⟩⟩


private lemma handles_mask (b : Band) (f : α → 𝓞 K) (c s c' s') :
    Handles (S:=S) t (Config.mask b f c s) (Config.mask b f c' s')
      (Config.mask b f ((1-t)*c+t*c') ((1-t)*s+t*s')) := by
  let T : Truss K α := {
    R := Empty, I := Unit, rel := Empty.elim, band := fun _ => b, read := fun _ => f }
  let p (c s) : T.Pos S := ⟨Empty.elim,fun _ => c+s, fun _ => c-s⟩
  have h (c s) : showAt (p c s) = Config.mask b f c s := by
    simp [showAt,p,T,unit,Config.mask]
  refine ⟨T,_,_,_,h ..,h ..,h ..,by rintro ⟨⟩,fun _ => ?_,fun _ => ?_⟩ <;> dsimp [p] <;> ring


lemma represent (h : Mix t x y z) :
    ∃ (T : Truss K α) (p q r : T.Pos S),
      showAt p = x ∧ showAt q = y ∧ showAt r = z ∧ Lerp t p q r := by
  change Handles ..
  induction h with
  | add _ _ hx hy => exact handles_add hx hy
  | record f h => exact handles_record f h
  | mask => exact handles_mask ..
  | refl x =>
    induction x using Config.induction_on
    case add h g => exact handles_add h g
    case record => exact handles_record _ (.refl ..)
    case mask b f c s =>
      convert handles_mask (S:=S) (t:=t) b f c s c s using 1
      ring_nf
    case zero =>
      let T : Truss K α := {
        R := Empty, I := Empty, rel := Empty.elim, band := Empty.elim, read := Empty.elim }
      let p : T.Pos S := ⟨Empty.elim,Empty.elim,Empty.elim⟩
      have h : showAt p = 0 := by simp [showAt,T]
      exact ⟨T,p,p,p,h,h,h,by rintro ⟨⟩,by rintro ⟨⟩,by rintro ⟨⟩⟩


lemma exists_show (x : Config S K α) :
    ∃ (T : Truss K α) (p : T.Pos S), showAt p = x := by
  obtain ⟨_,_,_,_,e,_⟩ := represent (t:=0) (.refl x)
  exact ⟨_,_,e⟩
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Beam -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Posting and contracting beam matrices -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

variable {S K X Y Z α : Type} [Field K] (P : Market S K)

def beam (p q : S) (A : α → X → Y → K) : Ledger P α :=
  post P (pair p q) (fun z x => A x z.1 z.2)


lemma beam_swap (p q : S) (A : α → X → Y → K) :
    beam P p q A = beam P q p (fun x j i => A x i j) :=
  post_eq (.prodComm ..) (fun _ _ _ h => ⟨h.2,h.1⟩) (fun _ => rfl)


/-- Beam contraction. -/
lemma fuse [Finite X] [Fintype Y] [Finite Z] (p q r : S)
    (A : α → X → Y → K) (B : α → Y → Z → K) :
    beam P p r (fun x i k => ∑ j, A x i j * B x j k) ≤
      beam P p q A + beam P q r B := by
  let := Fintype.ofFinite X
  let := Fintype.ofFinite Z
  simp only [beam, post_add]
  refine post_forward _ (Layout.Pure.mul
    (Layout.pure_eq (M := pair p r) (f := fun a => (a.1.1.1,a.1.2.2))
      (fun _ _ _ h => ⟨h.1.1.1,h.1.2.2⟩) (Layout.local_snd _ _))
    (Layout.pure_eq (M := .atom q Y) (f := fun a => a.1.1.2) (g := fun a => a.1.2.1)
      (fun _ _ _ h => h.1.1.2) (fun _ _ _ h => h.1.2.1))) ?_ ?_ ?_

  · intro; split_ifs <;> simp
  · simp; grind
  · rintro ⟨i,k⟩
    ext x
    simp [Finset.sum_apply,Fintype.sum_prod_type,ite_and,ite_apply]

def diagonal (w : X → K) (i j : X) : K := if i = j then w i else 0

def Fare [Finite X] (p q : S) (w : X → K) (c : ℝ) : Prop :=
  P.q.val (pair p q) (fun a => diagonal w a.1 a.2) ≤ c

lemma fare_one [Finite X] [Nonempty X] (p q : S) :
    Fare P p q (fun _ : X => 1) (P.q.dist p q * mass X) :=
  (P.q.val_wire p q X).le

lemma fare_soft [Fintype X] (p q : S) {w : X → K} {c : ℝ}
    (h : soft (P.q.dist p q) (fun i => scaleBot P.k (logBot (P.v (w i)))) ≤ c) :
    Fare P p q w c := by
  have g : (fun a : X × X => diagonal w a.1 a.2) = View.push (fun i => (i,i)) w := by
    funext ⟨i,j⟩
    simp [diagonal,View.push_apply,ite_and]
  rw [Fare,g,P.q.val_label (s:={p,q}) (by simp) _ _ (by simp [pair,or_imp,eq_comm])]
  exact h


variable {P}

lemma Fare.send [Finite X] [Finite Y] {p q : S} {w : Y → K} {c : ℝ}
    (h : Fare P p q w c) (r : S) (A : α → X → Y → K) :
    beam P r q (fun x i j => A x i j * w j) ≤ beam P r p A + coin c := by
  let := Fintype.ofFinite Y
  refine le_trans ?_ (add_le_add le_rfl (post_le_coin _ h))
  simpa [diagonal] using! fuse P r p q A (fun _ => diagonal w)


lemma Fare.double [Finite X] [Finite Y] {p q p' q' : S}
    {w : X → K} {v : Y → K} {c d : ℝ} (h : Fare P p p' w c) (g : Fare P q q' v d)
    (A : α → X → Y → K) :
    beam P p' q' (fun x i j => A x i j * w i * v j) ≤ beam P p q A + coin (c+d) := by
  rw [map_add,←add_assoc]
  refine (g.send _ (fun x i j => A x i j * w i)).trans (add_le_add ?_ le_rfl)
  rw [beam_swap,beam_swap P p q]
  exact h.send _ _

def kiosk (P : Market S K) (p : S) (f : α → X → K) : Ledger P α :=
  post P (.atom p X) (fun i x => f x i)

lemma beam_kiosk (p : S) (A : α → X → Y → K) :
    beam P p p A = kiosk P p (fun x (a : X × Y) => A x a.1 a.2) :=
  post_eq (.refl _) (fun _ _ _ h e => Prod.ext (h.1 e) (h.2 e)) (fun _ => rfl)

lemma kiosk_sum {I : Type} [Fintype I] {X : I → Type} (p : S) (A : ∀ i, α → X i → K) :
    (∑ i, kiosk P p (A i)) = kiosk P p (fun x (y : ∀ i, X i) => ∏ i, A i x (y i)) := by
  rw [show (∑ i, kiosk P p (A i)) = _ from post_sum ..]
  refine post_eq (.refl _) (fun _ _ _ h e => funext (fun i => h i e)) ?_
  intro; ext; simp [Finset.prod_apply]


variable [Finite α] [Nonempty α] [Finite X] [Nonempty X]

lemma kiosk_via {C : ℝ} (hk : 0 ≤ P.k) (p : S) (f : α → X → K) (u : α → Y)
    (hu : ∀ x y, u x = u y → f x = f y) (hb : ∀ x i, P.v (f x i) ≤ Real.exp C) :
    kiosk P p f ≤ stamp P p u + coin (P.k*C + P.q.dist p p *
      (mass (Set.range u) + mass X)) := by
  let Y' := Set.range u
  let := Fintype.ofFinite Y'
  let uu := Set.rangeFactorization u
  let g (y : Y') := f y.property.choose
  have he (x) : g (uu x) = f x := hu _ _ (uu x).property.choose_spec
  let A x (_ : Unit) (y : Y') : K := if uu x = y then 1 else 0
  have h := fuse P p p p A (fun _ => g)
  simp [A,he] at h

  refine le_trans ?_ (h.trans (add_le_add ?_ ?_))
  · exact le_of_eq (post_eq (Equiv.punitProd _).symm (fun _ _ _ h => ⟨fun _ => rfl,h⟩) (fun _ => rfl))
  · apply le_of_eq
    exact post_eq (Equiv.punitProd _) (fun _ _ _ h => h.2) (by intro; ext; congr! 3)
  rw [beam_kiosk]
  refine post_le_coin (fun y : Y' × X => g y.1 y.2) ?_
  rw [WithBot.coe_add,QPrice.dist_eq,Finset.pair_eq_singleton,← mass_prod]
  apply P.q.val_le_of_entry_le (by simp) (by simpa using Layout.supp_atom p _)
  intro y
  rw [logBot]
  split
  · exact bot_le
  · apply WithBot.coe_le_coe.mpr
    refine mul_le_mul_of_nonneg_left ((Real.log_le_log ?_ (hb _ _)).trans_eq (Real.log_exp C)) hk
    exact lt_of_le_of_ne (P.v.nonneg _) (Ne.symm ‹_›)


lemma beam_via {C : ℝ} [Finite Y] [Nonempty Y] (hk : 0 ≤ P.k)
    (p : S) (A : α → X → Y → K) (u : α → Z)
    (hu : ∀ x y, u x = u y → A x = A y) (hb : ∀ x i j, P.v (A x i j) ≤ Real.exp C) :
    beam P p p A ≤ stamp P p u + coin (P.k*C + P.q.dist p p *
      (mass (Set.range u) + (mass X + mass Y))) := by
  rw [beam_kiosk, ← mass_prod]
  exact kiosk_via hk _ _ _ (by intros; rw [hu _ _ ‹_›]) (fun _ _ => hb ..)
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Gust -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Upper bounded plays -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Entry log growth witness. -/
structure Gust (v : AbsoluteValue L ℝ) (x : α → L) (g : ℝ) : Prop where
  nn : 0 ≤ g
  le (a) : 2 * max 1 (v (x a)) ≤ Real.exp g

variable {v : AbsoluteValue L ℝ} {x : α → L} {g : ℝ}

lemma Gust.cell_le (h : Gust v x g) (a : α) (j k) :
    v (cell (x a) j k) ≤ Real.exp (g*j) := by
  rw [cell,map_mul,map_pow,mul_comm g,Real.exp_nat_mul]
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (h.le a) _)
  rw [mul_pow]
  apply mul_le_mul _ _ (pow_nonneg (v.nonneg _) _) (by positivity)

  · refine le_trans (b := (j.choose k : ℝ)) ?_ (by exact_mod_cast Nat.choose_le_two_pow j k)
    exact v.apply_nat_le_self _
  · exact (pow_le_pow_left₀ (v.nonneg _) (le_max_right _ _) _).trans
      (pow_le_pow_right₀ (le_max_left ..) (Nat.sub_le ..))


lemma Gust.brick_le (h : Gust v x g) (a : Fin n → α) {j} {d : ℝ}
    (hj : weight j ≤ d) (k) :
    v (brick (x ∘ a) j k) ≤ Real.exp (g*d) := by
  refine le_trans ?_ (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj h.nn))
  rw [brick,map_prod,weight,Finset.mul_sum,Real.exp_sum]
  exact Finset.prod_le_prod₀ (fun _ _ => v.nonneg _) (fun _ _ => h.cell_le ..)


lemma gust_exists {I : Type} [Finite I] [Finite α] (v : AbsoluteValue L ℝ) (x : I → α → L) :
    ∃ g, 0 ≤ g ∧ ∀ i, Gust v (x i) g := by
  let f (p : I × α) := 2 * max 1 (v (x p.1 p.2))
  obtain ⟨c,hc⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 0 c,le_max_left ..,fun i => ⟨le_max_left .., fun a => ?_⟩⟩
  exact (hc (Set.mem_range_self (i,a))).trans ((le_max_right ..).trans (Real.add_one_le_exp _ |>.trans' (by linarith)))




variable [Finite α] [Nonempty α]

lemma wave_via (P : Market S.Site L) (hk : 0 ≤ P.k) (hg : Gust P.v x g)
    (p q : S.Site) {r : ℝ} (hr : 0 ≤ r) (s : ℝ) :
    wave (n:=n) P p q r s x ≤ stamp P p id +
      coin (P.k*(g*r) +
        P.q.dist p p * (mass (Set.range (@id (Fin n → α))) +
          (mass (Batch n r) + mass (Batch n s))) +
        P.q.dist p q * mass (Batch n s)) := by
  let A (a : Fin n → α) (i : Batch n r) (j : Batch n s) := brick (x ∘ a) i j
  have h := (fare_one P p q).send p A
  simp only [mul_one] at h
  rw [map_add, ←add_assoc]
  exact h.trans (add_le_add (beam_via hk p A id (fun _ _ => congrArg A)
    (fun a i _ => hg.brick_le a (batch_le i hr) _)) le_rfl)

variable {na : Bool} {k} (p : PF.Rep S v na k)




lemma step_zero (q : S.Site) : ∃ d, Scene.Step 0 q d := by
  obtain ⟨a,x,rfl⟩ := Scene.exists_site q
  exact ⟨dist 0 x,by simpa using Scene.Step.apt a 0 x⟩

lemma stamp_bounded (q : S.Site) (f : α → β) :
    ∃ C, ∀ᶠ i in p.f, stamp (plain i.price) q f ≤ stamp (plain i.price) 0 id + coin C := by
  obtain ⟨d,h⟩ := step_zero q
  obtain ⟨C,hC⟩ := ((p.good.step h).mul_const (rangeLog f)).isBoundedUnder_le
  exact ⟨C,(eventually_map.mp hC).mono fun i hi => (stamp_move 0 q f).trans
    (add_le_add (stamp_mono _ fun _ _ => congrArg f) (coin_mono hi))⟩

lemma core_mass_bound (x y : ℝ) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    ∃ C, ∀ᶠ i in p.f,
      i.price.dist (S.core x) (S.core y) * mass (Batch n (d*i.t)) ≤
      dist x y * n * Real.log i.t + C := by
  obtain ⟨C,hC⟩ := (((p.good.core_fast x y).mul_const (n:ℝ)).add
    ((p.good.step (.core x y)).mul_const (n*Real.log (d+1)))).isBoundedUnder_le
  refine ⟨C, ?_⟩
  filter_upwards [eventually_map.mp hC] with i hi
  refine (mul_le_mul_of_nonneg_left (mass_batch hd (by exact_mod_cast i.pos)) (i.price.dist_nonneg ..)).trans ?_
  linarith


lemma wave_core_bound (hk : 0 ≤ k) (x : α → L) (a b : ℝ)
    {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (n : ℕ) :
    ∃ C, ∀ᶠ i in p.f,
      wave (n:=n) (plain i.price) (S.core a) (S.core b) (r*i.t) (s*i.t) x ≤
        stamp (plain i.price) 0 id + coin (dist a b * n * Real.log i.t + C) := by
  obtain ⟨g,_,hg⟩ := gust_exists v (fun _ : Unit => x)
  obtain ⟨A,hA⟩ := core_mass_bound p a a hr n
  obtain ⟨B,hB⟩ := core_mass_bound p a a hs n
  obtain ⟨C,hC⟩ := core_mass_bound p a b hs n
  obtain ⟨D,hD⟩ := stamp_bounded p (S.core a) (@id (Fin n → α))
  obtain ⟨E,hE⟩ := ((p.good.step (.core a a)).mul_const
    (mass (Set.range (@id (Fin n → α))))).isBoundedUnder_le
  refine ⟨k*g*r + A+B+C+D+E, ?_⟩
  filter_upwards [hA,hB,hC,hD,eventually_map.mp hE] with i ia ib ic ih ie
  have t0 : (0:ℝ) < i.t := by exact_mod_cast i.pos
  refine (wave_via _ (div_nonneg hk t0.le) (hg ()) _ _ (mul_nonneg hr t0.le) _).trans
    ((add_le_add ih le_rfl).trans ?_)
  rw [add_assoc,← map_add]

  refine add_le_add le_rfl (coin_mono ?_)
  rw [dist_self] at ia ib
  dsimp [plain]
  rw [show k / (i.t:ℝ) * (g * (r*i.t)) = k*g*r by field_simp]
  linear_combination ia + ib + ic + ie

variable (σ : K →+* L) (M : Mesh)

lemma packet_bound (hk : 0 ≤ k) {z : Sensor K α} (hz : 0 ≤ z.size) (o : Pick n) :
    ∃ C, ∀ᶠ i in p.f, packet (plain i.price) σ M i.t z o ≤
      stamp (plain i.price) 0 id + coin C := by
  cases o
  · exact ⟨0,.of_forall fun i => by rw [packet_none,map_zero,add_zero]; exact (stock_stamp ..).pos⟩
  rename_i o
  obtain ⟨C,hC⟩ := wave_core_bound p hk (fun a => σ (z.read a)) z.plus z.minus
    (cutP_nn (M.step_pos z).le (some o)) (cutM_nn (M.step_pos z).le (some o)) n
  refine ⟨C - debit M 1 z (some o), hC.mono fun i hi => (add_le_add hi le_rfl).trans ?_⟩
  rw [add_assoc,←map_add]
  refine add_le_add le_rfl (coin_mono ?_)
  simp only [space hz,debit_eq,units,Option.elim,ideal,Real.log_one]
  exact le_of_eq (by ring)


lemma boxes_bound (hk : 0 ≤ k) (n : ℕ) {x : Config S K α} (hx : x.Good) :
    ∃ C : ℝ, ∀ᶠ (i : PF.State S v na k) in p.f, ∀ u ∈ boxes (plain i.price) σ M n i.t x, cost u ≤ C := by
  suffices ∃ C : ℝ, ∀ᶠ (i : PF.State S v na k) in p.f, ∀ u ∈ boxes (plain i.price) σ M n i.t x,
      u ≤ stamp (plain i.price) 0 id + coin C by
    obtain ⟨C,hC⟩ := this
    obtain ⟨D,hD⟩ := ((p.good.step (.refl 0)).mul_const (mass (Fin n → α))).isBoundedUnder_le
    refine ⟨D+C,?_⟩
    filter_upwards [hC,eventually_map.mp hD] with i hi hd u hu
    refine (cost_mono (hi u hu)).trans ?_
    rw [cost_coin,cost_stamp,EReal.coe_add]
    rw [QPrice.dist_eq, Finset.pair_eq_singleton] at hd
    exact add_le_add (EReal.coe_le_coe hd) le_rfl
  induction x using Config.induction_on
  case zero =>
    exact ⟨0,.of_forall fun i => by simp; exact (stock_stamp ..).pos⟩
  case add h g =>
    obtain ⟨C,hC⟩ := h (good_add.mp hx).1
    obtain ⟨D,hD⟩ := g (good_add.mp hx).2
    refine ⟨C+D,?_⟩
    filter_upwards [hC,hD] with i hic hid
    rw [map_add]
    rintro _ ⟨_,hu,_,hv,rfl⟩
    exact (add_le_add (hic _ hu) (hid _ hv)).trans (by
      rw [add_add_add_comm,(stock_stamp ..).hand.eq,map_add])

  case record q B f =>
    simpa [repeatBy_stamp] using stamp_bounded p q (fun a : Fin n → α => fun i => f (a i))
  case mask =>
    choose C hC using packet_bound (n:=n) p σ M hk (good_sensor.mp hx)
    obtain ⟨D,hD⟩ := (Set.finite_range C).bddAbove
    refine ⟨D,(eventually_all.mpr hC).mono fun i hi => ?_⟩
    rw [boxes_sensor]
    rintro _ ⟨o,rfl⟩
    exact (hi o).trans (add_le_add le_rfl (coin_mono (hD (Set.mem_range_self _))))
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Script -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Truss election scripts -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Truss

structure Script (T : Truss K α) (n : ℕ) where
  M : Mesh
  o : T.I → Pick n
  t : ℝ

variable {T : Truss K α}

abbrev Leaf (r : T.R) (n : ℕ) := Fin n → Quotient (T.rel r)
abbrev Leaves (T : Truss K α) (n : ℕ) := ∀ r : T.R, Leaf r n

def tag (T : Truss K α) (a : Fin n → α) : T.Leaves n :=
  fun r => T.label r ∘ a

lemma Separates.inject (h : T.Separates) : Function.Injective (T.tag (n:=n)) :=
  fun _ _ e => funext fun i => h _ _ (fun r => congrFun (congrFun e r) i)

namespace Script
variable (s : Script T n)

def gap (i) := s.M.span (T.band i) (T.read i)
def plus (i) := cutP (s.gap i) (s.o i)
def minus (i) := cutM (s.gap i) (s.o i)

abbrev P (i) := Batch n (s.plus i * s.t)
abbrev B (i) := Batch n (s.minus i * s.t)
abbrev Pages := ∀ i, s.P i × s.B i
abbrev X := T.Leaves n × s.Pages

def layout : Layout T.Leg s.X :=
  (Layout.pi (fun r => Layout.atom (.inl r) _)).prod
    (Layout.pi fun i => pair (.inr (.inl i)) (.inr (.inr i)))


def rent (p : T.Pos S) : ℝ := ∑ i, debit s.M s.t (unit p i) (s.o i)


lemma rent_eq (p : T.Pos S) :
    s.rent p = ∑ i, (p.plus i - p.minus i) *
      drift s.t (T.band i) (s.gap i) (s.o i) := by
  simp [rent,debit]
  rfl

lemma rent_magnify (p : T.Pos S) (r : ℝ) :
    s.rent (magnify p r) = r * s.rent p := by simp [rent_eq,magnify,← mul_sub,mul_assoc,Finset.mul_sum]


def response (a : Fin n → α) (x : s.Pages) : 𝓞 K :=
  ∏ i, brick (T.read i ∘ a) (x i).1 (x i).2

def signal (x : s.X) (a : Fin n → α) : 𝓞 K :=
  if T.tag a = x.1 then s.response a x.2 else 0

def entry (x : s.X) : 𝓞 K := ∑ᶠ a, s.signal x a

def tensor (x : s.X) : K := s.entry x


variable [Finite α]

lemma at_tag (h : T.Separates) (a : Fin n → α) (x : s.Pages) :
    s.entry (T.tag a,x) = s.response a x := by
  let := Fintype.ofFinite α
  simp [entry, finsum_eq_sum_of_fintype, signal,h.inject.eq_iff]

lemma entry_cases (h : T.Separates) (x : s.X) :
    s.entry x = 0 ∨ ∃ a, s.entry x = s.response a x.2 := by
  obtain ⟨y,x⟩ := x
  by_cases he : ∃ a, T.tag a = y
  · obtain ⟨a,rfl⟩ := he
    exact .inr ⟨a, s.at_tag h a _⟩
  push Not at he
  left; simp [entry,signal,he]


variable [Nonempty α]

lemma tensor_ne (h : T.Separates) : s.tensor ≠ 0 := by
  obtain ⟨a⟩ : Nonempty (Fin n → α) := inferInstance
  have e : s.entry (T.tag a,0) = 1 := by simp [s.at_tag h,response]
  intro g
  simpa [tensor,e] using congrFun g (T.tag a,0)

def round (h : T.Separates) : PF.Round T.Leg K where
  X := s.X
  lay := s.layout
  tensor := s.tensor
  nonzero := s.tensor_ne h
  integral x := (s.entry x).property

def act (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) : Ledger m (Fin n → α) :=
  (∑ r, repeatBy (Fin n) (stamp m (p.point r) (T.label r))) +
  ∑ i, packet m σ s.M s.t (unit p i) (s.o i)


abbrev extend (σ : K →+* L) : 𝓞 K →+* L := σ.comp (algebraMap _ _)
lemma act_post (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) :
    s.act m σ p = post m (s.layout.map (seat p)) (fun x a => extend σ (s.signal x a)) +
      coin (-s.rent p) := by
  simp only [act,repeatBy_stamp]
  simp only [stamp_eq,labels_sum]
  simp only [labels,packet,unit_plus,unit_minus,
    Finset.sum_add_distrib,← map_sum,Finset.sum_neg_distrib,wave]
  rw [post_sum,← add_assoc, post_add]
  simp only [layout, pair,Layout.map_prod,Layout.map_pi,Layout.map_atom,seat,Sum.elim_inl,
    Sum.elim_inr,Function.comp_apply]
  congr 2

  ext x a
  simp only [Pi.mul_apply,Finset.prod_apply,ite_mul,one_mul,zero_mul,signal,response,
    apply_ite (extend σ),map_zero,map_prod,map_brick]
  congr! 3


lemma cost_act (h : T.Separates) (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) :
    cost (s.act m σ p) = ↑(m.q.real (s.layout.map (seat p)) (σ ∘ s.tensor) - s.rent p) := by
  have ht : σ ∘ s.tensor ≠ 0 := fun e =>
    s.tensor_ne h (funext (fun x => σ.injective (by simpa using congrFun e x)))
  let := Fintype.ofFinite α
  have eq : (fun x => ∑ a, extend σ (s.signal x a)) = σ ∘ s.tensor := by
    funext x
    rw [← map_sum]
    simp only [tensor,Function.comp_apply,entry,finsum_eq_sum_of_fintype]
    rfl
  rw [act_post,cost_coin,cost_post, eq, m.q.val_eq_real _ ht, embedBot_coe,← EReal.coe_add,sub_eq_add_neg]



end Script
end Truss


lemma sum_range {I X Y : Type*} [Fintype I] [AddCommMonoid Y]
    (f : I → X → Y) :
    (∑ i, Set.range (f i)) = Set.range (fun x : I → X => ∑ i, f i (x i)) := by
  ext
  rw [Set.mem_finsetSum]


  constructor
  · rintro ⟨g,h,rfl⟩
    choose x hx using fun i => h (Finset.mem_univ i)
    exact ⟨x,Finset.sum_congr rfl (fun _ _ => hx _)⟩
  · rintro ⟨x,rfl⟩
    exact ⟨_,fun _ => Set.mem_range_self _,rfl⟩

lemma singleton_range {X Y : Type*} [Add Y] (y : Y) (f : X → Y) :
    {y} + Set.range f = Set.range (fun x => y + f x) := by
  rw [Set.singleton_add, ← Set.range_comp]
  rfl

namespace Truss
variable [Finite α] [Nonempty α] {T : Truss K α}


lemma acts (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) (M : Mesh) (n : ℕ) (t : ℝ) :
    boxes m σ M n t (showAt p) =
      Set.range (fun o : T.I → Pick n => (Script.mk M o t).act m σ p) := by
  rw [showAt,map_add,map_sum,map_sum]
  simp only [boxes_record,boxes_sensor,Set.finsetSum_singleton,sum_range,singleton_range]
  rfl

lemma Script.act_mem (s : Script T n) (m : Market S.Site L) (σ : K →+* L) (p : T.Pos S) :
    s.act m σ p ∈ boxes m σ s.M n s.t (showAt p) := by
  rw [acts]; exact ⟨s.o,rfl⟩
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Mist -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Exponential tilt estimates -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm
open MeasureTheory
variable {a D : ℝ} {f : ℝ → ℝ}

/-- Thickness at a point, as a function of tilt. -/
def mist (a : ℝ) (f : ℝ → ℝ) (x t : ℝ) :=
  a * Real.exp (-a*x + t*f x)

def mean (a : ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  ∫ x in Set.Ioi (0:ℝ), mist a f x D⁻¹

/-- Charge in excess of nominal. -/
def shift (a : ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  D * (mean a f D - 1)

def MistOK (a : ℝ) (f : ℝ → ℝ) (D : ℝ) :=
  0 < a ∧ 0 < D ∧ ContinuousOn f (Set.Ici 0) ∧
  IntegrableOn (fun x => mist a f x D⁻¹) (Set.Ioi (0:ℝ))

lemma mist_zero (ha : 0 < a) :
    (∫ x in Set.Ioi (0:ℝ), mist a f x 0) = 1 := by
  simp [-neg_mul,mist, integral_const_mul, integral_exp_mul_Ioi (neg_neg_of_pos ha),ha.ne']

lemma mistOK_zero (ha : 0 < a) (hD : 0 < D) :
    MistOK a 0 D :=
  ⟨ha,hD,continuousOn_const,by
    simpa [mist] using! (integrableOn_exp_mul_Ioi (neg_neg_of_pos ha) 0).const_mul a⟩

lemma shift_zero (ha : 0 < a) :
    shift a 0 D = 0 := by
  simp [shift, mean, show ∀ x, mist a 0 x D⁻¹ = mist a 0 x 0 by simp [mist], mist_zero ha]

lemma convex_mist (ha : 0 < a) (x : ℝ) :
    ConvexOn ℝ Set.univ (mist a f x) :=
  ConvexOn.smul ha.le (convexOn_exp.comp_affineMap
    (AffineMap.const ℝ ℝ (-a*x) + (LinearMap.toSpanSingleton ℝ ℝ (f x)).toAffineMap))


lemma mist_zone (ha : 0 < a) (hf : Gauge f) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, |t| ≤ r →
      IntegrableOn (fun x => mist a f x t) (Set.Ioi (0:ℝ)) := by
  obtain ⟨hf,C,hC⟩ := hf
  have h := (continuous_id'.tendsto (0:ℝ)).mul_const C
  rw [zero_mul] at h
  obtain ⟨r,hr,g⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r from self_mem_nhdsWithin).and
    (h.mono_left nhdsWithin_le_nhds |>.eventually_lt_const ha)).exists
  change 0 < r at hr
  refine ⟨r,hr,fun t ht => ?_⟩
  refine ((integrableOn_exp_mul_Ioi (sub_neg.mpr g) 0).const_mul
    (a * Real.exp (r*C))).mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    have := hf.mono Set.Ioi_subset_Ici_self
    unfold mist; fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [mist,Real.norm_of_nonneg (by positivity), mul_assoc, ← Real.exp_add]
    apply mul_le_mul_of_nonneg_left _ ha.le
    have b : t*f x ≤ r*(C*(1+x)) := (le_abs_self (t*f x)).trans (by rw [abs_mul]; exact mul_le_mul ht (hC x hx.le) (abs_nonneg _) hr.le)
    exact Real.exp_le_exp.mpr (by linarith)

lemma mist_eventually (ha : 0 < a) (hf : Gauge f) :
    ∀ᶠ D in atTop, MistOK a f D := by
  obtain ⟨r,hr,h⟩ := mist_zone ha hf
  filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_zero.eventually_lt_const hr]
    with D hD g using ⟨ha,hD,hf.1,h _ (by rw [abs_of_pos (by positivity)]; exact g.le)⟩


lemma shift_limit (ha : 0 < a) (hf : Gauge f) :
    Tendsto (shift a f) atTop (𝓝 (expAvg a f)) := by
  obtain ⟨r,hr,h⟩ := mist_zone ha hf
  let s (t x : ℝ) := slope (mist a f x) 0 t
  have hz := h 0 (by simpa using hr.le)
  have ii (t) (ht : |t| ≤ r) : IntegrableOn (s t) (Set.Ioi (0:ℝ)) := by
    simp only [s,slope_def_field]
    exact ((h _ ht).sub hz).div_const _
  have b : ∀ᶠ D : ℝ in atTop, 0 < D⁻¹ ∧ |D⁻¹| ≤ r := by
    filter_upwards [eventually_gt_atTop 0,tendsto_inv_atTop_zero.eventually_lt_const hr] with D hD g
    exact ⟨by positivity, by rw [abs_of_pos (by positivity)]; exact g.le⟩
  suffices Tendsto (fun D : ℝ => ∫ x in Set.Ioi (0:ℝ), s D⁻¹ x) atTop (𝓝 (expAvg a f)) by
    apply this.congr'
    filter_upwards [b] with D g
    simp [s,slope_def_field,integral_mul_const,integral_sub (h _ g.2) hz,mist_zero ha,shift,mean]
    ring
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => max |s (-r) x| |s r x|) (b.mono fun _ g => (ii _ g.2).aestronglyMeasurable) ?_ ?_ ?_
  · filter_upwards [b] with D g
    refine .of_forall fun x => ?_
    have m := (convex_mist (f:=f) ha x).slope_mono (Set.mem_univ 0)
    exact abs_le_max_abs_abs
      (m ⟨trivial,neg_ne_zero.mpr hr.ne'⟩ ⟨trivial,g.1.ne'⟩ (abs_le.mp g.2).1)
      (m ⟨trivial,g.1.ne'⟩ ⟨trivial,hr.ne'⟩ (abs_le.mp g.2).2)
  · exact (ii _ (by simp [abs_of_pos hr])).abs.sup (ii _ (by simp [abs_of_pos hr])).abs
  · refine .of_forall fun x => ?_
    have d : HasDerivAt (mist a f x) (a * Real.exp (-a*x) * f x) 0 := by
      simpa [-neg_mul,mul_assoc] using!
        ((((hasDerivAt_id' 0).mul_const (f x)).const_add (-a*x)).exp.const_mul a)
    exact d.tendsto_slope.comp (tendsto_nhdsWithin_iff.mpr ⟨tendsto_inv_atTop_zero,
      b.mono fun _ g => g.1.ne'⟩)

lemma stair_sum {t : ℝ} (ht : 0 < t) {n : ℕ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Ioi 0)) (nn : ∀ x, 0 ≤ g x)
    (p : Fin n → ℝ)
    (h : ∀ j x, j.val / t < x → x ≤ (j.val + 1)/t → p j ≤ g x) :
    (∑ j, p j / t) ≤ ∫ x in Set.Ioi 0, g x := by
  let s (j : Fin n) := Set.Ioc (j.val/t) ((j.val+1)/t)
  have sub (j) : s j ⊆ Set.Ioi 0 := fun _ hx => lt_of_le_of_lt (by positivity) hx.1
  have dis {j k : Fin n} (h : j < k) : Disjoint (s j) (s k) :=
    Set.Ioc_disjoint_Ioc_of_le (div_le_div_of_nonneg_right
      (by exact_mod_cast (show j.val + 1 ≤ k.val from h)) ht.le)
  refine le_trans ?_ (setIntegral_mono_set (s:=⋃ i, s i) hg (.of_forall nn)
    (.of_forall (Set.iUnion_subset sub)))
  rw [integral_iUnion_fintype (fun _ => measurableSet_Ioc)
    (fun _ _ h => (lt_or_gt_of_ne h).elim dis fun h => (dis h).symm)
    (fun j => hg.mono_set (sub j))]
  refine Finset.sum_le_sum fun j _ => le_trans ?_
    (setIntegral_mono_on (f:=fun _ => p j) (integrableOn_const (by simp))
      (hg.mono_set (sub j)) measurableSet_Ioc (fun x hx => h _ x hx.1 hx.2))
  rw [setIntegral_const, Real.volume_real_Ioc, add_div, add_sub_cancel_left,
    max_eq_left (by positivity), smul_eq_mul,one_div,inv_mul_eq_div]

def raw (a D : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  -D*a*x + f x

def pool (a D : ℝ) (f : ℝ → ℝ) (r t d : ℝ) :=
  ∑ j : Segment (r*t), Real.exp (raw a D f (j.val/t) / d)


variable {ι : Type*} {l : Filter ι} {t d : ι → ℝ} {r ε : ℝ}


lemma mist_sum (h : MistOK a f D) (hr : 0 ≤ r) (hε : 0 < ε)
    (ht : Tendsto t l atTop) (hd : Tendsto d l (𝓝 D)) :
    ∀ᶠ i in l, a * pool a D f r (t i) (d i) / t i ≤ Real.exp ε * mean a f D := by
  obtain ⟨ha,hD,hf,hg⟩ := h
  have hs : Set.Icc (D/2) (D+1) ∈ 𝓝 D :=
    Icc_mem_nhds (half_lt_self hD) (lt_add_one _)
  have cf : ContinuousOn (fun z : ℝ × ℝ => raw a D f z.1 / z.2)
      (Set.Icc 0 (r+1) ×ˢ Set.Icc (D/2) (D+1)) := by
    refine ContinuousOn.div ?_ continuousOn_snd
      (fun _ hx => ((half_pos hD).trans_le hx.2.1).ne')
    exact ((continuousOn_const.mul continuousOn_fst).add
      (hf.comp continuousOn_fst (fun _ hx => hx.1.1)))
  obtain ⟨δ,hδ,u⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous cf) ε hε
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ((tendsto_const_nhds (x:=1)).div_atTop ht).eventually_lt_const hδ, hd.eventually hs,
    Metric.tendsto_nhds.mp hd δ hδ] with i ht hit hd hdi
  rw [mean, ← integral_const_mul, pool, Finset.mul_sum, Finset.sum_div]
  refine stair_sum (by positivity) (hg.const_mul _) (fun _ => by unfold mist; positivity) _ ?_
  intro j x lo hi
  rw [add_div] at hi
  have j0 : 0 ≤ j.val / t i := by positivity
  have j1 : j.val / t i ≤ r := (div_le_iff₀ (by positivity)).mpr (seg_le (by positivity) j)
  have x1 := hi.trans (add_le_add j1 ((one_div_le_one_div_of_le zero_lt_one ht).trans_eq (one_div_one)))
  have b := u (j.val/t i,d i) ⟨⟨j0,lo.le.trans x1⟩,hd⟩
    (x,D) ⟨⟨j0.trans lo.le,x1⟩,mem_of_mem_nhds hs⟩
    (by rw [Prod.dist_eq]; exact max_lt (Real.dist_eq .. ▸ abs_lt.mpr (by dsimp; constructor <;> linarith)) hdi)
  dsimp at b
  rw [mist,mul_left_comm (Real.exp ε), ← Real.exp_add,
    show -a*x + D⁻¹*f x = raw a D f x / D by unfold raw; field_simp]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (sub_le_iff_le_add.mp (le_trans (le_abs_self _) b.le))) ha.le

def span (a t : ℝ) := Real.log t - Real.log a


lemma mist_log (h : MistOK a f D) (hr : 0 ≤ r) (hε : 0 < ε)
    (ht : Tendsto t l atTop) (hd : Tendsto d l (𝓝 D))
    (hw : Tendsto (fun i => (d i - D) * Real.log (t i)) l (𝓝 0)) :
    ∀ᶠ i in l, d i * Real.log (pool a D f r (t i) (d i)) ≤
      D * span a (t i) + shift a f D + ε := by
  let s c := Real.exp c * mean a f D - 1
  have hs : Continuous s := by unfold s; fun_prop
  have le : D * s 0 < shift a f D + ε := by simpa [s,shift]
  obtain ⟨c,hc,hc'⟩ := ((show ∀ᶠ c in 𝓝[>] (0:ℝ), 0 < c from self_mem_nhdsWithin).and
    (((hs.tendsto 0).const_mul D).mono_left nhdsWithin_le_nhds |>.eventually_lt_const le)).exists
  have l := (hd.mul_const (s c)).add (hw.sub ((hd.sub_const D).mul_const (Real.log a)))
  rw [sub_self,zero_mul,sub_zero,add_zero] at l
  filter_upwards [l.eventually_lt_const hc', mist_sum h hr hc ht hd, hd.eventually_const_lt h.2.1,
    ht.eventually (eventually_gt_atTop 0)] with i hi sum pos ht
  have ha := h.1
  have hp : 0 < pool a D f r (t i) (d i) := by unfold pool; positivity
  have hb := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha hp) ht)
  rw [Real.log_div (by positivity) ht.ne',Real.log_mul ha.ne' hp.ne'] at hb
  unfold span
  dsimp [s] at hi
  linear_combination d i * hb + d i * sum + hi.le

lemma pool_zero (t d : ℝ) (hd' : 0 < d) :
    d * Real.log (pool a D f 0 t d) = f 0 := by
  unfold pool Segment
  rw [zero_mul,Nat.floor_zero]
  simp [raw]
  field_simp
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Car -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Leg rides -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Nominally constant-speed record leg. -/
structure Car (S : Scene) where
  site : ℝ → S.Site
  rate : ℝ
  step (x y) : Scene.Step (site x) (site y) |rate * (x-y)|

lemma car_exists {p q r : S.Site} {t} (h : Scene.Mix t p q r) :
    ∃ c : Car S, c.site 0 = p ∧ c.site 1 = q ∧ c.site t = r := by
  cases h with | apt a p q =>
  refine ⟨⟨fun x => a.site ((1-x) • p + x • q), dist p q, ?_⟩, by simp,by simp,rfl⟩
  intro x y
  convert Scene.Step.apt a _ _ using 1
  rw [abs_mul,abs_of_nonneg dist_nonneg,@dist_comm _ _ p q]
  simp only [dist_eq_norm]
  rw [show (1-x) • p + x • q - ((1-y) • p + y • q) = (x-y) • (q-p) by module,
    norm_smul,Real.norm_eq_abs,mul_comm]


namespace Truss

structure Train (T : Truss K α) (S : Scene) where
  car : T.R → Car S
  plus : T.I → ℝ
  minus : T.I → ℝ
  v : T.I → ℝ
  w : T.I → ℝ

variable {T : Truss K α}

namespace Train
variable (c : T.Train S)

def plusAt (t : ℝ) (i) := c.plus i + c.v i * t

def minusAt (t : ℝ) (i) := c.minus i - c.w i * t

def speed : T.Leg → ℝ := Sum.elim (fun r => (c.car r).rate) (Sum.elim c.v c.w)


def park (t : T.Leg → ℝ) : T.Pos S where
  point r := (c.car r).site (t (.inl r))
  plus i := c.plusAt (t (.inr (.inl i))) i
  minus i := c.minusAt (t (.inr (.inr i))) i

def ride (t : ℝ) : T.Pos S := c.park (fun _ => t)

def site (d : T.Leg) (t : ℝ) := seat (c.ride t) d

lemma seat_park (t) :
    seat (c.park t) = fun d => c.site d (t d) := by funext d; rcases d with _|_|_ <;> rfl


lemma lift {t} {p q r : T.Pos S} (h : Lerp t p q r) :
    ∃ c : T.Train S, c.ride 0 = p ∧ c.ride 1 = q ∧ c.ride t = r := by
  choose car h₀ h₁ ht using fun d => car_exists (h.point d)
  let c : T.Train S := ⟨car,p.plus,p.minus,fun i => q.plus i - p.plus i,
    fun i => p.minus i - q.minus i⟩
  refine ⟨c, Pos.ext (funext h₀) ?_ ?_,Pos.ext (funext h₁) ?_ ?_,Pos.ext (funext ht) ?_ ?_⟩
  all_goals funext i; simp [ride,park,c,plusAt,minusAt,h.plus,h.minus]; try ring


lemma interior_ride (hx : Interior (showAt (c.ride 0))) (hy : Interior (showAt (c.ride 1)))
    {t} (ht : t ∈ Set.Icc 0 1) : Interior (showAt (c.ride t)) := by
  simp only [Interior,sep_iff,strict_iff,ride,park,plusAt,minusAt] at *
  refine ⟨hx.1,fun i => ?_⟩
  rcases ht.1.eq_or_lt with e|e
  · rw [← e]; exact hx.2 i
  have := sub_nonneg.mpr ht.2
  linear_combination (1-t) * (hx.2 i) + t * (hy.2 i)


/-- Local setting for interpolation. -/
structure Track (U : Set ℝ) : Prop where
  convex : Convex ℝ U
  valid {t} (h : ∀ d, t d ∈ U) : (showAt (c.park t)).Valid

lemma track_nhds {t} (ht : Interior (showAt (c.ride t))) :
    ∃ U, IsOpen U ∧ t ∈ U ∧ c.Track U := by
  have h : ∀ᶠ z : ℝ × ℝ in 𝓝 (t,t), ∀ i, c.minusAt z.1 i ≤ c.plusAt z.2 i := by
    rw [eventually_all]
    intro i
    exact (Filter.Tendsto.eventually_lt
      (show ContinuousAt (fun z : ℝ × ℝ => c.minusAt z.1 i) (t,t) by unfold minusAt; fun_prop)
      (show ContinuousAt (fun z : ℝ × ℝ => c.plusAt z.2 i) (t,t) by unfold plusAt; fun_prop)
      ((strict_iff _).mp ht.2 i)).mono (fun _ hz => hz.le)

  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨_,Metric.isOpen_ball,Metric.mem_ball_self hr,convex_ball _ _,?_⟩
  intro u hu
  refine ⟨(sep_iff _).mpr ((sep_iff _).mp ht.1),(good_iff _).mpr (fun i => ?_)⟩
  exact sub (show (u (.inr (.inr i)),u (.inr (.inl i))) ∈ Metric.ball (t,t) r by
    rw [Metric.mem_ball,Prod.dist_eq]
    exact max_lt (hu _) (hu _)) i


lemma faster (d : T.I ⊕ T.I) (x y : ℝ) :
    ∃ u v, c.site (.inr d) x = S.core u ∧ c.site (.inr d) y = S.core v ∧
      dist u v = |c.speed (.inr d) * (x-y)| := by
  cases d
  · refine ⟨_,_,rfl,rfl,?_⟩
    simp [ride,park,speed,plusAt,Real.dist_eq,mul_sub]
  · refine ⟨_,_,rfl,rfl,?_⟩
    rw [dist_comm]
    simp [ride,park,speed,minusAt,Real.dist_eq,mul_sub]

    congr 1; ring
end Train
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Loss -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Recovery losses -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


def burden (b : Band) (M r s : ℝ) :=
  s * (M * b.a + b.b) + r

def loss (b : Band) (M r s : ℝ) :=
  2*s * Real.log (burden b M r s / (s * (b.a+b.b)))

variable {M r s : ℝ} (b : Band)

lemma burden_pos (h : 0 ≤ M) (hr : 0 ≤ r) (hs : 0 < s) :
    0 < burden b M r s := add_pos_of_pos_of_nonneg (mul_pos hs
    (add_pos_of_nonneg_of_pos (mul_nonneg h b.pos.le) b.pos')) hr

@[simp] lemma loss_zero : loss b M r 0 = 0 := by simp [loss]

lemma loss_unit : loss b M 0 s =
    2*s * Real.log ((M*b.a+b.b)/(b.a+b.b)) := by
  by_cases hs : s = 0
  · simp [hs]
  rw [loss,burden,add_zero,mul_div_mul_left _ _ hs]


lemma loss_contact :
    Tendsto (loss b M r) (𝓝 0) (𝓝 0) := by
  by_cases hr : r = 0
  · simp only [hr,show loss b M 0 = _ from funext (fun _ => loss_unit b)]
    simpa using (continuous_id'.tendsto (0:ℝ) |>.const_mul 2).mul_const
      (Real.log ((M*b.a+b.b)/(b.a+b.b)))
  let c := b.a+b.b
  have hc : c ≠ 0 := (add_pos b.pos b.pos').ne'
  have f : Tendsto (burden b M r) (𝓝 0) (𝓝 r) := by
    simpa [burden] using (show Continuous (burden b M r) by unfold burden; fun_prop).tendsto 0
  have h := (((continuous_id'.tendsto (0:ℝ)).mul ((f.log hr).sub_const (Real.log c))).sub
    (Real.continuous_mul_log.tendsto 0)).const_mul 2
  rw [zero_mul,zero_mul,sub_self,mul_zero] at h
  refine h.congr' ?_
  filter_upwards [f.eventually_ne hr] with x hx
  by_cases he : x = 0
  · simp [he]
  rw [loss, Real.log_div hx (mul_ne_zero he hc), Real.log_mul he hc]
  unfold c; ring

lemma loss_id (h : 0 ≤ M) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    2*s * Real.log (reach b) - 2*s * Real.log (2*s / burden b M r s)
      = loss b M r s := by
  rcases hs.eq_or_lt with e|e
  · simp [← e]
  rw [← mul_sub,← Real.log_div (reach_pos b).ne' (div_pos (mul_pos zero_lt_two e)
      (burden_pos b h hr e)).ne',reach,loss]
  congr 2
  field_simp
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
