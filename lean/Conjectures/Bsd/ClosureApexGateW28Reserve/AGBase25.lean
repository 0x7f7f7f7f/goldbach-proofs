import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase17
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase16
import Conjectures.Bsd.ClosureOaiPort02.OAI_Algebra_Order_MultiplicationBounds
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase15
import Mathlib.Analysis.Convex.Continuous
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase24
import Conjectures.Bsd.ClosureApexGateW28Reserve.AGBase22

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/- OAI_NumberTheory_RankCircuits_Aero_Rise -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Thermal limits of rent increments -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)

section
variable {X : Type}

def pads (A : Book X) := A.pairs.image Pair.site
@[simp] lemma pads_sites (A : Book X) : (pads A : Set X) = A.sites := by simp [pads,Book.sites]

lemma sites_subset {A B : Book X} (h : A.Fits B) : A.sites ⊆ B.sites := by
  rintro x ⟨p,hp,rfl⟩
  obtain ⟨q,hq,hf⟩ := h p hp
  exact ⟨q,hq,hf.1.symm⟩

variable [NormedAddCommGroup X] [InnerProductSpace ℝ X]

def glow (A : Book X) (p : Pair X) (k : X) :=
  max 0 (p.profile k - A.profile k)

lemma glow_eq (A : Book X) (p : Pair X) :
    glow A p = gain A.row (A.pairs ∪ {p}) - gain A.row A.pairs := by
  funext k
  rw [Pi.sub_apply,gain_eq,gain_eq]
  simp [glow,Book.profile,row_mem]

  rw [Finset.sup'_insert A.pairs_nonempty]
  grind

lemma glow_bounded {A : Book X} {p : Pair X} (h : p.site ∈ A.sites) :
    ∃ M, ∀ k, |glow A p k| ≤ M := by
  obtain ⟨q,hq,e⟩ := h
  refine ⟨max 0 (p.score-q.score), fun k => ?_⟩
  rw [glow,abs_of_nonneg (le_max_left ..)]
  have : q.profile k ≤ A.profile k := Finset.le_sup' (fun p => p.profile k) hq
  rw [Pair.profile,e] at this
  rw [Pair.profile]
  exact max_le_max le_rfl (by linarith)

lemma glow_sub {A B : Book X} (hf : A.Fits B) (p : Pair X) (k : X) :
    glow A p k - glow B p k = max 0 (min (B.profile k) (p.profile k) - A.profile k) := by
  have : A.profile k ≤ B.profile k := by
    refine Finset.sup'_le _ _ fun a ha => ?_
    obtain ⟨b,hb,h⟩ := hf a ha
    refine le_trans ?_ (Finset.le_sup' (fun p => p.profile k) hb)
    dsimp only [Pair.profile]
    rw [h.1]
    exact add_le_add h.2 le_rfl
  unfold glow
  grind

end

variable (r : d.Rep S) (F : Frame S)

/-- Width increment when adding a tap. -/
def rim (A : Book F.M) (p : Pair F.M) :=
  i.price.width ((insert p.site (pads A)).image F.site) - i.price.width ((pads A).image F.site)

def up (A : Book F.M) (p : Pair F.M) (T : ℝ) :=
  thermal (d.price i) F.site T A.row (A.pairs ∪ {p}) -
    thermal (d.price i) F.site T A.row A.pairs

lemma rise_map (A : Book F.M) (p : Pair F.M) :
    d.rise i (A.map F.site) (p.map F.site) = d.up i F A p i.t := by
  simp [rise,rentUp,rent,up,thermal,pairs_map,Finset.image_image]
  rfl

variable {A : Book F.M} {p : Pair F.M}

lemma rise_echo (hl : p.score < A.row.score) :
    (d.air r F.apt).Echo (fun i => d.up i F A p) (fun i => d.rim i F A p) (glow A p) := by
  have h := ((d.air r F.apt).echo (doubling _ _) (cozy_more hl)).sub
    ((d.air r F.apt).echo (doubling _ _) (cozy A))
  have e : sites A.row A.pairs = pads A := by simp [sites,pads,row_mem]
  have e' : sites A.row (A.pairs ∪ {p}) = insert p.site (pads A) := by
    ext; simp [sites,pads,row_mem]
  rw [e',e] at h
  rw [glow_eq]
  exact h

lemma rim_eq_zero (h : p.site ∈ A.sites) : d.rim i F A p = 0 := by
  rw [← pads_sites] at h
  rw [rim, Finset.insert_eq_of_mem h, sub_self]


lemma rise_limit (h : TapGood F A p) :
    Tendsto (fun i => d.rise i (A.map F.site) (p.map F.site)) r.f (𝓝 (tapBill F A p)) := by
  simp_rw [rise_map]
  exact ((d.rise_echo r F h.low).hot (glow_bounded h.site)
    (.of_forall fun i => d.rim_eq_zero i F h.site) (high r)).2

lemma rim_split {s : Split F.M} (h : SplitGood F A s) :
    ∀ᶠ i in r.f, d.rim i F A s.lo = d.rim i F s.B s.lo := by
  rcases h.sites with h₁ | h₂ | ⟨a,b,c,hab,hbc,hA,hB,hp⟩
  · exact .of_forall fun i => by
      rw [d.rim_eq_zero i F h₁,d.rim_eq_zero i F (sites_subset h.fits h₁)]
  · have e : pads s.B = pads A := Finset.coe_injective (by simpa)
    exact .of_forall fun i => by rw [rim,rim,e]
  have e : pads A = {Scene.xy b 0} := Finset.coe_injective (by simpa)
  have e' : pads s.B = {Scene.xy b 0,Scene.xy a 0} := Finset.coe_injective (by simpa)
  filter_upwards [exact_core r b b, exact_core r c b, exact_core r b c, exact_core r c a, exact_core r b a]
    with i h₀ h₁ h₂ h₃ h₄
  rw [rim,rim,e,e',hp]
  simp only [Finset.image_insert,Finset.image_singleton,Frame.site,Scene.Apt.site_xy_zero]

  have hi := i.price.width_insert {S.core b,S.core a} (Finset.mem_insert_self ..) (S.core c)
  have lo := i.price.width_mono (by simp : {S.core c,S.core a} ⊆ ({S.core c,S.core b,S.core a} : Finset _))
  simp [QPrice.dist,Real.dist_eq,abs_of_pos (sub_pos.mpr hab),
    abs_of_pos (sub_pos.mpr hbc),abs_of_neg (sub_neg.mpr hbc),
    abs_of_pos (sub_pos.mpr (hab.trans hbc))] at hi h₀ h₁ h₂ h₃ h₄
  linarith

lemma rise_split_limit {s : Split F.M} (h : SplitGood F A s) :
    Tendsto (fun i =>
      d.rise i (A.map F.site) (s.lo.map F.site) -
      d.rise i (s.B.map F.site) (s.lo.map F.site)) r.f (𝓝 (splitBill F A s)) := by
  have H := (d.rise_echo r F h.low).sub (d.rise_echo r F s.strict)
  rw [show glow A s.lo - glow s.B s.lo = _ from funext (glow_sub h.fits s.lo)] at H
  simp_rw [rise_map]
  refine (H.hot ?_ ?_ (high r)).2
  · obtain ⟨C,hC⟩ := h.bounded
    exact ⟨max 0 C, fun k => by rw [abs_of_nonneg (le_max_left ..)]; exact max_le_max le_rfl (hC k)⟩
  · exact (d.rim_split r F h).mono (fun i hi => sub_eq_zero.mpr hi)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Bias -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Script drift and format -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


lemma drift_affine (t : ℝ) (b : Band) (m : ℝ) (o : Pick n) :
    drift t b m o = units o * Real.log t + drift 1 b m o := by
  simp [drift]
  ring

lemma batch_drift (b : Band) {m d} (hd : 0 ≤ d) (o : Pick n)
    (he : o = none → d = 0) :
    ∃ C, ∀ t, 1 ≤ t → mass (Batch n (d*t)) ≤ C + drift t b m o := by
  cases o
  · rw [he rfl]
    exact ⟨0,fun t _ => by simp [mass,drift,tick,cutP,cutM,units]⟩
  rename_i j
  refine ⟨n * Real.log (d+1) - drift 1 b m (some j),fun t ht => (mass_batch hd ht).trans ?_⟩
  rw [drift_affine t]
  simp only [units,Option.elim]
  linarith


lemma mass_layout {J X : Type} [Fintype J] [Finite X] [Nonempty X] (L : Layout J X) :
    mass X ≤ ∑ j, mass (L.Leg j) := by
  rw [← mass_pi]
  exact mass_inj ⟨fun x j => L.coord j x, fun _ _ e => L.separate (fun j =>
    (L.coord_eq_iff ..).mp (congrFun e j))⟩

namespace Truss

instance [Nonempty α] {T : Truss K α} (s : Script T n) : Nonempty s.X :=
  ⟨T.tag (Classical.arbitrary _),0⟩

structure Election (T : Truss K α) (n : ℕ) where
  M : Mesh
  o : T.I → Pick n

namespace Election
variable {T : Truss K α} (e : Election T n)

def script (t : ℝ) : Script T n := ⟨e.M,e.o,t⟩
def gap (i) := e.M.span (T.band i) (T.read i)

/-- Debit gradient per unit *outward* displacement. -/
def grade (t : ℝ) : T.Leg → ℝ :=
  Sum.elim (fun _ => 0) (fun i =>
    let j := Sum.elim id id i
    drift t (T.band j) (e.gap j) (e.o j))

lemma grade_affine (d : T.Leg) : ∃ k, ∀ t, e.grade t d = k * Real.log t + e.grade 1 d := by
  cases d
  · exact ⟨0,by simp [grade]⟩
  · exact ⟨_,fun t => drift_affine ..⟩

variable [Finite α] [Nonempty α]

lemma leg_record (t : ℝ) (r : T.R) :
    mass ((e.script t).layout.Leg (.inl r)) ≤ mass (Leaf r n) :=
  Geo.leg_vol_le _ _ (fun x => x.1 r) (by simp [Script.layout,pair])


lemma leg_grade (d : T.Leg) :
    ∃ C, ∀ t, 1 ≤ t → mass ((e.script t).layout.Leg d) ≤ C + e.grade t d := by
  rcases d with r | i | i
  · exact ⟨_,fun _ _ => by rw [show e.grade _ _ = 0 from rfl,add_zero]; exact e.leg_record ..⟩
  · obtain ⟨C,hC⟩ := batch_drift (m:=e.gap i) (T.band i)
      (cutP_nn (e.M.span_pos (T.band i) (T.read i)).le (e.o i)) (e.o i)
      (by intro h; rw [h]; rfl)
    exact ⟨C,fun t ht => le_trans (Geo.leg_vol_le _ _ (fun x => (x.2 i).1)
      (by simp [Script.layout,pair])) (hC t ht)⟩
  · obtain ⟨C,hC⟩ := batch_drift (m:=e.gap i) (T.band i)
      (cutM_nn (e.M.span_pos (T.band i) (T.read i)).le (e.o i)) (e.o i)
      (by intro h; rw [h]; rfl)
    exact ⟨C,fun t ht => le_trans (Geo.leg_vol_le _ _ (fun x => (x.2 i).2)
      (by simp [Script.layout,pair])) (hC t ht)⟩


lemma format : ∃ C, ∀ᶠ t : ℕ in atTop,
    mass (e.script t).X ≤ C * Real.log t := by
  choose k hk using e.grade_affine
  choose C hC using e.leg_grade
  refine ⟨∑ d, (k d + |C d + e.grade 1 d|), ?_⟩
  filter_upwards [eventually_ge_atTop 1, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop 1)] with t ht hh
  change 1 ≤ Real.log (t:ℝ) at hh
  refine (mass_layout (e.script t).layout).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun d _ => (hC d _ (by exact_mod_cast ht)).trans ?_)
  rw [hk d,add_mul,add_left_comm]
  exact add_le_add le_rfl ((le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hh))
end Election
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Playbill -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # PF menu of script plays -/

section
noncomputable section


namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


variable [NumberField K] [Finite α]

def wind (f : α → 𝓞 K) :=
  (gust_exists (NormedField.toAbsoluteValue ℂ) (fun σ : Arch K => fun a => σ (f a))).choose

lemma wind_nn (f : α → 𝓞 K) : 0 ≤ wind f := (gust_exists ..).choose_spec.1

lemma wind_gust (f : α → 𝓞 K) (σ : Arch K) :
    Gust (NormedField.toAbsoluteValue ℂ) (fun a => σ (f a)) (wind f) :=
  (gust_exists _ (fun σ : Arch K => fun a => σ (f a))).choose_spec.2 σ

def Mesh.fees (M : Mesh) : Fees K where
  fee b f := wind f * M.span b f
  nonneg _ _ := mul_nonneg (wind_nn _) (M.span_pos ..).le

variable [Nonempty α]

namespace Truss
variable {T : Truss K α}

omit [NumberField K] in
lemma fees_show (p : T.Pos S) (f : Fees K) :
    f.total (showAt p) = ∑ i, f.fee (T.band i) (T.read i) := by
  simp [Fees.total,showAt]

  generalize (Finset.univ : Finset T.I) = s
  induction s using Finset.induction_on <;> simp [*]; rfl


lemma Script.bill (p : T.Pos S) (s : Script T n) (ht : 0 ≤ s.t)
    (h : T.Separates) (σ : Arch K) (x : s.X) :
    ‖σ (s.tensor x)‖ ≤ Real.exp (s.t * (s.M.fees.total (showAt p) * n)) := by
  rw [fees_show, Finset.sum_mul,Finset.mul_sum,Real.exp_sum]
  change ‖extend σ (s.entry x)‖ ≤ _
  rcases s.entry_cases h x with h | ⟨a,h⟩
  · rw [h,map_zero,norm_zero]; positivity
  rw [h,response,map_prod,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [map_brick]
  have hg : 0 ≤ s.gap i := (s.M.span_pos ..).le
  have hp : 0 ≤ s.plus i := cutP_nn hg _
  refine ((wind_gust (T.read i) σ).brick_le a (batch_le _ (mul_nonneg hp ht)) _).trans ?_
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cutP_le hg (s.o i)) ht)
    (wind_nn (T.read i))).trans ?_
  change _ ≤ s.t * (wind (T.read i) * s.gap i * n)
  exact le_of_eq (by ring)


def Election.card (e : Election T n) (hn : 0 < n) (p : T.Pos S)
    (hp : (showAt p).Valid) : PF.Card S K where
  D := T.Leg
  round t := (e.script t).round ((sep_iff p).mp hp.sep)
  site := seat p
  rate := (n : ℝ)⁻¹
  score t := - (e.script t).rent p / n
  bill := e.M.fees.total (showAt p)
  pos := by positivity
  nonneg := by rw [fees_show]; exact Finset.sum_nonneg (fun _ _ => Fees.nonneg ..)
  arch := .of_forall fun t σ x => by
    rw [div_inv_eq_mul]
    exact (e.script t).bill p (Nat.cast_nonneg t) ((sep_iff p).mp hp.sep) _ _
  format := e.format
  leg d hd := by
    rcases d with r | i | i
    · exact ⟨_,.of_forall fun t => e.leg_record t r⟩
    · exact (hd ⟨_,rfl⟩).elim
    · exact (hd ⟨_,rfl⟩).elim
  upper := by
    intro L _ σ v na k h P
    have hk : 0 ≤ k := by cases h <;> positivity
    obtain ⟨C,hC⟩ := boxes_bound P σ e.M hk n hp.good
    refine ⟨C / n, hC.mono fun i hi => ?_⟩
    have h' := hi _ ((e.script i.t).act_mem ..)
    rw [Script.cost_act _ ((sep_iff p).mp hp.sep),EReal.coe_le_coe_iff] at h'
    rw [← div_eq_inv_mul,← add_div,add_comm,← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)


def menu (M : Mesh) (hn : 0 < n) (p : T.Pos S) (hp : (showAt p).Valid) : PF.Menu S K where
  I := T.I → Pick n
  floor := 0
  card o := (Election.mk M o).card hn p hp


variable (M : Mesh) (hn : 0 < n) (p : T.Pos S) (hp : (showAt p).Valid)
variable (σ : K →+* L) {v : AbsoluteValue L ℝ} {na : Bool} {k} (i : PF.State S v na k)


def Script.cashOut (s : Script T n) : ℝ :=
  i.price.real (s.layout.map (seat p)) (σ ∘ s.tensor)

lemma play_face (o : T.I → Pick n) :
    ((menu M hn p hp).card o).play σ i =
      ((Script.mk M o i.t).cashOut p σ i - (Script.mk M o i.t).rent p) / n := by
  rw [sub_eq_add_neg,add_comm,add_div,div_eq_inv_mul _ _]
  -- possibly first div
  simp only [menu, Election.card,Election.script,Script.round,Script.cashOut,PF.Card.play,
    PF.Round.cost,div_eq_inv_mul]



private lemma transfer_max {I J : Type*} (play : I → ℝ) (offer : I → J)
    {s : Set J} {value : J → EReal} {n a : ℝ} (hn : 0 < n)
    (ha : IsGreatest (value '' s) ↑(n * a))
    (hs : s = Set.range offer)
    (he : ∀ i, value (offer i) = ↑(n * play i)) :
    IsGreatest (Set.range play) a := by
  subst s
  constructor
  · obtain ⟨_,⟨i,rfl⟩,h⟩ := ha.1
    exact ⟨i,mul_left_cancel₀ hn.ne' (EReal.coe_eq_coe_iff.mp ((he i).symm.trans h))⟩
  rintro _ ⟨i,rfl⟩
  exact le_of_mul_le_mul_left (EReal.coe_le_coe_iff.mp ((he i).ge.trans
    (ha.2 ⟨_,⟨i,rfl⟩,rfl⟩))) hn

lemma play_max (m : Market S.Site L)
    (he : ∀ {X} [Finite X] (l : Layout S.Site X) f, m.q.real l f = i.price.real l f) :
    IsGreatest (Set.range fun o => ((menu M hn p hp).card o).play σ i)
      (peak m σ M n i.t (showAt p)) := by
  have hn' : (0:ℝ) < n := by positivity
  refine transfer_max (I:=T.I → Pick n) _ (fun o => (Script.mk M o i.t).act m σ p)
    hn' (peak_max (P:=m) (σ:=σ) (M:=M) (t:=i.t) hn hp.sep) (acts ..) (fun o => ?_)
  rw [play_face,mul_div_cancel₀ _ hn'.ne',Script.cost_act _ ((sep_iff p).mp hp.sep), he,Script.cashOut]


lemma play_peak (m : Market S.Site L)
    (he : ∀ {X} [Finite X] (l : Layout S.Site X) f, m.q.real l f = i.price.real l f) :
    (menu M hn p hp).play σ i = peak m σ M n i.t (showAt p) := by
  have h := play_max M hn p hp σ i m he
  apply le_antisymm
  · exact PF.Menu.play_le _ _ _ (peak_nn hn hp.sep) (fun _ => h.2 (Set.mem_range_self _))
  obtain ⟨o,g⟩ := h.1
  rw [←g]
  exact PF.Menu.card_le ..


lemma play_pay_le :
    ((menu M hn p hp).pay 1).play σ i ≤ (menu M hn p hp).play σ i +
      M.fees.total (showAt p) := by
  apply PF.Menu.play_le
  · exact (PF.Menu.floor_le (menu M hn p hp) σ i).trans (le_add_of_nonneg_right
      (((menu M hn p hp).card (fun _ => none)).nonneg))
  intro o
  refine le_trans ?_ (add_le_add (PF.Menu.card_le (menu M hn p hp) _ _ o) le_rfl)
  simp only [menu,Election.card]
  simp [PF.Menu.pay,PF.Card.pay,PF.Card.play,add_right_comm]


lemma play_scale_card {r : ℝ} (hr : 0 < r) (hp' : (showAt (magnify p r)).Valid)
    (o : T.I → Pick n) :
    ((menu M hn (magnify p r) hp').card o).play σ i =
      r * (((menu M hn p hp).scale r hr).card o).play σ i := by
  simp only [PF.Menu.scale,PF.Card.play,PF.Card.scale,menu,Election.card,
    Script.rent_magnify,seat_magnify p hr.le]
  rw [mul_add, mul_div_assoc',mul_neg, ← mul_assoc r (_/_), mul_div_cancel₀ _ hr.ne']


set_option maxHeartbeats 400000 in
lemma play_scale {r : ℝ} (hr : 0 < r) (hp' : (showAt (magnify p r)).Valid) :
    (menu M hn (magnify p r) hp').play σ i =
      r * ((menu M hn p hp).scale r hr).play σ i := by
  apply le_antisymm
  · apply PF.Menu.play_le
    · exact mul_nonneg hr.le (((menu M hn p hp).scale r hr).floor_le σ i)
    intro o
    refine (play_scale_card M hn p hp σ i hr hp' o).le.trans ?_
    exact mul_le_mul_of_nonneg_left (PF.Menu.card_le ((menu M hn p hp).scale r hr) σ i o) hr.le
  rw [← le_div_iff₀' hr]
  apply PF.Menu.play_le
  · exact div_nonneg ((menu M hn _ hp').floor_le σ i) hr.le
  intro o
  rw [le_div_iff₀' hr]
  refine (play_scale_card M hn p hp σ i hr hp' o).ge.trans ?_
  exact PF.Menu.card_le (menu M hn (magnify p r) hp') σ i o
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Ticket -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # A ticket per mesh stage -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


open PF
variable [Finite α] {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ}


/-- Peak at state. -/
def play (σ : K →+* L) (M : Mesh) (n : ℕ) (x : Config S K α) (i : State S v na k) :=
  peak (plain i.price) σ M n i.t x

/-- Machine average. -/
def ticket (m : Mean (Rep S v na k)) (σ : K →+* L) (M : Mesh) (n : ℕ) (x : Config S K α) :=
  rate m (play σ M n x)


open Truss
variable [NumberField K] [Nonempty α] (m : Mean (Rep S v na k)) {σ : K →+* L}
  (hσ : Mode σ v na k) (M : Mesh) (hn : 0 < n) {x : Config S K α}


include hσ in
lemma ticket_menu {T : Truss K α} (p : T.Pos S) (hp : (showAt p).Valid) :
    ticket m σ M n (showAt p) = m.avg ((menu M hn p hp).eval σ) :=
  ((menu_quote m hσ _).congr
    (fun i => play_peak M hn p hp σ i (plain i.price) (fun _ _ => rfl))).rate


include hσ hn in
lemma play_quote (hx : x.Valid) : Quote m (play σ M n x) (ticket m σ M n x) := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu m hσ M hn p hx]
  exact (menu_quote m hσ _).congr fun i =>
    play_peak M hn p hx σ i (plain i.price) (fun _ _ => rfl)


include hn in
lemma Inner.peak_quote (d : Inner K L) (m : Mean (d.Rep S)) (hx : x.Valid) :
    Quote m (fun i => peak (d.market i) d.σ M n i.t x) (ticket m d.σ M n x) := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu m d.mode M hn p hx]
  exact (menu_quote m d.mode _).congr fun i =>
    play_peak M hn p hx d.σ i (d.market i) (fun _ _ => rfl)

section

include hσ hn

lemma ticket_nn (hx : x.Valid) : 0 ≤ ticket m σ M n x :=
  (quote_const ..).le (play_quote m hσ M hn hx) (fun _ => peak_nn hn hx.sep)

lemma ticket_mono (hx : x.Valid) {y : Config S K α} (hy : y.Good) :
    ticket m σ M n x ≤ ticket m σ M n (x+y) :=
  (play_quote m hσ M hn hx).le (play_quote m hσ M hn (hx.add hy))
    (fun _ => peak_mono hn hx.sep _)

lemma ticket_free (hx : x.Valid) {p : S.Site} {f : α → β} (h : x.Holds p f) :
    ticket m σ M n (x + record p f) = ticket m σ M n x :=
  (play_quote m hσ M hn hx.record).eq (play_quote m hσ M hn hx)
    (fun _ => peak_free hn hx.sep h)


lemma ticket_move {p q : S.Site} {d : ℝ} (h : Scene.Step p q d)
    {f : α → β} (hx : (x + record p f).Valid) :
    ticket m σ M n (x + record q f) ≤ ticket m σ M n (x + record p f) + d * rangeLog f :=
  (play_quote m hσ M hn ((valid_move_record q).mp hx)).le
    ((play_quote m hσ M hn hx).add ((step_quote m h).mul_const _)) (fun _ => peak_move hn hx.sep)


variable [Finite β] [Nonempty β]

lemma ticket_pull (hx : x.Valid) (e : β ≃ α) :
    ticket m σ M n (pull e x) = ticket m σ M n x :=
  (play_quote m hσ M hn (hx.pull e.injective)).eq (play_quote m hσ M hn hx) (fun _ => peak_pull x e)

lemma ticket_prod (hx : x.Valid) {y : Config S K β} (hy : y.Valid) :
    ticket m σ M n (x.prod y) = ticket m σ M n x + ticket m σ M n y :=
  (play_quote m hσ M hn (hx.prod hy)).eq
    ((play_quote m hσ M hn hx).add (play_quote m hσ M hn hy)) (fun _ => peak_prod hn hx hy)

end

variable (F : Formula S K)

include hn

lemma ticket_fin (hx : x.Valid) (v : FinPlace K) :
    ticket (F.hot v) v.2 M n x ≤ ticket F.cold F.σ₀ M n x := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu _ (.fin v.2 1 zero_lt_one) M hn p hx,
      ticket_menu _ (.cold F.σ₀) M hn p hx]
  exact F.fin _ v


lemma ticket_arch (hx : x.Valid) (σ : Arch K) :
    ticket (F.warm σ) σ M n x ≤ ticket F.cold F.σ₀ M n x + M.fees.total x := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu _ (.arch σ 1 zero_lt_one) M hn p hx,
      ticket_menu _ (.cold F.σ₀) M hn p hx]
  refine (F.arch (menu M hn p hx) σ).trans ?_
  exact (menu_quote _ (.cold F.σ₀) _).le
    ((menu_quote _ (.cold F.σ₀) _).add (quote_const ..)) (fun _ => play_pay_le ..)


lemma ticket_scale (hx : x.Valid) {r : ℝ} (hr : 0 < r) :
    ticket F.cold F.σ₀ M n (Config.scale r x) = r * ticket F.cold F.σ₀ M n x := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  have hp' : (showAt (magnify p r)).Valid := by rw [show_magnify]; exact hx.scale hr.le
  rw [← show_magnify, ticket_menu _ (.cold F.σ₀) M hn _ hp', ticket_menu _ (.cold F.σ₀) M hn p hx]
  calc
    _ = r * F.toMeans.c ((menu M hn p hx).scale r hr) :=
        (menu_quote _ (.cold F.σ₀) _).eq ((menu_quote _ (.cold F.σ₀) _).const_mul r)
          (fun _ => play_scale ..)
    _ = _ := congrArg (r * ·) (F.scale ..)


lemma ticket_pf (hx : x.Valid) (s : Finset (FinPlace K)) :
    ∑ v ∈ s, (ticket F.cold F.σ₀ M n x - ticket (F.hot v) v.2 M n x) ≤
      ∑ σ, (ticket (F.warm σ) σ M n x - ticket F.cold F.σ₀ M n x) := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  simp_rw [ticket_menu F.cold (.cold F.σ₀) M hn p hx,
    fun v => ticket_menu (F.hot v) (.fin v.2 1 zero_lt_one) M hn p hx,
    fun σ => ticket_menu (F.warm σ) (.arch σ 1 zero_lt_one) M hn p hx]
  exact F.pf _ s
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Heat -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Warm fares -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

abbrev State (S : Scene) := PF.State S (NormedField.toAbsoluteValue ℂ) false 1

abbrev Rep (S : Scene) := PF.Rep S (NormedField.toAbsoluteValue ℂ) false 1

abbrev mk (i : State S) := plain i.price

variable (p : Rep S) (i : State S)


lemma pos : 0 < (i.t:ℝ) := by exact_mod_cast i.pos

lemma kn : 0 ≤ (mk i).k := one_div_nonneg.mpr (pos _).le


def glow (x : ℝ) : ℂ := Real.exp x

@[simp] lemma glow_zero : glow 0 = 1 := by simp [glow]

@[simp] lemma norm_glow (x) : ‖glow x‖ = Real.exp x := by
  rw [glow,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

lemma glow_mul (x y) : glow x * glow y = glow (x+y) := by
  rw [glow,glow,glow,Real.exp_add,Complex.ofReal_mul]


def tail (a D : ℝ) (f : ℝ → ℝ) (t : ℝ) (j : ℕ) :=
  glow (-D*a*j + t*f (j/t))

def tails (a D : ℝ) (f : ℝ → ℝ) (r t : ℝ) (j : Segment (r*t)) :=
  tail a D f t j.val

lemma log_glow (e) :
    scaleBot (mk i).k (logBot ((mk i).v (glow e))) = ↑(e / i.t) := by
  change scaleBot (1 / i.t) (logBot ‖glow e‖) = _
  rw [norm_glow,logBot,ite_eq_right (Real.exp_pos _).ne',Real.log_exp,scaleBot_coe]
  congr 1; ring


variable {a D r ε x y : ℝ} {f : ℝ → ℝ}


lemma fare_bill {u v : S.Site} {d c : ℝ} (hd : 0 < d)
    (h : (mk i).q.dist u v = d)
    (hb : d * Real.log (pool a D f r i.t d) ≤ c) :
    Fare (mk i) u v (tails a D f r i.t) c := by
  apply fare_soft
  rw [soft,h,ite_eq_right hd.ne']
  simp_rw [tails,tail,log_glow,scaleBot_coe,expBot_coe]
  have ht := pos i
  simp_rw [show ∀ x : ℝ,
    d⁻¹ * ((-D*a*x + i.t*f (x / i.t)) / i.t) = raw a D f (x / i.t) / d by
      intro; unfold raw; field_simp]
  rw [← pool]
  rw [logBot,ite_eq_right (by unfold pool; positivity),scaleBot_coe]
  exact WithBot.coe_le_coe.mpr hb

def charge (a D : ℝ) (f : ℝ → ℝ) (r t : ℝ) :=
  if r = 0 then f 0 else D * span a t + shift a f D

lemma fare_limit (h : MistOK a f D) (hr : 0 ≤ r) (hε : 0 < ε) (hD : dist x y = D) :
    ∀ᶠ i in p.f,
      Fare (mk i) (S.core x) (S.core y) (tails a D f r i.t) (charge a D f r i.t + ε) := by
  subst D
  have hd := p.good.step (.core x y)
  filter_upwards [hd.eventually_const_lt h.2.1,
    mist_log h hr hε (high p) hd (p.good.core_fast x y)] with i hi hm
  apply fare_bill i hi rfl
  unfold charge
  split
  · subst r
    rw [pool_zero _ _ hi]
    exact le_add_of_nonneg_right hε.le
  exact hm

section
variable {R : Type} {P : Market R L} {u v w u' v' : Ledger P α} {c d : ℝ}

def Pay (u : Ledger P α) (c : ℝ) (v : Ledger P α) : Prop :=
  u ≤ v + coin c

lemma Pay.le (h : Pay u c v) : u ≤ v + coin c := h

lemma Pay.budget (h : Pay u c v) (g : c ≤ d) : Pay u d v :=
  h.le.trans (add_le_add le_rfl (coin_mono g))

lemma Pay.sub (h : Pay u c v) (g : w ≤ u) : Pay w c v := g.trans h

lemma Pay.over (h : Pay u c v) (g : v ≤ w) : Pay u c w :=
  h.le.trans (add_le_add g le_rfl)

lemma Pay.trans (h : Pay u c v) (g : Pay v d w) : Pay u (c+d) w := by
  rw [Pay,add_comm c,map_add,← add_assoc]
  exact h.over g

lemma Pay.add (h : Pay u c v) (g : Pay u' d v') :
    Pay (u+u') (c+d) (v+v') := by
  rw [Pay,map_add,add_add_add_comm v v']
  exact add_le_add h g

lemma Pay.before (h : Pay u c v) (w) : Pay (w+u) c (w+v) := by
  rw [Pay,add_assoc]
  exact add_le_add le_rfl h

lemma Pay.after (h : Pay u c v) (w) : Pay (u+w) c (v+w) := by
  rw [add_comm, add_comm v]
  exact h.before w

lemma Pay.use (h : Pay u c v) (g : Hand w v) : Pay (w+u) c w :=
  g.pay h

lemma Pay.adjust (h : Pay u c v) (d) : Pay (u + coin d) (c+d) v := by
  rw [Pay,map_add,← add_assoc]
  exact add_le_add h le_rfl

lemma Pay.repeatBy (h : Pay u c v) (n : ℕ) :
    Pay (repeatBy (Fin n) u) (n*c) (repeatBy (Fin n) v) := by
  have := repeatBy_le (I:=Fin n) h.le
  simpa [Pay] using this

lemma pay_sum {I : Type} [Fintype I] {u v : I → Ledger P α} {c : I → ℝ}
    (h : ∀ j, Pay (u j) (c j) (v j)) :
    Pay (∑ j, u j) (∑ j, c j) (∑ j, v j) := by
  rw [Pay,map_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ => h j
end


/-- Sufficient local volume budget. -/
def Vent (X : Type) (u : α → β) (t ε : ℝ) : Prop :=
  (mass (Set.range u) + mass X) / t ≤ ε

lemma vent (X : ℝ → Type) (h : Tendsto (fun t => mass (X t) / t) atTop (𝓝 0))
    (u : α → β) (hε : 0 < ε) :
    ∀ᶠ i in p.f, Vent (X i.t) u i.t ε := by
  have g := ((tendsto_const_nhds (x:=mass (Set.range u))).div_atTop tendsto_id).add h
  rw [add_zero] at g
  filter_upwards [(g.comp (high p)).eventually_le_const hε] with i hi
  rw [Vent,add_div]; exact hi

abbrev Seat (r t : ℝ) := Segment (r*t)

abbrev Row (r t : ℝ) := Seat r t × Seat r t

lemma row_limit (hr : 0 ≤ r) :
    Tendsto (fun t => mass (Row r t) / t) atTop (𝓝 0) := by
  simpa [add_div] using (seg_limit hr).add (seg_limit hr)

lemma rows_limit {I : Type} [Fintype I] {r : I → ℝ} (hr : ∀ j, 0 ≤ r j) :
    Tendsto (fun t => mass (∀ j, Row (r j) t) / t) atTop (𝓝 0) := by
  simpa [Finset.sum_div] using tendsto_finsetSum Finset.univ fun j _ => row_limit (hr j)


lemma singleton (q : S.Site) :
    (mk i).q.width {q} = 1 / i.t :=
  i.price.width_singleton_arch (by change ‖(2:ℂ)‖ = _; norm_num) q


variable {i} [Finite α] [Nonempty α]

lemma Vent.post {X : Type} [Finite X] [Nonempty X] {u : α → β}
    (h : Vent X u i.t ε) (q : S.Site) (A : α → X → ℂ) {c : ℝ}
    (hu : ∀ x y, u x = u y → A x = A y)
    (hb : ∀ x j, ‖A x j‖ ≤ Real.exp (i.t*c)) :
    Pay (kiosk (mk i) q A) (c + ε) (stamp (mk i) q u) := by
  refine Pay.budget (kiosk_via (kn i) q A u hu hb) ?_
  rw [QPrice.dist_eq, Finset.pair_eq_singleton,singleton,one_div,inv_mul_eq_div]

  rw [show (mk i).k = 1 / i.t from rfl, one_div,inv_mul_cancel_left₀ (pos i).ne']
  exact add_le_add le_rfl h


lemma Vent.beam {u : α → β}
    (h : Vent (Row r i.t) u i.t ε) (q : S.Site)
    (A : α → Seat r i.t → Seat r i.t → ℂ) {c : ℝ}
    (hu : ∀ x y, u x = u y → A x = A y)
    (hb : ∀ x j k, ‖A x j k‖ ≤ Real.exp (i.t*c)) :
    Pay (beam (mk i) q q A) (c + ε) (stamp (mk i) q u) := by
  rw [beam_kiosk]
  exact h.post q _ (fun x y e => by rw [hu _ _ e]) (fun _ _ => hb ..)


lemma transfer (u : α → β) (hD : dist x y = D) (hε : 0 < ε) :
    ∀ᶠ i in p.f, Pay (stamp (mk i) (S.core y) u) (D * rangeLog u + ε)
      (stamp (mk i) (S.core x) u) := by
  subst D
  filter_upwards [((p.good.step (.core x y)).mul_const (rangeLog u)).eventually_le_const
    ((lt_add_iff_pos_right _).mpr hε)] with i h
  exact Pay.budget (stamp_move (P := mk i) (S.core x) (S.core y) u) h


lemma hub (hε : 0 < ε) :
    ∀ᶠ i in p.f, cost (stamp (mk i) 0 (@id α)) ≤ ε := by
  filter_upwards [((tendsto_const_nhds (x:=mass α)).div_atTop (high p)).eventually_le_const hε]
    with i h
  rw [cost_stamp,singleton,one_div,inv_mul_eq_div]
  exact EReal.coe_le_coe_iff.mpr h
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Dart -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Weighted requests -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

variable (p : Rep S) (i : State S) (σ : Arch K) (M : Mesh) {z : Sensor K α}

/-- Crossing a block in one step. -/
lemma cross {X Y : Type} [Finite X] [Finite Y]
    {L : Layout S.Site X} {N : Layout S.Site Y} {f : X → α → ℂ} {g : Y → α → ℂ} {c : ℝ}
    (h : Y ↪ X) (hl : N.Local L h)
    (u : Y → ℂ) (hp : (L.prod N).Pure (fun p => u p.2)) (hn : ∀ y, ‖u y‖ ≤ 1)
    (hg : ∀ y x, glow (c * i.t) * g y x = u y * f (h y) x) :
    post (mk i) N g + coin c ≤ post (mk i) L f := by
  have e : (mk i).q.val (.subsingle S.Site Unit) (fun _ => glow (c*i.t)) = c := by
    rw [QPrice.val_const,log_glow,mul_div_cancel_right₀ _ (pos i).ne']
  calc
    _ = post (mk i) N (fun y x => glow (c*i.t) * g y x) := by
      rw [add_comm, ← post_eq_coin _ e, post_add]
      exact post_eq (Equiv.punitProd _) (fun _ _ _ h => h.2) (fun _ => rfl)
    _ ≤ _ := ?_
  let := Fintype.ofFinite X
  refine post_forward _ ((Layout.pure_eq (L.local_fst N) (hl.comp (L.local_snd N))).mul hp) ?_ ?_ ?_
  · intro p
    split
    · rw [one_mul]; exact hn _
    · simp
  · simp
    grind
  · intro y
    ext; simp [hg,ite_smul,ite_apply]

def weightCell (x : ℂ) (b : Band) (s : ℝ) (j k : ℕ) :=
  cell x j k * glow (-s * (b.a*j + b.b*k))

lemma prod_weightCell (x : Fin n → ℂ) (b : Band) (s : ℝ) (j k : Fin n → ℕ) :
    ∏ l, weightCell (x l) b s (j l) (k l) =
      brick x j k * glow (-s * (b.a*weight j + b.b*weight k)) := by
  simp only [brick,weightCell,glow,weight,Finset.prod_mul_distrib,
    ← Complex.ofReal_prod, ← Real.exp_sum, ← Finset.mul_sum, Finset.sum_add_distrib]


def dart (z : Sensor K α) (r : ℝ) :=
  beam (mk i) (S.core z.plus) (S.core z.minus) (fun x (j k : Seat r i.t) =>
    weightCell (σ (z.read x)) z.band z.size j.val k.val)


def ward {m : ℝ} (s : ℝ) (j : Batch n m) :=
  glow (s * (weight j.val - m))

lemma ward_bound {m s : ℝ} (hm : 0 ≤ m) (hs : 0 ≤ s) (j : Batch n m) :
    ‖ward s j‖ ≤ 1 := by
  rw [ward, norm_glow,Real.exp_le_one_iff]
  exact mul_nonpos_of_nonneg_of_nonpos hs (sub_nonpos.mpr (batch_le j hm))

lemma packet_dart (hz : 0 ≤ z.size) {o : Pick n} {r : ℝ}
    (hp : cutP (M.step z) o ≤ r) (hm : cutM (M.step z) o ≤ r) :
    Pay (packet (mk i) σ M i.t z o) (-(units o * ideal i.t z))
      (repeatBy (Fin n) (dart i σ z r)) := by
  have ht := (pos i).le
  have a := mul_nonneg (cutP_nn (M.step_pos z).le o) ht
  have b := mul_nonneg (cutM_nn (M.step_pos z).le o) ht
  rw [Pay, ← coin_move,packet,wave,add_assoc,← map_add,debit_eq,neg_add_rev,add_assoc,neg_add_cancel, add_zero]
  simp only [dart,beam,repeatBy_apply,pre_post,post_sum]
  refine cross i (((readBatch ((max_eq_right a).le.trans (mul_le_mul_of_nonneg_right hp ht))).prodMap
      (readBatch ((max_eq_right b).le.trans (mul_le_mul_of_nonneg_right hm ht)))).trans
        (Equiv.arrowProdEquivProdArrow ..).symm.toEmbedding)
    ?_ (fun y => ward (z.size*z.band.a) y.1 * ward (z.size*z.band.b) y.2) ?_ ?_ ?_
  · intro _ _ _ h l
    exact ⟨fun e => by simp; rw [h.1 e],fun e => by simp; rw [h.2 e]⟩
  · exact Layout.Pure.mul (Layout.At.pure (fun _ _ h => by rw [h.2.1 rfl]))
      (Layout.At.pure (fun _ _ h => by rw [h.2.2 rfl]))
  · intro y
    rw [norm_mul]
    exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right (ward_bound a (mul_nonneg hz z.band.pos.le) _) (norm_nonneg _)
      (ward_bound b (mul_nonneg hz z.band.pos'.le) _)
  · intro y x
    rw [Finset.prod_apply]
    let f := (fun a => σ (z.read a)) ∘ x
    change _ * brick f _ _ = _ * ∏ l, weightCell (f l) z.band z.size (y.1.val l) (y.2.val l)
    rw [prod_weightCell,ward,ward,glow_mul,mul_comm,mul_left_comm (glow _) (brick ..),glow_mul]
    congr 2
    unfold tick
    ring


def rebate (t : ℝ) (z : Sensor K α) (r : ℝ) :=
  if r = 0 then (0:ℝ) else ideal t z

def load (z : Sensor K α) (r : ℝ) :=
  dart i σ z r + coin (-rebate i.t z r)

def radius (M : Mesh) (z : Sensor K α) (o : Pick n) :=
  M.step z * units o

lemma radius_nn (z : Sensor K α) (o : Pick n) : 0 ≤ radius M z o := by
  exact mul_nonneg (M.step_pos z).le (by cases o <;> simp [units])


lemma packet_load (hz : 0 ≤ z.size) (hn : 0 < n) (o : Pick n) :
    packet (mk i) σ M i.t z o ≤ repeatBy (Fin n) (load i σ z (radius M z o)) := by
  have h := M.step_pos z
  rw [load,map_add,repeatBy_coin,Fintype.card_fin]
  refine (packet_dart i σ M hz ?_ ?_).budget ?_
  · cases o
    · simp [radius,units,cutP]
    · exact cutP_le h.le _
  · cases o
    · simp [radius,units,cutM]
    · exact cutM_le h.le _
  · cases o <;> simp [rebate,radius,units,h.ne',hn.ne']
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Float -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Two-ended transport -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

variable (p : Rep S) (i : State S)


abbrev Socket (α : Type) := α → ℕ → ℕ → ℂ

/-- Endpoint matrix. -/
def endcap (u : α → β) (a s r t : ℝ) (F : Socket β) (x : α) (j p : Seat r t) :=
  if p.val ≤ j.val then F (u x) j.val p.val * glow (-s*a*j.val) else 0

def socket (u : α → β) (y a s r : ℝ) (F : Socket β) :=
  beam (mk i) (S.core y) 0 (endcap u a s r i.t F)

def wraps (u : α → β) (a d : ℝ) (g : ℝ → ℝ) (r t ε : ℝ) (F : Socket β) : Prop :=
  ∀ x (j p : ℕ), p ≤ j → (j:ℝ) ≤ r*t →
    ‖F (u x) j p‖ ≤ Real.exp (d*a*((j:ℝ)-p) + t*(g (j/t) + ε))


def spoolFee (a : ℝ) (g : ℝ → ℝ) (s r t : ℝ) :=
  if r = 0 then g 0 else s * span a t + expAvg a g


variable {a d ε : ℝ} {g : ℝ → ℝ}

lemma socketPay [Finite α] [Nonempty α] (u : α → β)
    (ha : 0 < a) (hd : 0 < d) (hg : Gauge g) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ x y : ℝ, dist x 0 = d → dist x y = s-d → ∀ r ≥ 0,
      ∀ p : Rep S, ∀ᶠ i in p.f, ∀ F, wraps u a d g r i.t ε F →
        Pay (socket i u y a s r F) (spoolFee a g s r i.t + 5*ε)
          (stamp (mk i) (S.core x) u) := by
  have t : Tendsto (fun s => s-d) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_id
  filter_upwards [t.eventually (mist_eventually ha hg),
      t.eventually ((shift_limit ha hg).eventually_le_const (lt_add_of_pos_right _ hε))]
    with s ok he x y hx hy r hr p
  filter_upwards [vent p _ (row_limit hr) u hε,
    fare_limit p (mistOK_zero ha hd) hr hε hx,
    fare_limit p ok hr hε hy] with i v front rear F hF
  let A (w : α) (j k : Seat r i.t) :=
    if k.val ≤ j.val then
      F (u w) j.val k.val * glow (-(d*a*((j.val:ℝ)-k.val)) - i.t*g (j.val/i.t)) else 0
  have kiosk := v.beam (S.core x) A
    (fun _ _ e => by unfold A; rw [e])
    (c:=ε) (by
      intro w j k; unfold A; split
      swap; · rw [norm_zero]; positivity
      rw [norm_mul,norm_glow]
      rename_i hk
      refine (mul_le_mul_of_nonneg_right (hF _ _ _ hk (seg_le (by positivity) _)) (by positivity)).trans_eq ?_
      rw [← Real.exp_add]
      congr 1; ring)
  refine ((Pay.trans (rear.double front A) kiosk).sub ?_).budget ?_
  · apply le_of_eq
    rw [socket]
    congr 1
    funext w j k
    unfold endcap tails tail A
    split
    · simp only [mul_assoc,glow_mul,Pi.zero_apply]
      congr 2; ring
    · simp
  · rw [spoolFee,charge,charge,shift_zero ha]
    split
    · rw [Pi.zero_apply]
      linarith
    · linarith

def Meld (u : α → β) (f : α → ℂ) (C : Socket α)
    (L : Socket β) (R : Socket α) : Prop :=
  ∀ x j k, cell (f x) j k =
    ∑ p ∈ Finset.range (j+1), ∑ q ∈ Finset.range (k+1),
      C x p q * L (u x) j p * R x k q


lemma capSum {n : ℕ} (j : Fin n) (f : ℕ → ℂ) :
    (∑ p : Fin n, if p.val ≤ j.val then f p.val else 0) =
      ∑ p ∈ Finset.range (j.val+1), f p := by
  rw [Fin.sum_univ_eq_sum_range (fun p => if p ≤ j.val then f p else 0),
    ← Finset.sum_filter]
  congr 1
  ext
  simp; omega


lemma Meld.cell {u : α → β} {f C L R} (h : Meld u f C L R)
    (x : α) (b : Band) (s : ℝ) {r t : ℝ} (j k : Seat r t) :
    weightCell (f x) b s j.val k.val =
      ∑ p, endcap u b.a s r t L x j p *
        ∑ q, C x p.val q.val * endcap id b.b s r t R x k q := by
  unfold weightCell
  rw [h]
  simp only [← capSum, endcap, Finset.sum_mul, ite_mul, zero_mul, id_eq]
  refine Finset.sum_congr rfl fun p _ => ?_
  split
  swap; · rfl
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  split
  · rw [mul_add,←glow_mul]
    simp only [mul_assoc]
    ring_nf
  · ring

def center (C : Socket α) (r : ℝ) :=
  kiosk (mk i) 0 (fun x (z : Row r i.t) => C x z.1.val z.2.val)

abbrev point (b : Band) (z : α → 𝓞 K) (s : ℝ) : Sensor K α :=
  ⟨b,z,0,s⟩


lemma Meld.dart {σ : Arch K} {z : α → 𝓞 K} {u : α → β} {C L R}
    (h : Meld u (fun x => σ (z x)) C L R) (b : Band) (s r : ℝ) :
    dart i σ (point b z s) r ≤ center i C r +
      (socket i u s b.a s r L + socket i id (-s) b.b s r R) := by
  let A := endcap u b.a s r i.t L
  let B (x) (j k : Seat r i.t) := C x j.val k.val
  let D x j k := endcap id b.b s r i.t R x k j
  have g := fuse (mk i) (S.core s) 0 (S.core (-s)) A
    (fun x j k => ∑ q, B x j q * D x q k)
  have l := fuse (mk i) 0 0 (S.core (-s)) B D
  rw [beam_kiosk,beam_swap _ _ _ D] at l
  rw [add_left_comm]
  refine le_trans ?_ (g.trans (add_le_add le_rfl l))
  unfold Warm.dart
  simp only [Sensor.plus,Sensor.minus,zero_add,zero_sub]
  apply le_of_eq
  congr 1
  funext x j k
  exact h.cell x b s j k


def tariff (b : Band) (g h : ℝ → ℝ) (s : ℝ) :=
  s * b.rate + (expAvg b.a g + expAvg b.b h)


lemma rate_pos (b : Band) : 0 < b.rate := by
  have := b.pos
  have := b.pos'
  refine Real.log_pos ((lt_div_iff₀ (by positivity)).mpr ?_)
  nlinarith [pow_pos (sub_pos.mpr b.lt) 2]


lemma rate_eq (b : Band) :
    b.rate = -Real.log b.a - Real.log b.b - 2*Real.log (reach b) := by
  have := b.pos
  have := b.pos'
  rw [Band.rate,reach,Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
  push_cast; ring


lemma covers (b : Band) (g h : ℝ → ℝ) (z : α → 𝓞 K) :
    ∀ᶠ s in atTop, ∀ r t, spoolFee b.a g s r t + spoolFee b.b h s r t -
      rebate t (point b z s) r ≤ tariff b g h s := by
  filter_upwards [eventually_ge_atTop
    ((g 0+h 0-(expAvg b.a g + expAvg b.b h))/b.rate)] with s hs r t
  rw [spoolFee,spoolFee,rebate,tariff]
  split
  · rwa [sub_zero,←sub_le_iff_le_add, ← div_le_iff₀ (rate_pos b)]
  · rw [rate_eq]
    dsimp [span, ideal,point]
    exact le_of_eq (by ring)


def marks (d e : ℝ) (u : α → β) :=
  stamp (mk i) (S.core d) u + stamp (mk i) (S.core (-e)) id

lemma dispatch [Finite α] [Nonempty α] (σ : Arch K) (b : Band)
    (z : α → 𝓞 K) (u : α → β) {e : ℝ} (hd : 0 < d) (he : 0 < e) {h : ℝ → ℝ}
    (hg : Gauge g) (hh : Gauge h) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ r ≥ 0, ∀ p : Rep S, ∀ᶠ i in p.f, ∀ C L R,
      Meld u (fun x => σ (z x)) C L R →
      wraps u b.a d g r i.t ε L → wraps id b.b e h r i.t ε R →
      Pay (load i σ (point b z s) r) (tariff b g h s + 10*ε)
        (center i C r + marks i d e u) := by
  filter_upwards [socketPay (S:=S) u b.pos hd hg hε,
    socketPay (S:=S) (@id α) b.pos' he hh hε, covers b g h z,
    eventually_ge_atTop d,eventually_ge_atTop e] with s plus minus cov sd se r hr p
  filter_upwards [plus d s (by rw [Real.dist_eq,sub_zero,abs_of_pos hd])
      (by rw [dist_comm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr sd)]) r hr p,
    minus (-e) (-s) (by rw [Real.dist_eq,sub_zero,abs_neg,abs_of_pos he])
      (by rw [Real.dist_eq,neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr se)]) r hr p]
    with i plus minus C L R m hl hr
  have t := ((plus L hl).add (minus R hr)).before (center i C r)
  refine ((t.sub (m.dart i b s r)).adjust _).budget ?_
  linarith [cov r i.t]
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Ground -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Cluster transport -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

variable (p : Rep S) (i : State S)
    [Finite α] [Nonempty α] {I : Type} [Fintype I] {σ : Arch K}
    {b : I → Band} {z : I → α → 𝓞 K} {u : α → β} {s d e ε : ℝ}
    (c : Cert b z u σ d)

def root : Ledger (mk i) α :=
  stamp (mk i) 0 id

def ground (u : α → β) (d e s : ℝ) :=
  root i + marks i d e u + stamp (mk i) (S.core (-s)) id

def pad (u : α → β) (d s : ℝ) :=
  root i + stamp (mk i) (S.core d) u + stamp (mk i) (S.core (-s)) id

lemma pad_le : pad i u d s ≤ ground i u d e s := add_le_add (add_le_add le_rfl (le_add_of_nonneg_right (stock_stamp ..).pos)) le_rfl


lemma ground_price (u : α → β) (hd : 0 < d) (he : 0 < e)
    (hs : e ≤ s) (hε : 0 < ε) :
    ∀ᶠ i in p.f, Pay (ground i u d e s)
      (s * mass α + d * rangeLog u + 3*ε) (root i) := by
  have x : dist 0 d = d := by rw [dist_comm,Real.dist_eq,sub_zero,abs_of_pos hd]
  have y : dist 0 (-e) = e := by rw [Real.dist_eq,zero_sub,neg_neg,abs_of_pos he]
  have w : dist (-e) (-s) = s-e := by rw [Real.dist_eq,neg_sub_neg,abs_of_nonneg (sub_nonneg.mpr hs)]
  filter_upwards [transfer p u x hε, transfer p (@id α) y hε, transfer p (@id α) w hε]
    with i cue fore aft
  rw [Scene.core_zero] at cue fore
  have hand : Hand (root i (α:=α)) (root i) := (stock_stamp ..).hand
  refine ((aft.use (stock_stamp ..).hand.before.before).trans
    (((cue.over (stamp_mono _ (fun _ _ => congrArg u))).add fore).use (hand.add hand))).budget ?_
  rw [show rangeLog (@id α) = mass α by simp [mass,rangeLog]]
  linarith

lemma dominates (r : I → ℝ) : ∃ M : ℝ, 0 < M ∧ ∀ j, r j ≤ M := by
  obtain ⟨b,h⟩ := (Set.finite_range r).bddAbove
  exact ⟨max 1 b,lt_max_of_lt_left zero_lt_one,fun j => le_max_of_le_right (h ⟨j,rfl⟩)⟩


lemma setup (he : ∀ j, c.reach ≤ e * (b j).b)
    {r : I → ℝ} (hr : ∀ j, 0 ≤ r j) (hε : 0 < ε) :
    ∀ᶠ i in p.f, ∃ C : I → Socket α,
      Pay (∑ j, center i (C j) (r j)) (c.theta + ε + ε) (root i) ∧
      ∀ j, ∃ L R,
        Meld u (fun x => σ (z j x)) (C j) L R ∧
        wraps u (b j).a d (c.g j) (r j) i.t ε L ∧
        wraps id (b j).b e (c.h j) (r j) i.t ε R := by
  obtain ⟨M,hM,hm⟩ := dominates r
  filter_upwards [p.good.temp.eventually (c.factor _ _ hM hε),
    vent p _ (rows_limit hr) (@id α) hε] with i hi v
  obtain ⟨C,L,R,meld,box,left,right⟩ := hi
  have g (j) := mul_le_mul_of_nonneg_right (hm j) (pos i).le
  have a (j) (k : Seat (r j) i.t) := (seg_le (mul_nonneg (hr j) (pos i).le) k).trans (g j)
  refine ⟨C,?_,?_⟩
  · simp only [center,kiosk_sum]
    exact v.post _ _ (fun x y h => by rw [show x=y from h]) (fun _ _ => box _ _ _ (fun _ => a ..) (fun _ => a ..))
  · intro j
    refine ⟨_,_, meld j, fun x k l hl hk => left _ _ _ _ hl (hk.trans (g j)), ?_⟩
    intro x k l hl hk
    exact (right j x k l hl (hk.trans (g j))).trans (Real.exp_le_exp.mpr
      (add_le_add (mul_le_mul_of_nonneg_right (he j) (by exact sub_nonneg.mpr (by exact_mod_cast hl))) le_rfl))


def flight (σ : Arch K) (b : I → Band) (z : I → α → 𝓞 K) (u : α → β)
    (d s : ℝ) (r : I → ℝ) :=
  pad i u d s + ∑ j, load i σ (point (b j) (z j) s) (r j)

def ceiling (s : ℝ) := s * (mass α + ∑ j, (b j).rate) + d * rangeLog u + c.bound


omit [Nonempty α] in
lemma Pay.release {i : State S} {u v : Ledger (mk i) α} {c a b : ℝ}
    (h : Pay u c v) (g : cost v ≤ a) (le : a+c ≤ b) :
    cost u ≤ b :=
  (cost_mono h.le).trans (by
    rw [cost_coin]
    refine (add_le_add g le_rfl).trans ?_
    rwa [← EReal.coe_add,EReal.coe_le_coe_iff])

lemma transport (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ (p : Rep S) (r : I → ℝ), (∀ j, 0 ≤ r j) →
      ∀ᶠ i in p.f, cost (flight i σ b z u d s r) ≤ ↑(ceiling c s + ε) := by
  obtain ⟨e,he,dom⟩ := dominates fun j => c.reach / (b j).b
  have reach (j) := (div_le_iff₀ (b j).pos').mp (dom j)
  let δ := ε / (6 + 10 * Fintype.card I)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_all.mpr (fun j =>
      dispatch (S:=S) σ (b j) (z j) u hd he (c.gauge_g j) (c.gauge_h j) hδ),
      eventually_ge_atTop e] with s hs se p r hr
  filter_upwards [eventually_all.mpr (fun j => hs j _ (hr j) p),
    setup p c reach hr hδ, ground_price p u hd he se hδ,
    hub (α:=α) p hδ] with i send fix price zero
  obtain ⟨C,ctr,R⟩ := fix
  choose L R meld left right using R
  have t := pay_sum (fun j => send j _ _ _ (meld j) (left j) (right j))
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at t
  have g : Hand (ground i u d e s) (root i + ∑ _ : I, marks i d e u) :=
    (stock_stamp ..).hand.more.more.add (hand_sum fun _ _ =>
      ((stock_stamp ..).add (stock_stamp ..)).hand.before.more)
  refine ((((t.trans (ctr.after _)).use g).trans price).sub
    (add_le_add (pad_le i) le_rfl)).release zero ?_
  simp only [tariff, ceiling, Cert.bound, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_add_distrib, ←Finset.mul_sum]
  have eq : δ * (6 + 10*(Fintype.card I : ℝ)) = ε :=
    div_mul_cancel₀ _ (by positivity)
  linear_combination eq.le

omit [Finite α] [Nonempty α] in
lemma interior_cluster (hs : 0 < s) :
    Interior (cluster S b z s) := by
  refine ⟨valid_id.sep.add.add, ?_⟩
  simp [Strict, cluster, Multiset.mem_sum, Config.mask]
  intro
  exact hs


lemma ticket_cert [NumberField K] (m : Mean (Rep S)) (M : Mesh)
    (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ s in atTop, ∀ n, 0 < n →
      ticket m σ M n (cluster S b z s + record (S.core d) u) ≤ ceiling c s + ε := by
  filter_upwards [eventually_gt_atTop 0, transport (S:=S) c hd hε] with s hs h n hn
  have hx : (cluster S b z s + record (S.core d) u).Valid := (interior_cluster hs).record.valid
  refine (play_quote m (.arch σ 1 zero_lt_one) M hn hx).le' (quote_const ..) fun p => ?_
  let Z j := point (b j) (z j) s
  let r (o : I → Pick n) (j) := radius M (Z j) (o j)
  filter_upwards [eventually_all.mpr fun o => h p (r o) (fun _ => radius_nn ..)] with i hot
  apply peak_le hn hx.sep
  rw [cluster,add_right_comm _ (∑ _, _),add_right_comm _ (record (S.core (-s)) _)]
  simp only [map_add, map_sum, boxes_record,Config.mask,boxes_sensor,Set.singleton_add_singleton]
  rintro _ ⟨_,rfl,_,hm,rfl⟩
  obtain ⟨g,hg,rfl⟩ := (Set.mem_finsetSum ..).mp hm
  choose o ho using fun j => hg (Finset.mem_univ j)
  calc
    _ ≤ cost (repeatBy (Fin n) (flight i σ b z u d s (r o))) := by
      apply cost_mono
      simp only [flight,pad,map_add,map_sum]
      refine add_le_add le_rfl (Finset.sum_le_sum fun j _ => ?_)
      rw [← ho]
      exact packet_load i σ M hs.le hn _
    _ ≤ _ := by
      rw [cost_repeatBy,Fintype.card_fin,← nsmul_eq_mul, EReal.coe_nsmul]
      exact nsmul_le_nsmul_right (hot o) _
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Latch -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Held sensor cost -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Warm

variable (p : Rep S) (i : State S) (σ : Arch K) (M : Mesh) {z : Sensor K α}


variable {B : ℝ}

lemma ratio_le (hB : 1 ≤ B) : Real.exp (-B) ≤ 1/2 := by
  rw [Real.exp_neg, ← one_div]
  exact one_div_le_one_div_of_le (by norm_num) (by linarith [Real.add_one_le_exp B])

def delta (B : ℝ) := 2*Real.exp (-B)

lemma exp_delta (hB : 1 ≤ B) : Real.exp (-delta B) + Real.exp (-B) ≤ 1 := by
  rw [Real.exp_neg,← one_div,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
  have h := ratio_le hB
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith))
  unfold delta
  nlinarith [Real.exp_pos (-B)]


def eased (b : Band) (s B : ℝ) :=
  (s*(b.a+b.b) - delta B) / (2*s)

lemma easing {b : Band} {s : ℝ} (hB : 1 ≤ B) (hs : 1 ≤ s*b.a) :
    0 < s ∧ 0 < eased b s B ∧
    2*s * (-Real.log (eased b s B) - Real.log (reach b)) ≤ 100 * Real.exp (-B) / b.a := by
  have ha := b.pos
  have sp := pos_of_mul_pos_left (zero_lt_one.trans_le hs) ha.le
  have hb : 1 ≤ s*b.b := hs.trans (mul_le_mul_of_nonneg_left b.lt.le sp.le)
  have hd : delta B ≤ 1 := by unfold delta; linarith [ratio_le hB]
  have p : s*b.a ≤ s*(b.a+b.b) - delta B := by linarith
  have q := (mul_pos sp ha).trans_le p
  have he : 0 < eased b s B := div_pos q (by positivity)
  refine ⟨sp,he,?_⟩
  rw [← Real.log_inv,← Real.log_div (inv_pos.mpr he).ne' (reach_pos b).ne']
  calc
    _ ≤ 2*s * ((eased b s B)⁻¹ / reach b - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos (inv_pos.mpr he) (reach_pos b))) (by positivity)
    _ = 2*s * delta B / (s*(b.a+b.b)-delta B) := by
      unfold eased reach; field_simp; ring
    _ ≤ 2*s * delta B / (s*b.a) := div_le_div_of_nonneg_left (by unfold delta; positivity)
      (mul_pos sp ha) p
    _ ≤ _ := by unfold delta; field_simp; linarith


def lamp (f : ℂ) (b : Band) (s B : ℝ) (j k : ℕ) :=
  cell (f * glow (-(s*b.a))) j k * glow (-delta B) ^ k

lemma lamp_bound {f : ℂ} {b : Band} {s : ℝ} (hB : 1 ≤ B)
    (hf : B + Real.log (max 1 ‖f‖) ≤ s*b.a) (j k : ℕ) :
    ‖lamp f b s B j k‖ ≤ 1 := by
  have h : ‖f * glow (-(s*b.a))‖ ≤ Real.exp (-B) := by
    rw [norm_mul,norm_glow,Real.exp_neg (s*b.a),← div_eq_mul_inv,
      div_le_iff₀ (by positivity), ← Real.exp_add]
    exact (le_max_right 1 _).trans ((Real.log_le_iff_le_exp (by positivity)).mp (by linarith))
  unfold lamp cell
  rw [norm_mul,norm_pow,norm_glow,norm_mul,norm_pow,Complex.norm_natCast]
  rcases le_or_gt k j with g|g
  swap; · simp [Nat.choose_eq_zero_of_lt g]
  rw [mul_comm, ← mul_assoc, mul_right_comm]
  refine le_trans ?_ (pow_le_one₀ (by positivity) ((add_le_add le_rfl h).trans (exp_delta hB)) (n:=j))
  rw [add_pow]
  exact Finset.single_le_sum (f:=fun k => Real.exp (-delta B)^k *
    ‖f * glow (-(s*b.a))‖ ^ (j-k) * (j.choose k : ℝ))
    (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le g))


lemma glow_pow (x) (n : ℕ) :
    glow x ^ n = glow (n*x) := by simp [glow, Real.exp_nat_mul]

lemma lamp_eq (f : ℂ) (b : Band) {s : ℝ} (hs : 0 < s) (B t : ℝ) (j k : ℕ) :
    weightCell f b s j k =
      lamp f b s B j k * tail (eased b s B) (2*s) 0 t k := by
  unfold weightCell lamp tail cell
  rcases le_or_gt k j with g|g
  swap; · simp [Nat.choose_eq_zero_of_lt g]
  rw [mul_pow, glow_pow, glow_pow]
  simp only [mul_assoc,glow_mul, Nat.cast_sub g, Pi.zero_apply]
  congr 3
  unfold eased
  field_simp; ring

variable [Finite α] [Nonempty α] {ε : ℝ}


lemma load_held (hB : 1 ≤ B)
    (hb : ∀ x, B + Real.log (max 1 ‖σ (z.read x)‖) ≤ z.size * z.band.a)
    {r : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) :
    ∀ᶠ i in p.f,
      Pay (load i σ z r) (100 * Real.exp (-B) / z.band.a + ε)
        (stamp (mk i) (S.core z.plus) z.read) := by
  have hl : 1 ≤ z.size * z.band.a :=
    (hB.trans (le_add_of_nonneg_right (Real.log_nonneg (le_max_left ..)))).trans
      (hb (Classical.ofNonempty))
  obtain ⟨hs,he,le⟩ := easing hB hl
  filter_upwards [vent p _ (row_limit hr) z.read (half_pos hε),
      fare_limit p (mistOK_zero he (mul_pos zero_lt_two hs)) hr (half_pos hε) (space hs.le)]
    with i vent fare
  let A (x : α) (j k : Seat r i.t) := lamp (σ (z.read x)) z.band z.size B j.val k.val
  have kiosk := vent.beam (S.core z.plus) A
    (fun _ _ e => by unfold A; rw [e])
    (c:=0) (fun x _ _ => by rw [mul_zero,Real.exp_zero]; exact lamp_bound hB (hb x) ..)
  unfold load dart
  simp_rw [lamp_eq _ _ hs B i.t]
  refine ((Pay.trans (fare.send _ A) kiosk).adjust _).budget ?_
  have nn : 0 ≤ 100 * Real.exp (-B) / z.band.a := by have := z.band.pos; positivity
  rw [charge,rebate,shift_zero he]
  split
  · simp; linarith
  · unfold ideal span
    linear_combination le

lemma ticket_held [NumberField K] (m : Mean (Rep S)) (hn : 0 < n) {x : Config S K α}
    (hx : x.Valid) (hz : 0 ≤ z.size) (h : x.Holds (S.core z.plus) z.read) (hB : 1 ≤ B)
    (hb : ∀ x, B + Real.log (max 1 ‖σ (z.read x)‖) ≤ z.size * z.band.a) :
    ticket m σ M n (x + sensor z) ≤
      ticket m σ M n x + 100 * Real.exp (-B) / z.band.a := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  rw [add_assoc]
  refine (play_quote m (.arch σ 1 zero_lt_one) M hn (hx.add (good_sensor.mpr hz))).le'
    ((play_quote m (.arch σ 1 zero_lt_one) M hn hx).add (quote_const ..)) fun p => ?_
  filter_upwards [eventually_all.mpr (fun o : Pick n =>
    load_held p σ hB hb (radius_nn M z o) hε)] with i g
  apply peak_le hn hx.sep.add
  rw [map_add,boxes_sensor]
  rintro _ ⟨u,hu,_,⟨o,rfl⟩,rfl⟩
  refine (cost_mono ((((g o).repeatBy n).sub (packet_load i σ M hz hn o)).use
    (box_hand hu h)).le).trans ?_
  rw [cost_coin,mul_add (n:ℝ) (play ..),EReal.coe_add]
  exact add_le_add (le_peak hn hx.sep hu) le_rfl
end Warm
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Rig -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Block requests for inner sensor -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Inner

variable (d : Inner K L) (i : d.State S)


def drag (z : Sensor K α) (x y : ℝ) : ℝ :=
  z.size * (z.band.a*x + z.band.b*y)

abbrev block (z : Sensor K α) (n : ℕ) :
    Device S.Site ((Fin n → α) → L) where
  X := (Fin n → ℕ) × (Fin n → ℕ)
  loc := pair (S.core z.plus) (S.core z.minus)
  w x := -drag z (weight x.1/i.t) (weight x.2/i.t) - n * d.trim i z
  val x a := brick (d.signal z ∘ a) x.1 x.2
  isScore := by
    let p (j : Fin n → ℕ) := -drag z (weight j/i.t) 0 - n * d.trim i z
    let q (k : Fin n → ℕ) := -drag z 0 (weight k/i.t)
    convert (Layout.isScore_atom _ p).prod (Layout.isScore_atom _ q) using 1
    funext; dsimp [p,q,drag]; ring


lemma mint_block (z : Sensor K α) (n : ℕ) :
    mint (d.market i) (d.block i z n) = repeatBy (Fin n) (d.lens i z) := by
  rw [lens,openSensor,scope,←mint_bonus,repeatBy_mint]
  refine mint_eq (Equiv.arrowProdEquivProdArrow ..).symm
    (fun _ _ _ h j => ⟨fun e => congrFun (h.1 e) j,fun e => congrFun (h.2 e) j⟩) ?_ ?_

  · intro x; ext
    simp [block,brick,cell,Finset.prod_apply,add_comm (Polynomial.C _),
      Polynomial.coeff_X_add_C_pow,mul_comm]
  · intro x
    simp [block,weight,drag,scopeDev,front,rear,Finset.sum_add_distrib,← Finset.mul_sum]

    ring

variable {z : Sensor K α} (M : Mesh)

lemma drag_mono (hz : 0 ≤ z.size) {x y x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    drag z x y ≤ drag z x' y' := by
  have := z.band.pos
  have := z.band.pos'
  unfold drag
  gcongr

lemma packet_upper (hz : 0 ≤ z.size) (o : Pick n) :
    packet (d.market i) d.σ M i.t z o ≤
      repeatBy (Fin n) (d.lens i z) + coin (n * |d.trim i z - ideal i.t z|) := by
  have tn := d.tpos i
  cases o
  · rw [packet_none]
    refine add_nonneg (repeatBy_nn (d.lens_nn i hz)) ?_
    rw [← map_zero coin]
    exact coin_mono (by positivity)
  rename_i o
  rw [packet,wave,post,← mint_block,← mint_bonus,← mint_bonus]
  refine via (le_of (fun x => (x.1.val,x.2.val))
    (fun _ _ _ h => ⟨fun e => congrArg Subtype.val (h.1 e),
      fun e => congrArg Subtype.val (h.2 e)⟩) (fun _ => rfl) ?_)
  intro x

  have hg := (M.step_pos z).le
  have h := drag_mono hz
    ((div_le_iff₀ tn).mpr (batch_le x.1 (mul_nonneg (cutP_nn hg _) tn.le)))
    ((div_le_iff₀ tn).mpr (batch_le x.2 (mul_nonneg (cutM_nn hg _) tn.le)))
  have ha := mul_le_mul_of_nonneg_left (le_abs_self (d.trim i z - ideal i.t z)) (Nat.cast_nonneg (α:=ℝ) n)
  simp [debit_eq,drag,units,tick]
  unfold drag at h
  linear_combination h + ha


variable [Finite α] [Nonempty α]

private lemma overhead (n : ℕ) {x : Config S K α} (hx : x.Good) :
    ∃ fee : d.State S → ℝ, (∀ p : d.Rep S, Tendsto fee p.f (𝓝 0)) ∧
      ∀ i, ∀ u ∈ boxes (d.market i) d.σ M n i.t x,
        u ≤ repeatBy (Fin n) (d.raw i x) + coin (fee i) := by
  induction x using Config.induction_on
  case add h g =>
    obtain ⟨a,ha,fa⟩ := h (good_add.mp hx).1
    obtain ⟨b,hb,fb⟩ := g (good_add.mp hx).2
    refine ⟨fun i => a i + b i, fun p => by simpa using (ha p).add (hb p), fun i => ?_⟩
    rw [map_add,map_add,map_add,map_add]
    rintro _ ⟨_,hu,_,hv,rfl⟩
    exact (add_le_add (fa i _ hu) (fb i _ hv)).trans_eq (add_add_add_comm ..)

  case mask b f c s =>
    let z : Sensor K α := ⟨b,f,c,s⟩
    have hz : 0 ≤ z.size := good_mask.mp hx
    refine ⟨fun i => n * |d.trim i z - ideal i.t z|,
      fun p => by simpa using (d.trim_ideal p hz).abs.const_mul (n:ℝ), fun i => ?_⟩
    rw [raw_sensor,boxes_sensor]
    rintro _ ⟨o,rfl⟩
    exact d.packet_upper i M hz o
  all_goals exact ⟨fun _ => 0,fun _ => tendsto_const_nhds,by simp⟩


lemma block_spot (n : ℕ) {x : Config S K α} (hx : x.Valid) :
    cost (repeatBy (Fin n) (d.raw i x)) = ↑(n*d.spot x i) := by
  rw [cost_repeatBy, ← d.spot_coe hx, Fintype.card_fin,
    ← nsmul_eq_mul,EReal.coe_nsmul]


lemma ticket_upper [NumberField K] (m : Mean (d.Rep S)) (hn : 0 < n) {x : Config S K α}
    (hx : x.Valid) :
    ticket m d.σ M n x ≤ d.toll m x := by
  obtain ⟨fee,hf,h⟩ := d.overhead M n hx.good
  have hp : (0:ℝ) < n := by positivity
  apply le_of_mul_le_mul_left _ hp
  rw [← add_zero ((n:ℝ)*d.toll ..)]
  refine ((peak_quote M hn d m hx).const_mul _).le (((d.quote_spot m hx).const_mul _).add
    (quote m hf)) fun i => ?_
  obtain ⟨u,hu,e⟩ := peak_witness (d.market i) d.σ M i.t hn hx.sep

  have a := cost_mono (h i _ hu)
  rwa [cost_coin,block_spot _ _ _ hx,e,← EReal.coe_add,EReal.coe_le_coe_iff] at a
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Gate -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Partitioning a block -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Inner

variable (d : Inner K L) (i : d.State S) (M : Mesh) {z : Sensor K α}

abbrev Gate (n : ℕ) := Option (Fin n)

abbrev Bin (n : ℕ) := Gate n × Gate n

def gate (n : ℕ) (m x : ℝ) : Gate n :=
  if h : ⌊x/m⌋₊ < n then some ⟨_,h⟩ else none

lemma sound {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x) {j : Fin n}
    (e : gate n m x = some j) : cut m j ≤ x + m ∧ x ≤ cut m j := by
  unfold gate at e
  split at e <;> cases e
  unfold cut
  have lo := (le_div_iff₀ hm).mp (Nat.floor_le (div_nonneg hx hm.le))
  have hi := (div_le_iff₀ hm).mp (Nat.lt_floor_add_one (x/m)).le
  dsimp
  constructor <;> linarith

lemma overflow {m x : ℝ} (hm : 0 < m) (hx : 0 ≤ x)
    (e : gate n m x = none) : m * n ≤ x := by
  unfold gate at e
  split at e
  · cases e
  rename_i h
  rw [mul_comm,← le_div_iff₀ hm]
  exact (Nat.cast_le.mpr (not_lt.mp h)).trans (Nat.floor_le (div_nonneg hx hm.le))


def gateLane (z : Sensor K α) (u : Fin n → ℕ) :=
  gate n (M.step z) (weight u / i.t)

def accept (z : Sensor K α) (b : Bin n) (x : (d.block i z n).X) : Prop :=
  (d.gateLane i M z x.1, d.gateLane i M z x.2) = b

def piece (z : Sensor K α) (b : Bin n) (x : (d.block i z n).X) :=
  if d.accept i M z b x then (d.block i z n).val x else 0

lemma piece_sum (z : Sensor K α) (x : (d.block i z n).X) :
    (d.block i z n).val x = ∑ b, d.piece i M z b x := by
  classical
  symm
  let key := (d.gateLane i M z x.1, d.gateLane i M z x.2)
  rw [Finset.sum_eq_single_of_mem key (Finset.mem_univ _)]
  · exact ite_eq_left rfl
  · intro b _ hb
    exact ite_eq_right (Ne.symm hb)

abbrev patch (z : Sensor K α) (b : Bin n) :=
  mint (d.market i) (replace (d.block i z n) (d.piece i M z b))


lemma patch_le {b : Bin n} {E : Device S.Site ((Fin n → α) → L)}
    (f : (d.block i z n).X → E.X)
    (hl : (d.block i z n).loc.Local E.loc f)
    (h : ∀ x, d.accept i M z b x →
       (d.block i z n).val x = E.val (f x) ∧
       (d.block i z n).w x ≤ E.w (f x)) :
    d.patch i M z b ≤ mint _ E := by
  refine via (le_mul f (fun x => if d.accept i M z b x then 1 else 0) hl ?_ ?_ ?_)
  · rcases b with ⟨j,k⟩
    simp only [accept,Prod.mk.injEq]
    simp_rw [show ∀ (p q : Prop) [Decidable p] [Decidable q] [Decidable (p ∧ q)],
      (if p ∧ q then (1:L) else 0) = (if p then 1 else 0) * (if q then 1 else 0) by
        intros p q _ _ _
        by_cases hp : p <;> simp [hp]]
    exact Layout.Pure.mul (Layout.At.pure (fun _ _ e => by rw [e.1 rfl]))
      (Layout.At.pure (fun _ _ e => by rw [e.2 rfl]))
  · intro x
    split
    · rename_i a; simpa [piece,a] using (h x a).1
    · rename_i a; simp [piece,a]
  · intro x
    split
    · rename_i a; simpa using (h x a).2
    · simp

def clip (m : ℝ) (u : Fin n → ℕ) : Batch n m :=
  if h : weight u ≤ max 0 m then ⟨u,h⟩ else 0

lemma clip_ok {m : ℝ} (u : Fin n → ℕ) (h : weight u ≤ m) :
    (clip m u).val = u := by simp [clip,h.trans (le_max_right 0 _)]

def gapDrag (M : Mesh) (z : Sensor K α) :=
  drag z (M.step z) (M.step z)


lemma patch_good (hz : 0 ≤ z.size) (j k : Fin n) :
    d.patch i M z (some j, some k) ≤
      packet _ d.σ M i.t z (some (j,k)) +
      coin (n * (ideal i.t z - d.trim i z) + gapDrag M z) := by
  rw [packet,wave,post,← mint_bonus,← mint_bonus]
  refine d.patch_le i M (fun x => (clip _ x.1, clip _ x.2))
    (fun _ _ _ h => ⟨fun e => congrArg (clip _) (h.1 e), fun e => congrArg (clip _) (h.2 e)⟩) ?_
  intro x a
  have ht := d.tpos i
  obtain ⟨p,q⟩ := Prod.mk.inj a
  obtain ⟨j1,j2⟩ := sound (M.step_pos z) (div_nonneg (weight_nn _) ht.le) p
  obtain ⟨k1,k2⟩ := sound (M.step_pos z) (div_nonneg (weight_nn _) ht.le) q
  constructor
  · simp [cutP,cutM,clip_ok _ ((div_le_iff₀ ht).mp j2),clip_ok _ ((div_le_iff₀ ht).mp k2)]
    rfl
  · have h := drag_mono hz j1 k1
    simp [debit_eq,tick,units,cutP,cutM,gapDrag]
    unfold drag at *
    linear_combination h

def half (z : Sensor K α) : Sensor K α := {z with band :=
  ⟨z.band.a/2, z.band.b/2, half_pos z.band.pos, by linarith [z.band.lt]⟩}

def shadow (M : Mesh) (z : Sensor K α) :=
  M.step z * z.band.a * z.size / 2


lemma drag_tail (hz : 0 ≤ z.size) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : M.step z * n ≤ x ∨ M.step z * n ≤ y) :
    drag (half z) x y + n * shadow M z ≤ drag z x y := by
  have g : M.step z * n ≤ x+y := by rcases h with h|h <;> linarith
  have ha := mul_nonneg z.band.pos.le hz
  have hb := mul_nonneg hy hz
  dsimp [drag,half,shadow]
  linear_combination (z.band.a*z.size/2) * g + (y*z.size/2) * z.band.lt.le

variable [Finite α] [Nonempty α]


def surplus (z : Sensor K α) :=
  shadow M z - (d.trim i (half z) - d.trim i z + d.spill i z)


lemma patch_bad (hz : 0 ≤ z.size) (b : Bin n)
    (h : b.1 = none ∨ b.2 = none) :
    d.patch i M z b ≤
      mint _ (d.block i z n) + coin (-(n * d.surplus i M z)) := by
  let c : ℝ := -(n * d.surplus i M z) - n * d.spill i z
  calc
    _ ≤ mint _ (d.block i (half z) n) + coin c := ?_
    _ ≤ _ := ?_
  · rw [← mint_bonus]
    refine d.patch_le i M id (fun _ _ _ => id) ?_
    intro x a
    refine ⟨rfl,?_⟩
    unfold accept at a
    rw [← a] at h
    have hx := div_nonneg (weight_nn x.1) (d.tpos i).le
    have hy := div_nonneg (weight_nn x.2) (d.tpos i).le
    have g := drag_tail M hz hx hy
      (h.imp (overflow (M.step_pos z) hx) (overflow (M.step_pos z) hy))
    simp [c,surplus]
    linear_combination g
  · have h0 : 0 ≤ (half z).size := hz
    have g := (d.lens_le i h0).trans (d.decode_lens i (z:=z) hz)
    rw [mint_block,mint_block]
    refine (add_le_add (repeatBy_le g) le_rfl).trans_eq ?_
    rw [map_add, repeatBy_coin,Fintype.card_fin,add_assoc,← map_add]
    rw [show (n:ℝ) * d.spill i z + c = -((n:ℝ) * d.surplus i M z) from add_sub_cancel ..]

lemma pair_supp {R X Y : Type} {p q : R} {s : Finset R} (hp : p ∈ s) (hq : q ∈ s) :
    (pair (X:=X) (Y:=Y) p q).supp ⊆ s :=
  (Layout.supp_prod ..).trans (Set.union_subset
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hp))
    ((Layout.supp_atom ..).trans (Set.singleton_subset_iff.mpr hq)))


lemma lens_hunt (hz : 0 ≤ z.size) {s : Finset S.Site}
    (hp : S.core z.plus ∈ s) (hq : S.core z.minus ∈ s) {c r : ℝ}
    (hr : i.price.width s * Real.log (Fintype.card (Bin n)) < r)
    (hgood : n * (ideal i.t z - d.trim i z) + gapDrag M z ≤ c-r)
    (hbad : r ≤ n * d.surplus i M z) :
    Hunt s (repeatBy (Fin n) (d.lens i z))
      (Set.range (packet (d.market i) d.σ M i.t z)) c := by
  rw [← mint_block]
  refine hunt_fragments (d.price i) ⟨_,hp⟩ (d.block i z n) (pair_supp hp hq)
    (d.piece i M z) (d.piece_sum i M z) hr _ ?_
  intro b
  by_cases h : b.1 = none ∨ b.2 = none
  · exact .inr ((d.patch_bad i M hz b h).trans (add_le_add le_rfl (coin_mono (neg_le_neg hbad))))
  rcases b with ⟨_|j,_|k⟩
  · simp at h
  · simp at h
  · simp at h
  left
  refine ⟨_,⟨some (j,k),rfl⟩, ?_, (d.patch_good i M hz j k).trans
    (add_le_add le_rfl (coin_mono hgood)), ?_⟩
  · exact Here.add ⟨_,rfl,pair_supp hp hq⟩ (here_coin _)
  · change ∃ fee, _ ≤ mint (d.market i) _ + _
    rw [mint_block]
    exact ⟨_,d.packet_upper i M hz _⟩
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Return -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Returning to inner costs -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


namespace Inner

variable (d : Inner K L) (i : d.State S) (M : Mesh) {z : Sensor K α}

lemma width_bounded (s : Finset S.Site) :
    ∃ W, ∀ p : d.Rep S, ∀ᶠ i in p.f, i.price.width s ≤ W := by
  choose r h using fun q : S.Site => step_zero q
  refine ⟨r 0 + ∑ q ∈ s, r q + 1,fun p => ?_⟩
  have a := (p.good.step (h 0)).add (tendsto_finsetSum s fun q _ => p.good.step (h q))
  filter_upwards [a.eventually_lt_const (lt_add_one _)] with i hi
  exact (i.price.width_le_star 0 s).trans hi.le


lemma bins_small :
    Tendsto (fun n : ℕ => Real.log (Fintype.card (Bin n)) / n) atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (tendsto_atTop_add_const_right _ (1:ℝ) hn)).mul
    (((tendsto_const_nhds (x:=(1:ℝ))).div_atTop hn).const_add (1:ℝ))
  rw [zero_mul] at h
  have g := h.add h
  rw [add_zero] at g
  refine g.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  simp [Bin,Gate]
  rw [Real.log_mul (by positivity) (by positivity)]
  field_simp


variable [Finite α]

def reserve (z : Sensor K α) :=
  shadow M z - (2*z.size * Real.log 2 + d.tollLoss z)

lemma surplus_limit (hz : 0 ≤ z.size) (p : d.Rep S) :
    Tendsto (fun i => d.surplus i M z) p.f (𝓝 (d.reserve M z)) := by
  have h := ((d.trim_ideal p (z:=half z) hz).sub (d.trim_ideal p hz)).add_const
    (2*z.size * Real.log 2)
  rw [sub_self,zero_add] at h
  refine ((h.add (d.spill_tendsto hz p)).const_sub (shadow M z)).congr fun i => ?_
  rw [surplus,ideal,ideal, show reach (half z).band = 2*reach z.band by
    simp only [half,reach,← add_div]
    rw [div_div_eq_mul_div]; ring,
    Real.log_mul (by norm_num) (reach_pos _).ne', show (half z).size = z.size from rfl]
  ring


/-- Block returnable at sublinear loss. -/
def Returns (x : Config S K α) : Prop :=
  ∀ᶠ s in atTop, ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ p : d.Rep S, ∀ᶠ i in p.f,
    Hunt s (repeatBy (Fin n) (d.raw i x)) (boxes (d.market i) d.σ M n i.t x) (n * ε)


lemma Returns.add {x y : Config S K α} {d : Inner K L} {M}
    (h : d.Returns M x) (g : d.Returns M y) :
    d.Returns M (x+y) := by
  filter_upwards [h,g] with s a b ε hε
  filter_upwards [a _ (half_pos hε), b _ (half_pos hε)] with n a b p
  filter_upwards [a p,b p] with i a b
  rw [map_add,map_add,map_add]
  exact (a.add b).mono (by linarith)

lemma returns_zero : d.Returns M (0 : Config S K α) := by
  refine .of_forall fun _ ε h => .of_forall fun n _ => .of_forall fun i => ?_
  rw [map_zero,map_zero,map_zero]
  exact hunt_refl here_zero (by simp) (by positivity)


variable [Nonempty α] {x : Config S K α}

lemma returns_record (p : S.Site) (f : α → β) :
    d.Returns M (record p f) := by
  filter_upwards [eventually_finset_mem_atTop p] with s h ε hε
  refine .of_forall fun n _ => .of_forall fun i => ?_
  rw [raw_record,boxes_record, repeatBy_stamp]
  exact hunt_refl (here_stamp h _) rfl (by positivity)


lemma returns_sensor (hz : 0 ≤ z.size) (hr : 0 < d.reserve M z) :
    d.Returns M (sensor (S:=S) z) := by
  filter_upwards [eventually_finset_mem_atTop (S.core z.plus),
    eventually_finset_mem_atTop (S.core z.minus)] with s hp hq ε hε
  obtain ⟨W,hW⟩ := d.width_bounded s
  obtain ⟨a,ha,h⟩ := exists_between (lt_min hε hr)
  have hd := sub_pos.mpr (lt_min_iff.mp h).1
  filter_upwards [eventually_gt_atTop 0,
    (bins_small.const_mul W).eventually_lt_const (by rwa [mul_zero] : W*0 < a),
    ((tendsto_const_nhds (x:=gapDrag M z)).div_atTop tendsto_natCast_atTop_atTop).eventually_lt_const hd]
    with n hn hb hg p
  have npos : (0:ℝ) < n := by positivity
  have c := (div_lt_iff₀ npos).mp hg
  have g := ((d.trim_ideal p hz).neg.const_mul (n:ℝ)).add_const (gapDrag M z)
  rw [neg_zero,mul_zero,zero_add] at g
  filter_upwards [hW p,g.eventually_lt_const c,
      (d.surplus_limit M hz p).eventually_const_lt (lt_min_iff.mp h).2] with i w g b
  rw [raw_sensor,boxes_sensor]
  refine d.lens_hunt i M hz hp hq ?_ ?_ (mul_le_mul_of_nonneg_left b.le npos.le)
  · rw [← mul_div_assoc,div_lt_iff₀ npos,mul_comm a] at hb
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right w (Real.log_natCast_nonneg _)) hb
  · linear_combination g.le


lemma returned [NumberField K] (m : Mean (d.Rep S)) (hx : x.Valid) (h : d.Returns M x) :
    Tendsto (fun n => ticket m d.σ M n x) atTop (𝓝 (d.toll m x)) := by
  refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => ?_⟩
  swap
  · filter_upwards [eventually_gt_atTop 0] with n hn using (d.ticket_upper M m hn hx).trans_lt hb
  obtain ⟨ε,hε,e⟩ := exists_between (sub_pos.mpr ha)
  obtain ⟨s,hs⟩ := h.exists
  filter_upwards [eventually_gt_atTop 0,hs _ hε] with n hn g
  suffices d.toll m x ≤ ticket m d.σ M n x + ε by linarith
  refine ((d.quote_spot m hx).le' ((peak_quote M hn d m hx).add (quote_const ..))) fun p => ?_
  filter_upwards [g p] with i h
  obtain ⟨y,hy,_,b,eb,lo⟩ := h.offer here_zero (by rw [zero_add]; exact d.block_spot i n hx)
  rw [zero_add] at eb
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ)<n)
  rw [mul_add]
  exact lo.trans (add_le_add (EReal.coe_le_coe_iff.mp (eb.ge.trans (le_peak hn hx.sep hy))) le_rfl)


def flat (r : ℝ) : Mesh where
  gap _ _ := max 1 r
  pos _ _ := lt_max_of_lt_left zero_lt_one


omit [Nonempty α] in
lemma reserve_eventually (hz : 0 < z.size) :
    ∀ᶠ r in atTop, 0 < d.reserve (flat r) z := by
  let c := 2*z.size * Real.log 2 + d.tollLoss z
  filter_upwards [eventually_gt_atTop (c * 2 / z.size / z.band.a)] with r hr
  rw [reserve,sub_pos,shadow,lt_div_iff₀ zero_lt_two,← div_lt_iff₀ hz,← div_lt_iff₀ z.band.pos]
  exact lt_max_of_lt_right hr


lemma returns_flat (hx : Strict x) :
    ∀ᶠ r in atTop, d.Returns (flat r) x := by
  induction x using Config.induction_on
  case add f g =>
    filter_upwards [f (strict_add.mp hx).1,g (strict_add.mp hx).2] with r a b using a.add b
  case zero => exact .of_forall fun _ => d.returns_zero _
  case record => exact .of_forall fun _ => d.returns_record _ _ _
  case mask =>
    rw [Config.mask,strict_sensor] at hx
    filter_upwards [d.reserve_eventually hx] with r h using d.returns_sensor _ hx.le h


def ratio (b : Band) (m : ℝ) :=
  Real.log 2 + Real.log ((m*b.a+b.b)/(b.a+b.b))
end Inner


/-- Standard cold return mesh. -/
def standard : Mesh where
  gap b m := max 1 (4 * (Inner.ratio b m + 1) / b.a)
  pos _ _ := lt_max_of_lt_left zero_lt_one

namespace Inner

variable (d : Inner K L) (i : d.State S) (M : Mesh) {z : Sensor K α}

variable [Finite α] (hk : d.k = 0)

include hk


lemma reserve_standard (hz : 0 < z.size) :
    0 < d.reserve standard z := by
  rw [reserve,sub_pos,shadow,lt_div_iff₀ zero_lt_two,tollLoss,d.dust_zero hk,loss_unit]
  have h : 4 * (ratio z.band (count z.read) + 1) / z.band.a ≤ standard.step z :=
    le_max_right _ _
  rw [div_le_iff₀ z.band.pos] at h
  unfold ratio at h
  linear_combination z.size * h + 4*hz


lemma returns_standard [Nonempty α] {x : Config S K α} (hx : Strict x) :
    d.Returns standard x := by
  induction x using Config.induction_on
  case add f g => exact (f (strict_add.mp hx).1).add (g (strict_add.mp hx).2)
  case zero => exact d.returns_zero _
  case record => exact d.returns_record _ _ _
  case mask =>
    rw [Config.mask,strict_sensor] at hx
    exact d.returns_sensor _ hx.le (d.reserve_standard hk hx)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Rail -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Rent drift along rails -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


open Geo PF
namespace Truss
variable {T : Truss K α}

/-- Three clock points on train. -/
structure Rail (T : Truss K α) (S : Scene) where
  train : T.Train S
  x : ℝ
  y : ℝ
  r : ℝ

namespace Rail

variable (g : T.Rail S)

def clock (u : Knot) := (1-coord g.r u)*g.x + coord g.r u*g.y
def site (d) (u) := g.train.site d (g.clock u)
def pos (z : Grid T.Leg) := g.train.park (g.clock ∘ z)

lemma placement (z : Grid T.Leg) : place g.site z = seat (g.pos z) := by
  rw [pos,Train.seat_park]; rfl

def diff (d) := g.train.speed d * (g.y-g.x)
def length (d) := |g.diff d|
def pitch (e : T.Election n) (t d) :=
  if 0 ≤ g.diff d then e.grade t d else -e.grade t d

variable (e : T.Election n)

lemma pitch_abs (t d) : |g.pitch e t d| = |e.grade t d| := by
  unfold pitch; split <;> simp

lemma pitch_mul (t d) :
    g.length d * g.pitch e t d = g.diff d * e.grade t d := by
  unfold length pitch
  split
  · rw [abs_of_nonneg ‹_›]
  · rw [abs_of_neg (lt_of_not_ge ‹_›),neg_mul_neg]


lemma rent_park (t : ℝ) (a : T.Leg → ℝ) :
    (e.script t).rent (g.train.park a) =
      (e.script t).rent (g.train.ride 0) +
        ∑ d, a d * g.train.speed d * e.grade t d := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [Election.grade,Train.speed,Script.rent_eq,Train.ride,Train.park,
    Train.plusAt,Train.minusAt,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold Election.gap Election.script Script.gap; dsimp; ring


lemma drift (t : ℝ) :
    Drift g.r g.length (g.pitch e t) (fun z => (e.script t).rent (g.pos z)) := by
  intro z d u
  dsimp only [pos]
  rw [pitch_mul,rent_park,rent_park,add_assoc,add_right_inj]
  rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp [clock,diff]
    ring
  · intro d' _ hne; simp [hne]


lemma pitch_cap [Finite α] [Nonempty α] :
    ∃ C, ∀ t, 1 ≤ t → ∀ d, mass ((e.script t).layout.Leg d) ≤ C + |g.pitch e t d| := by
  choose c hc using e.leg_grade
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C,fun t ht d => ?_⟩
  rw [pitch_abs]
  exact (hc d t ht).trans (add_le_add (hC (Set.mem_range_self _)) (le_abs_self _))


variable {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ} (p : Rep S v na k)

lemma error (d : T.Leg) (x y : ℝ) :
    Tendsto (fun i : State S v na k =>
      abs (i.price.dist (g.train.site d x) (g.train.site d y) - |g.train.speed d * (x-y)|) *
        (1 + |e.grade i.t d|)) p.f (𝓝 0) := by
  cases d
  · rename_i d
    simp [Election.grade]
    simpa using! ((p.good.step ((g.train.car d).step x y)).sub_const |(g.train.car d).rate * (x-y)|).abs
  · rename_i d
    obtain ⟨a,b,ha,hb,h⟩ := g.train.faster d x y
    simp_rw [ha,hb,← h]

    simp_rw [mul_add,mul_one,← abs_mul]
    have hnorm := (p.good.step (.core a b)).sub_const (dist a b)
    obtain ⟨w,hw⟩ := e.grade_affine (.inr d)
    have hadd := ((p.good.core_fast a b).mul_const w).add
      (hnorm.mul_const (e.grade 1 (.inr d)))
    convert hnorm.abs.add hadd.abs using 2
    · rw [hw]
      congr 2; ring

    · simp


lemma near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in p.f, ∀ d,
      Near i.price.dist (g.site d) g.r (g.length d) (g.pitch e i.t d) η := by
  simp only [Near,eventually_all]
  intro d a b
  have he : |coord g.r a - coord g.r b| * g.length d =
      |g.train.speed d * (g.clock a - g.clock b)| := by
    rw [length,diff,← abs_mul]
    congr 1
    unfold clock
    ring
  simp_rw [pitch_abs,he]
  exact (g.error e p d ..).eventually (ge_mem_nhds hη)


lemma site_cap :
    ∃ C, ∀ᶠ i in p.f, i.price.dist 0 0 ≤ C ∧ ∀ d u, i.price.dist 0 (g.site d u) ≤ C := by
  let f : Option (T.Leg × Knot) → S.Site := fun x =>
    Option.elim x 0 (fun y => g.site y.1 y.2)
  have hb x : ∃ c, ∀ᶠ i in p.f, i.price.dist 0 (f x) ≤ c := by
    obtain ⟨d,h⟩ := step_zero (f x)
    exact (p.good.step h).isBoundedUnder_le
  choose c hc using hb
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  exact ⟨C,(eventually_all.mpr hc).mono fun i hi => ⟨(hi none).trans (hC (Set.mem_range_self _)),
    fun d u => (hi (some (d,u))).trans (hC (Set.mem_range_self _))⟩⟩
end Rail
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Fence -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Local barrier principle -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


/-- Local convexity on a neighborhood suffices to go below a chord. -/
lemma below_chord {f : ℝ → ℝ}
    (h : ∀ s ∈ Set.Icc 0 1, ∃ U, IsOpen U ∧ s ∈ U ∧ ConvexOn ℝ U f)
    {t} (ht : t ∈ Set.Icc 0 1) :
    f t ≤ (1-t) * f 0 + t * f 1 := by
  have cont : ContinuousOn f (Set.Icc 0 1) := by
    intro s hs
    obtain ⟨U,o,m,c⟩ := h s hs
    exact ((c.continuousOn o).continuousAt (o.mem_nhds m)).continuousWithinAt
  let g s := f s - ((1-s) * f 0 + s * f 1)
  apply sub_nonpos.mp
  change g t ≤ 0
  by_contra! ht'
  let k s := g s + (g t)*s*(s-1)
  have cn : ContinuousOn k (Set.Icc 0 1) := by unfold k g; fun_prop
  obtain ⟨u,hu,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨t,ht⟩ cn
  have pos : 0 < k u := lt_of_lt_of_le (by
    change 0 < k t
    rw [show k t = g t*((t-1/2)^2+3/4) by unfold k;ring]
    positivity) (hm ht)
  have iu : 0 < u := lt_of_le_of_ne hu.1 (by rintro rfl; simp [k,g] at pos)
  have ju : u < 1 := lt_of_le_of_ne hu.2 (by rintro rfl; simp [k,g] at pos)


  obtain ⟨U,o,m,c⟩ := h u hu
  obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (o.mem_nhds m) (Icc_mem_nhds iu ju))
  let d := r/2
  have hd : 0 < d := by positivity
  have hp := sub (show u+d ∈ Metric.ball u r by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold d;constructor <;> linarith)
  have hq := sub (show u-d ∈ Metric.ball u r by rw [Metric.mem_ball,Real.dist_eq,abs_lt]; unfold d;constructor <;> linarith)
  have hcv := c.2 hp.1 hq.1 (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, show 1/2*(u+d) + 1/2*(u-d) = u by ring] at hcv
  have gd := mul_pos ht' (sq_pos_of_pos hd)
  have gp := hm hp.2
  have gq := hm hq.2
  unfold k g at gp gq; unfold g at gd
  simp only [Set.mem_ofPred_eq] at gp gq
  linarith only [gp,gq,hcv,gd]
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Sky -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Ticket convexity -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField
open scoped Pointwise

variable {S : Scene} {K L α β : Type} [Field K] [Field L] {n : ℕ}


open Geo PF

variable [Finite α] [Nonempty α]
  {v : AbsoluteValue L ℝ} {na : Bool} {k : ℝ} (σ : K →+* L)

namespace Truss
variable {T : Truss K α} (m : Mesh)


lemma Script.cover (s : Script T n) (p : T.Pos S) (hp : T.Separates)
    (i : State S v na k) (b : ℝ) :
    cost (s.act (plain i.price) σ p) ≤ b ↔
      i.price.val (s.layout.map (seat p)) (σ ∘ s.tensor) ≤ ↑(s.rent p + b) := by
  have h : σ ∘ s.tensor ≠ 0 := fun e =>
    s.tensor_ne hp (funext (fun x => σ.injective (by simpa using congrFun e x)))
  rw [cost_act s hp,EReal.coe_le_coe_iff, i.price.val_eq_real _ h,WithBot.coe_le_coe,
    sub_le_iff_le_add',plain]


lemma envelope (hn : 0 < n) (p : T.Pos S) (hp : T.Separates)
    (i : State S v na k) (b : ℝ) :
    n * play σ m n (showAt p) i ≤ b ↔
      ∀ o, let s := (Election.mk (T:=T) (n:=n) m o).script i.t
        i.price.val (s.layout.map (seat p)) (σ ∘ s.tensor) ≤ ↑(s.rent p + b) := by



  have hs := (sep_iff p).mpr hp
  constructor
  · intro h o
    exact (Script.cover σ _ _ hp _ _).mp
      ((le_peak hn hs ((Election.mk m o).script _ |>.act_mem ..)).trans (EReal.coe_le_coe h))
  intro h
  obtain ⟨u,hu,e⟩ := peak_witness (plain i.price) σ m i.t hn hs
  rw [acts] at hu
  obtain ⟨o,rfl⟩ := hu
  exact EReal.coe_le_coe_iff.mp (e.ge.trans ((Script.cover σ _ _ hp _ _).mpr (h o)))


namespace Rail
variable (g : T.Rail S)

lemma local_bound (hr : g.r ∈ Set.Ioo 0 1) (hs : T.Separates) (p : Rep S v na k)
    (hn : 0 < n) (f : Grid T.Leg → ℝ)
    (hf : ∀ z, ∀ᶠ i in p.f, n * play σ m n (showAt (g.pos z)) i ≤ f z)
    (b : ℝ) (hb : (1-g.r) * f (fun _ => .L) + g.r * f (fun _ => .R) < b) :
    ∀ᶠ i in p.f, n * play σ m n (showAt (g.pos (fun _ => .M))) i ≤ b := by
  simp only [envelope σ m hn _ hs,eventually_all]

  intro o
  let e : Election T n := ⟨m,o⟩
  obtain ⟨A,hA⟩ := g.site_cap p
  obtain ⟨B,hB⟩ := g.pitch_cap e
  let C := max 0 (max A B)
  have ac : A ≤ C := le_max_of_le_right (le_max_left ..)
  have bc : B ≤ C := le_max_of_le_right (le_max_right ..)
  obtain ⟨η,hη,slope⟩ := landscape (length:=g.length) hr (fun _ => abs_nonneg _)
    hb (show 0 ≤ C from le_max_left ..)
  filter_upwards [eventually_all.mpr hf,hA,g.near e p hη] with i hi hia hin
  rw [← placement]
  refine slope i.price _ 0 (hia.1.trans ac) (fun d u => (hia.2 d u).trans ac)
    _ hin _ (g.drift e i.t) _ _ (fun d =>
      (hB i.t (by exact_mod_cast i.pos) d).trans (add_le_add bc le_rfl)) ?_
  intro z
  rw [placement]
  exact (envelope σ m hn _ hs _ _).mp (hi z) o


private lemma pass {J : Type} (l r x : J)
    {μ : Mean (Rep S v na k)} {f : J → State S v na k → ℝ} {F : J → ℝ} {t : ℝ}
    (hf : ∀ j, Quote μ (f j) (F j))
    (h : ∀ (p : Rep S v na k) (y : J → ℝ), (∀ j, ∀ᶠ i in p.f, f j i ≤ y j) →
      ∀ b, (1-t)*y l + t*y r < b → ∀ᶠ i in p.f, f x i ≤ b) :
    F x ≤ (1-t)*F l + t*F r := by
  apply le_of_forall_pos_le_add
  intro ε hε
  refine (hf x).le' ((((hf l).const_mul _).add ((hf r).const_mul _)).add
    (quote_const μ ε)) fun p => ?_
  let w j := resolve (f j) p
  have hf' j : Tendsto (f j) p.f (𝓝 (w j)) := (hf j).stable p
  let b := (1-t)*w l + t*w r + ε/2
  have hh := h p (fun j => w j + ε/4) (fun j => (hf' j).eventually (ge_mem_nhds (by linarith)))
    b (by unfold b;linarith)
  exact EventuallyLE.trans (g:=fun _ => b) hh (((((hf' l).const_mul (1-t)).add ((hf' r).const_mul t)).add_const ε).eventually
    (le_mem_nhds (show b < _ by unfold b;linarith)))


end Rail
variable [NumberField K] {σ} (μ : Mean (Rep S v na k)) (hσ : Mode σ v na k) (hn : 0 < n)

include hσ hn

lemma Rail.ride_bound (g : T.Rail S) (hr : g.r ∈ Set.Ioo 0 1)
    (hv : ∀ z, (showAt (g.pos z)).Valid) :
    ticket μ σ m n (showAt (g.train.ride ((1-g.r)*g.x + g.r*g.y))) ≤
      (1-g.r) * ticket μ σ m n (showAt (g.train.ride g.x)) +
        g.r * ticket μ σ m n (showAt (g.train.ride g.y)) := by
  have hs := (sep_iff _).mp (hv (fun _ => .L)).sep
  have h := pass (t:=g.r) (fun _ => .L) (fun _ => .R) (fun _ => .M)
    (fun z => (play_quote μ hσ m hn (hv z)).const_mul n)
      (fun p => g.local_bound σ m hr hs p hn)
  rw [mul_left_comm (1-g.r),mul_left_comm g.r,← mul_add] at h
  have := le_of_mul_le_mul_left h (by positivity)
  simpa [Rail.pos, Function.comp_def,Rail.clock,coord, Train.ride]


lemma Train.local_convex {c : T.Train S} {U : Set ℝ} (h : c.Track U) :
    ConvexOn ℝ U (fun t => ticket μ σ m n (showAt (c.ride t))) := by
  refine convexOn_iff_forall_pos.mpr ⟨h.convex,?_⟩
  intro x hx y hy a b ha hb he
  obtain rfl : a = 1-b := by linarith
  refine Rail.ride_bound m μ hσ hn ⟨c,x,y,b⟩ (show b ∈ _ from ⟨hb,by linarith⟩) (fun z =>
    h.valid fun d => ?_)
  have hz := coord_mem (t:=b) ⟨hb.le,by linarith⟩ (z d)
  exact h.convex hx hy (sub_nonneg.mpr hz.2) hz.1 (sub_add_cancel ..)


end Truss

open Truss

lemma ticket_convex [NumberField K] {σ} (μ : Mean (Rep S v na k))
    (hσ : Mode σ v na k) (m : Mesh) (hn : 0 < n)
    {x y z : Config S K α} (hx : Interior x) (hy : Interior y)
    {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hz : Mix t x y z) :
    ticket μ σ m n z ≤ (1-t)*ticket μ σ m n x + t*ticket μ σ m n y := by
  obtain ⟨T,p,q,r,rfl,rfl,rfl,h⟩ := represent hz
  obtain ⟨c,rfl,rfl,rfl⟩ := Train.lift h
  refine below_chord (f:=fun s => ticket μ σ m n (showAt (c.ride s))) (fun s hs => ?_) ht
  obtain ⟨U,o,u,g⟩ := c.track_nhds (c.interior_ride hx hy hs)
  exact ⟨U,o,u,c.local_convex m μ hσ hn g⟩
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Lift -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Extension frames -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


open WireGeometry

lemma mix_dist {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {t : ℝ}
    (ht : t ∈ Set.Icc 0 1) (x y : E) :
    Between dist x y ((1-t) • x + t • y) t := by
  simp only [Between, dist_eq_norm,
    show x - ((1-t) • x + t • y) = t • (x-y) by module,
    show (1-t) • x + t • y - y = (1-t) • (x-y) by module,
    norm_smul,Real.norm_of_nonneg ht.1,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]
  exact ⟨trivial,trivial⟩

namespace Inner

local instance : OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Geometry := Geo.geometry

abbrev Tower (S : Scene) := S.Site ⊕ (S.Site × S.Site)

variable (d : Inner K L) {t : ℝ} (ht : t ∈ Set.Icc 0 1)

include ht in
lemma exists_w (i : d.State S) :
    ∃ w : Window (d.price i) t (Tower S), ∀ l r,
      Between w.q.d (w.inc l) (w.inc r) (.inr (l,r)) t := by
  obtain ⟨U,q,h,b⟩ := Price.Geometry.insert_many (d.price i) Prod.fst Prod.snd _ (fun _ => ht)
  exact ⟨⟨U,q,Sum.inl,h,ht⟩,fun l r => b (l,r)⟩


def window (i : d.State S) := (d.exists_w ht i).choose

def lane (i : d.State S) (l r : S.Site) : Lane (d.window ht i) :=
  ⟨l,r,.inr (l,r),(d.exists_w ht i).choose_spec l r⟩

lemma window_dist (i : d.State S) (x y : S.Site) :
    (d.window ht i).q.d ((d.window ht i).inc x) ((d.window ht i).inc y) = i.price.dist x y :=
  Price.Extends.d (d.window ht i).extends_price x y

lemma core_path (p : d.Rep S) (x y : ℝ) :
    ∀ᶠ i in p.f, (d.window ht i).Paths (S.core x) (S.core y) (S.core ((1-t)*x+t*y)) := by
  filter_upwards [exact_core p x y,exact_core p x ((1-t)*x+t*y),
    exact_core p ((1-t)*x+t*y) y] with i e a b
  rw [Window.Paths,Between,window_dist,window_dist,window_dist,e,a,b]
  exact mix_dist ht x y

def gap (l r m : S.Site) (i : d.State S) :=
  (d.window ht i).q.d (.inr (l,r)) ((d.window ht i).inc m)

lemma gap_sq (l r m : S.Site) (i : d.State S) :
    d.gap ht l r m i ^ 2 ≤
      (1-t)*i.price.dist l m ^ 2 + t*i.price.dist m r ^ 2 -
        t*(1-t)*i.price.dist l r ^ 2 := by
  rw [← d.window_dist ht i,← d.window_dist ht i,← d.window_dist ht i]
  rw [(d.window ht i).q.d_comm _ ((d.window ht i).inc r)]
  exact Price.Geometry.cat _ ht (d.lane ht i l r).fits _


lemma gap_tendsto (p : d.Rep S) {l r m : S.Site} (h : Scene.Mix t l r m) :
    Tendsto (d.gap ht l r m) p.f (𝓝 0) := by
  cases h
  rename_i a l r
  let x := (1-t) • l + t • r
  have e : (1-t)*dist l x^2 + t*dist x r^2 - t*(1-t)*dist l r^2 = 0 := by
    rw [(mix_dist ht l r).1,(mix_dist ht l r).2]
    ring
  have h := ((((p.good.step (.apt a l x)).pow 2).const_mul (1-t)).add
    (((p.good.step (.apt a x r)).pow 2).const_mul t)).sub
    (((p.good.step (.apt a l r)).pow 2).const_mul (t*(1-t)))
  rw [e] at h
  have g := h.sqrt
  rw [Real.sqrt_zero] at g
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds g
    (fun i => (d.window ht i).q.d_nonneg ..)
    (fun i => Real.le_sqrt_of_sq_le (d.gap_sq ht _ _ _ i))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Moving -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Convexity of inner costs -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

open Filter Topology Config NumberField

variable {S : Scene} {K L α β : Type} [Field K] [Field L]


namespace Inner

variable (d : Inner K L) {t : ℝ} (ht : t ∈ Set.Icc 0 1)

def tween (x y : Sensor K α) (t : ℝ) : Sensor K α :=
  ⟨x.band, x.read, (1-t)*x.center+t*y.center, (1-t)*x.size+t*y.size⟩

private lemma lens_couple {x y : Sensor K α} (hb : x.band = y.band)
    (h : x.read = y.read) (hx : 0 ≤ x.size) (hy : 0 ≤ y.size) :
    ∃ fee, ∀ p : d.Rep S,
      Tendsto fee p.f (𝓝 0) ∧ ∀ᶠ i in p.f,
        Convoy (d.window ht i) (d.lens i x) (d.lens i y) (d.lens i (tween x y t)) (fee i) := by
  let z := tween x y t
  have hz : 0 ≤ z.size := add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx) (mul_nonneg ht.1 hy)
  refine ⟨fun i => -d.trim i z - ((1-t)*(-d.trim i x)+t*(-d.trim i y)), fun p => ⟨?_,?_⟩⟩
  · have hh := ((d.trim_ideal p hz).neg.sub (((d.trim_ideal p hx).neg.const_mul (1-t)).add
      ((d.trim_ideal p hy).neg.const_mul t)))
    simp only [neg_zero,mul_zero,add_zero,sub_zero] at hh
    apply hh.congr
    intro
    simp only [ideal,z,tween,hb]
    ring
  filter_upwards [d.core_path ht p x.plus y.plus,d.core_path ht p x.minus y.minus] with i a b
  have g : Convoy (d.window ht i) (d.openSensor i x) (d.openSensor i y) (d.openSensor i z) 0 := by
    unfold openSensor
    rw [show d.signal y = d.signal x by funext; simp [signal,h]]
    apply convoy_scope
    · simp only [front,(show z.plus = (1-t)*x.plus+t*y.plus by simp [z,tween,Sensor.plus]; ring)]
      exact a
    · simp only [rear,show z.minus = (1-t)*x.minus+t*y.minus by simp [z,tween,Sensor.minus]; ring]
      exact b
    · simp [front,z,tween,hb]; ring
    · simp [rear,z,tween,hb]; ring
  simpa only [zero_add] using! g.add (convoy_coin (-d.trim i x) (-d.trim i y) (-d.trim i z))


variable [Finite α] [Nonempty α]

lemma stasis (i : d.State S) (x : Config S K α) :
    Convoy (d.window ht i) (d.raw i x) (d.raw i x) (d.raw i x) 0 := by
  induction x using Config.induction_on with
  | zero => rw [map_zero]; exact convoy_zero
  | add _ _ a b => rw [map_add]; exact a.plus b
  | record => rw [raw_record]; exact convoy_stamp_refl ..
  | mask =>
    rw [raw_sensor,lens]
    exact (convoy_scope_refl ..).plus (convoy_coin_refl _)


variable {x y z : Config S K α}

lemma couple (hx : x.Good) (hy : y.Good) (h : Mix t x y z) :
    ∃ fee, ∀ p : d.Rep S,
      Tendsto fee p.f (𝓝 0) ∧ ∀ᶠ i in p.f,
        Convoy (d.window ht i) (d.raw i x) (d.raw i y) (d.raw i z) (fee i) := by
  induction h with
  | refl x =>
    exact ⟨_,fun _ => ⟨tendsto_const_nhds,.of_forall fun i => d.stasis ht i x⟩⟩
  | add _ _ a b =>
    rw [good_add] at hx hy
    obtain ⟨f,hf⟩ := a hx.1 hy.1
    obtain ⟨g,hg⟩ := b hx.2 hy.2
    refine ⟨fun i => f i + g i, fun p => ⟨by simpa using (hf p).1.add (hg p).1,?_⟩⟩
    filter_upwards [(hf p).2,(hg p).2] with i u v
    simpa only [map_add] using u.add v
  | @mask b f c s c' s' =>
    simp only [raw_sensor,Config.mask]
    exact d.lens_couple ht rfl rfl (good_mask.mp hx) (good_mask.mp hy)
  | @record l r m _ f h =>
    refine ⟨fun i => d.gap ht l r m i * rangeLog f, fun p =>
      ⟨by simpa using (d.gap_tendsto ht p h).mul_const (rangeLog f), .of_forall fun i => ?_⟩⟩
    rw [raw_record,raw_record,raw_record]
    exact convoy_stamp (d.lane ht i l r) f m


include ht in
lemma toll_convex (m : Mean (d.Rep S)) (hx : x.Valid) (hy : y.Valid) (h : Mix t x y z) :
    d.toll m z ≤ (1-t)*d.toll m x + t*d.toll m y := by
  obtain ⟨fee,hf⟩ := d.couple ht hx.good hy.good h
  have hz := h.valid ht hx hy
  refine ((d.quote_spot m hz).le' ((((d.quote_spot m hx).const_mul _).add
    ((d.quote_spot m hy).const_mul _)).add (quote m fun p => (hf p).1)) ?_).trans_eq (add_zero _)
  intro p
  filter_upwards [(hf p).2] with i g
  rw [← EReal.coe_le_coe_iff,d.spot_coe hz]
  exact g.le _ (d.spot_coe hx i).ge (d.spot_coe hy i).ge
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_RankCircuits_Aero_Flex -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

/-! # Flexing the board -/

section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical

namespace Inner
open Chip Spectrum Set Filter Topology
variable {S : Scene} {K L : Type} [Field K] [Field L]
  (d : Inner K L) (i : d.State S)
open Spool
variable {R α β : Type} (n : ℕ)

variable {u : ℝ} (hu : u ∈ Icc 0 1)
  {t w j : Extras S R L α}

lemma solder_stasis (e : Extra S R L α) :
    Convoy (d.window hu i) (d.solder i n e) (d.solder i n e) (d.solder i n e) 0 := by
  cases e with
  | tap => exact convoy_port_refl ..
  | split =>
    rw [solder,fork,Spool.packet,bank_singleton,bank_sum]
    exact (((convoy_sum fun _ _ => convoy_port_refl ..).plus (convoy_port_refl ..)).plus
      (convoy_port_refl ..)).plus (convoy_coin_refl _)

lemma solders_stasis (t : Extras S R L α) :
    Convoy (d.window hu i) (d.solders i n t) (d.solders i n t) (d.solders i n t) 0 := by
  induction t using Multiset.induction_on with
  | empty => rw [map_zero]; exact convoy_zero
  | cons e t ih =>
    rw [← Multiset.singleton_add,map_add,solders_one]
    exact (d.solder_stasis i n hu e).plus ih

variable (r : d.Rep S)

lemma prong_convoy (z : Signal R L α) (x y : ℝ) {a b e : ℝ} (h : e ≤ (1-u)*a + u*b) :
    ∀ᶠ i in r.f, Convoy (d.window hu i)
      (d.prong i ⟨S.core x,a⟩ z)
      (d.prong i ⟨S.core y,b⟩ z)
      (d.prong i ⟨S.core ((1-u)*x+u*y),e⟩ z) 0 := by
  filter_upwards [d.core_path hu r x y] with i hi
  refine convoy_port _ hi ?_
  change e / _ ≤ (1-u)*(a/_) + u*(b/_)
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right h (by positivity)

lemma solders_convoy (h : Mix u t w j) :
    ∀ᶠ i in r.f, Convoy (d.window hu i)
      (d.solders i n t) (d.solders i n w) (d.solders i n j) 0 := by
  induction h with
  | refl => exact .of_forall fun i => d.solders_stasis i n hu _
  | add _ _ h g =>
    filter_upwards [h,g] with i a b
    rw [map_add,map_add,map_add]
    exact a.plus b
  | tap =>
    simp only [solders_one,solder]
    exact d.prong_convoy hu r _ _ _ le_rfl

variable [Finite α] [Nonempty α] {c a b : Config S K α}

lemma board_convoy (ha : a.Good) (hb : b.Good) (h : Config.Mix u a b c) (g : Mix u t w j) :
    ∃ fee, Tendsto fee r.f (𝓝 0) ∧
      ∀ n, ∀ᶠ i in r.f, Convoy (d.window hu i)
        (d.board i n a t) (d.board i n b w) (d.board i n c j) (fee i) := by
  obtain ⟨fee,hf⟩ := d.couple hu ha hb h
  refine ⟨fee,(hf r).1,fun n => ?_⟩
  filter_upwards [(hf r).2,d.solders_convoy n hu r g] with i h₁ h₂
  simpa only [add_zero] using! (h₁.issue feed).add h₂

lemma board_stasis (c : Config S K α) (t : Extras S R L α) :
    Convoy (d.window hu i) (d.board i n c t) (d.board i n c t) (d.board i n c t) 0 :=
  ((d.stasis hu i c).issue feed).plus (d.solders_stasis i n hu t)

include hu in
lemma board_bridge (c : Config S K α) {z : Signal R L α} {x y a b e : ℝ}
    (hx : Has t n z ⟨S.core x,a⟩)
    (hy : Has t n z ⟨S.core y,b⟩)
    (h : e ≤ (1-u)*a + u*b) :
    ∀ᶠ i in r.f,
      Spool.play (d.board i n c t + d.prong i ⟨S.core ((1-u)*x+u*y),e⟩ z) ≤
        Spool.play (d.board i n c t) := by
  filter_upwards [d.prong_convoy hu r z x y h] with i hi
  have g := (d.board_stasis i n hu c t).plus hi
  rw [(d.board_has i n c hx).eq, (d.board_has i n c hy).eq] at g
  by_contra! bad
  obtain ⟨w,h₁,h₂⟩ := EReal.exists_between_coe_real bad
  apply h₂.not_ge
  exact (g.le echo h₁.le h₁.le).trans_eq (congrArg _ (by ring))
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end

/- OAI_NumberTheory_EllipticRank_Gate_Lesson_Pair -/
section
/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2. -/

section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Gate

open OAI.NumberTheory.RankCircuits DeskTheory DeskTheory.Proof
open Flow (Test)
open LEX LEX.Env LEX.Env.Trace
open scoped Classical
variable {E : Env} {τ : E.Trace} {A B : Exact E.Ω}
variable {F G : Type} {f : E.Ω → F} {g : E.Ω → G}

lemma tap_pair_lo (d) : tap f d + tap g d ≤ tap (fun t => (f t,g t)) d :=
  Test.both (Test.exact_le.mpr fun _ _ a => congrArg Prod.fst (a.eq le_rfl))
    (Test.exact_le.mpr fun _ _ a => congrArg Prod.snd (a.eq le_rfl))

lemma tap_pair_hi (d) : tap (fun t => (f t,g t)) d ≤ tap f d + tap g d :=
  Test.exact_le.mpr fun _ _ a => Prod.ext (a.eq Test.fst_le) (a.eq Test.snd_le)

lemma H_taps (h : τ.Good A) (l : τ.Live A f) (m : τ.Live A g) :
    τ.H A (fun t => (f t,g t)) = τ.p (A.stamp 0 + (tap f 1 + tap g 1)) :=
  (h.read (l.pair m) 1).p_congr (add_le_add le_rfl (tap_pair_hi 1))
    (add_le_add le_rfl (tap_pair_lo 1))

lemma H_pair_eq {s : Finset E.Root}
    (h : τ.Good A) (j : (start s).Good B) (d : Disjoint τ.roots s)
    (l : τ.Live A f) (m : (start s).Live B g) :
    (τ.enlarge s).H (A+B) (fun t => (f t,g t)) = τ.H A f + (start s).H B g := by
  rw [H_taps (h.enlarge j d) (l.enlarge_left _ _) (m.enlarge_right _ _),
    Test.add_stamp, add_add_add_comm]
  exact (h.read l 1).enlarge_p (j.read m 1) d

variable {p : Station E.C G} (w : E.Seat p)

lemma H_self : (start {w.root}).H (tap w.sym) w.sym = E.rate p :=
  ((w.good 0).read .refl 1).p_congr
    (Test.both (Test.exact_mono zero_le_one) le_rfl) Test.snd_le
    |>.trans ((w.p_start 1).trans (one_mul _))

lemma H_fresh (h : τ.Good A) (n : w.root ∉ τ.roots) (l : τ.Live A f) :
    (τ.enlarge {w.root}).H (A + tap w.sym) (fun t => (f t,w.sym t)) = τ.H A f + E.rate p := by
  rw [H_pair_eq h (w.good 0) (by simpa) l .refl, H_self]
end Gate
end EllipticRank
end NumberTheory
end OAI
end
end
end
