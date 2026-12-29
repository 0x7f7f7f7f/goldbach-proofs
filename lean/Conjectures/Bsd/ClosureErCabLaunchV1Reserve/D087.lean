import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D086
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
-- OAI.NumberTheory.EllipticRank.Ambient.Blues.TwoTracks

-- OAI.NumberTheory.RankCircuits.Aero.Playbill
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
variable [NumberField K] [Finite α]
def wind (f:α → 𝓞 K) :=
  (gust_exists (NormedField.toAbsoluteValue ℂ) (fun σ:Arch K => fun a => σ (f a))).choose
lemma wind_nn (f:α → 𝓞 K) : 0 ≤ wind f:= (gust_exists ..).choose_spec.1
lemma wind_gust (f:α → 𝓞 K) (σ:Arch K) :
    Gust (NormedField.toAbsoluteValue ℂ) (fun a => σ (f a)) (wind f) :=
  (gust_exists _ (fun σ:Arch K => fun a => σ (f a))).choose_spec.2 σ
def Mesh.fees (M:Mesh) : Fees K where
  fee b f:= wind f * M.span b f
  nonneg _ _:= mul_nonneg (wind_nn _) (M.span_pos ..).le
variable [Nonempty α]
namespace Truss
variable {T:Truss K α}
omit [NumberField K] in
lemma fees_show (p:T.Pos S) (f:Fees K) :
    f.total (showAt p) = ∑ i,f.fee (T.band i) (T.read i) := by
  simp [Fees.total,showAt]
  generalize (Finset.univ:Finset T.I) = s
  induction s using Finset.induction_on <;> simp [*];rfl
lemma Script.bill (p:T.Pos S) (s:Script T n) (ht:0 ≤ s.t)
    (h:T.Separates) (σ:Arch K) (x:s.X) :
    ‖σ (s.tensor x)‖ ≤ Real.exp (s.t * (s.M.fees.total (showAt p) * n)) := by
  rw [fees_show,Finset.sum_mul,Finset.mul_sum,Real.exp_sum]
  change ‖extend σ (s.entry x)‖ ≤ _
  rcases s.entry_cases h x with h | ⟨a,h⟩
  · rw [h,map_zero,norm_zero];positivity
  rw [h,response,map_prod,norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => ?_)
  rw [map_brick]
  have hg:0 ≤ s.gap i:= (s.M.span_pos ..).le
  have hp:0 ≤ s.plus i:= cutP_nn hg _
  refine ((wind_gust (T.read i) σ).brick_le a (batch_le _ (mul_nonneg hp ht)) _).trans ?_
  apply Real.exp_le_exp.mpr
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (cutP_le hg (s.o i)) ht)
    (wind_nn (T.read i))).trans ?_
  change _ ≤ s.t * (wind (T.read i) * s.gap i * n)
  exact le_of_eq (by ring)
def Election.card (e:Election T n) (hn:0 < n) (p:T.Pos S)
    (hp:(showAt p).Valid) : PF.Card S K where
  D:= T.Leg
  round t:= (e.script t).round ((sep_iff p).mp hp.sep)
  site:= seat p
  rate:= (n:ℝ)⁻¹
  score t:= - (e.script t).rent p / n
  bill:= e.M.fees.total (showAt p)
  pos:= by positivity
  nonneg:= by rw [fees_show];exact Finset.sum_nonneg (fun _ _ => Fees.nonneg ..)
  arch:= .of_forall fun t σ x => by
    rw [div_inv_eq_mul]
    exact (e.script t).bill p (Nat.cast_nonneg t) ((sep_iff p).mp hp.sep) _ _
  format:= e.format
  leg d hd:= by
    rcases d with r | i | i
    · exact ⟨_,.of_forall fun t => e.leg_record t r⟩
    · exact (hd ⟨_,rfl⟩).elim
    · exact (hd ⟨_,rfl⟩).elim
  upper:= by
    intro L _ σ v na k h P
    have hk:0 ≤ k:= by cases h <;> positivity
    obtain ⟨C,hC⟩ := boxes_bound P σ e.M hk n hp.good
    refine ⟨C / n,hC.mono fun i hi => ?_⟩
    have h' := hi _ ((e.script i.t).act_mem ..)
    rw [Script.cost_act _ ((sep_iff p).mp hp.sep),EReal.coe_le_coe_iff] at h'
    rw [← div_eq_inv_mul,← add_div,add_comm,← sub_eq_add_neg]
    exact div_le_div_of_nonneg_right h' (Nat.cast_nonneg _)
def menu (M:Mesh) (hn:0 < n) (p:T.Pos S) (hp:(showAt p).Valid) : PF.Menu S K where
  I:= T.I → Pick n
  floor:= 0
  card o:= (Election.mk M o).card hn p hp
variable (M:Mesh) (hn:0 < n) (p:T.Pos S) (hp:(showAt p).Valid)
variable (σ:K →+* L) {v:AbsoluteValue L ℝ} {na:Bool} {k} (i:PF.State S v na k)
def Script.cashOut (s:Script T n) : ℝ:=
  i.price.real (s.layout.map (seat p)) (σ ∘ s.tensor)
lemma play_face (o:T.I → Pick n) :
    ((menu M hn p hp).card o).play σ i =
      ((Script.mk M o i.t).cashOut p σ i - (Script.mk M o i.t).rent p) / n:= by
  rw [sub_eq_add_neg,add_comm,add_div,div_eq_inv_mul _ _]
  simp only [menu,Election.card,Election.script,Script.round,Script.cashOut,PF.Card.play,
    PF.Round.cost,div_eq_inv_mul]
private lemma transfer_max {I J:Type*} (play:I → ℝ) (offer:I → J)
    {s:Set J} {value:J → EReal} {n a:ℝ} (hn:0 < n)
    (ha:IsGreatest (value '' s) ↑(n * a))
    (hs:s = Set.range offer)
    (he: ∀ i,value (offer i) = ↑(n * play i)) :
    IsGreatest (Set.range play) a:= by
  subst s
  constructor
  · obtain ⟨_,⟨i,rfl⟩,h⟩ := ha.1
    exact ⟨i,mul_left_cancel₀ hn.ne' (EReal.coe_eq_coe_iff.mp ((he i).symm.trans h))⟩
  rintro _ ⟨i,rfl⟩
  exact le_of_mul_le_mul_left (EReal.coe_le_coe_iff.mp ((he i).ge.trans
    (ha.2 ⟨_,⟨i,rfl⟩,rfl⟩))) hn
lemma play_max (m:Market S.Site L)
    (he: ∀ {X} [Finite X] (l:Layout S.Site X) f,m.q.real l f = i.price.real l f) :
    IsGreatest (Set.range fun o => ((menu M hn p hp).card o).play σ i)
      (peak m σ M n i.t (showAt p)) := by
  have hn' : (0:ℝ) < n:= by positivity
  refine transfer_max (I:=T.I → Pick n) _ (fun o => (Script.mk M o i.t).act m σ p)
    hn' (peak_max (P:=m) (σ:=σ) (M:=M) (t:=i.t) hn hp.sep) (acts ..) (fun o => ?_)
  rw [play_face,mul_div_cancel₀ _ hn'.ne',Script.cost_act _ ((sep_iff p).mp hp.sep),he,Script.cashOut]
lemma play_peak (m:Market S.Site L)
    (he: ∀ {X} [Finite X] (l:Layout S.Site X) f,m.q.real l f = i.price.real l f) :
    (menu M hn p hp).play σ i = peak m σ M n i.t (showAt p) := by
  have h:= play_max M hn p hp σ i m he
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
lemma play_scale_card {r:ℝ} (hr:0 < r) (hp' : (showAt (magnify p r)).Valid)
    (o:T.I → Pick n) :
    ((menu M hn (magnify p r) hp').card o).play σ i =
      r * (((menu M hn p hp).scale r hr).card o).play σ i:= by
  simp only [PF.Menu.scale,PF.Card.play,PF.Card.scale,menu,Election.card,
    Script.rent_magnify,seat_magnify p hr.le]
  rw [mul_add,mul_div_assoc',mul_neg,← mul_assoc r (_/_),mul_div_cancel₀ _ hr.ne']
lemma play_scale {r:ℝ} (hr:0 < r) (hp' : (showAt (magnify p r)).Valid) :
    (menu M hn (magnify p r) hp').play σ i =
      r * ((menu M hn p hp).scale r hr).play σ i:= by
  apply le_antisymm
  · apply PF.Menu.play_le
    · exact mul_nonneg hr.le (((menu M hn p hp).scale r hr).floor_le σ i)
    intro o
    erw [play_scale_card M hn p hp σ i hr hp' o]
    exact mul_le_mul_of_nonneg_left (PF.Menu.card_le ..) hr.le
  rw [← le_div_iff₀' hr]
  apply PF.Menu.play_le
  · exact div_nonneg ((menu M hn _ hp').floor_le σ i) hr.le
  intro o
  erw [le_div_iff₀' hr,← play_scale_card M hn p hp σ i hr hp' o]
  exact PF.Menu.card_le ..
end Truss
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end

-- OAI.NumberTheory.RankCircuits.Aero.Rail
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
open Geo PF
namespace Truss
variable {T:Truss K α}
structure Rail (T:Truss K α) (S:Scene) where
  train:T.Train S
  x:ℝ
  y:ℝ
  r:ℝ
namespace Rail
variable (g:T.Rail S)
def clock (u:Knot) := (1-coord g.r u)*g.x + coord g.r u*g.y
def site (d) (u) := g.train.site d (g.clock u)
def pos (z:Grid T.Leg) := g.train.park (g.clock ∘ z)
lemma placement (z:Grid T.Leg) : place g.site z = seat (g.pos z) := by
  rw [pos,Train.seat_park];rfl
def diff (d) := g.train.speed d * (g.y-g.x)
def length (d) := |g.diff d|
def pitch (e:T.Election n) (t d) :=
  if 0 ≤ g.diff d then e.grade t d else -e.grade t d
variable (e:T.Election n)
lemma pitch_abs (t d) : |g.pitch e t d| = |e.grade t d| := by
  unfold pitch;split <;> simp
lemma pitch_mul (t d) :
    g.length d * g.pitch e t d = g.diff d * e.grade t d:= by
  unfold length pitch
  split
  · rw [abs_of_nonneg ‹_›]
  · rw [abs_of_neg (lt_of_not_ge ‹_›),neg_mul_neg]
lemma rent_park (t:ℝ) (a:T.Leg → ℝ) :
    (e.script t).rent (g.train.park a) =
      (e.script t).rent (g.train.ride 0) +
        ∑ d,a d * g.train.speed d * e.grade t d:= by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp [Election.grade,Train.speed,Script.rent_eq,Train.ride,Train.park,
    Train.plusAt,Train.minusAt,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by unfold Election.gap Election.script Script.gap;dsimp;ring
lemma drift (t:ℝ) :
    Drift g.r g.length (g.pitch e t) (fun z => (e.script t).rent (g.pos z)) := by
  intro z d u
  dsimp only [pos]
  rw [pitch_mul,rent_park,rent_park,add_assoc,add_right_inj]
  rw [← sub_eq_iff_eq_add',← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem d (Finset.mem_univ _)]
  · simp [clock,diff]
    ring
  · intro d' _ hne;simp [hne]
lemma pitch_cap [Finite α] [Nonempty α] :
    ∃ C,∀ t,1 ≤ t → ∀ d,mass ((e.script t).layout.Leg d) ≤ C + |g.pitch e t d| := by
  choose c hc using e.leg_grade
  obtain ⟨C,hC⟩ := (Set.finite_range c).bddAbove
  refine ⟨C,fun t ht d => ?_⟩
  rw [pitch_abs]
  exact (hc d t ht).trans (add_le_add (hC (Set.mem_range_self _)) (le_abs_self _))
variable {v:AbsoluteValue L ℝ} {na:Bool} {k:ℝ} (p:Rep S v na k)
lemma error (d:T.Leg) (x y:ℝ) :
    Tendsto (fun i:State S v na k =>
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
    have hnorm:= (p.good.step (.core a b)).sub_const (dist a b)
    obtain ⟨w,hw⟩ := e.grade_affine (.inr d)
    have hadd:= ((p.good.core_fast a b).mul_const w).add
      (hnorm.mul_const (e.grade 1 (.inr d)))
    convert hnorm.abs.add hadd.abs using 2
    · rw [hw]
      congr 2;ring
    · simp
lemma near {η:ℝ} (hη:0 < η) :
    ∀ᶠ i in p.f,∀ d,
      Near i.price.dist (g.site d) g.r (g.length d) (g.pitch e i.t d) η:= by
  simp only [Near,eventually_all]
  intro d a b
  have he: |coord g.r a - coord g.r b| * g.length d =
      |g.train.speed d * (g.clock a - g.clock b)| := by
    rw [length,diff,← abs_mul]
    congr 1
    unfold clock
    ring
  simp_rw [pitch_abs,he]
  exact (g.error e p d ..).eventually (ge_mem_nhds hη)
lemma site_cap :
    ∃ C,∀ᶠ i in p.f,i.price.dist 0 0 ≤ C ∧ ∀ d u,i.price.dist 0 (g.site d u) ≤ C:= by
  let f:Option (T.Leg × Knot) → S.Site:= fun x =>
    Option.elim x 0 (fun y => g.site y.1 y.2)
  have hb x: ∃ c,∀ᶠ i in p.f,i.price.dist 0 (f x) ≤ c:= by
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

-- OAI.NumberTheory.RankCircuits.Aero.Ticket
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
open scoped Pointwise
variable {S:Scene} {K L α β:Type} [Field K] [Field L] {n:ℕ}
open PF
variable [Finite α] {v:AbsoluteValue L ℝ} {na:Bool} {k:ℝ}
def play (σ:K →+* L) (M:Mesh) (n:ℕ) (x:Config S K α) (i:State S v na k) :=
  peak (plain i.price) σ M n i.t x
def ticket (m:Mean (Rep S v na k)) (σ:K →+* L) (M:Mesh) (n:ℕ) (x:Config S K α) :=
  rate m (play σ M n x)
open Truss
variable [NumberField K] [Nonempty α] (m:Mean (Rep S v na k)) {σ:K →+* L}
  (hσ:Mode σ v na k) (M:Mesh) (hn:0 < n) {x:Config S K α}
include hσ in
lemma ticket_menu {T:Truss K α} (p:T.Pos S) (hp:(showAt p).Valid) :
    ticket m σ M n (showAt p) = m.avg ((menu M hn p hp).eval σ) :=
  ((menu_quote m hσ _).congr
    (fun i => play_peak M hn p hp σ i (plain i.price) (fun _ _ => rfl))).rate
include hσ hn in
lemma play_quote (hx:x.Valid) : Quote m (play σ M n x) (ticket m σ M n x) := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu m hσ M hn p hx]
  exact (menu_quote m hσ _).congr fun i =>
    play_peak M hn p hx σ i (plain i.price) (fun _ _ => rfl)
include hn in
lemma Inner.peak_quote (d:Inner K L) (m:Mean (d.Rep S)) (hx:x.Valid) :
    Quote m (fun i => peak (d.market i) d.σ M n i.t x) (ticket m d.σ M n x) := by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu m d.mode M hn p hx]
  exact (menu_quote m d.mode _).congr fun i =>
    play_peak M hn p hx d.σ i (d.market i) (fun _ _ => rfl)
section
include hσ hn
lemma ticket_nn (hx:x.Valid) : 0 ≤ ticket m σ M n x:=
  (quote_const ..).le (play_quote m hσ M hn hx) (fun _ => peak_nn hn hx.sep)
lemma ticket_mono (hx:x.Valid) {y:Config S K α} (hy:y.Good) :
    ticket m σ M n x ≤ ticket m σ M n (x+y) :=
  (play_quote m hσ M hn hx).le (play_quote m hσ M hn (hx.add hy))
    (fun _ => peak_mono hn hx.sep _)
lemma ticket_free (hx:x.Valid) {p:S.Site} {f:α → β} (h:x.Holds p f) :
    ticket m σ M n (x + record p f) = ticket m σ M n x:=
  (play_quote m hσ M hn hx.record).eq (play_quote m hσ M hn hx)
    (fun _ => peak_free hn hx.sep h)
lemma ticket_move {p q:S.Site} {d:ℝ} (h:Scene.Step p q d)
    {f:α → β} (hx:(x + record p f).Valid) :
    ticket m σ M n (x + record q f) ≤ ticket m σ M n (x + record p f) + d * rangeLog f:=
  (play_quote m hσ M hn ((valid_move_record q).mp hx)).le
    ((play_quote m hσ M hn hx).add ((step_quote m h).mul_const _)) (fun _ => peak_move hn hx.sep)
variable [Finite β] [Nonempty β]
lemma ticket_pull (hx:x.Valid) (e:β ≃ α) :
    ticket m σ M n (pull e x) = ticket m σ M n x:=
  (play_quote m hσ M hn (hx.pull e.injective)).eq (play_quote m hσ M hn hx) (fun _ => peak_pull x e)
lemma ticket_prod (hx:x.Valid) {y:Config S K β} (hy:y.Valid) :
    ticket m σ M n (x.prod y) = ticket m σ M n x + ticket m σ M n y:=
  (play_quote m hσ M hn (hx.prod hy)).eq
    ((play_quote m hσ M hn hx).add (play_quote m hσ M hn hy)) (fun _ => peak_prod hn hx hy)
end
variable (F:Formula S K)
include hn
lemma ticket_fin (hx:x.Valid) (v:FinPlace K) :
    ticket (F.hot v) v.2 M n x ≤ ticket F.cold F.σ₀ M n x:= by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu _ (.fin v.2 1 zero_lt_one) M hn p hx,
      ticket_menu _ (.cold F.σ₀) M hn p hx]
  exact F.fin _ v
lemma ticket_arch (hx:x.Valid) (σ:Arch K) :
    ticket (F.warm σ) σ M n x ≤ ticket F.cold F.σ₀ M n x + M.fees.total x:= by
  obtain ⟨T,p,rfl⟩ := exists_show x
  rw [ticket_menu _ (.arch σ 1 zero_lt_one) M hn p hx,
      ticket_menu _ (.cold F.σ₀) M hn p hx]
  refine (F.arch (menu M hn p hx) σ).trans ?_
  exact (menu_quote _ (.cold F.σ₀) _).le
    ((menu_quote _ (.cold F.σ₀) _).add (quote_const ..)) (fun _ => play_pay_le ..)
lemma ticket_scale (hx:x.Valid) {r:ℝ} (hr:0 < r) :
    ticket F.cold F.σ₀ M n (Config.scale r x) = r * ticket F.cold F.σ₀ M n x:= by
  obtain ⟨T,p,rfl⟩ := exists_show x
  have hp' : (showAt (magnify p r)).Valid:= by rw [show_magnify];exact hx.scale hr.le
  rw [← show_magnify,ticket_menu _ (.cold F.σ₀) M hn _ hp',ticket_menu _ (.cold F.σ₀) M hn p hx]
  calc
    _ = r * F.toMeans.c ((menu M hn p hx).scale r hr) :=
        (menu_quote _ (.cold F.σ₀) _).eq ((menu_quote _ (.cold F.σ₀) _).const_mul r)
          (fun _ => play_scale ..)
    _ = _:= congrArg (r * ·) (F.scale ..)
lemma ticket_pf (hx:x.Valid) (s:Finset (FinPlace K)) :
    ∑ v ∈ s,(ticket F.cold F.σ₀ M n x - ticket (F.hot v) v.2 M n x) ≤
      ∑ σ,(ticket (F.warm σ) σ M n x - ticket F.cold F.σ₀ M n x) := by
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

-- OAI.NumberTheory.RankCircuits.Aero.Wire
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
open Filter Topology Config NumberField
variable {S:Scene} {K L α β:Type} [Field K] [Field L]
namespace Inner
scoped instance decSite:DecidableEq S.Site:= fun _ _ => Classical.propDecidable _
variable (d:Inner K L) (m:Mean (d.Rep S))
section
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
def air (p:d.Rep S) (a:S.Apt E) :
    Air (d.State S) (FloorSpace E) L S.Site where
  u:= p.u
  site _:= a.site
  av:= d.w
  width i:= i.price.width
  price:= d.price
  metric x y:= p.good.step (.apt a x y)
lemma limit_width [MeasurableSpace E] [BorelSpace E] (p:d.Rep S)
    (a:S.Apt E) {s:Finset (FloorSpace E)} (hs:s.Nonempty) :
    Tendsto (fun i => i.price.width (s.image a.site)) p.f (𝓝 (gwidth s)) :=
  (d.air p a).width_limit s hs
end
variable [Finite α] [Nonempty α]
lemma toll_wire {I:Type} [Fintype I] [Nonempty I] (a:I → S.Site)
    {w} (hw:Quote m (fun i => i.price.width (Finset.univ.image a)) w) :
    d.toll m (∑ j,record (a j) (@id α)) = w * Real.log (Nat.card α) := by
  refine (Quote.rate ?_)
  refine (hw.mul_const _).congr (fun i => ?_)
  simp only [spot,map_sum,raw_record,cost_stamps,EReal.toReal_coe]
  exact congrArg (· * _) (d.width i (Finset.univ_nonempty.image a)).symm
lemma toll_pair {p q:S.Site} {w} (h:Scene.Step p q w) :
    d.toll m (record p (@id α) + record q id) = w * Real.log (Nat.card α) := by
  let a (b:Bool) := if b then p else q
  have hw:Quote m (fun i => i.price.width (Finset.univ.image a)) w:= by
    simpa [a,QPrice.dist] using step_quote m h
  simpa [a] using d.toll_wire (α:=α) m a hw
lemma raw_copy (i:d.State S) {x:Config S K α} {I:Type} (a:I → S.Site)
    {s r:Finset I} (hs:s.Nonempty) (hr:s ⊆ r)
    {B:Type} {f:α → B} (h: ∀ j ∈ s,x.Holds (a j) f) :
    d.raw i (x + ∑ j ∈ r,record (a j) f) ≤ d.raw i x +
      coin ((i.price.width (r.image a) - i.price.width (s.image a)) * rangeLog f) := by
  have:= d.algClosed
  have hh:Hand (d.raw i x) (∑ k ∈ s.image a,stamp _ k f) := by
    refine hand_sum fun k hk => ?_
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hk
    exact d.raw_hand i (h j hj)
  simp only [map_add,map_sum,raw_record]
  refine hh.pay (le_trans ?_ (stamps_copy (d.price i) (hs.image a)
    (Finset.image_subset_image hr) f))
  exact (stock_sum (fun _ _ => stock_stamp ..)).gather (fun _ hj =>
    Finset.single_le_sum (f:=fun k => stamp (d.market i) k f) (fun _ _ => (stock_stamp ..).pos) (Finset.mem_image_of_mem a hj))
variable {E:Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (a:S.Apt E)
lemma toll_diag {s:Finset (FloorSpace E)} (hs:s.Nonempty) :
    d.toll m (∑ j ∈ s,record (a.site j) (@id α)) =
      gwidth s * Real.log (Nat.card α) := by
  have:= hs.to_subtype
  rw [← Finset.sum_coe_sort]
  apply d.toll_wire
  refine quote m (fun p => ?_)
  rw [show Finset.univ.image (fun j:s => a.site j) = s.image a.site by ext;simp]
  exact d.limit_width p a hs
lemma toll_copy {x:Config S K α} (hx:x.Valid)
    {s r:Finset (FloorSpace E)} (hs:s.Nonempty) (hr:s ⊆ r)
    {B:Type} {f:α → B} (h: ∀ j ∈ s,x.Holds (a.site j) f) :
    d.toll m (x + ∑ j ∈ r,record (a.site j) f)
      ≤ d.toll m x + (gwidth r - gwidth s) * rangeLog f:=
  d.toll_le_pay m (hx.add (by simp)) hx
    (quote m fun p => ((d.limit_width p a (hs.mono hr)).sub (d.limit_width p a hs)).mul_const _)
    (fun i => d.raw_copy i a.site hs hr h)
end Inner
end Aero
end RankCircuits
end NumberTheory
end OAI
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
namespace WdB107
open OAI.NumberTheory.RankCircuits NSA Growth Square
variable (z:Params) {s:Slot} {h x:fixed Real}

private theorem localDockScale:z.d ≤ z.G:= by
  apply le_trans _ z.rG.le
  exact le_of_not_ge fun h => z.gaps_d.2 (z.on_r.2.mono h)

private theorem localDockTick:z.G.Tiny (1 / (z.n:fixed Real)) := by
  have k:Grow z.sharp.v 1 ((z.T:fixed Real)^4) := by
    simpa only [one_pow] using z.bounds.1.grow.pow 4
  apply Scale.Tiny.mono (G:= z.sharp) _ z.sharp_ge
  intro w
  apply Grow.trans_much k z.on_n.2
  simpa only [one_mul,div_mul_cancel₀ _ z.on_n.1.ne'] using
    Grow.mul w (Grow.refl (z.n:fixed Real))

private theorem lowSlack (mh:z.G.Mod h) (pos:0 < z.G.res h)
    (l:AlmostLE z.G.v h x) :
    AlmostEq z.G.v (min h (x-1/z.n)) h ∧ 0 ≤ min h (x-1/z.n) := by
  have t:AlmostEq z.G.v x (x-1/z.n) := by
    unfold AlmostEq
    rw [sub_sub_cancel]
    exact localDockTick z
  have u:= l.trans t.le
  have n: ¬ AlmostLE z.G.v h 0:= by
    intro k
    have e:= (Scale.res_le_iff mh z.G.mod_zero).mpr k
    rw [Scale.res_zero] at e
    exact pos.not_ge e
  refine ⟨?_, le_min (le_of_not_ge fun e => n (.of_le e))
    (le_of_not_ge fun e => n (u.trans (.of_le e)))⟩
  rcases le_total h (x-1/z.n) with v|v
  · rw [min_eq_left v]; exact AlmostEq.refl _
  · rw [min_eq_right v]; exact AlmostLE.antisymm (.of_le v) u

private theorem highSlack (pos:AlmostLE z.G.v 0 h) (l:AlmostLE z.G.v x h) :
    AlmostEq z.G.v (max (max h 0) x) h:=
  AlmostLE.antisymm (((AlmostLE.refl h).max_lub pos).max_lub l)
    (.of_le ((le_max_left ..).trans (le_max_left ..)))

private theorem tickBound {t b:fixed Real} (ht:t ≤ (z.n:fixed Real)⁻¹)
    (hb:1 ≤ b) : t / b / z.n ≤ 1 / z.n:= by
  have w:= Much.abs_lt (localDockTick z)
  rw [one_div,abs_of_pos (inv_pos.mpr z.on_n.1),abs_one] at w
  apply div_le_div_of_nonneg_right _ z.on_n.1.le
  exact (div_le_iff₀ (zero_lt_one.trans_le hb)).mpr
    (by rw [one_mul]; exact ht.trans (w.le.trans hb))

private theorem slotInv (hs:z.Live s) : z.G.Mod s.a⁻¹ ∧ z.G.Mod s.b⁻¹:= by
  have t:= hs.mod.2.1.mono (localDockScale z)
  exact ⟨t,t.of_between (inv_pos.mpr s.b_pos).le (inv_anti₀ s.a_pos s.lt.le)⟩

private theorem flagMod (a:Mode) : z.G.Mod a.flag:= by
  unfold Mode.flag
  split
  · exact z.G.mod_zero
  · exact z.G.mod_one

private theorem farePos {p:HPrime} {e:fixed Nat} {a:Mode} (hs:z.Live s)
    (l:AlmostLE z.G.v (z.fare p e + s.t * p.log * a.flag) (h*s.a)) :
    AlmostLE z.G.v 0 h:= by
  have m:0 ≤ a.flag:= by unfold Mode.flag; split <;> norm_num
  have k:= AlmostLE.trans (AlmostLE.of_le
    (add_nonneg (z.fare_nonneg p e) (mul_nonneg (mul_nonneg s.t_pos.le p.log_pos.le) m))) l
  have u:= k.mul_right_nonneg (inv_pos.mpr s.a_pos).le (slotInv z hs).1
  rwa [zero_mul,mul_inv_cancel_right₀ s.a_pos.ne'] at u
end WdB107

-- OAI.NumberTheory.RankCircuits.Rectangle.Dock.Exchange
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open NumberField
section
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} (X:Cabin P)
set_option synthInstance.maxSize 2048 in
def tax (a:Gauge) : ℤ:=
  if a.shape = 2 then 0 else P.e X.j * (X.m:ℤ)
set_option synthInstance.maxSize 2048 in
lemma balance (a:Gauge) (x y:ℤ)
    (h:X.tax a ≤ (P.e X.j:ℤ) * x + y) :
    (WPrism.move ((P.pp^x * P.uu^y)) (X.berth a)) ≤ X.berth a:= by
  rw [tax] at h
  split at h
  · rename_i t
    rw [berth,t,shift_comm,shift_le_shift]
    exact P.ratio_pp_uu _ _ h
  · exact P.pp_uu (X.on_berth _) h
set_option synthInstance.maxSize 2048 in
lemma transfer_P (a:Gauge) (x:ℤ) (d:ℕ)
    (h:X.tax a + d ≤ (P.e X.j:ℤ) * x) :
    (WPrism.move (P.pp^x) (X.berth a)) ≤ (WPrism.move (P.uu^d) (X.berth a)) := by
  rw [← shift_le_shift (P.uu^d)⁻¹,shift_inv,←shift_mul,mul_comm,
    ←zpow_natCast,←zpow_neg]
  exact X.balance _ _ _ (by omega)
set_option synthInstance.maxSize 2048 in
lemma transfer_U (a:Gauge) (x:ℤ) (d:ℕ)
    (h:X.tax a + (P.e X.j:ℤ) * x ≤ d) :
    (WPrism.move (P.uu^d) (X.berth a)) ≤ (WPrism.move (P.pp^x) (X.berth a)) := by
  rw [← shift_le_shift (P.pp^x)⁻¹,shift_inv,←shift_mul,
    ←zpow_natCast,←zpow_neg]
  exact X.balance _ _ _ (by rw [mul_neg];omega)
private lemma lm107 (I:Type) {U V:P.Fˣ} {Z:P.Lattice} (h:WPrism.move U Z≤WPrism.move V Z):
    (lanes I Z).map ((U:P.F) • LinearMap.id)≤(lanes I Z).map ((V:P.F) • LinearMap.id):=
 (lanes_shift Z U).le.trans ((lanes_mono I h).trans (lanes_shift Z V).ge)
end Cabin
end
namespace Params
open NSA.Pin21
variable [PrismAPI] (z:Params) {p:HPrime}
namespace Cell
variable {z}
set_option synthInstance.maxSize 2048 in
private abbrev ch107 (z:Params) (p:HPrime) :=
  extend (extend (extend (extend (extend start z.k constV) p constV) z.n constV) z.bar constV)
   z.maps (a:=fun t=>∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2)
   ⟨fun g=>NSA.Transfer.Prog.rep_readType _ _ _ _ (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
     (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _
     (NSA.Transfer.Prog.models_push _ _ _ _ _ _ _ NSA.Transfer.Prog.models_empty g.1.1.1.2) g.1.2) g.2)⟩

private abbrev t107 (c:z.Cell p) (s:Slot) (a:Mode):=
 extend (extend (extend (ch107 z p) c (a:=fun t=>(t.2 t.1.1.1.2).Chip)
   ⟨fun g=>NSA.Transfer.Prog.rep_readType _ _ _ _ ((ch107 z p).sound g)⟩)
   s constV) a constV
def tax (c:z.Cell p) (s:Slot) (a:Mode):fixed ℤ:=
 (Image.mk (C:=t107 c s a) (I:=fixed ℤ) (fun _=>ℤ) constV).pick (fun t=>(t.1.1.2.room t.1.2).tax t.2)
open ShelfModel Transfer Transfer.Prog
open GermKit in
omit [PrismAPI] in
private lemma pair107.{w107} {U:Type 1} {F:U→Type w107} {s:Hy U} {I:NSA.Obj.{w107}} {x:I}
 (p:∃t:Hy (Sigma F),Lift.map Sigma.fst t=s∧∃(k:Stage) (a:Sample→Sigma F),Rep k t a∧Rep k x (fun i=>(a i).2))
 {j:Stage} {a:Sample→U} {b:∀i,F (a i)} (l:Rep j s a) (q:Rep j x b):
 Rep j p.choose (fun i=>(⟨a i,b i⟩:Sigma F)):=by
 obtain ⟨e,k,u,v,w⟩:=p.choose_spec
 have y:Rep k s (fun i=>(u i).1):=e ▸ Lift.rep_map Sigma.fst v
 let fn (t:Sigma F):= (t.1,D.mk _ t.2)
 have inj:Function.Injective fn:=by
   rintro ⟨a,i⟩ ⟨b,n⟩ h
   have w:a=b:=congrArg Prod.fst h
   subst b
   exact congrArg (Sigma.mk a) (dyn_inj (congrArg Prod.snd h))
 apply rep_hy.mpr
 rw [rep_hy.mp v]
 have m:G.map fn (g k u)=G.map fn (g j (fun i=>(⟨a i,b i⟩:Sigma F))):=by
   have d:=congrArg₂ (G.map₂ Prod.mk) ((rep_hy.mp y).symm.trans (rep_hy.mp l))
    (show pay k (fun i=>(u i).2)=pay j b from w.symm.trans q)
   exact d
 obtain ⟨r,u',v',e1,e2⟩:=pair_surj (g k u) (g j (fun i=>(⟨a i,b i⟩:Sigma F):Sample→Sigma F))
 rw [←e1,←e2] at m ⊢
 change g r (fun i=>fn (u' i))=g r (fun i=>fn (v' i)) at m
 exact geq.mpr ((geq.mp m).mono fun _ h=>inj h)
set_option maxHeartbeats 1550000 in
private lemma tp107 (c:z.Cell p) (s:Slot) (a:Mode):
    Val (t107 c s a) (c.tempo s) (a:=fun _=>ℤ)
      (fun t=>(t.1.1.2.P.e (t.1.1.2.room t.1.2).j:ℤ)):=by
  refine ⟨?_⟩
  intro j W g
  have u:=g.1.1.1
  have w:=(ch107 z p).sound u
  have y:=g.1.1.2
  have d:=g.1.2
  first
  | exact rep_read _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ w d) y)
  | have k:=u.1.1.1.1.2
    have q:=u.1.1.1.2
    have n:=u.1.1.2
    have f:=u.1.2
    have m:Rep j (z.atlas p) _:=rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ models_empty k) n) f) u.2) q)
    let U:=Σ e:((StationField × Nat.Primes) × ℕ) × ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
    let V:=Σ d:U × Stamp,d.1.2.Chip
    let ψ (i:Sample):V:=
      let e:=(W i).1.1.1
      ⟨(⟨(((e.1.1.1.1.2,e.1.1.1.2),e.1.1.2),e.1.2),e.2 e.1.1.1.2⟩,(W i).1.2),(W i).1.1.2⟩
    refine Lift.rep_map (X:=ψ) (fun t:V=>(t.2.P.e (t.2.room t.1.2).j:ℤ)) ?_
    apply pair107
    · apply Lift.rep_map₂ Prod.mk
      · apply pair107
        · exact Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk k q) n) f
        · exact m
      · exact d
    · exact y
set_option maxHeartbeats 1800000 in
set_option synthInstance.maxSize 2048 in
lemma Lit.score_tax {c:z.Cell p} {s} (h:c.Lit s) (a):
    c.score s (c.tax s a)=z.ask p s*a.flag:=by
  obtain ⟨j,W,g⟩:=(t107 c s a).ok
  have t:Rep j (c.tax s a) _:=rep_read _ _ _ _ _ _ _ ((t107 c s a).sound g)
  have u:=g.1.1.1
  have w:=(ch107 z p).sound u
  have y:=g.1.1.2
  have d:=g.1.2
  have e:=Lift.rep_map Gauge.shape g.2
  have atwo:=Lift.rep_map Gauge.shape (rep_std j (⟨2,0⟩:Gauge))
  rw [Mode.flag]
  split
  · rename_i r
    have v:c.tax s a=0:=by
      apply (t.eq_iff (rep_std j (0:ℤ))).mpr
      exact ((e.eq_iff atwo).mp r).mono fun i b=>if_pos b
    rw [mul_zero,v,score]
    simp
  · rename_i r
    have b:Rep j (c.panes s) _:=rep_read _ _ _ _ _ _ _
      (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ w y) d)
    have zt:=(tp107 c s a).get g
    have v:c.tax s a=c.tempo s*c.panes s:=by
      apply (t.eq_iff (Lift.rep_map₂ (fun a b:ℤ=>a*b) zt (Lift.rep_map (fun n:ℕ=>(n:ℤ)) b))).mpr
      exact ((tr_not _ _ (e.eq_iff atwo)).mp r).mono fun i b=>if_neg b
    rw [mul_one,v,h.score_m]
end Cell
set_option synthInstance.maxSize 2048 in
lemma through_lit {s} {K L:z.soil p}
    (target:z.ghost s ≤ L) (on: ∀ c:z.Cell p,c.Lit s → (Params.pointLe c K L)) : K ≤ L:= by
  rw [pointwise];intro c;by_cases h:c.Lit s
  · exact on c h
  · rw [point_mem];exact fun _ _ => (z.ghost_all h _).mono target
set_option synthInstance.maxSize 2048 in
lemma ghost_wind_berth (s a) (u:z.Wind p) : z.ghost s ≤ (Params.Wind.blow u (z.berth s a)) := by
  rw [←z.ghost_wind s u];exact u.mono (z.ghost_le ..)
variable {s:Slot} {a:Mode} {d:z.Pulse p} {x:(fixed Int)}
open Transfer Transfer.Prog ShelfModel
section
universe u107 v107
variable {j:Stage} {G:Type u107} {A:G→Type v107} {I:NSA.Obj.{v107}} {e:Prog.Env G}
  {s:Sample→G} {y:∀i,A (s i)} {x:I} {f:∀t,A t}
private abbrev p107:=@models_push j G A I e x s y
private abbrev r107 {h:Prog.Fits G A f e I}:=@rep_read j G A f e I h s
private abbrev t107:=@rep_readType j G A e s
private abbrev w107 {P:G→Prop}:=@tr_readProp j G P e s
end
open GermKit in
omit [PrismAPI] in
private lemma pick107 {U:Type 1} {F:U→Type} {f:∀ i,F i} {s:Hy U} {I:NSA.Obj.{0}}
 (p:∃ x:I,∃ (k:Stage) (a:Sample→U),Rep k s a∧Rep k x (fun i=>f (a i)))
 {j:Stage} {a:Sample→U} (h:Rep j s a):Rep j p.choose (fun i=>f (a i)):=by
 obtain ⟨k,b,l,u⟩:=p.choose_spec
 exact u.trans (congrArg (G.map (fun i=>D.mk _ (f i))) ((rep_hy.mp l).symm.trans (rep_hy.mp h)))
private abbrev ex107 (c:z.Cell p) (s:Slot) (a:Mode) (x:fixed ℤ) (d:z.Pulse p):=
 extend (extend (extend (Cell.t107 c s a) x constV) z.L constV) d
   (a:=fun e=>(e.1.1.1.1.1.2 e.1.1.1.1.1.1.1.1.2).Chip→ℕ)
   ⟨fun g=>rep_arr (t107 ((Cell.ch107 z p).sound g.1.1.1.1.1)) (rep_std _ ℕ)⟩
set_option maxHeartbeats 3200000 in
private lemma exsend107 (c:z.Cell p) (s:Slot) (a:Mode) (x:fixed ℤ) (d:z.Pulse p):
    (c.tax s a + d c ≤ c.tempo s * x→
     Params.pointLe c (Wind.blow (z.ballast x) (z.berth s a)) (Wind.blow (z.gust d) (z.berth s a))) ∧
    (c.tax s a + c.tempo s * x ≤ d c→
     Params.pointLe c (Wind.blow (z.gust d) (z.berth s a)) (Wind.blow (z.ballast x) (z.berth s a))):=by
 obtain ⟨j,O,h⟩:=(z.ex107 c s a x d).ok
 let W i:=(O i).1.1.1
 have g:=(h.1.1.1)
 have l:=h.1.2
 have X:=h.1.1.2
 have u:=g.1.1.1
 have w:=(Cell.ch107 z p).sound u
 have v:=p107 (I:=fixed Type) (A:=fun _=>Type) w l
 have y:=g.1.1.2
 have k:Rep j (z.chip p) _:=t107 w
 have T:Rep j (c.tax s a) _:=r107 ((Cell.t107 c s a).sound g)
 have U:=Lift.rep_map₂ (fun a b:ℤ=>a*b) ((Cell.tp107 c s a).get g) X
 have D:=Lift.rep_map (fun n:ℕ=>(n:ℤ)) (rep_ieval k (rep_std j ℕ) h.2 y)
 have P:=rep_truth (Lift.rep_map₂ (fun a b:ℤ=>a≤b) (Lift.rep_map₂ (fun a b:ℤ=>a+b) T D) U)
 have Q:=rep_truth (Lift.rep_map₂ (fun a b:ℤ=>a≤b) (Lift.rep_map₂ (fun a b:ℤ=>a+b) T U) D)
 let A i:=(W i).1.1.1.2 (W i).1.1.1.1.1.1.2
 have B:Rep j (z.berth (p:=p) s a) (fun i=>(A i).berth (I:=(O i).1.2) (W i).1.2 (W i).2):=by
   first
   | exact r107 (p107 (p107 v g.1.2) g.2)
   | let R:=Σ e:((StationField × Nat.Primes) × ℕ) × ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
     let ψ (i:Sample):((R × Type) × Stamp) × Gauge:=
       let e:=(W i).1.1.1
       (((⟨(((e.1.1.1.1.2,e.1.1.1.2),e.1.1.2),e.1.2),A i⟩,(O i).1.2),(W i).1.2),(W i).2)
     have F:=u.1.1.1.1.2
     have N:=u.1.1.2
     have C:=u.1.2
     have M:=u.1.1.1.2
     have E:Rep j (z.atlas p) _:=r107 (p107 (p107 (p107 (p107 (p107 models_empty F) N) C) u.2) M)
     refine pick107 (a:=ψ) (F:=fun e=>e.1.1.1.2.Land e.1.1.2) (f:=fun e=>e.1.1.1.2.berth e.1.2 e.2) _ ?_
     apply Lift.rep_map₂ Prod.mk
     · apply Lift.rep_map₂ Prod.mk
       · apply Lift.rep_map₂ Prod.mk
         · apply Cell.pair107
           · exact Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk F M) N) C
           · exact E
         · exact l
       · exact g.1.2
     · exact g.2
 have J:Rep j (z.ballast (p:=p) x) _:=r107 (p107 w X)
 have H:Rep j (z.gust d) _:=r107 (p107 w h.2)
 have Y:Rep j (Wind.blow (z.ballast x) (z.berth (p:=p) s a)) _:=
   r107 (p107 (p107 (p107 v l) (r107 (p107 v J))) B)
 have Z:Rep j (Wind.blow (z.gust d) (z.berth s a)) _:=
   r107 (p107 (p107 (p107 v l) (r107 (p107 v H))) B)
 have I:Rep j (z.vec c z.L) _:=t107 (p107 (p107 w y) l)
 have e:=p107 (I:=z.chip p) (A:=fun e=>(e.1.2 e.1.1.1.1.2).Chip) v y
 have re {q:Sample→Prop} (r:Reidx j) (v:Filter.Eventually q (NSA.base j)):
     Filter.Eventually (fun i=>q (r i)) (NSA.base r.stage):=
   (Filter.eventually_congr (r.eqv.mono fun _ h=>iff_of_eq (congrArg q h))).mpr v
 rw [point_mem,point_mem]
 constructor
 · intro a₀ b₀
   obtain ⟨ρ,L,m⟩:=I.exists_rep b₀
   have K:Tr _ (Params.Land.Holds (Wind.blow (z.ballast x) (z.berth s a)) b₀) _:=w107 (p107 (p107 (e.reidx ρ) (Y.reidx ρ)) m)
   have R:Tr _ (Params.Land.Holds (Wind.blow (z.gust d) (z.berth s a)) b₀) _:=w107 (p107 (p107 (e.reidx ρ) (Z.reidx ρ)) m)
   refine (tr_arrow _ _ _ _ K R).mpr ((re ρ (P.mp a₀)).mono fun i hj=>?_)
   simp only [Atlas.landHas,Atlas.send_apply,Atlas.wind_apply,Atlas.gust,Atlas.ballast,Atlas.berth]
   intro h₀
   have J:=Cabin.lm107 (O (ρ i)).1.2 (((W (ρ i)).1.1.2.room (W (ρ i)).1.2).transfer_P (W (ρ i)).2 _ _ hj)
   exact J h₀
 · intro a₀ b₀
   obtain ⟨ρ,L,m⟩:=I.exists_rep b₀
   have K:Tr _ (Params.Land.Holds (Wind.blow (z.ballast x) (z.berth s a)) b₀) _:=w107 (p107 (p107 (e.reidx ρ) (Y.reidx ρ)) m)
   have R:Tr _ (Params.Land.Holds (Wind.blow (z.gust d) (z.berth s a)) b₀) _:=w107 (p107 (p107 (e.reidx ρ) (Z.reidx ρ)) m)
   refine (tr_arrow _ _ _ _ R K).mpr ((re ρ (Q.mp a₀)).mono fun i hj=>?_)
   simp only [Atlas.landHas,Atlas.send_apply,Atlas.wind_apply,Atlas.gust,Atlas.ballast,Atlas.berth]
   intro h₀
   have J:=Cabin.lm107 (O (ρ i)).1.2 (((W (ρ i)).1.1.2.room (W (ρ i)).1.2).transfer_U (W (ρ i)).2 _ _ hj)
   exact J h₀
lemma ballast_vs_gust (h: ∀ c:z.Cell p,c.Lit s →
    z.ask p s * a.flag + c.height (d c) * c.pitch s ≤ z.fare p x) :
    (Params.Wind.blow (z.ballast x) (z.berth s a)) ≤ (Params.Wind.blow (z.gust d) (z.berth s a)) := by
  refine z.through_lit (z.ghost_wind_berth ..) (fun c k => ?_)
  specialize h c k
  rw [←k.score_tax,←c.score_nat,←c.score_add,←c.score_tempo s,c.score_le] at h
  exact (z.exsend107 c s a x d).1 h
set_option synthInstance.maxSize 2048 in
lemma gust_vs_ballast (h: ∀ c:z.Cell p,c.Lit s →
    z.ask p s * a.flag + z.fare p x ≤ c.height (d c) * c.pitch s) :
    (Params.Wind.blow (z.gust d) (z.berth s a)) ≤ (Params.Wind.blow (z.ballast x) (z.berth s a)) := by
  refine z.through_lit (z.ghost_wind_berth ..) (fun c k => ?_)
  specialize h c k
  rw [←k.score_tax,←c.score_nat,←c.score_tempo s,←c.score_add,c.score_le] at h
  exact (z.exsend107 c s a x d).2 h
omit [PrismAPI] in
private lemma native107 {j:Stage} {I:NSA.Obj.{0}} {T:Sample→Type}
   (i:Rep j I T) (f:I→fixed ℝ) (F:∀t,T t→ℝ)
   (h:∀ (k:I) (r:Reidx j) (x:∀t,T (r t)),Rep r.stage k x→Rep r.stage (f k) (fun t=>F (r t) (x t))):
   Native f:=by
 obtain ⟨a,y⟩:=(rep_arr i (rep_std j ℝ)).exists_represented F
 refine ⟨a,fun k=>?_⟩
 obtain ⟨r,x,g⟩:=i.exists_rep k
 exact ((h k r x g).eq_iff (rep_ieval (i.reidx r) (rep_std _ ℝ) (y.reidx r) g)).mpr
   (Filter.Eventually.of_forall fun _=>rfl)
private abbrev row107:=Σ t:(Σ _:(Σ _:(Σ _:(Σ _:Unit,StationField),Nat.Primes),ℕ),ℝ),
  ∀ p:Nat.Primes,Atlas t.1.1.1.2 p t.1.2 t.2
private abbrev frm107 (t:row107):=t.2 t.1.1.1.2
section
variable {z} {j:Stage} {R:Sample→ row107} {S:Sample→Type} {C:∀i,(frm107 (R i)).Chip}
  {I:NSA.Obj.{0}} {X Y:z.Land p I} {U V:∀i,(frm107 (R i)).Land (S i)} {c:z.Cell p} {A:Sample→ℝ}
private abbrev cx107 (X Y:z.Land p I) (c:z.Cell p):=
 let e:=extend (Cell.ch107 z p) I constV
 let g:=extend e X (a:=fun t=>(frm107 t.1).Land t.2)
    ⟨fun x=>rep_readType _ _ _ _ (e.sound x)⟩
 let h:=extend g Y (a:=fun t=>(frm107 t.1.1).Land t.1.2)
    ⟨fun x=>rep_readType _ _ _ _ (e.sound x.1)⟩
 extend h c (a:=fun t=>(frm107 t.1.1.1).Chip)
    ⟨fun x=>rep_readType _ _ _ _ ((Cell.ch107 z p).sound x.1.1.1)⟩
set_option maxHeartbeats 1200000 in
private lemma den107 (h:(Cell.ch107 z p).valid j R) (b:Rep j I S)
  (x:Rep j X U) (y:Rep j Y V) (u:Rep j z.area A) (d:Rep j c C):
  Rep j (z.density X Y c) (fun i=>Atlas.len (U i) (V i) (C i)/(C i).cell.b/A i):=by
 have f:Rep j (Cell.freq (z:=z) (p:=p) c) _:=r107 (p107 ((Cell.ch107 z p).sound h) d)
 have e:=(cx107 X Y c).sound (s:=fun i=>⟨⟨⟨⟨R i,S i⟩,U i⟩,V i⟩,C i⟩) (j:=j) ⟨⟨⟨⟨h,b⟩,x⟩,y⟩,d⟩
 have a:Rep j ((Image.mk (C:=cx107 X Y c) (I:=fixed ℝ) (fun _=>ℝ) constV).pick
   (fun t=>Atlas.len t.1.1.2 t.1.2 t.2)) _:=r107 e
 exact pd (pd a f) u
end
set_option maxHeartbeats 1420000 in
private lemma nativeKL107 (K L:z.soil p):Native (z.density K L):=by
 obtain ⟨j,W,H⟩:=(extend (extend (Cell.ch107 z p) z.L constV) z.area constV).ok
 have g:=H.1
 have b:=(Cell.ch107 z p).sound g.1
 have I:Rep j (z.chip p) _:=rep_readType _ _ _ _ b
 have e:=(extend (Cell.ch107 z p) z.L constV).sound g
 have Y:Rep j (z.parcel p z.L) _:=rep_readType _ _ _ _ e
 obtain ⟨u,X,h⟩:=Y.exists_rep K
 obtain ⟨v,Z,k⟩:=(Y.reidx u).exists_rep L
 have m:=(g.2.reidx u).reidx v
 have l:=(I.reidx u).reidx v
 have y:=h.reidx v
 let E:=Cell.ch107 z p
 have n:=E.ext (E.ext g.1 u) v
 have o:=(H.2.reidx u).reidx v
 exact native107 l (z.density K L) (fun i c=>Atlas.len (X (v i)) (Z i) c/c.cell.b/(W (u (v i))).2)
   (fun _ r _ t=>den107 (E.ext n r) (m.reidx r) (y.reidx r) (k.reidx r) (o.reidx r) t)
end Params
set_option synthInstance.maxSize 2048 in
theorem flag_canon:Mode.canon.flag = 1:= by
  unfold Mode.flag
  apply if_neg
  have e (a:Gauge) : Mode.shape (std a) = std a.shape:=
    (Lift.rep_map Gauge.shape (rep_std .first a)).unique (rep_std .first _)
  unfold Mode.IsRatio Mode.canon Mode.ratio
  rw [e,e,std_inj]
  decide
set_option synthInstance.maxSize 2048 in
theorem flag_le (a:Mode) : 0 ≤ a.flag ∧ a.flag ≤ 1:= by
  rw [Mode.flag];split <;> norm_num
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Engine.Marks
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
set_option synthInstance.maxSize 2048 in
def Marks (X:z.Stage) (U:X.Sub) (N:z.soil p) :=
  ∀ ⦃o⦄ ⦃x:z.Bit o⦄ (hx:((X.num).contains (x))),((U).contains (X.view x hx)) ↔ Hue (z.dyeHot p x) N
variable {U V:X.Sub}
namespace Marks
variable (h:Marks X U N)
include h
set_option synthInstance.maxSize 2048 in
lemma zone (hx:((X.num).contains (x))) : ((U.zone).contains (x)) ↔ Hue (z.dyeHot p x) N:=
  Sub.view_mem.symm.trans (h hx)
set_option synthInstance.maxSize 2048 in
lemma le (k:Marks X V M) (l:N ≤ M) : U ≤ V:= by
  rintro _ _ ⟨x,hx,rfl⟩
  exact (k _).mpr (((h.zone (U.hi hx)).mp hx).mono l)
set_option synthInstance.maxSize 2048 in
lemma eq (k:Marks X V N) : U = V:= le_antisymm (h.le k le_rfl) (k.le h le_rfl)
set_option synthInstance.maxSize 2048 in
lemma inf (k:Marks X V M) : Marks X (U ⊓ V) (N ⊓ M) := by
  intro _ x hx;rw [Sub.mem_inf,h hx,k hx,hue_inf]
end Marks
set_option synthInstance.maxSize 2048 in
def tile (X:z.Stage) (N:z.soil p) : X.Sub:=
  ⟨(X.num ⊓ z.hot N) ⊔ X.den,le_sup_right,sup_le inf_le_left X.le⟩
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1300000 in
lemma legal_tile:Legal (fun q W (N:z.soil q) => tile W N) := by
  refine legal_fun fun _ _ hp => plot_fun fun _ r _ hx => plot_fun fun J q _ hn => ?_
  have x:= hx.reindex q
  have f:= (z.legal_hot.map ((hp.reindex r).reindex q)).app hn
  have n:= Stage.legal_num.map x
  have d:= Stage.legal_den.map x
  have i:= ((Zone.legal_inf.map (legal_auto z.w J)).app n).app f
  have a:= ((Zone.legal_sup.map (legal_auto z.w J)).app i).app d
  exact (((HX.Obj.Sub.legal_mk.map (Stage.legal_obj.map x)).app a).app
    (plot_proof fun _ => le_sup_right)).app
      (plot_proof fun _ => sup_le inf_le_left (Stage.le _))
namespace Fits
variable (h:Fits X K L)
include h
set_option synthInstance.maxSize 2048 in
lemma tile_zone (l:K ≤ N) : (tile X N).zone = X.num ⊓ z.hot N:=
  sup_of_le_left (by
    rw [← h.den];exact inf_le_inf_left _ (z.hot_mono h.hp h.low l))
set_option synthInstance.maxSize 2048 in
lemma marks (l:K ≤ N) : Marks X (tile X N) N:= by
  intro _ x hx
  refine Sub.view_mem.trans ?_
  erw [h.tile_zone l,Zone.mem_inf,and_iff_right hx]
  exact z.dyeHot_truth h.hp (h.low.trans l) (h.master hx)
set_option synthInstance.maxSize 2048 in
lemma marks_top:Marks X ⊤ L:= fun _ _ hx => iff_of_true Sub.mem_top (h.hue hx)
set_option synthInstance.maxSize 2048 in
lemma marks_bot:Marks X ⊥ K:= by
  rw [show (⊥ : X.Sub) = tile X K by
    rw [← Sub.zone_inj,h.tile_zone le_rfl,h.den];rfl]
  exact h.marks le_rfl
set_option synthInstance.maxSize 2048 in
lemma mark_zone (m:Marks X U N) (l:K ≤ N) :
    U.zone = X.num ⊓ z.hot N:= by
  rw [m.eq (h.marks l),h.tile_zone l]
set_option synthInstance.maxSize 2048 in
lemma sub (m:Marks X U N) (l:K ≤ N) (r:N ≤ L) : Fits (X.sub U) K N where
  hp:= h.hp
  low:= h.low
  le:= l
  cover:= r.trans h.cover
  num:= (h.mark_zone m l).le.trans inf_le_right
  den:= by
    change U.zone ⊓ _ = _
    rw [h.mark_zone m l]
    erw [inf_assoc,inf_of_le_right (z.hot_mono h.hp h.low l)]
    exact h.den
set_option synthInstance.maxSize 2048 in
lemma quo (m:Marks X U N) (l:K ≤ N) (r:N ≤ L) : Fits (X.quo U) N L where
  hp:= h.hp
  low:= h.low.trans l
  le:= r
  cover:= h.cover.trans (sup_le_sup_right l _)
  num:= h.num
  den:= (h.mark_zone m l).symm
end Fits
namespace Model
variable (h:Model X K L)
include h
set_option synthInstance.maxSize 2048 in
lemma sub (m:Marks X U N) (l:K ≤ N) (r:N ≤ L) : Model (X.sub U) K N:= by
  refine ⟨h.fits.sub m l r,?_⟩
  change U.zone ⊔ _ = _
  rw [h.mark_zone m l]
  erw [sup_comm,← sup_inf_assoc_of_le _ (z.hot_mono h.hp h.low l),
    sup_comm,h.fills,inf_of_le_right (z.hot_mono h.hp (h.low.trans l) r)]
set_option synthInstance.maxSize 2048 in
lemma quo (m:Marks X U N) (l:K ≤ N) (r:N ≤ L) : Model (X.quo U) N L:= by
  refine ⟨h.fits.quo m l r,?_⟩
  exact le_antisymm (sup_le h.num (z.hot_mono h.hp (h.low.trans l) r))
    (h.fills.ge.trans (sup_le_sup_left (z.hot_mono h.hp h.low l) _))
set_option synthInstance.maxSize 2048 in
lemma dim (m:Marks X U N) (l:K ≤ N) (r:N ≤ L) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v ((U.dim / z.unit).val) (z.vol K N)) := (h.sub m l r).size
set_option synthInstance.maxSize 2048 in
lemma leak (m:Marks X U N) (l:K ≤ N) (r:N ≤ L)
    (k:Marks X V M) (a:K ≤ M) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (((U.leak V) / z.unit).val) (z.vol M N)) := by
  have t:= h.dim m l r
  have d:= h.dim (k.inf m) (le_inf a l) (inf_le_right.trans r)
  rw [← z.vol_add (h.sub m l r).link (le_inf a l) inf_le_right,z.vol_inf] at t
  rw [Sub.leak,inf_comm,sub_div,Scale.R.val_sub]
  have e:= AlmostEq.sub t d
  rw [add_sub_cancel_left] at e
  exact e
set_option synthInstance.maxSize 2048 in
lemma mark_if (l:K ≤ N) (r:N ≤ L)
    (incl:U ≤ tile X N) (large:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.vol K N) ((U.dim / z.unit).val))) :
    Marks X U N:= by
  have b:= AlmostLE.trans (AlmostEq.le (h.dim (h.marks l) l r)) large
  have d:= (div_le_div_iff_of_pos_right z.unit_pos).mp (Scale.R.le_iff.mpr b)
  rw [Sub.eq_of_le_of_dim_ge incl d]
  exact h.marks l
set_option synthInstance.maxSize 2048 in
lemma sup (m:Marks X U N) (l:K ≤ N) (r:N ≤ L)
    (k:Marks X V M) (a:K ≤ M) (b:M ≤ L) :
    Marks X (U ⊔ V) (N ⊔ M) := by
  have c:= l.trans (le_sup_left (b:= M))
  refine h.mark_if c (sup_le r b)
    (sup_le (m.le (h.marks c) le_sup_left) (k.le (h.marks c) le_sup_right)) ?_
  have e:= h.leak m l r k a
  rw [U.leak_eq,sub_div] at e
  rw [← z.vol_add (link_ground h.low c ((sup_le r b).trans h.cover)) a le_sup_right,
    sup_comm N,z.vol_sup]
  rw [Scale.R.val_sub] at e
  have g:= AlmostEq.add (h.dim k a b) e
  rw [add_comm _ (_-_),sub_add_cancel] at g
  exact AlmostEq.le (AlmostEq.symm g)
end Model
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Dock.Moored
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {s:Slot} (hp:z.Has p) (hs:z.Live s)
set_option synthInstance.maxSize 2048 in
lemma beats_one (p) : z.Beats (p:= p) (z.rhythm 1) (z.bar/4) := by
  simpa only [hnatCast_one,one_mul] using z.beats_rhythm (p:=p) 1 (by rw [hnatCast_one];exact z.G.mod_one)
omit [PrismAPI] in
private lemma small107 {x y:Hy ℝ} (u:AlmostEq z.G.v x y):z.buoy.Mod (x-y):=
 Grow.of_abs_le (Much.abs_lt u).le
include hp hs
private lemma cost107:z.buoy.Mod (z.ask p s):=by
 have v:=z.small107 (z.ask_approx hp s)
 simpa only [sub_add_cancel] using v.add (((z.t29 hs).mul (z.log29 hp)).mono z.gaps_buoy.1.le)
set_option maxHeartbeats 540000 in
set_option synthInstance.maxSize 2048 in
lemma stroke_one_ballast (a) {x} (m:z.buoy.Mod (z.load x)) :
    (Params.Wind.blow (z.stroke 1) (z.berth (p:= p) s a)) ≤ (Params.Wind.blow (z.ballast x) (z.berth s a)) := by
  refine z.gust_vs_ballast (fun c k => ?_)
  have u:=k.pitch hs
  have t:=s.a_pos.trans u.1
  have n:=z.small107 (z.beats_one p c)
  have j: z.buoy.Mod a.flag:=B29.down z.buoy.mod_one (flag_le a).1 (flag_le a).2
  have v:=((z.cost107 hp hs).mul j).add (m.mul ((z.log29 hp).mono z.gaps_buoy.1.le))
  have q:=B29.down (hs.mod.2.1.mono z.gaps_buoy.1.le) (inv_pos.mpr t).le (inv_anti₀ s.a_pos u.1.le)
  have g:=B29.far (((v.mul q).sub n).mul (show z.buoy.Mod 4 from z.buoy.mod_std 4))
    z.gaps_buoy.2 z.gaps.2.2.1
  rw [fare_eq]
  rw [← div_le_iff₀ t,div_eq_mul_inv]
  linarith only [g]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 480000 in
lemma one_inward {a b} (ha:z.Light a) (hb:z.Light b) :
    (Params.Wind.blow (z.stroke 1) (z.berth (p:= p) s a)) ≤ z.berth s b:= by
  refine ((z.stroke 1).mono (z.berth_high s a)).trans (le_trans ?_ (z.berth_low s b))
  rw [Wind.swap,Wind.le_left,←Wind.mul,←z.ballast_neg,←z.ballast_add]
  exact z.stroke_one_ballast hp hs _ (by
    rw [z.load_add]
    unfold load
    rw [neg_sub,load_sub_cast,cast_fullBill]
    rw [sub_div,add_div]
    have q:= ((z.sep29 hs hp).add (z.ratio29 hs)).mono z.gaps_buoy.1.le
    exact (q.sub ha).add hb)
set_option synthInstance.maxSize 2048 in
lemma stroke_inward {a b} (ha:z.Light a) (hb:z.Light b)
    {i j} (g:i < j) :
    (Params.Wind.blow (z.stroke j) (z.berth (p:= p) s a)) ≤ (Params.Wind.blow (z.stroke i) (z.berth s b)) := by
  have l:i+1 ≤ j:=by
    obtain ⟨u,x,y,h,k⟩:=pair_rep_hy i j
    exact (ple (pa h (po u)) k).mpr (((plt h k).mp g).mono fun _ a=>Nat.succ_le_of_lt a)
  refine (z.stroke_anti l _).trans ?_
  rw [stroke_add,Wind.mul]
  exact (z.stroke i).mono (z.one_inward hp hs ha hb)
set_option synthInstance.maxSize 2048 in
lemma stroke_le {a b} (ha:z.Light a) (hb:z.Light b) {i} (g:1 ≤ i) :
    (Params.Wind.blow (z.stroke i) (z.berth (p:= p) s a)) ≤ z.berth s b:=
  (z.stroke_anti g _).trans (z.one_inward hp hs ha hb)
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 610000 in
lemma master_plain :
    (Params.Wind.blow (z.ballast (z.countMaster p)) (z.plain (p:= p) s)) ≤ (Params.Wind.blow (z.stroke 8) (z.plain s)) := by
  refine z.ballast_vs_gust (fun c k => ?_)
  have l:z.wideMaster ≤ z.fare p (z.countMaster p) := (z.fare_step ..).1
  rw [flag_canon,mul_one]
  refine le_trans ?_ l
  have bp:=z.gaps.2.2.1
  have md:=z.gaps_buoy.1.le
  have u:=k.pitch hs
  have c₀:=B29.down (((B29.twoMod z.d).mul hs.mod.1).mono md)
    (s.a_pos.trans u.1).le (u.2.le.trans s.b_le)
  have n:=z.small107 (z.beats_full p c)
  have m:=(z.cost107 hp hs).add (n.mul c₀)
  have i:=B29.far (m.add m) z.gaps_buoy.2 bp
  have j:=B29.far ((show z.buoy.Mod 4 from z.buoy.mod_std 4).mul c₀) z.gaps_buoy.2 bp
  have g:=B29.far z.buoy.mod_one z.gaps_buoy.2 bp
  unfold wideMaster
  linarith only [i,mul_le_mul_of_nonneg_right j.le bp.le,mul_le_mul_of_nonneg_right g.le bp.le]
set_option synthInstance.maxSize 2048 in
lemma sea_plain:z.sea ≤ (Params.Wind.blow (z.stroke 8) (z.plain (p:= p) s)) := by
  have e:z.earth ≤ z.plain (p:= p) s:= by rw [plain_eq];exact le_sup_left
  rw [sea_formula]
  exact sup_le ((Wind.mono _ e).trans (z.master_plain hp hs)) (Wind.mono _ e)
set_option synthInstance.maxSize 2048 in
lemma sea_berth {a} (ha:z.Light a) {i} (l:i < 8) :
    z.sea ≤ (Params.Wind.blow (z.stroke i) (z.berth (p:= p) s a)) :=
  (z.sea_plain hp hs).trans (z.stroke_inward hp hs (Grow.change z.valid_canon z.gaps_buoy.1.le) ha l)
omit hp hs in
set_option synthInstance.maxSize 2048 in
lemma plain_roof {K:z.soil p} (h:z.ghost s ≤ K) :
    z.plain s ≤ K ⊔ z.earth:= by rw [plain_eq,sup_comm];exact sup_le_sup h le_rfl
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Dock.Slack
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
set_option synthInstance.maxSize 2048 in
lemma no_later (p) {h x:(fixed Real)} (mh:z.G.Mod h) (pos:0 < z.G.res h)
    (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v h x)) :
    ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧ ∀ c:z.Cell p,c.height (d c) ≤ x:= by
  let b:= min h (x-1/z.n)
  obtain ⟨e,bp⟩ := WdB107.lowSlack z mh pos l
  exact ⟨z.pulse p b,z.plays_of_beats (fun c => AlmostEq.trans (z.beats_pulse bp p c) e) mh,
    fun c => (z.pulse_est bp c).2.trans (add_le_of_le_sub_left (by
      have k:= WdB107.tickBound z c.tick_bounds.2 (c.frequencies.1.trans c.frequencies.2.1)
      linear_combination k + min_le_right h (x-1/z.n)))⟩
set_option synthInstance.maxSize 2048 in
lemma no_earlier (p) {h x:(fixed Real)} (mh:z.G.Mod h) (pos:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v 0 h))
    (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x h)) :
    ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧ ∀ c:z.Cell p,x ≤ c.height (d c) := by
  let b:= max (max h 0) x
  have e:= WdB107.highSlack z pos l
  have bp:0 ≤ b:= (le_max_right ..).trans (le_max_left ..)
  exact ⟨_,z.plays_of_beats (fun c => AlmostEq.trans (z.beats_pulse bp p c) e) mh,
    fun c => (le_max_right ..).trans (z.pulse_est bp c).1⟩
variable {s:Slot} (hp:z.Has p) (hs:z.Live s)
include hs
variable {h x:(fixed Real)} (mh:z.G.Mod h)
include mh
set_option synthInstance.maxSize 2048 in
lemma pulse_low (pos:0 < z.G.res h) (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (h*s.b) x)) :
    ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧
      ∀ c:z.Cell p,c.Lit s → c.height (d c) * c.pitch s ≤ x:= by
  have r:= AlmostLE.mul_right_nonneg l (inv_pos.mpr s.b_pos).le (WdB107.slotInv z hs).2
  rw [mul_inv_cancel_right₀ s.b_pos.ne',← div_eq_mul_inv] at r
  obtain ⟨d,u,q⟩ := z.no_later p mh pos r
  exact ⟨d,u,fun c k =>
    (mul_le_mul_of_nonneg_left (k.pitch hs).2.le (c.height_nonneg _)).trans
      ((le_div_iff₀ s.b_pos).mp (q c))⟩
set_option synthInstance.maxSize 2048 in
lemma pulse_high (pos:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v 0 h)) (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x (h*s.a))) :
    ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧
      ∀ c:z.Cell p,c.Lit s → x ≤ c.height (d c) * c.pitch s:= by
  have r:= AlmostLE.mul_right_nonneg l (inv_pos.mpr s.a_pos).le (WdB107.slotInv z hs).1
  rw [mul_inv_cancel_right₀ s.a_pos.ne',← div_eq_mul_inv] at r
  obtain ⟨d,u,q⟩ := z.no_earlier p mh pos r
  exact ⟨d,u,fun c k =>
    ((div_le_iff₀ s.a_pos).mp (q c)).trans
      (mul_le_mul_of_nonneg_left (k.pitch hs).1.le (c.height_nonneg _))⟩
include hp
set_option synthInstance.maxSize 2048 in
lemma ballast_le_roll {a:Mode} {e} (pos:0 < z.G.res h)
    (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (h*s.b) (z.fare p e - s.t * p.log * a.flag))) :
    ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧
      (Params.Wind.blow (z.ballast e) (z.berth s a)) ≤ (Params.Wind.blow (z.gust d) (z.berth s a)) := by
  have k:= AlmostEq.mul_right (z.ask_approx hp s) (WdB107.flagMod z a)
  obtain ⟨d,u,q⟩ := z.pulse_low (p:= p) hs mh pos
    (AlmostLE.trans l (AlmostEq.le (AlmostEq.sub (.refl _) k.symm)))
  exact ⟨d,u,z.ballast_vs_gust (fun c g => le_sub_iff_add_le'.mp (q c g))⟩
set_option synthInstance.maxSize 2048 in
lemma roll_le_ballast {a:Mode} {e:(fixed Nat)}
    (l:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (z.fare p e + s.t * p.log * a.flag) (h*s.a))) :
    ∃ d:z.Pulse p,z.Plays d (z.G.res h) ∧
      (Params.Wind.blow (z.gust d) (z.berth s a)) ≤ (Params.Wind.blow (z.ballast e) (z.berth s a)) := by
  have pos:= WdB107.farePos z (p:= p) (e:= e) (a:= a) hs l
  have k:= AlmostEq.mul_right (z.ask_approx hp s) (WdB107.flagMod z a)
  obtain ⟨d,u,q⟩ := z.pulse_high (p:= p) hs mh pos
    (show AlmostLE z.G.v (z.ask p s * a.flag + z.fare p e) (h*s.a) by
      rw [add_comm]
      exact AlmostLE.trans (AlmostEq.le (AlmostEq.add (.refl _) k)) l)
  exact ⟨d,u,z.gust_vs_ballast q⟩
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Engine.MarksRoll
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
set_option synthInstance.maxSize 2048 in
lemma Model.mark_image (h:Model X K L) (g:Model Y P Q)
    {U:X.Sub} (m:Marks X U N) (l:K ≤ N) (u:N ≤ L)
    {V:Y.Sub} {r:z.Pen p} (low:r.Sends K P) (high:r.Sends N Q)
    (adj: ∀ W M,Marks Y W M → P ≤ M →
      ∃ B,Marks X B (r.pull M) ∧ V.leak W = U.leak B) :
    Marks Y V (P ⊔ r.send N) := by
  have law W M (mw:Marks Y W M) (a:P ≤ M) : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (((V.leak W) / z.unit).val) (z.vol M (r.send N))) := by
    obtain ⟨B,b,e⟩ := adj W M mw a
    rw [e,← r.vol]
    exact h.leak m l u b ((low.to a).pull)
  refine g.mark_if le_sup_left (sup_le g.le high.send) ?_ ?_
  · have t:= law _ (P ⊔ r.send N) (g.marks le_sup_left) le_sup_left
    rw [z.vol_zero le_sup_right] at t
    rw [← Sub.leak_eq_zero]
    exact (div_eq_zero_iff.mp (Scale.R.eq_iff.mpr t)).resolve_right z.unit_pos.ne' 
  · have t:= law _ _ g.marks_bot le_rfl
    rw [Sub.leak_bot] at t
    rw [z.vol_sup]
    exact AlmostEq.le (AlmostEq.symm t)
variable {d:z.Pulse p} {t:z.G.R} {U V:X.Sub}
set_option synthInstance.maxSize 2048 in
lemma Fits.back (h:Fits X K L) (e:z.Plays d t)
    (m:Marks X U N) (l:z.sea ≤ N) :
    Marks X (U.back t) ((z.time d).pull N) := by
  intro o x hx
  erw [Sub.mem_back,El.view_roll,m _,← z.dyeHot_truth h.hp l
    (Zone.roll_mem _ t (h.master hx)),z.hot_roll h.hp e l (h.master hx),
    z.dyeHot_truth h.hp (l.trans (z.time_sends d N).pull) (h.master hx)]
set_option synthInstance.maxSize 2048 in
lemma Model.roll (h:Model X K L) (e:z.Plays d t)
    (m:Marks X U N) (l:K ≤ N) (r:N ≤ L) :
    Marks X (U.roll t) (K ⊔ (z.time d).send N) :=
  h.mark_image h m l r (z.time_sends d K) ((z.time_sends d N).to r)
    (fun W _ w a => ⟨_,h.back e w (h.low.trans a),U.leak_roll W t⟩)
set_option synthInstance.maxSize 2048 in
lemma Model.rollIm (h:Model X K L) (e:z.Plays d t) :
    Marks X (X.obj.rollIm t) (K ⊔ (z.time d).send L) :=
  h.roll e h.marks_top h.le le_rfl
set_option synthInstance.maxSize 2048 in
lemma Fits.rollIm_le (h:Fits X K L) (e:z.Plays d t)
    (m:Marks X U N) (l:z.sea ≤ N) (s:(z.time d).Sends L N) :
    X.obj.rollIm t ≤ U:= by
  rw [← Sub.leak_eq_zero,HX.Obj.rollIm,Sub.leak_roll,Sub.leak_eq_zero]
  exact h.marks_top.le (h.back e m l) s.pull
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Lens.Columns
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Atlas
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
set_option maxHeartbeats 1280000 in
private lemma door107 (A:Atlas k₀ p n b) (I:Type) {s t:Stamp} (w:Stamp) {k:ℕ}
 (c:A.Chip) (y:c.Lit t) (f:A.LensMatch s t k) (l g:ℕ) (d:A.Chip→ℕ):
 let a:=A.berth (I:=I) s ⟨0,0⟩
 let v:=A.berth (I:=I) t ⟨0,0⟩
 let e:ℤ:=c.P.e (c.room t).j
 let m:ℤ:=(c.room s).m
 let r:ℤ:=(c.room t).m
 let x:ℤ:=d c
 let u:=(gust d).pen (I:=I)
 let h:=pointLe c (I:=I)
 (t.m n≤ p.val^k*l → h ((A.ballast (s.m n+l:ℕ)).pen.send v) (A.slit t s) ∧
   h (A.slit t s) ((A.ballast (s.m n-l:ℕ)).pen.send v)) ∧
 (x+e*(m+r)≤ e*g → h ((A.ballast g).pen.send (A.joint s t)) (u.send (A.joint s t))) ∧
 (e*(m+r)≤ x → h (u.send a) (A.slit s t) ∧ h (u.send v) (A.slit t s)) ∧
 (x+e*m≤ e*r → h (A.slit s t) (u.send a)) ∧
 (w≤ s → w.toBand=s.toBand → x+e*m≤ e*r+e*(c.room w).m →
   h (landInf (A.slit s t) (A.ghost w)) (u.send a)):=by
 simp only [pointLe,send_apply,wind_apply,inf_apply,berth,Cabin.berth_zero,joint,slit,
   ghost,ballast,gust,lanes_shift,lanes_inf,zpow_natCast]

 have o:=f.lt y
 refine ⟨fun a=>⟨?_,?_⟩,fun h=>?_,fun h=>?_,fun h=>?_,fun z e h=>?_⟩
 · rw [←(f.on y).2.1]
   exact lanes_mono I (Cabin.slit_upper o (c.P.e_scale k (f.step y)).ge (by rwa [(f.on y).2.2]))
 · rw [←(f.on y).2.1]
   exact lanes_mono I (Cabin.slit_lower o (c.P.e_scale k (f.step y)).ge (by rwa [(f.on y).2.2]))
 · exact lanes_mono I (Cabin.lock_coat o (by exact_mod_cast h))
 · have u:=Cabin.slits_u o (d:=d c) (by exact_mod_cast h)
   exact ⟨lanes_mono I u.1,lanes_mono I u.2⟩
 · exact lanes_mono I (Cabin.slit_lo o (by exact_mod_cast h))
 · have i:(c.room w).m≤ (c.room s).m:=(c.room_part z).elim (fun h=>h ▸ Nat.zero_le _) (·.2)
   refine lanes_mono I ?_
   apply Cabin.slit_layer o (Chip.same ((f.lit c).mpr y) e).1 i
   zify [i]
   rwa [mul_sub,←add_sub_assoc,sub_le_iff_le_add]
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
section
omit [PrismAPI]
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 760000 in
lemma slab_count (hp:z.Has p) (k:(fixed Nat)) (t:Slot) :
    ∃ n:(fixed Nat),t.m z.n ≤ p.nat ^ k * n ∧
      (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.fare p n) (t.t / p.num ^ k * p.log)) := by
  have g:=one_le_num_pow p k
  have v:=zero_lt_one.trans_le g
  refine ⟨z.step p (z.ask p t / p.num^k),?_,?_⟩
  · generalize h:z.step _ _ = n
    rw [← hnatCast_le (α:=ℤ),← z.fare_mono p]
    calc
      _ ≤ p.num^k * z.fare p n:= (div_le_iff₀' v).mp
        (by rw [← h];exact (z.fare_step ..).1)
      _ = _:= by
        unfold fare HPrime.num
        rw [hintCast_hnatCast,hintCast_hnatCast,hnatCast_mul,hnatCast_hpow]
        ring
  · rw [div_mul_eq_mul_div]
    refine AlmostEq.trans (z.step_approx hp (div_nonneg (z.fare_nonneg p (t.m z.n)) v.le)) ?_
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact AlmostEq.mul_right (z.ask_approx hp t) (B35.down z.G.mod_one (inv_pos.mpr v).le (inv_le_one_of_one_le₀ g))
set_option synthInstance.maxSize 2048 in
lemma fare_add_nat (p) (a b:(fixed Nat)) :
    z.fare p (a + b:(fixed Nat)) = z.fare p a + z.fare p b:= by
  rw [← z.fare_add,hnatCast_add]
set_option synthInstance.maxSize 2048 in
lemma sub_le_fare_nat (p) (a b:(fixed Nat)) :
    z.fare p a - z.fare p b ≤ z.fare p (a - b:(fixed Nat)) := by
  rw [sub_le_iff_le_add,← z.fare_add_nat,z.fare_mono,hnatCast_le]
  obtain ⟨j,u,v,hu,hv⟩:=pair_rep_hy a b
  exact (ple hu (pa (ps hu hv) hv)).mpr (Filter.Eventually.of_forall fun i=>by omega)
end
variable {z} {s t:Slot} {k:(fixed Nat)}
open NSA.Pin21 Transfer Transfer.Prog ShelfModel
section
universe u v
variable {j:Stage}
private abbrev jp107 {A:Type u} {B:Type v} {x:Hy A} {y:Hy B} {a:Sample→ A} {b:Sample→ B}
 (r:Rep j x a) (q:Rep j y b):=Lift.rep_map₂ Prod.mk r q
end
private abbrev lens107 (c:z.Cell p) (s t w:Slot) (k l g:fixed ℕ) (d:z.Pulse p):=
 extend (extend (extend (extend (extend (extend (extend (Cell.t107 c t .canon)
  z.L constV) s constV) w constV) k constV) l constV) g constV) d
  (a:=fun v=>(frm107 v.1.1.1.1.1.1.1.1.1).Chip→ℕ)
  ⟨fun h=>rep_arr (t107 ((Cell.ch107 z p).sound h.1.1.1.1.1.1.1.1.1)) (rep_std _ ℕ)⟩
set_option maxHeartbeats 2600000 in
private lemma steps107 (c:z.Cell p) (h:z.Pairing s t p k) (y:c.Lit t) (w:Slot) (l g:fixed ℕ) (d:z.Pulse p):
 let e:=c.tempo t
 let m:fixed ℤ:=c.panes s
 let r:fixed ℤ:=c.panes t
 let x:fixed ℤ:=d c
 let u:=z.gust d
 let j:=z.joint (p:=p) s t
 let a:=z.plain (p:=p) s
 let b:=z.plain (p:=p) t
 let f:=z.slit (p:=p) s t
 let v:=z.slit (p:=p) t s
 (t.m z.n≤ p.nat^k*l → pointLe c (Wind.blow (z.ballast (s.m z.n+l:fixed ℕ)) b) v ∧
   pointLe c v (Wind.blow (z.ballast (s.m z.n-l:fixed ℕ)) b)) ∧
 (x+e*(m+r)≤ e*g → pointLe c (Wind.blow (z.ballast g) j) (Wind.blow u j)) ∧
 (e*(m+r)≤ x → pointLe c (Wind.blow u a) f ∧ pointLe c (Wind.blow u b) v) ∧
 (x+e*m≤ e*r → pointLe c f (Wind.blow u a)) ∧
 (w≤ s → w.I=s.I → c.Lit w ∧ (x+e*m≤ e*r+e*c.panes w → pointLe c (f ⊓ z.ghost w) (Wind.blow u a))):=by
 obtain ⟨j,O,H⟩:=(lens107 c s t w k l g d).ok
 have V:=H.1.1.1.1.1.1.1
 let R i:=(O i).1.1.1.1.1.1.1.1.1.1
 let U:=Σ e:((StationField × Nat.Primes) × ℕ) × ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
 let f (i:Sample):U:=let a:=R i;⟨(((a.1.1.1.1.2,a.1.1.1.2),a.1.1.2),a.1.2),frm107 a⟩
 let L i:=(O i).1.1.1.1.1.1.2
 let A i:=(O i).1.1.1.1.1.2
 let B i:=(O i).1.1.1.1.1.1.1.1.2
 let C i:=(O i).1.1.1.1.1.1.1.1.1.2
 let D i:=(O i).1.1.1.1.2
 let I i:=(f i).2.Land (L i)
 have u:=V.1.1.1
 have m:=(Cell.ch107 z p).sound u
 have l₀:=H.1.1.1.1.1.1.2
 have z₀:=p107 (I:=fixed Type) (A:=fun _=>Type) m l₀
 have S:=H.1.1.1.1.1.2
 have T:=V.1.2
 have Y:=V.1.1.2
 have W:=H.1.1.1.1.2
 have K:=H.1.1.1.2
 have F:=u.1.1.1.1.2
 have N:=u.1.1.2
 have Q:=u.1.2
 have M:=u.1.1.1.2
 have E:Rep j (z.atlas p) _:=r107 (p107 (p107 (p107 (p107 (p107 models_empty F) N) Q) u.2) M)
 have P:=jp107 (jp107 (jp107 F M) N) Q
 have J:Tr j (z.LensMatch s t p k) (fun i=>(f i).2.LensMatch (A i) (B i) (O i).1.1.1.2):=by
  first
  | exact w107 (p107 (p107 (p107 m S) T) K)
  | exact rep_truth (Lift.rep_map (X:=fun i=>(((f i,A i),B i),(O i).1.1.1.2))
     (fun v=>v.1.1.1.2.LensMatch v.1.1.2 v.1.2 v.2) (jp107 (jp107 (jp107 (Cell.pair107 _ P E) S) T) K))
 have b:Tr j (c.Lit t) _:=w107 (p107 (p107 m Y) T)
 have ow:Tr j (c.Lit w) _:=w107 (p107 (p107 m Y) W)
 have leq:Tr j (w≤ s) _:=rep_truth (Lift.rep_map₂ (fun a b:Stamp=>a≤ b) W S)
 have eql:Tr j (w.I=s.I) _:=(Lift.rep_map Stamp.toBand W).eq_iff (Lift.rep_map Stamp.toBand S)
 have pl {a b:z.soil p} {X Z:∀i,I i} (v:Rep j a X) (r:Rep j b Z):
     Tr j (pointLe c a b) (fun i=>Atlas.pointLe (C i) (X i) (Z i)):=by
   first
   | exact w107 (p107 (p107 (p107 z₀ Y) v) r)
   | let D₀:=Σ e:U × Type,e.1.2.Chip
     let D₁:=Σ e:D₀,e.1.1.2.Land e.1.2
     let D₂:=Σ e:D₁,e.1.1.1.2.Land e.1.1.2
     exact rep_truth (Lift.rep_map (X:=fun i=>(⟨⟨⟨(f i,L i),C i⟩,X i⟩,Z i⟩:D₂))
       (fun e=>Atlas.pointLe e.1.1.2 e.1.2 e.2)
       (Cell.pair107 _ (Cell.pair107 _ (Cell.pair107 _ (jp107 (Cell.pair107 _ P E) l₀) Y) v) r))
 have a:Rep j (z.berth (p:=p) s .canon) (fun i=>(f i).2.berth (I:=L i) (A i) ((⟨0,0⟩:Gauge))):=by
   first
   | exact r107 (p107 (p107 (z₀) S) (rep_std j (⟨0,0⟩:Gauge)))
   | exact pick107 (a:=fun i=>(((f i,L i),A i),(⟨0,0⟩:Gauge))) (F:=fun e=>e.1.1.1.2.Land e.1.1.2)
      (f:=fun e=>e.1.1.1.2.berth e.1.2 e.2) _ (jp107 (jp107 (jp107 (Cell.pair107 _ P E) l₀) S) (rep_std j (⟨0,0⟩:Gauge)))
 have b₁:Rep j (z.berth (p:=p) t .canon) (fun i=>(f i).2.berth (I:=L i) (B i) ((⟨0,0⟩:Gauge))):=by
   first
   | exact r107 (p107 (p107 (z₀) T) (rep_std j (⟨0,0⟩:Gauge)))
   | exact pick107 (a:=fun i=>(((f i,L i),B i),(⟨0,0⟩:Gauge))) (F:=fun e=>e.1.1.1.2.Land e.1.1.2)
      (f:=fun e=>e.1.1.1.2.berth e.1.2 e.2) _ (jp107 (jp107 (jp107 (Cell.pair107 _ P E) l₀) T) (rep_std j (⟨0,0⟩:Gauge)))
 have f₁:Rep j (z.slit (p:=p) s t) (fun i=>(f i).2.slit (I:=L i) (A i) (B i)):=by
   first
   | exact r107 (p107 (p107 (z₀) S) T)
   | exact pick107 (a:=fun i=>(((f i,L i),A i),B i)) (F:=fun e=>e.1.1.1.2.Land e.1.1.2)
      (f:=fun e=>e.1.1.1.2.slit e.1.2 e.2) _ (jp107 (jp107 (jp107 (Cell.pair107 _ P E) l₀) S) T)
 have v:Rep j (z.slit (p:=p) t s) (fun i=>(f i).2.slit (I:=L i) (B i) (A i)):=by
   first
   | exact r107 (p107 (p107 (z₀) T) S)
   | exact pick107 (a:=fun i=>(((f i,L i),B i),A i)) (F:=fun e=>e.1.1.1.2.Land e.1.1.2)
      (f:=fun e=>e.1.1.1.2.slit e.1.2 e.2) _ (jp107 (jp107 (jp107 (Cell.pair107 _ P E) l₀) T) S)
 have q:Rep j (z.joint (p:=p) s t) (fun i=>(f i).2.joint (I:=L i) (A i) (B i)):=by
   first
   | exact r107 (p107 (p107 (z₀) S) T)
   | exact pick107 (a:=fun i=>(((f i,L i),A i),B i)) (F:=fun e=>e.1.1.1.2.Land e.1.1.2)
      (f:=fun e=>e.1.1.1.2.joint e.1.2 e.2) _ (jp107 (jp107 (jp107 (Cell.pair107 _ P E) l₀) S) T)
 have w₁:Rep j (z.ghost (p:=p) w) (fun i=>(f i).2.ghost (I:=L i) (D i)):=by
   first
   | exact r107 (p107 (z₀) W)
   | exact pick107 (a:=fun i=>((f i,L i),D i)) (F:=fun e=>e.1.1.2.Land e.1.2)
      (f:=fun e=>e.1.1.2.ghost e.2) _ (jp107 (jp107 (Cell.pair107 _ P E) l₀) W)
 have tm:=(Cell.tp107 c t .canon).get V
 have ms:Rep j (c.panes s) _:=r107 (p107 (p107 m Y) S)
 have mt:Rep j (c.panes t) _:=r107 (p107 (p107 m Y) T)
 have mw:Rep j (c.panes w) _:=r107 (p107 (p107 m Y) W)
 have dt:=phnat (α:=ℤ) (rep_ieval (t107 m) (rep_std _ ℕ) H.2 Y)
 have r₀:=phnat (α:=ℤ) ms
 have r₁:=phnat (α:=ℤ) mt
 have r₂:=phnat (α:=ℤ) mw
 have g₀:=phnat (α:=ℤ) H.1.2
 have sn:=Lift.rep_map₂ Stamp.m S N
 have tn:=Lift.rep_map₂ Stamp.m T N
 have n:=Lift.rep_map (fun p:Nat.Primes=>p.val) M
 have p₀:=ple tn (pm (ppow n K) H.1.1.2)
 have t₀:=pm tm (pa r₀ r₁)
 have t₁:=pa dt (pm tm r₀)
 have t₂:=pm tm r₁
 have T₁:=ple (pa dt t₀) (pm tm g₀)
 have T₂:=ple t₀ dt
 have T₃:=ple t₁ t₂
 have T₄:=ple t₁ (pa t₂ (pm tm r₂))
 have u₀:Rep j (z.gust d) _:=r107 (p107 m H.2)
 have u₁:Rep j (z.ballast (p:=p) g) _:=r107 (p107 m g₀)
 have u₂:Rep j (z.ballast (p:=p) (s.m z.n+l:fixed ℕ)) _:=r107 (p107 m (phnat (α:=ℤ) (pa sn H.1.1.2)))
 have u₃:Rep j (z.ballast (p:=p) (s.m z.n-l:fixed ℕ)) _:=r107 (p107 m (phnat (α:=ℤ) (ps sn H.1.1.2)))
 have ua:Rep j (Wind.blow (z.gust d) (z.plain s)) _:=r107 (p107 (p107 (p107 z₀ l₀) (r107 (p107 z₀ u₀))) a)
 have ub:Rep j (Wind.blow (z.gust d) (z.plain t)) _:=r107 (p107 (p107 (p107 z₀ l₀) (r107 (p107 z₀ u₀))) b₁)
 have uq:Rep j (Wind.blow (z.gust d) (z.joint s t)) _:=r107 (p107 (p107 (p107 z₀ l₀) (r107 (p107 z₀ u₀))) q)
 have gq:Rep j (Wind.blow (z.ballast g) (z.joint (p:=p) s t)) _:=r107 (p107 (p107 (p107 z₀ l₀) (r107 (p107 z₀ u₁))) q)
 have pb:Rep j (Wind.blow (z.ballast (s.m z.n+l:fixed ℕ)) (z.plain (p:=p) t)) _:=r107 (p107 (p107 (p107 z₀ l₀) (r107 (p107 z₀ u₂))) b₁)
 have nb:Rep j (Wind.blow (z.ballast (s.m z.n-l:fixed ℕ)) (z.plain (p:=p) t)) _:=r107 (p107 (p107 (p107 z₀ l₀) (r107 (p107 z₀ u₃))) b₁)
 have inf₀:Rep j (z.slit (p:=p) s t ⊓ z.ghost w) _:=r107 (p107 (p107 z₀ f₁) w₁)
 have both:=(J.mp h.fit).and (b.mp y)
 have out i (v:(f i).2.LensMatch (A i) (B i) (O i).1.1.1.2 ∧ (C i).Lit (B i)):=
    Atlas.door107 (f i).2 (L i) (D i) (C i) v.2 v.1 (O i).1.1.2 (O i).1.2 (O i).2
 refine ⟨fun a=>(tr_and _ _ _ _ (pl pb v) (pl v nb)).mpr ((both.and (p₀.mp a)).mono fun i o=>(out i o.1).1 o.2),
   fun a=>(pl gq uq).mpr ((both.and (T₁.mp a)).mono fun i o=>(out i o.1).2.1 o.2),
   fun a=>(tr_and _ _ _ _ (pl ua f₁) (pl ub v)).mpr ((both.and (T₂.mp a)).mono fun i o=>(out i o.1).2.2.1 o.2),
   fun a=>(pl f₁ ua).mpr ((both.and (T₃.mp a)).mono fun i o=>(out i o.1).2.2.2.1 o.2),fun ws e=>?_⟩
 have q₀:=both.and ((leq.mp ws).and (eql.mp e))
 refine ⟨ow.mpr (q₀.mono fun i t=>?_),fun a=>(pl inf₀ ua).mpr
   ((q₀.and (T₄.mp a)).mono fun i o=>(out i o.1.1).2.2.2.2 o.1.2.1 o.1.2.2 o.2)⟩
 have r:(C i).Lit (A i):=(t.1.1.lit _).mpr t.1.2
 exact show (C i).Lit (D i) from (by rw [Atlas.Chip.Lit,t.2.2];exact r)
namespace Pairing
variable (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
lemma slit_high_above :
    ∃ g:(fixed Nat),(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.fare p g) ((s.t + t.t / p.num^k) * p.log)) ∧
      (Params.Wind.blow (z.ballast g) (z.plain (p:= p) t)) ≤ z.slit t s:= by
  obtain ⟨n,a,b⟩ := z.slab_count h.has k t
  refine ⟨s.m z.n + n,?_,?_⟩
  · rw [add_mul,z.fare_add_nat];exact AlmostEq.add (z.ask_approx h.has s) b
  refine z.through_lit (z.ghost_slit ..) (fun c y => ?_)
  exact ((steps107 c h y s n 0 (z.rhythm 0)).1 a).1
set_option synthInstance.maxSize 2048 in
lemma slit_high_below :
    ∃ g:(fixed Nat),(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v ((s.t - t.t / p.num^k) * p.log) (z.fare p g)) ∧
      z.slit t s ≤ (Params.Wind.blow (z.ballast g) (z.plain (p:= p) t)) := by
  obtain ⟨n,a,b⟩ := z.slab_count h.has k t
  refine ⟨s.m z.n - n,?_,?_⟩
  · have l:z.ask p s - z.fare p n ≤ z.fare p (s.m z.n - n:(fixed Nat)) :=
      z.sub_le_fare_nat ..
    rw [sub_mul]
    exact AlmostLE.trans (AlmostEq.le (AlmostEq.symm (AlmostEq.sub (z.ask_approx h.has s) b))) (.of_le l)
  refine z.through_lit (z.ghost_wind_berth ..) (fun c y => ?_)
  exact ((steps107 c h y s n 0 (z.rhythm 0)).1 a).2
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Lens.Rule
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z} {s t:Slot} {k:(fixed Nat)}
namespace Cell
set_option synthInstance.maxSize 2048 in
lemma Lit.score_cross {c:z.Cell p} (l:c.Lit s) (t) :
    c.score t (c.tempo t * c.panes s) = z.ask p s:= by rw [score_tempo,l.panes,ask]
end Cell
namespace Pairing
variable (h:z.Pairing s t p k) {d:z.Pulse p}
include h
set_option synthInstance.maxSize 2048 in
lemma off_joint {c:z.Cell p} (l: ¬ c.Lit t) (u:z.Wind p) (x:z.yarn c) :
    Params.Land.Holds (Params.Wind.blow u (z.joint s t)) x :=
  (Land.holds_inf.mpr ⟨z.ghost_all ((h.fit.lit c).not.mpr l) x,z.ghost_all l x⟩).mono
    (h.split.ghost_joint u)
set_option synthInstance.maxSize 2048 in
lemma joint_vs {g:(fixed Nat)} (l: ∀ c:z.Cell p,c.Lit t →
    c.height (d c) * c.pitch t ≤ z.fare p g - (z.ask p s + z.ask p t)) :
    (Params.Wind.blow (z.ballast g) (z.joint (p:= p) s t)) ≤ (Params.Wind.blow (z.gust d) (z.joint s t)) := by
  rw [pointwise];intro c
  by_cases y:c.Lit t
  case neg => rw [point_mem];exact fun _ _ => h.off_joint y _ _
  have f:= h.fit
  have x:= (f.lit c).mpr y
  specialize l c y
  rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
      ← c.score_tempo t,← c.score_add,← c.score_add,c.score_le,← mul_add] at l
  exact (steps107 c h y s 0 g d).2.1 l
set_option synthInstance.maxSize 2048 in
lemma slits_u (l: ∀ c:z.Cell p,c.Lit t →
    z.ask p s + z.ask p t ≤ c.height (d c) * c.pitch t) :
    (Params.Wind.blow (z.gust d) (z.plain s)) ≤ z.slit s t ∧ (Params.Wind.blow (z.gust d) (z.plain t)) ≤ z.slit t s:= by
  have f:= h.fit
  rw [pointwise,pointwise,← forall_and]
  intro c
  by_cases y:c.Lit t
  case neg =>
    rw [point_mem,point_mem]
    exact ⟨fun _ _ => (z.ghost_all ((f.lit c).not.mpr y) _).mono (z.ghost_slit ..),
      fun _ _ => (z.ghost_all y _).mono (z.ghost_slit ..)⟩
  have x:= (f.lit c).mpr y
  specialize l c y
  rw [← c.score_nat,← x.score_cross t,← y.score_m,← c.score_add,c.score_le,← mul_add] at l
  exact (steps107 c h y s 0 0 d).2.2.1 l
set_option synthInstance.maxSize 2048 in
lemma slit_u (l: ∀ c:z.Cell p,c.Lit t →
    c.height (d c) * c.pitch t ≤ z.ask p t - z.ask p s) :
    z.slit s t ≤ (Params.Wind.blow (z.gust d) (z.plain s)) := by
  refine z.through_lit (z.ghost_wind_berth ..) (fun c x => ?_)
  have f:= h.fit
  have y:= (f.lit c).mp x
  specialize l c y
  rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
    ← c.score_add,c.score_le] at l
  exact (steps107 c h y s 0 0 d).2.2.2.1 l
set_option synthInstance.maxSize 2048 in
lemma slit_layer {w:Slot} (ws:w ≤ s) (e:w.I = s.I)
    (l: ∀ c:z.Cell p,c.Lit t →
      c.height (d c) * c.pitch t ≤ z.ask p t + z.ask p w - z.ask p s) :
    z.slit s t ⊓ z.ghost w ≤ (Params.Wind.blow (z.gust d) (z.plain s)) := by
  refine z.through_lit (z.ghost_wind_berth ..) (fun c x => ?_)
  have f:= h.fit
  have y:= (f.lit c).mp x
  have r:=(steps107 c h y w 0 0 d).2.2.2.2 ws e
  have j:=r.1
  specialize l c y
  rw [le_sub_iff_add_le,← c.score_nat,← x.score_cross t,← y.score_m,
    ← j.score_cross t,← c.score_add,← c.score_add,c.score_le] at l
  exact r.2 l
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.EllipticRank.Ambient.Offers.PlayerCredit
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open DeskTheory
namespace Params
variable (z:Params) {p:HPrime} {s:Slot}
set_option synthInstance.maxSize 2048 in
def lint (s p) :=
  z.load (z.sepBill s p) * (p.log * (2*z.bar) + 1/z.n) * (z.k.dg * hexp (-z.n))
set_option synthInstance.maxSize 2048 in
lemma lint_tiny (hp:z.Has p) (hs:z.Live s) : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.lint s p) 0) := by
  have x:z.k.dg*hexp (-z.n)=hexp (-(z.n-hlog z.k.dg)):=by
    obtain ⟨j,_,_,a,b⟩:=pair_rep_hy z.k.dg (z.n:Hy ℝ)
    apply ((pm a (Lift.rep_map Real.exp (pn b))).eq_iff
     (Lift.rep_map Real.exp (pn (ps b (Lift.rep_map Real.log a))))).mpr
    filter_upwards [(ple (po j) a).mp z.k.dg_ge] with i hi
    rw [neg_sub,Real.exp_sub,Real.exp_log (zero_lt_one.trans_le hi),Real.exp_neg,div_eq_mul_inv]
  change AlmostEq z.G.v _ _
  unfold lint AlmostEq
  rw [x,sub_zero,mul_comm]
  have r:z.G.Mod (hlog z.k.dg):=z.fits.log_dg.mono (z.ur.le.trans z.rG.le)
  have t:=WdB107.localDockTick z
  have n:Much z.G.v 1 (z.n:Hy ℝ):=by
    intro h
    apply t
    simpa only [one_mul,mul_one,div_mul_cancel₀ _ z.on_n.1.ne'] using Grow.mul (Grow.refl (1/(z.n:Hy ℝ))) h
  have pos:=sub_pos.mpr (B29.far r n z.on_n.1)
  have m:z.G.Tiny (z.n-hlog z.k.dg)⁻¹:=by
    intro h
    apply n
    have y:z.G.Mod (z.n-hlog z.k.dg):=by
      simpa only [Scale.Mod,one_mul,inv_mul_cancel₀ pos.ne'] using Grow.mul h (Grow.refl (z.n-hlog z.k.dg))
    simpa only [Scale.Mod,sub_add_cancel] using y.add r
  have e:=inv_large _ pos
  have k:z.G.Tiny (hexp (-(z.n-hlog z.k.dg))):=
    Grow.trans_much (Grow.of_abs_le (by rw [abs_of_pos e.1,abs_of_pos (inv_pos.mpr pos)];exact e.2)) m
  have u:=WdB107.localDockScale z
  exact k.mul_mod (((z.sep29 hs hp).mono u).mul ((((z.log29 hp).mono u).mul
    ((B29.twoMod z.G).mul (z.on_r.2.mono z.rG.le))).add t.mod))
variable [PrismAPI]
open NSA.Pin21 Transfer Transfer.Prog ShelfModel
private abbrev l107 (p:HPrime):=extend (Cell.ch107 z p) z.L constV
private abbrev ca107 (s:Slot) (p:HPrime):=extend (z.l107 p) (z.sepBill s p) constV
private abbrev cut107 (s:Slot) (p:HPrime):fixed ℝ:=
 (Image.mk (C:=z.ca107 s p) (I:=fixed ℝ) (fun _=>ℝ) constV).pick
    (fun t=>(frm107 t.1.1).lint t.1.2 t.2)
omit [PrismAPI] in
private lemma point107 {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ} (A:Atlas k p n b)
 (I:Type) (m:ℕ) (pos:0<(n:ℝ)):
 let d:ℝ:=Module.finrank ℚ k.K
 m/(n:ℝ)*(Real.log p.val*(2*b)+1/n)*(d*Real.exp (-n))*(d*Nat.card I*n*n)=A.lint I m:=by
 dsimp only
 unfold Atlas.lint Atlas.lanesSale WPrism.ell
 field_simp
 <;> ring
set_option maxHeartbeats 1150000 in
lemma lint_scale (s p):z.lint s p*z.area=z.cut107 s p:=by
 obtain ⟨j,O,g⟩:=(z.ca107 s p).ok
 have d:=g.1.1
 have n:=phnat (α:=ℝ) d.1.1.2
 have f:=Lift.rep_map (fun k:StationField=>(Module.finrank ℚ k.K:ℝ)) d.1.1.1.1.2
 have l:=Lift.rep_map Real.log (phnat (α:=ℝ) (Lift.rep_map (fun p:Nat.Primes=>p.val) d.1.1.1.2))
 have a:=pm (pm (pm f (phnat (α:=ℝ) (rep_hcard g.1.2))) n) n
 have y:=pm (pd (phnat (α:=ℝ) g.2) n) (pa (pm l (pm (rep_std j (2:ℝ)) d.1.2)) (pd (po j) n))
 have x:Rep j (z.cut107 s p) _:=r107 ((z.ca107 s p).sound g)
 unfold lint load
 rw [hintCast_hnatCast]
 exact ((pm (pm y (pm f (Lift.rep_map Real.exp (pn n)))) a).eq_iff x).mpr
  (((plt (pz _) n).mp z.on_n.1).mono fun i o=>point107 (frm107 (O i).1.1) _ _ o)
def dusk:z.Pulse p:=
 (Image.mk (C:=Cell.ch107 z p) (I:=z.Pulse p) (fun t=>(frm107 t).Chip→ℕ)
  ⟨fun x=>rep_arr (t107 ((Cell.ch107 z p).sound x)) (rep_std _ ℕ)⟩).pick (fun t=>(frm107 t).dusk)
lemma dusk_long (c:z.Cell p):z.rhythm 1 c≤ z.dusk c:=by
 obtain ⟨j,W,g⟩:=(Cell.ch107 z p).ok
 have m:=(Cell.ch107 z p).sound g
 have u:Rep j (z.chip p) _:=t107 m
 obtain ⟨r,X,v⟩:=u.exists_rep c
 have a:Rep j (z.rhythm (p:=p) 1) _:=r107 (p107 m (po j))
 have b:Rep j (z.dusk (p:=p)) _:=r107 m
 apply (ple (rep_ieval (u.reidx r) (rep_std _ ℕ) (a.reidx r) v)
   (rep_ieval (u.reidx r) (rep_std _ ℕ) (b.reidx r) v)).mpr
 filter_upwards [(ple (pz _) (g.1.2.reidx r)).mp z.gaps.2.2.1.le] with i e
 exact (one_mul _).le.trans ((frm107 (W (r i))).dusk_long e (X i))
set_option synthInstance.maxSize 2048 in
def voucher (s:Slot) (p:HPrime) :=
  z.vol (z.plain (p:= p) s) (z.berth s .sep) - z.lint s p
set_option synthInstance.maxSize 2048 in
lemma voucher_est (hp:z.Has p) (hs:z.Live s) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.voucher s p) (s.t * s.nu * z.k.diff p / 2)) := by
  have lo:z.plain (p:= p) s ≤ z.berth s .sep:=
    z.berth_shape Mode.sep.shape_min (by simp) s
  rw [voucher,← z.debt_eq lo]
  simpa only [sub_zero] using! AlmostEq.sub (z.debt_sep hp hs) (z.lint_tiny hp hs)
private abbrev cu107 (s:Slot) (p:HPrime):=
 let a:=extend (z.ca107 s p) (HIdx.classical z.L).idxFin (a:=fun t=>Fintype t.1.2)
  ⟨fun h=>rep_FintObj h.1.2⟩
 let c:=extend a z.kit (a:=fun t=>Kit t.1.1.1.1.1.1.1.2.K)
  ⟨fun h=>NF.rep_kits h.1.1.1.1.1.1.1.2⟩
 extend (extend c s constV) (z.voucher s p*z.area) constV
omit [PrismAPI] in
private lemma sold107 {k:StationField} {q:Nat.Primes} {n:ℕ} {b:ℝ}
 (A:Atlas k q n b) (L:Type) [Fintype L] [Nonempty L] (t:Kit k.K) (s:Stamp) (m:ℕ) (y:ℝ)
 (pos:0≤ b) (l:s.b≤ b) (nn:0<(n:ℝ))
 (pk:Atlas.landLe (A.berth (I:=L) s ⟨1,0⟩) ((A.ballast m).pen.pull (A.berth s ⟨0,0⟩)))
 (ud:Atlas.landLe (A.berth (I:=L) s ⟨1,0⟩) ((Atlas.gust A.dusk).pen.pull (A.berth s ⟨0,0⟩)))
 (e:let a:ℝ:=(Module.finrank ℚ k.K:ℝ)*Nat.card L*n*n
    y=(∑ v,wt k.K*A.fee (A.berth (I:=L) s ⟨0,0⟩) (A.berth s ⟨1,0⟩) v)/a*a-A.lint L m):
 ∀ (S:Scene) (g:Setup k.K S),Laws g →
   Sale.Discount g t s.toBand (s.m n) q (L:=L) 0 (2*b*n) m y:=by
 have d:(Module.finrank ℚ k.K:ℝ)≠0:=by exact_mod_cast Module.finrank_pos.ne'
 have c:(Nat.card L:ℝ)≠0:=by exact_mod_cast Nat.card_pos.ne'
 dsimp only at e
 rw [div_mul_cancel₀ _ (mul_ne_zero (mul_ne_zero (mul_ne_zero d c) nn.ne') nn.ne')] at e
 intro S g laws
 refine A.discount (L:=L) (r:=fun c=>(0:(L→c.P.F) →ₗ[c.P.T] (L→c.P.F))) pos l t ?_ ?_ (fun _ _ h=>h) ?_ pk ud e.le
 · exact fun _ _ _=>isIntegral_zero
 · exact fun _=>Cabin.letter_zero _
 · intro c x hx
   exact Submodule.zero_mem (A.berth (I:=L) s ⟨0,0⟩ c)
set_option maxHeartbeats 2450000 in
lemma sale_voucher (hp:z.Has p) (hs:z.Live s):
 pred (z.cu107 s p) (fun u=>
  let a:=u.1.1.1.1.1.1
  letI:=u.1.1.1.2
  ∀ (S:Scene) (g:Setup a.1.1.1.1.2.K S),Laws g →
   Sale.Discount g u.1.1.2 u.1.2.toBand (u.1.2.m a.1.1.2) a.1.1.1.2 (L:=u.1.1.1.1.1.2)
    0 (2*a.1.2*a.1.1.2) u.1.1.1.1.2 u.2):=by
  have pos:=z.gaps.2.2.1.le
  have l:s.b ≤ z.bar:= by
    have t:=Grow.trans_much ((z.d.mod_one.add z.d.mod_one).mul hs.mod.1) z.gaps_d.2
    have u:=t.abs_lt
    rw [one_add_one_eq_two,abs_of_pos z.gaps.2.2.1] at u
    exact s.b_le.trans ((le_abs_self _).trans u.le)
  have pk:z.berth s .sep ≤ (z.ballast (z.sepBill s p)).pen.pull (z.plain (p:= p) s) := by
    rw [← Rod.adjoint,Wind.send,← berth_twist]
    exact z.berth_sep s
  have ud:z.berth s .sep ≤ (z.gust z.dusk).pen.pull (z.plain (p:= p) s) :=
    (Rod.adjoint ..).mp ((z.gust_anti z.dusk_long _).trans
      (z.one_inward hp hs (Grow.change z.valid_sep z.gaps_buoy.1.le)
        (Grow.change z.valid_canon z.gaps_buoy.1.le)))
  have e:z.voucher s p * z.area =
      z.tab (z.req (z.plain (p:= p) s) (z.berth s .sep)) * z.area -
      z.cut107 s p:=by
    rw [voucher,total_req,sub_mul,z.lint_scale]
  obtain ⟨j,O,H⟩:=(z.cu107 s p).ok
  let R i:=(O i).1.1.1.1.1.1
  let U:=Σ e:((StationField × Nat.Primes) × ℕ) × ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
  let f (i:Sample):U:=let a:=R i;⟨(((a.1.1.1.1.2,a.1.1.1.2),a.1.1.2),a.1.2),frm107 a⟩
  let L i:=(O i).1.1.1.1.1.2
  let A i:=(O i).1.2
  have u:=H.1.1.1.1.1.1
  have l₀:=H.1.1.1.1.1.2
  have m:=(Cell.ch107 z p).sound u
  have v:=(z.l107 p).sound H.1.1.1.1.1
  have S:=H.1.2
  have F:=u.1.1.1.1.2
  have N:=u.1.1.2
  have Q:=u.1.2
  have M:=u.1.1.1.2
  have E:Rep j (z.atlas p) _:=r107 (p107 (p107 (p107 (p107 (p107 models_empty F) N) Q) u.2) M)
  have P:=jp107 (jp107 (jp107 F M) N) Q
  have a:Rep j (z.plain (p:=p) s) (fun i=>(f i).2.berth (I:=L i) (A i) ⟨0,0⟩):=by
   first
   | exact r107 (p107 (p107 v S) (rep_std j (⟨0,0⟩:Gauge)))
   | exact pick107 (a:=fun i=>(((f i,L i),A i),(⟨0,0⟩:Gauge))) (F:=fun e=>e.1.1.1.2.Land e.1.1.2)
      (f:=fun e=>e.1.1.1.2.berth e.1.2 e.2) _ (jp107 (jp107 (jp107 (Cell.pair107 _ P E) l₀) S) (rep_std j (⟨0,0⟩:Gauge)))
  have b:Rep j (z.berth (p:=p) s .sep) (fun i=>(f i).2.berth (I:=L i) (A i) ⟨1,0⟩):=by
   first
   | exact r107 (p107 (p107 v S) (rep_std j (⟨1,0⟩:Gauge)))
   | exact pick107 (a:=fun i=>(((f i,L i),A i),(⟨1,0⟩:Gauge))) (F:=fun e=>e.1.1.1.2.Land e.1.1.2)
      (f:=fun e=>e.1.1.1.2.berth e.1.2 e.2) _ (jp107 (jp107 (jp107 (Cell.pair107 _ P E) l₀) S) (rep_std j (⟨1,0⟩:Gauge)))
  have x:Rep j (z.ballast (p:=p) (z.sepBill s p)) _:=r107 (p107 m (phnat (α:=ℤ) H.1.1.1.1.2))
  have y:Rep j (z.dusk (p:=p)) _:=r107 m
  have w:Rep j (z.gust (p:=p) z.dusk) _:=r107 (p107 m y)
  have k:Rep j ((z.ballast (z.sepBill s p)).pen.pull (z.plain (p:=p) s)) _:=
   r107 (p107 (p107 (p107 v l₀) (r107 (p107 v x))) a)
  have r:Rep j ((z.gust z.dusk).pen.pull (z.plain (p:=p) s)) _:=
   r107 (p107 (p107 (p107 v l₀) (r107 (p107 v w))) a)
  have K:Tr j (z.berth (p:=p) s .sep≤(z.ballast (z.sepBill s p)).pen.pull (z.plain s)) _:=w107 (p107 (p107 v b) k)
  have D:Tr j (z.berth (p:=p) s .sep≤(z.gust z.dusk).pen.pull (z.plain s)) _:=w107 (p107 (p107 v b) r)
  have R₀:Rep j (z.req (z.plain (p:=p) s) (z.berth s .sep)) _:=
   r107 (p107 (p107 (p107 (p107 (p107 (p107 (p107 (p107 models_empty F) M) N) Q) l₀) u.2) a) b)
  have T:Rep j (z.tab (z.req (z.plain (p:=p) s) (z.berth s .sep))) _:=
   r107 (p107 (p107 (p107 (p107 (p107 models_empty F) M) R₀) l₀) N)
  have n:=phnat (α:=ℝ) N
  have d:=Lift.rep_map (fun k:StationField=>(Module.finrank ℚ k.K:ℝ)) F
  have ar:=pm (pm (pm d (phnat (α:=ℝ) (rep_hcard l₀))) n) n
  have rb:Rep j (z.cut107 s p) _:=r107 ((z.ca107 s p).sound H.1.1.1.1)
  have eq:=(H.2.eq_iff (ps (pm T ar) rb)).mp e
  refine (w107 ((z.cu107 s p).sound H)).mpr ?_
  filter_upwards [(ple (pz _) Q).mp pos,(ple (Lift.rep_map Band.b (Lift.rep_map Stamp.toBand S)) Q).mp l,
    (plt (pz _) n).mp z.on_n.1,(tr_nonempty _ _ l₀).mp z.nonempty,K.mp pk,D.mp ud,eq] with i o h t u a b d
  letI:Fintype (L i):=(O i).1.1.1.2
  letI:Nonempty (L i):=u
  exact sold107 (f i).2 (L i) (O i).1.1.2 (A i) (O i).1.1.1.1.2 (O i).2 o h t a b d
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Deck.Bars
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
set_option synthInstance.maxSize 2048 in
lemma plays_film (p) : z.Plays (p:= p) (z.rhythm 2) (z.B/2) := by
  have mb:z.G.Mod z.bar:= z.on_r.2.mono z.rG.le
  have mt:z.G.Mod 2:= by simpa only [std_ofNat] using z.G.mod_std 2
  have h: ¬ z.G.Tiny 2:= fun k => k (Grow.of_abs_le (by norm_num))
  have m:z.G.Mod (z.bar/2) := by
    rw [div_eq_mul_inv]
    exact mb.mul (Scale.mod_inv_of_nontiny h)
  have k:= z.plays_of_beats (z.beats_film p) m
  rw [Scale.res_div mb mt h,Scale.res_ofNat] at k
  exact k
set_option synthInstance.maxSize 2048 in
lemma plays_bar (p) : z.Plays (p:= p) (z.rhythm 4) z.B:=
  z.plays_of_beats (z.beats_bar p) (z.on_r.2.mono z.rG.le)
set_option synthInstance.maxSize 2048 in
lemma plays_full (p) : z.Plays (p:= p) (z.rhythm 8) (2*z.B) := by
  have mb:z.G.Mod z.bar:= z.on_r.2.mono z.rG.le
  have mt:z.G.Mod 2:= by simpa only [std_ofNat] using z.G.mod_std 2
  have k:= z.plays_of_beats (z.beats_full p) (mt.mul mb)
  rw [Scale.res_mul mt mb,Scale.res_ofNat] at k
  exact k
variable {z} {K L:z.soil p} {X:z.Stage} {t:z.G.R} {d:z.Pulse p}
set_option synthInstance.maxSize 2048 in
lemma Model.wind (h:Model X K L) (hd:z.Plays d t) :
    Marks X (X.obj.rollIm t) (K ⊔ (Params.Wind.blow (z.gust d) L)) := by
  rw [Wind.blow,gust_pen];exact h.rollIm hd
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Deck.Tight
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
set_option synthInstance.maxSize 2048 in
lemma Model.tighten (h:Model X K L) (m:z.sea ≤ M) (sum:K ⊔ M = L)
    (cov:M ≤ (K ⊓ M) ⊔ z.earth) (num:X.num ≤ z.hot M) : Model X (K ⊓ M) M:= by
  have f:Fits X (K ⊓ M) M:=
    { hp:= h.hp
      low:= le_inf h.low m
      le:= inf_le_right
      cover:= cov
      num:= num
      den:= by rw [z.hot_inf h.hp h.low m,inf_comm (z.hot K),← inf_assoc,
        inf_of_le_left num,h.den] }
  apply f.model
  rw [z.vol_inf,← z.vol_sup,sum]
  exact AlmostEq.le (AlmostEq.symm h.size)
set_option synthInstance.maxSize 2048 in
lemma Fits.roll_mark (h:Fits X K L) {d:z.Pulse p} {t}
    (e:z.Plays d t) (k:K ≤ N) (s:(z.time d).Sends L N)
    (wide:Marks X (X.obj.rollIm t) M) (l:N ≤ M) :
    Marks X (X.obj.rollIm t) N:= by
  have m:= h.marks k
  rw [le_antisymm (h.rollIm_le e m (h.low.trans k) s) (m.le wide l)]
  exact m
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Dock.Grid
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
section
open NumberField
variable {K:Type} [Field K] [NumberField K] {p:Nat.Primes}
  {v:FinEmb K p} {J:ℤ} (P:WPrism v J)
namespace Cabin
variable {P} (X:Cabin P)
set_option synthInstance.maxSize 2048 in
lemma crate_cover {k d:ℕ} (h:(P.e X.j:ℤ) * k + d ≤ (P.e X.j:ℤ) * X.m) :
    X.ghost ⊓ P.O ≤ P.crate k d:= by
  have u:P.e X.j * k + d ≤ P.e X.j * X.m:= by exact_mod_cast h
  have l:k ≤ X.m:= le_of_mul_le_mul_left (by omega) (P.e_pos X.j)
  have e:d ≤ P.e X.j * (X.m-k) := by rw [Nat.mul_sub];omega
  intro a ha
  obtain ⟨x,rfl⟩ := P.mem_O.mp ha.2
  have v:= (P.atX_ι_zero X.clean).mp (P.mem_I.mp ha.1)
  rw [P.crate_ι]
  apply Ideal.mem_of_dvd _ v
  apply box_mono dvd_rfl (pow_dvd_pow P.U e)
  rw [pow_mul]
  exact box_pow (P.X_in X.j) (by dsimp;omega)
end Cabin
end
namespace Atlas
private lemma grid107 {k:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ} (A:Atlas k p n b)
 (I:Type) (s:Stamp) (c:A.Chip) (i:ℕ) (d:A.Chip→ℕ)
 (h:(c.P.e (c.room s).j:ℤ)*i+d c≤(c.P.e (c.room s).j:ℤ)*(c.room s).m):
 pointLe c (landInf (A.ghost s) (A.earth I))
  (landSup ((A.ballast i).pen.send (A.earth I)) ((gust d).pen.send (A.earth I))):=by
 simp only [pointLe,inf_apply,sup_apply,send_apply,wind_apply,ghost,earth,ballast,gust,lanes_shift,lanes_sup,lanes_inf,zpow_natCast]
 try erw [lanes_shift,lanes_shift,lanes_sup]
 exact lanes_mono I ((c.room s).crate_cover h)
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
set_option synthInstance.maxSize 2048 in
def grid (i:(fixed Nat)) (d:z.Pulse p) (K:z.soil p) :=
  (Params.Wind.blow (z.stroke 4) K) ⊔ ((Params.Wind.blow (z.ballast i) K) ⊔ (Params.Wind.blow (z.gust d) K))
set_option synthInstance.maxSize 2048 in
lemma grid_mono (i) (d:z.Pulse p) : Monotone (z.grid i d) :=
  fun _ _ l => sup_le_sup (Wind.mono _ l) (sup_le_sup (Wind.mono _ l) (Wind.mono _ l))
set_option synthInstance.maxSize 2048 in
lemma grid_le (i) (d:z.Pulse p) (K) : z.grid i d K ≤ K:=
  sup_le (z.gust_le ..) (sup_le (z.ballast_le_nat ..) (z.gust_le ..))
set_option synthInstance.maxSize 2048 in
lemma grid_plain (i) (d:z.Pulse p) (s) :
    z.grid i d (z.plain s) = z.ghost s ⊔ z.grid i d z.earth:= by
  rw [plain_eq]
  simp only [grid,Wind.sup,ghost_wind]
  ac_rfl
open NSA.Pin21 Transfer Transfer.Prog ShelfModel
set_option maxHeartbeats 1250000 in
private lemma cover107 (c:z.Cell p) (s:Slot) (i:fixed ℕ) (d:z.Pulse p)
 (h:c.tempo s*i+d c≤ c.tempo s*c.panes s):
 pointLe c (z.ghost s ⊓ z.earth)
   (Wind.blow (z.ballast i) z.earth ⊔ Wind.blow (z.gust d) z.earth):=by
 obtain ⟨j,O,H⟩:=(lens107 c s s s 0 0 i d).ok
 have V:=H.1.1.1.1.1.1.1
 let R i:=(O i).1.1.1.1.1.1.1.1.1.1
 let U:=Σ e:((StationField × Nat.Primes) × ℕ) × ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
 let f (i:Sample):U:=let a:=R i;⟨(((a.1.1.1.1.2,a.1.1.1.2),a.1.1.2),a.1.2),frm107 a⟩
 let L i:=(O i).1.1.1.1.1.1.2
 let A i:=(O i).1.1.1.1.1.2
 let B i:=(O i).1.1.1.1.1.1.1.1.2
 let C i:=(O i).1.1.1.1.1.1.1.1.1.2
 let D i:=(O i).1.1.1.1.2
 let I i:=(f i).2.Land (L i)
 have u:=V.1.1.1
 have m:=(Cell.ch107 z p).sound u
 have l₀:=H.1.1.1.1.1.1.2
 have z₀:=p107 (I:=fixed Type) (A:=fun _=>Type) m l₀
 have S:=H.1.1.1.1.1.2
 have T:=V.1.2
 have Y:=V.1.1.2
 have W:=H.1.1.1.1.2
 have K:=H.1.1.1.2
 have F:=u.1.1.1.1.2
 have N:=u.1.1.2
 have Q:=u.1.2
 have M:=u.1.1.1.2
 have E:Rep j (z.atlas p) _:=r107 (p107 (p107 (p107 (p107 (p107 models_empty F) N) Q) u.2) M)
 have P:=jp107 (jp107 (jp107 F M) N) Q
 have pl {a b:z.soil p} {X Z:∀i,I i} (v:Rep j a X) (r:Rep j b Z):
     Tr j (pointLe c a b) (fun i=>Atlas.pointLe (C i) (X i) (Z i)):=by
   first
   | exact w107 (p107 (p107 (p107 z₀ Y) v) r)
   | let D₀:=Σ e:U × Type,e.1.2.Chip
     let D₁:=Σ e:D₀,e.1.1.2.Land e.1.2
     let D₂:=Σ e:D₁,e.1.1.1.2.Land e.1.1.2
     exact rep_truth (Lift.rep_map (X:=fun i=>(⟨⟨⟨(f i,L i),C i⟩,X i⟩,Z i⟩:D₂))
       (fun e=>Atlas.pointLe e.1.1.2 e.1.2 e.2)
       (Cell.pair107 _ (Cell.pair107 _ (Cell.pair107 _ (jp107 (Cell.pair107 _ P E) l₀) Y) v) r))
 have w₁:Rep j (z.ghost (p:=p) s) (fun i=>(f i).2.ghost (I:=L i) (B i)):=by
   first
   | exact r107 (p107 (z₀) T)
   | exact pick107 (a:=fun i=>((f i,L i),B i)) (F:=fun e=>e.1.1.2.Land e.1.2)
      (f:=fun e=>e.1.1.2.ghost e.2) _ (jp107 (jp107 (Cell.pair107 _ P E) l₀) T)
 have tm:=(Cell.tp107 c s .canon).get V
 have ms:Rep j (c.panes s) _:=r107 (p107 (p107 m Y) T)
 have dt:=phnat (α:=ℤ) (rep_ieval (t107 m) (rep_std _ ℕ) H.2 Y)
 have k:=phnat (α:=ℤ) H.1.2
 have l:=ple (pa (pm tm k) dt) (pm tm (phnat (α:=ℤ) ms))
 have a:Rep j (z.earth (p:=p) (I:=z.L)) _:=r107 z₀
 have r:Rep j (z.ghost (p:=p) s ⊓ z.earth) _:=r107 (p107 (p107 z₀ w₁) a)
 have u:Rep j (z.gust d) _:=r107 (p107 m H.2)
 have v:Rep j (z.ballast (p:=p) i) _:=r107 (p107 m k)
 have X:Rep j (Wind.blow (z.gust d) z.earth) _:=r107 (p107 (p107 (p107 z₀ l₀) (r107 (p107 z₀ u))) a)
 have Z:Rep j (Wind.blow (z.ballast (p:=p) i) z.earth) _:=r107 (p107 (p107 (p107 z₀ l₀) (r107 (p107 z₀ v))) a)
 have b:Rep j (Wind.blow (z.ballast i) z.earth ⊔ Wind.blow (z.gust d) z.earth) _:=r107 (p107 (p107 z₀ Z) X)
 exact (pl r b).mpr ((l.mp h).mono fun i t=>Atlas.grid107 (f i).2 (L i) (B i) (C i) _ _ t)
set_option synthInstance.maxSize 2048 in
lemma grid_ghost (i:(fixed Nat)) (d:z.Pulse p) (s)
    (h: ∀ c:z.Cell p,c.Lit s →
      z.fare p i + c.height (d c) * c.pitch s ≤ z.ask p s) :
    (z.bow s.a s.b).Sends (z.ghost s ⊓ z.earth) (z.grid i d z.earth) := by
  intro c x hx
  by_cases hc:c ∈ z.fog s.a s.b
  · rw [bow,z.prune_on hc];rw [Cell.fog_lit] at hc
    apply Land.Holds.mono _ le_sup_right
    refine (point_mem c).mp ?_ x hx
    specialize h c hc
    rw [←c.score_tempo s,←c.score_nat,←c.score_add,←hc.score_m,c.score_le] at h
    exact z.cover107 c s i d h
  · rw [bow,z.prune_off hc];simp
set_option synthInstance.maxSize 2048 in
lemma rim_grid (i:(fixed Nat)) (d:z.Pulse p) :
    z.rim i ⊔ (Params.Wind.blow (z.gust d) z.stock) = z.raise (z.grid i d z.earth) := by
  unfold rim stock raise
  rw [Wind.sup,←sup_assoc,sup_of_le_left ((z.gust_le ..).trans le_sup_left),sup_assoc,
    Wind.swap (z.gust d),← Wind.sup,wall,sup_comm ((Params.Wind.blow (z.ballast _) _)),sup_assoc]
  rfl
set_option synthInstance.maxSize 2048 in
lemma ghost_pull_bow {s} {K L:z.soil p} (h:z.ghost s ≤ L) (l:K ≤ L) :
    (z.bow s.a s.b).pull K ≤ L:= by
  rw [Land.le_iff];intro c x hx
  by_cases hc:c ∈ z.fog s.a s.b
  · rw [Rod.holds_pull,bow,z.prune_on hc] at hx;exact hx.mono l
  · exact (z.ghost_all (Cell.fog_lit.not.mp hc) x).mono h
variable {s:Slot} (hs:z.sea ≤ (Params.Wind.blow (z.stroke 8) (z.plain (p:= p) s)))
include hs
set_option synthInstance.maxSize 2048 in
lemma sea_grid (i) (d:z.Pulse p) :
    z.sea ≤ (Params.Wind.blow (z.stroke 2) (z.grid i d (z.plain s))) := by
  refine le_trans ?_ ((z.stroke 2).mono le_sup_left)
  rw [← Wind.mul,← stroke_add]
  exact hs.trans (z.stroke_anti (by norm_num) _)
set_option synthInstance.maxSize 2048 in
lemma pull_grid (i) (d:z.Pulse p) :
    (z.bow s.a s.b).pull (z.raise (z.grid i d z.earth)) ≤
    (Params.Wind.blow (z.stroke 2) (z.grid i d (z.plain s))) := by
  refine z.ghost_pull_bow ?_ (sup_le (z.sea_grid hs ..)
    ((z.stroke 2).mono (by rw [grid_plain];exact le_sup_right)))
  rw [grid_plain,Wind.sup,ghost_wind];exact le_sup_left
set_option synthInstance.maxSize 2048 in
lemma stock_grid (i:(fixed Nat)) (d:z.Pulse p)
    (h: ∀ c:z.Cell p,c.Lit s →
      z.fare p i + c.height (d c) * c.pitch s ≤ z.ask p s) :
    ((Params.Wind.blow (z.stroke 2) (z.grid i d (z.plain s)))) ⊓ z.stock ≤
    (z.bow s.a s.b).pull (z.raise (z.grid i d z.earth)) := by
  rw [Rod.pull_iff,stock,raise,inf_comm,sup_inf_assoc_of_le _ (z.sea_grid hs ..),
    inf_comm,←Wind.inf]
  refine z.raise_send (z.bow_sends ..) ?_
  rw [grid_plain,sup_comm,sup_inf_assoc_of_le _ (z.grid_le ..)]
  exact (z.bow_sends ..).sup (z.grid_ghost i d s h)
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Engine.Paints
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
set_option synthInstance.maxSize 2048 in
def Paints (X Y:z.Stage) (f:(HX.Hom (X.obj) (Y.obj))) (N:z.soil p) (r:z.Pen p) :=
  ∀ ⦃o⦄ ⦃x y:z.Bit o⦄ ⦃hx:((X.num).contains (x))⦄ ⦃hy:((Y.num).contains (y))⦄,
    f (X.view x hx) = Y.view y hy →
    Tint N (r.paint (z.dyeHot p x)) (z.dyeHot p y)
variable {f g:(HX.Hom (X.obj) (Y.obj))} {r s:z.Pen p}
set_option synthInstance.maxSize 2048 in
lemma Stage.rep (X:z.Stage) (u:X.El o) :
    ∃ x h,u = X.view x h:= by
  induction u using El.ind;exact ⟨_,_,rfl⟩
namespace Paints
variable (h:Paints X Y f N r)
include h
set_option synthInstance.maxSize 2048 in
lemma mono (l:N ≤ P) : Paints X Y f P r:=
  fun _ _ _ _ _ e => (h e).mono l
set_option synthInstance.maxSize 2048 in
lemma iff (target:Fits Y N P) (hx:((X.num).contains (x))) (hy:((Y.num).contains (y))) :
    f (X.view x hx) = Y.view y hy ↔ Tint N (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  refine ⟨fun e => h e,fun t => ?_⟩
  obtain ⟨w,hw,e⟩ := Y.rep (f (X.view x hx))
  rw [e];exact (target.tint _ _).mp ((h e).symm.trans t)
set_option synthInstance.maxSize 2048 in
lemma eq (k:Paints X Y g N r) (target:Fits Y N P) : f = g:= by
  apply HX.Hom.ext;intro u;obtain ⟨x,hx,rfl⟩ := X.rep u
  obtain ⟨y,hy,e⟩ := Y.rep (g (X.view x hx))
  exact ((h.iff target _ _).mpr (k e)).trans e.symm
set_option synthInstance.maxSize 2048 in
lemma congr (source:Fits X K L) (agree:(r-s).Sends L N) : Paints X Y f N s:= by
  intro _ x y hx hy e
  have t:= agree.hue (source.hue hx)
  rw [Rod.sub_paint] at t
  exact (Tint.symm t).trans (h e)
set_option synthInstance.maxSize 2048 in
lemma after {g:(HX.Hom (Z.obj) (X.obj))} (k:Paints Z X g K s) (send:r.Sends K N) :
    Paints Z Y (f.comp g) N (r.comp s) := by
  intro _ x y hx hy e;rw [Rod.comp_paint]
  obtain ⟨w,hw,eg⟩ := X.rep (g (Z.view x hx))
  rw [Hom.comp_apply] at e
  exact (send.tint (k eg)).trans (h (show f (X.view w hw) = Y.view y hy from eg ▸ e))
set_option synthInstance.maxSize 2048 in
lemma preimage {V} (m:Marks Y V M) (l:N ≤ M) :
    Marks X (f.preimage V) (r.pull M) := by
  intro _ x hx
  obtain ⟨y,hy,e⟩ := Y.rep (f (X.view x hx))
  rw [f.mem_preimage,e,m hy,hue_pull,((h e).mono l).iff]
set_option synthInstance.maxSize 2048 in
lemma ker (target:Fits Y N P) : Marks X f.ker (r.pull N) :=
  h.preimage target.marks_bot le_rfl
set_option synthInstance.maxSize 2048 in
lemma image {U} (source:Model X K L) (target:Model Y N P)
    (m:Marks X U M) (l:K ≤ M) (u:M ≤ L)
    (low:r.Sends K N) (high:r.Sends M P) :
    Marks Y (f.image U) (N ⊔ r.send M) :=
  source.mark_image target m l u low high
    (fun W _ w a => ⟨_,h.preimage w a,f.leak_image U W⟩)
set_option synthInstance.maxSize 2048 in
lemma range (source:Model X K L) (target:Model Y N P)
    (low:r.Sends K N) (high:r.Sends L P) :
    Marks Y f.range (N ⊔ r.send L) :=
  h.image source target source.marks_top source.le le_rfl low high
set_option synthInstance.maxSize 2048 in
lemma add (k:Paints X Y g N s) (target:Fits Y N P) :
    Paints X Y (f+g) N (r+s) := by
  intro _ x y hx hy e
  obtain ⟨u,hu,eu⟩ := Y.rep (f (X.view x hx))
  obtain ⟨v,hv,ev⟩ := Y.rep (g (X.view x hx))
  rw [Hom.add_apply,eu,ev,add_view] at e
  rw [Rod.add_paint]
  exact ((h eu).add (k ev)).trans
    ((((z.dyeHot_add target.hp (target.master hu) (target.master hv)).mono target.low).symm).trans
      ((target.tint _ _).mpr e))
set_option synthInstance.maxSize 2048 in
lemma sub (k:Paints X Y g N s) (target:Fits Y N P) :
    Paints X Y (f-g) N (r-s) := by
  intro _ x y hx hy e
  obtain ⟨u,hu,eu⟩ := Y.rep (f (X.view x hx))
  obtain ⟨v,hv,ev⟩ := Y.rep (g (X.view x hx))
  rw [Hom.sub_apply,eu,ev,sub_view] at e
  rw [Rod.sub_paint]
  exact ((h eu).sub (k ev)).trans
    ((((z.dyeHot_sub target.hp (target.master hu) (target.master hv)).mono target.low).symm).trans
      ((target.tint _ _).mpr e))
end Paints
set_option synthInstance.maxSize 2048 in
lemma Fits.paints_zero (target:Fits Y N P) (X:z.Stage) :
    Paints X Y 0 N 0:= by
  intro _ x y hx hy e
  rw [Rod.zero_paint];rw [Hom.zero_apply,← view_zero] at e
  exact (((z.dyeHot_zero target.hp).mono target.low).symm).trans ((target.tint _ _).mpr e)
set_option synthInstance.maxSize 2048 in
lemma Fits.paints_id (h:Fits X K L) :
    Paints X X (Hom.id _) K .id:= by
  intro _ x y hx hy e
  rw [Rod.id_paint];rw [Hom.id_apply] at e
  exact (h.tint _ _).mpr e
set_option synthInstance.maxSize 2048 in
lemma Paints.surj (h:Paints X Y f N r)
    (source:Model X K L) (target:Model Y N P)
    (low:r.Sends K N) (high:r.Sends L P) (surj:P ≤ N ⊔ r.send L) :
    f.Surjective:= by
  rw [← Hom.range_eq_top_iff]
  exact top_unique (target.marks_top.le (h.range source target low high) surj)
set_option synthInstance.maxSize 2048 in
lemma Paints.maps (h:Paints X Y f N r)
    {U V} (m:Marks X U M) (n:Marks Y V P) (l:N ≤ P)
    (send:r.Sends M P) :
    f.image U ≤ V:=
  f.image_le.mpr (m.le (h.preimage n l) send.pull)
variable {g' : (HX.Hom (Y.obj) (Z.obj))}
set_option synthInstance.maxSize 2048 in
lemma Paints.comp (h:Paints Y Z g' M r) (k:Paints X Y f K s) (send:r.Sends K M) :
    Paints X Z (g'.comp f) M (r*s) := h.after k send
set_option synthInstance.maxSize 2048 in
lemma Paints.eq_of (h:Paints X Y f M r) (k:Paints X Y g M s)
    (source:Fits X K L) (target:Fits Y M N) (agree:(r-s).Sends L M) :
    f = g:= (h.congr source agree).eq k target
set_option synthInstance.maxSize 2048 in
lemma Paints.eq_same (h:Paints X Y f M r) (k:Paints X Y g M s)
    (target:Fits Y M N) (agree:r = s) : f = g:= h.eq (agree ▸ k) target
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Lens.Depth
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
variable {z} {s t:Slot} {k:(fixed Nat)}
namespace Pairing
variable (h:z.Pairing s t p k)
include h
set_option synthInstance.maxSize 2048 in
lemma joint_sea {i} (l:i ≤ 8) :
    z.sea ≤ (Params.Wind.blow (z.stroke i) (z.joint (p:= p) s t)) := by
  have hs:= h.low;have ht:= h.high;have hp:= h.has
  refine le_trans ?_ (z.stroke_anti l _)
  have b:= z.earth_joint (p:= p) s t
  rw [sea_formula]
  refine sup_le ((Wind.mono _ b).trans (h.joint_vs (fun c y => ?_))) (Wind.mono _ b)
  have k:z.wideMaster ≤ z.fare p (z.countMaster p) := (z.fare_step ..).1
  refine (le_sub_iff_add_le).mpr (le_trans ?_ k)
  have bp:=z.gaps.2.2.1
  have md:=z.gaps_buoy.1.le
  have u:=y.pitch ht
  have c₀:=B29.down (((B29.twoMod z.d).mul ht.mod.1).mono md)
    (t.a_pos.trans u.1).le (u.2.le.trans t.b_le)
  have n:=z.small107 (z.beats_full p c)
  have m:=((z.cost107 hp hs).add (z.cost107 hp ht)).add (n.mul c₀)
  have i:=B29.far (m.add m) z.gaps_buoy.2 bp
  have j:=B29.far ((show z.buoy.Mod 4 from z.buoy.mod_std 4).mul c₀) z.gaps_buoy.2 bp
  have g:=B29.far z.buoy.mod_one z.gaps_buoy.2 bp
  unfold wideMaster
  linarith only [i,mul_le_mul_of_nonneg_right j.le bp.le,mul_le_mul_of_nonneg_right g.le bp.le]
set_option synthInstance.maxSize 2048 in
lemma joint_extra {x j} (hx:z.Width x) (m:z.Digits p j x)
    (l:z.G.res ((s.t+t.t)*p.log) < z.G.res x) :
    ∃ a,0 < a ∧ ∃ d:z.Pulse p,z.Plays d a ∧
      (Params.Wind.blow (z.ballast j) (z.joint s t)) ≤ (Params.Wind.blow (z.gust d) (z.joint s t)) := by
  have hs:= h.low;have ht:= h.high;have hp:= h.has
  let a:= (x - (s.t+t.t)*p.log) / t.b
  have D:=WdB107.localDockScale z
  have m₁:=hx.2.mono D
  have m₂:=(((z.t29 hs).add (z.t29 ht)).mul (z.log29 hp)).mono D
  have m₃:=(WdB107.slotInv z ht).2
  have m₄:=B29.down (((B29.twoMod z.d).mul ht.mod.1).mono D) t.b_pos.le t.b_le
  have pos:0<z.G.res a:=by
    unfold a
    rw [div_eq_mul_inv,Scale.res_mul (m₁.sub m₂) m₃,Scale.res_sub m₁ m₂]
    apply mul_pos (sub_pos.mpr l)
    have e:=(Scale.res_le_iff z.G.mod_zero m₃).mpr (AlmostLE.of_le (inv_pos.mpr t.b_pos).le)
    rw [Scale.res_zero] at e
    refine lt_of_le_of_ne e ?_
    intro i
    have d:=Scale.res_mul m₄ m₃
    rw [mul_inv_cancel₀ t.b_pos.ne',Scale.res_one,←i,mul_zero] at d
    exact one_ne_zero d
  have b:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v (a*t.b) (z.fare p j - (z.ask p s + z.ask p t))) := by
    unfold a;rw [div_mul_cancel₀ _ t.b_pos.ne',add_mul]
    exact AlmostEq.le (AlmostEq.symm (AlmostEq.sub m.approx
      (AlmostEq.add (z.ask_approx hp s) (z.ask_approx hp t))))
  obtain ⟨d,u,r⟩ := z.pulse_low (p:= p) ht (by unfold a;rw [div_eq_mul_inv];exact (m₁.sub m₂).mul m₃) pos b
  exact ⟨_,pos,d,u,h.joint_vs r⟩
set_option synthInstance.maxSize 2048 in
lemma stroke_slits :
    (Params.Wind.blow (z.stroke 1) (z.plain (p:= p) s)) ≤ z.slit s t ∧
    (Params.Wind.blow (z.stroke 1) (z.plain (p:= p) t)) ≤ z.slit t s:= by
  have hs:= h.low;have ht:= h.high;have hp:= h.has
  refine h.slits_u (fun c y => ?_)
  have u:=y.pitch ht
  have e:=t.a_pos.trans u.1
  have n:=z.small107 (z.beats_one p c)
  have v:=(z.cost107 hp hs).add (z.cost107 hp ht)
  have q:=B29.down (ht.mod.2.1.mono z.gaps_buoy.1.le) (inv_pos.mpr e).le (inv_anti₀ t.a_pos u.1.le)
  have g:=B29.far (((v.mul q).sub n).mul (show z.buoy.Mod 4 from z.buoy.mod_std 4))
    z.gaps_buoy.2 z.gaps.2.2.1
  rw [← div_le_iff₀ e,div_eq_mul_inv]
  linarith only [g]
set_option synthInstance.maxSize 2048 in
lemma stroke_free :
    (Params.Wind.blow (z.stroke 1) (z.freejoint (p:= p) s t)) ≤ z.joint s t:= by
  refine ((z.stroke 1).mono h.split.polaris_onto).trans ?_
  rw [Wind.sup,← Wind.send_blow]
  refine sup_le (z.gust_le ..) ?_
  rw [Rod.send_iff,← Rod.pull_iff,h.split.pull_polaris]
  exact h.stroke_slits.1
set_option synthInstance.maxSize 2048 in
lemma stroke_roof :
    (Params.Wind.blow (z.stroke 2) (z.freejoint (p:= p) s t)) ≤ (Params.Wind.blow (z.stroke 2) (z.joint s t)) ⊔ z.earth:=
  (z.stroke_anti (show 1 ≤ 2 by norm_num) _).trans
    (h.stroke_free.trans (h.split.joint_roof _))
end Pairing
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Deck.Bow
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
set_option synthInstance.maxSize 2048 in
lemma Paints.range_dim {f:(HX.Hom (X.obj) (Y.obj))} {r:z.Pen p}
    (h:Paints X Y f N r)
    (source:Model X K L) (target:Model Y N P)
    (low:r.Sends K N) (high:r.Sends L P) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v ((f.range.dim / z.unit).val) (z.vol N (r.send L))) := by
  rw [← z.vol_sup]
  exact target.dim (h.range source target low high) le_sup_left (sup_le target.le high.send)
variable {a b c d:(fixed Real)} {f g:(HX.Hom (X.obj) (X.obj))}
namespace Paints
set_option synthInstance.maxSize 2048 in
lemma bow_comp {g:(HX.Hom (Y.obj) (X.obj))} {r}
    (h:Paints X X f K (z.bow a b)) (k:Paints Y X g K r) :
    Paints Y X (f.comp g) K (z.bow a b * r) :=
  h.comp k (z.bow_sends ..)
set_option synthInstance.maxSize 2048 in
lemma bow_zero (h:Paints X X f K (z.bow a a)) (s:Fits X K L) : f = 0:=
  h.eq_same (s.paints_zero X) s (z.bow_zero a)
set_option synthInstance.maxSize 2048 in
lemma bow_mono (h:Paints X X f K (z.bow a b)) (k:Paints X X g K (z.bow c d))
    (s:Fits X K L) (l:a ≤ c) (u:d ≤ b) :
    f.comp g = g:=
  (h.bow_comp k).eq_same k s (z.bow_mono l u)
set_option synthInstance.maxSize 2048 in
lemma bow_proj (h:Paints X X f K (z.bow a b)) (s:Fits X K L) :
    f.Projector:= h.bow_mono h s le_rfl le_rfl
set_option synthInstance.maxSize 2048 in
lemma bow_comm {r:z.Pen p} {g:(HX.Hom (Y.obj) (Y.obj))} {t:(HX.Hom (Y.obj) (X.obj))}
    (h:Paints X X f K (z.bow a b)) (k:Paints Y Y g N (z.bow a b))
    (e:Paints Y X t K r) (s:Fits X K L) (low:r.Sends N K) :
    f.comp t = t.comp g:=
  (h.bow_comp e).eq_same (e.comp k low) s (z.bow_comm ..)
set_option synthInstance.maxSize 2048 in
lemma bow_dim (h:Paints X X f K (z.bow a b)) (m:Model X K L)
    (ha:0 < a) (l:a ≤ b) (u:b ≤ a*p.num) (md:z.G.Mod d)
    (on: ∀ c ∈ z.fog a b,(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v (z.density K L c) d)) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq z.G.v ((f.range.dim / z.unit).val) (d * hlog (b/a))) := by
  refine AlmostEq.trans (h.range_dim m m (z.bow_sends ..) (z.bow_sends ..))
    (z.integrate_shade m.hp ha l u md _ (Params.nativeKL107 _ _ _) ?_ ?_)
  · intro c hc;rw [bow,z.density_prune_on _ _ hc];exact on c hc
  · intro c hc;rw [bow,z.density_prune_off _ _ hc];exact AlmostEq.refl _
end Paints
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Deck.Sheet
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime} {x:(fixed Real)}
set_option synthInstance.maxSize 2048 in
def stage₂ (p:HPrime) (x:(fixed Real)) : z.Stage:=
  ⟨z.red₂ p (z.v x),⊥,bot_le⟩
set_option synthInstance.maxSize 2048 in
def stageFilm (p:HPrime) (x:(fixed Real)) : z.Stage:=
  (z.stage₂ p x).sub (z.film x p)
set_option synthInstance.maxSize 2048 in
def stageY (p:HPrime) (x:(fixed Real)) : z.Stage:=
  (z.stageFilm p x).quo ((z.film x p).obj.rollIm z.B)
set_option synthInstance.maxSize 2048 in
theorem legal_stage₂:Legal z.stage₂:=
  legal_fun fun _ _ hp => plot_fun fun J r _ hx =>
    Plot.app (Plot.app (Plot.app (Stage.legal_mk J)
      (Plot.app (Plot.app (z.toChassis.legal_red₂.map (hp.reindex r))
        (legal_auto z.w J)) (z.toSheets.legal_v.map hx)))
      (legal_auto (⊥ : z.H.Zone z.w) J)) (plot_proof fun _ => bot_le)
set_option synthInstance.maxSize 2048 in
theorem legal_stageFilm:Legal z.stageFilm:=
  legal_fun fun _ _ hp => plot_fun fun _ r _ hx =>
    (Stage.legal_sub.map ((z.legal_stage₂.map (hp.reindex r)).app hx)).app
      ((z.toSheets.legal_film.map hx).app (hp.reindex r))
set_option synthInstance.maxSize 2048 in
theorem legal_stageY:Legal z.stageY:=
  legal_fun fun _ _ hp => plot_fun fun J r _ hx =>
    (Stage.legal_quo.map ((z.legal_stageFilm.map (hp.reindex r)).app hx)).app
      (Plot.app (Plot.app (HX.Obj.legal_rollIm J)
        (Stage.legal_obj.map ((z.legal_stageFilm.map (hp.reindex r)).app hx))) (legal_auto z.B J))
set_option synthInstance.maxSize 2048 in
lemma stage₂_num (hx:z.Strip x) : (z.stage₂ p x).num ≤ z.master p:= by
  exact z.under hx
variable {j:(fixed Nat)}
set_option synthInstance.maxSize 2048 in
lemma fits_stage₂ (hp:z.Has p) (hx:z.Strip x)
    (hi:j ≤ z.countMaster p) (fare:(OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE z.G.v x (z.fare p j))) :
    Fits (z.stage₂ p x) (z.wall (p:= p) j 8) z.earth where
  hp:= hp
  low:= z.sea_wall hi le_rfl
  le:= z.wall_earth ..
  cover:= le_sup_right
  num:= by rw [z.hot_earth hp];exact z.stage₂_num hx
  den:= by
    rw [wall_8];exact z.clears hp hx hi fare
set_option synthInstance.maxSize 2048 in
lemma model_stage₂ (h:z.Digits p j x) :
    Model (z.stage₂ p x) (z.wall (p:= p) j 8) z.earth:= by
  have hx:= h.strip
  have mb:z.G.Mod z.bar:= z.on_r.2.mono z.rG.le
  have mt:z.G.Mod 2:= B35.twoMod _
  have mx:z.G.Mod x:= B35.down mb hx.1 hx.2
  apply (z.fits_stage₂ h.hp hx h.bound (AlmostEq.le (AlmostEq.symm h.approx))).model
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE _ _ ((((z.red₂ p (z.v x)).dim - (⊥ : z.H.Zone z.w).dim) / z.unit).val))
  rw [Chassis.red₂,z.Q.dim_red_pos h.hp,z.dim_strip hx,
    Zone.dim_bot,sub_zero,show 2*z.B = z.G.res (2*z.bar) by rw [Scale.res_mul mt mb,Scale.res_ofNat],
    mul_left_comm _ z.unit,mul_div_cancel_left₀ _ z.unit_pos.ne',
    ← Scale.res_mul (mt.mul mb) mx]
  exact AlmostLE.trans (AlmostEq.le (z.wall_vol h)) (AlmostEq.le (Scale.res_approx ((mt.mul mb).mul mx)))
set_option synthInstance.maxSize 2048 in
lemma master_fits₂ (hp:z.Has p) (hx:z.Strip x) :
    Fits (z.stage₂ p x) (z.wall (p:= p) (z.countMaster p) 8) z.earth:=
  z.fits_stage₂ hp hx le_rfl (by
    have q:=z.gaps_buoy.2.abs_lt
    rw [abs_one,abs_of_pos z.gaps.2.2.1] at q
    exact AlmostLE.of_le (hx.2.trans ((le_self_pow₀ q.le (by decide:2≠0)).trans (z.fare_step p z.wideMaster).1)))
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end

-- OAI.NumberTheory.RankCircuits.Rectangle.Engine.Draw
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
open HX DeskTheory
open Params
set_option synthInstance.maxSize 2048 in
open Transfer.Prog in
set_option maxHeartbeats 1600000 in
lemma legal_Sends [PrismAPI] (z:Params) : Legal (@Rod.Sends _ z) := by
  have e: @Rod.Sends _ z = fun {_ _ _} r X Y => X ≤ r.pull Y:= by
    funext _ _ _ r _ _;exact propext r.pull_iff.symm
  rw [e]
  refine legal_fun fun _ _ hp=>plot_fun fun _ a _ hi=>plot_fun fun _ b _ hj=>
    plot_fun fun _ c _ hr=>plot_fun fun _ d _ hx=>plot_fun fun W e _ hy=>?_
  have p:=((((hp.reindex a).reindex b).reindex c).reindex d).reindex e
  have i:=(((hi.reindex b).reindex c).reindex d).reindex e
  have j:=((hj.reindex c).reindex d).reindex e
  have r:=(hr.reindex d).reindex e
  exact plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W) (legal_auto z.k W)) p) (legal_auto z.n W)) (legal_auto z.bar W)) (legal_auto z.maps W)) i) (hx.reindex e)) (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W) (legal_auto z.k W)) p) (legal_auto z.n W)) (legal_auto z.bar W)) (legal_auto z.maps W)) i) j) r) hy)))
namespace Boat
open Params
variable [PrismAPI] (z:Boat) [Fair z] {p:HPrime}
open HX.Obj
variable {o:Obs z.G} {x y:z.Bit o}
variable {z} {X Y Z:z.Stage} {K L M N P Q:z.soil p}
variable {r:z.Pen p}
set_option synthInstance.maxSize 2048 in
def scrHot (P:z.soil p) (r:z.Pen p) : z.ground p:=
  (r.comp z.left - z.right).pull P
set_option synthInstance.maxSize 2048 in
lemma sea_scrHot (low:r.Sends z.sea P) (l:z.sea ≤ P) :
    z.sea ≤ scrHot P r:= by
  rw [scrHot,Rod.pull_iff]
  intro _ _ m
  rw [Rod.sub_hit,Rod.comp_hit]
  exact (low (z.left_sea m)).sub ((z.right_sea m).mono l)
set_option synthInstance.maxSize 2048 in
lemma scrHot_truth (hp:z.Has p) (low:r.Sends z.sea P) (l:z.sea ≤ P)
    (m:((z.master p).contains (x))) (n:((z.master p).contains (y))) :
    ((z.hotPair (scrHot P r)).contains (x.pair y)) ↔ Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  rw [z.pair_color_iff hp (sea_scrHot low l) m n]
  simp [scrHot];rfl
set_option synthInstance.maxSize 2048 in
structure CanDraw (X Y:z.Stage) (K L P Q:z.soil p) (r:z.Pen p) : Prop where
  source:Fits X K L
  target:Model Y P Q
  low:r.Sends K P
  high:r.Sends L Q
namespace CanDraw
variable (h:CanDraw X Y K L P Q r)
include h
set_option synthInstance.maxSize 2048 in
lemma sea:r.Sends z.sea P:= h.low.on h.source.low
set_option synthInstance.maxSize 2048 in
lemma zipped :
    z.left.send ((scrHot P r ⊓ z.left.pull L) ⊓ z.earth) = L ⊓ z.earth:= by
  refine le_antisymm (le_inf
    (z.left.adjoint _ _ |>.mpr (inf_le_left.trans inf_le_right))
    ((z.left_earth.on inf_le_right).send)) ?_
  rw [Land.le_iff]
  intro _ v m
  obtain ⟨l,e⟩ := Land.holds_inf.mp m
  obtain ⟨a,b,p,k,t⟩ := Land.holds_sup.mp ((h.high l).mono h.target.cover)
  refine z.left.holds_send.mpr ⟨z.zip v b,?_,z.left_zip ..⟩
  simp [scrHot,l,z.zip_earth e k,← t,p]
open Filter
set_option synthInstance.maxSize 2048 in
lemma total (hx:((X.num).contains (x))) :
    ∃ y,(Y.num).contains y ∧ Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  have low:= le_inf (sea_scrHot h.sea h.target.low)
    ((z.left_sea.to h.source.high).pull)
  have a:= h.source.num hx
  rw [← z.project h.source.hp low h.source.high h.zipped] at a
  obtain ⟨u,m,rfl⟩ := Zone.mem_image.mp a
  obtain ⟨l,n⟩ := Zone.mem_prod.mp (z.hotPair_le _ m)
  have t:Tint P (r.paint (z.dyeHot p u.fst)) (z.dyeHot p u.snd) := by
    rw [← Pin.eta (z:= u),z.pair_color_iff h.source.hp low l n] at m
    simp only [Land.holds_inf,scrHot,Rod.holds_pull,Rod.sub_hit,Rod.comp_hit,
      left_zip,right_zip,eventually_and] at m
    exact m.1
  obtain ⟨y,hy,e⟩ := h.target.lift ((z.dyeHot_truth h.source.hp h.target.high n).mpr
    ((t.mono h.target.le).iff.mp (h.high.hue (h.source.hue hx))))
  exact ⟨y,hy,t.trans e⟩
set_option synthInstance.maxSize 2048 in
lemma den :
    ((HX.Obj.prod (X.obj) (Y.obj))).den ≤ z.hotPair (scrHot P r) := by
  intro _ u hu
  obtain ⟨l,n⟩ := (Zone.mem_prod (U:= X.den) (V:= Y.den)).mp hu
  rw [← h.source.den,Zone.mem_inf] at l
  rw [← h.target.den,Zone.mem_inf] at n
  erw [← Pin.eta (z:= u),scrHot_truth h.source.hp h.sea h.target.low
    (h.source.master l.1) (h.target.master n.1)]
  exact (h.low.hue (z.dyeHot_member h.source.hp h.source.low l.2)).sub
    (z.dyeHot_member h.source.hp h.target.low n.2)
set_option synthInstance.maxSize 2048 in
def graph:((HX.Obj.prod (X.obj) (Y.obj))).Sub:=
  ⟨_,le_inf ((HX.Obj.prod (X.obj) (Y.obj))).le h.den,inf_le_left⟩
set_option synthInstance.maxSize 2048 in
lemma mem_graph (l:((X.num).contains (x))) (n:((Y.num).contains (y))) :
    ((h.graph).contains ((X.view x l).pair (Y.view y n))) ↔ Tint P (r.paint (z.dyeHot p x)) (z.dyeHot p y) := by
  have a:((((HX.Obj.prod (X.obj) (Y.obj))).num).contains (x.pair y)) := Zone.mem_prod.mpr (by erw [Pin.fst_pair,Pin.snd_pair];exact ⟨l,n⟩)
  erw [El.pair_view,Sub.view_mem,graph,Zone.mem_inf,and_iff_right a]
  exact scrHot_truth h.source.hp h.sea h.target.low (h.source.master l) (h.target.master n)
set_option synthInstance.maxSize 2048 in
def draw:(HX.Hom (X.obj) (Y.obj)) where
  graph:= h.graph
  isGraph:= {
    total:= by
      intro u
      obtain ⟨x,l,rfl⟩ := X.rep u
      obtain ⟨y,n,t⟩ := h.total l
      exact ⟨_,(h.mem_graph l n).mpr t⟩
    single:= by
      intro a b c
      obtain ⟨x,l,rfl⟩ := X.rep a
      obtain ⟨y,m,rfl⟩ := Y.rep b
      obtain ⟨v,n,rfl⟩ := Y.rep c
      erw [h.mem_graph,h.mem_graph,← h.target.tint]
      exact fun f g => f.symm.trans g
  }
set_option synthInstance.maxSize 2048 in
lemma paints:Paints X Y h.draw P r:=
  fun _ _ _ l n t => (h.mem_graph l n).mp (Hom.pair_mem_graph.mpr t)
end CanDraw
open NSA.Pin21 NSA.Transfer NSA.Transfer.Prog
private abbrev cp107 (z:Boat) (p:HPrime):=extend (Cell.ch107 z.toParams p) z.L constV
private abbrev pr107 (z:Boat) (p:HPrime):Image (cp107 z p) (z.rods p z.twin z.L):=
 ⟨fun e=>let L:=e.2;(e.1.2 e.1.1.1.1.2).Rod (L⊕L) L,
  ⟨by
    intro j W g
    have l:Rep j z.twin _:=t107 (p107 models_empty g.2)
    have R:Rep j (z.rods p z.twin z.L) _:=t107 (p107 (p107 ((Cell.ch107 z.toParams p).sound g.1) l) g.2)
    exact R⟩⟩
set_option maxHeartbeats 1950000 in
private lemma lr107 (z:Boat):Legal (@left _ z) ∧ Legal (@right _ z):=by
 have a:(@left _ z)=fun p=>(z.pr107 p).pick (fun e=>Atlas.left (A:=e.1.2 e.1.1.1.1.2) (I:=e.2)):=by
   first
   | rfl
   | funext p
     obtain ⟨j,W,g⟩:=(z.cp107 p).ok
     have r:Rep j ((z.pr107 p).pick (fun e=>Atlas.left (A:=e.1.2 e.1.1.1.1.2) (I:=e.2))) _:=
       r107 ((z.cp107 p).sound g)
     apply Rep.unique _ r
     let U:=Σ e:((StationField × Nat.Primes) × ℕ) × ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
     let Y (i):U:=let t:=(W i).1
                  ⟨(((t.1.1.1.1.2,t.1.1.1.2),t.1.1.2),t.1.2),t.2 t.1.1.1.2⟩
     refine pick107 (a:=fun i=>(Y i,(W i).2)) (F:=fun e=>e.1.2.Rod (e.2⊕e.2) e.2)
       (f:=fun e=>Atlas.left (A:=e.1.2)) _ ?_
     have u:=g.1
     have k:=u.1.1.1.1.2
     have q:=u.1.1.1.2
     have n:=u.1.1.2
     have b:=u.1.2
     have y:Rep j (z.atlas p) _:=r107 (p107 (p107 (p107 (p107 (p107 models_empty k) n) b) u.2) q)
     exact Lift.rep_map₂ Prod.mk (Cell.pair107 _ (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk
       (Lift.rep_map₂ Prod.mk k q) n) b) y) g.2
 have b:(@right _ z)=fun p=>(z.pr107 p).pick (fun e=>Atlas.right (A:=e.1.2 e.1.1.1.1.2) (I:=e.2)):=by
   first
   | rfl
   | funext p
     obtain ⟨j,W,g⟩:=(z.cp107 p).ok
     have r:Rep j ((z.pr107 p).pick (fun e=>Atlas.right (A:=e.1.2 e.1.1.1.1.2) (I:=e.2))) _:=
       r107 ((z.cp107 p).sound g)
     apply Rep.unique _ r
     let U:=Σ e:((StationField × Nat.Primes) × ℕ) × ℝ,Atlas e.1.1.1 e.1.1.2 e.1.2 e.2
     let Y (i):U:=let t:=(W i).1
                  ⟨(((t.1.1.1.1.2,t.1.1.1.2),t.1.1.2),t.1.2),t.2 t.1.1.1.2⟩
     refine pick107 (a:=fun i=>(Y i,(W i).2)) (F:=fun e=>e.1.2.Rod (e.2⊕e.2) e.2)
       (f:=fun e=>Atlas.right (A:=e.1.2)) _ ?_
     have u:=g.1
     have k:=u.1.1.1.1.2
     have q:=u.1.1.1.2
     have n:=u.1.1.2
     have b:=u.1.2
     have y:Rep j (z.atlas p) _:=r107 (p107 (p107 (p107 (p107 (p107 models_empty k) n) b) u.2) q)
     exact Lift.rep_map₂ Prod.mk (Cell.pair107 _ (Lift.rep_map₂ Prod.mk (Lift.rep_map₂ Prod.mk
       (Lift.rep_map₂ Prod.mk k q) n) b) y) g.2
 rw [a,b]
 constructor
 all_goals
   refine legal_fun fun W _ p=>?_
   exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W) (legal_auto z.k W)) p) (legal_auto z.n W)) (legal_auto z.bar W)) (legal_auto z.maps W)) (legal_auto z.L W))
set_option maxHeartbeats 2350000 in
lemma legal_draw:Legal (@CanDraw.draw _ z _) := by
  refine legal_fun fun _ p hp=>plot_fun fun _ e1 X hX=>
    plot_fun fun _ e2 Y hY=>plot_fun fun _ e3 K hK=>
    plot_fun fun _ e4 L hL=>plot_fun fun _ e5 P hP=>
    plot_fun fun _ e6 Q hQ=>plot_fun fun _ e7 r hr=>
    plot_fun fun W e8 h hh=>?_
  have xp:=((((((((hp.reindex e1).reindex e2).reindex e3).reindex e4).reindex e5).reindex e6).reindex e7).reindex e8)
  have xX:=(((((((hX.reindex e2).reindex e3).reindex e4).reindex e5).reindex e6).reindex e7).reindex e8)
  have xY:=((((((hY.reindex e3).reindex e4).reindex e5).reindex e6).reindex e7).reindex e8)
  have xP:=(((hP.reindex e6).reindex e7).reindex e8)
  have xr:=(hr.reindex e8)
  have x:=Stage.legal_obj.map xX
  have y:=Stage.legal_obj.map xY
  have b:=(HX.Obj.legal_prod.map x).app y
  have i:=(z.legal_hotPair.map xp)
  have a:=(lr107 z).1.map xp
  have d:=(lr107 z).2.map xp
  have p:=xp
  have t:=legal_auto z.twin W
  have l:=legal_auto z.L W
  refine (((HX.Hom.legal_mk.map x).app y).app ((((HX.Obj.Sub.legal_mk.map b).app
    (((Zone.legal_inf.map (HX.Obj.legal_wire.map b)).app (HX.Obj.legal_num.map b)).app
     (i.app ?_))).app (plot_proof _)).app (plot_proof _))).app (plot_proof _)
  exact plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W) (legal_auto z.k W)) p) (legal_auto z.n W)) (legal_auto z.bar W)) (legal_auto z.maps W)) t) l) (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W) (legal_auto z.k W)) p) (legal_auto z.n W)) (legal_auto z.bar W)) (legal_auto z.maps W)) t) l) (plot_read _ _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W) (legal_auto z.k W)) p) (legal_auto z.n W)) (legal_auto z.bar W)) (legal_auto z.maps W)) t) l) l) xr) a))) d))) xP)
open Classical in
set_option synthInstance.maxSize 2048 in
def render (flag:Prop) (X Y:z.Stage) (K L P Q:z.soil p) (r:z.Pen p)
    (ok:flag → z.Has p → Fits X K L ∧ Model Y P Q) :
    (HX.Hom (X.obj) (Y.obj)) :=
  if h:flag ∧ z.Has p ∧ r.Sends K P ∧ r.Sends L Q then
    CanDraw.draw ⟨(ok h.1 h.2.1).1,(ok h.1 h.2.1).2,h.2.2.1,h.2.2.2⟩
  else 0
set_option synthInstance.maxSize 2048 in
open Transfer.Prog in
set_option maxHeartbeats 2100000 in
lemma legal_render:Legal (@render _ z _) := by
  refine legal_fun fun _ p hp=>plot_fun fun _ e1 a ha=>
    plot_fun fun _ e2 X hX=>plot_fun fun _ e3 Y hY=>
    plot_fun fun _ e4 K hK=>plot_fun fun _ e5 L hL=>
    plot_fun fun _ e6 P hP=>plot_fun fun _ e7 Q hQ=>
    plot_fun fun _ e8 r hr=>plot_fun fun W e9 h hh=>?_
  have xp:=(((((((((hp.reindex e1).reindex e2).reindex e3).reindex e4).reindex e5).reindex e6).reindex e7).reindex e8).reindex e9)
  have xa:=((((((((ha.reindex e2).reindex e3).reindex e4).reindex e5).reindex e6).reindex e7).reindex e8).reindex e9)
  have xX:=(((((((hX.reindex e3).reindex e4).reindex e5).reindex e6).reindex e7).reindex e8).reindex e9)
  have xY:=((((((hY.reindex e4).reindex e5).reindex e6).reindex e7).reindex e8).reindex e9)
  have xK:=(((((hK.reindex e5).reindex e6).reindex e7).reindex e8).reindex e9)
  have xL:=((((hL.reindex e6).reindex e7).reindex e8).reindex e9)
  have xP:=(((hP.reindex e7).reindex e8).reindex e9)
  have xQ:=((hQ.reindex e8).reindex e9)
  have xr:=(hr.reindex e9)
  have l:=((legal_Sends z.toParams).map xp).app (legal_auto z.L W)
  have m:=(l.app (legal_auto z.L W)).app xr
  have hf:=((m.app xK).app xP)
  have hg:=((m.app xL).app xQ)
  have hp:Plot (fun i=>z.Has (p (e1 (e2 (e3 (e4 (e5 (e6 (e7 (e8 (e9 i))))))))))):=
    plot_readProp _ _ (plot_push _ _ (plot_push _ _ (plot_push _ _ (legal_auto Transfer.Prog.empty W)
      (legal_auto hPrimes W)) (legal_auto z.primes W)) xp)
  have d:=((((((((legal_draw.map xp).app xX).app xY).app xK).app xL).app xP).app xQ).app xr)
  have o:=(HX.Hom.legal_zero.map (Stage.legal_obj.map xX)).app (Stage.legal_obj.map xY)
  classical
  refine plot_dite ((legal_and.map xa).app ((legal_and.map hp).app ((legal_and.map hf).app hg)))
    (plot_fun fun _ r _ _=>(d.reindex r).app (plot_proof _)) (plot_fun fun _ r _ _=>o.reindex r)
set_option synthInstance.maxSize 2048 in
lemma paints_render {flag:Prop} {ok}
    (on:flag) (hp:z.Has p) (low:r.Sends K P) (high:r.Sends L Q) :
    Paints X Y (render flag X Y K L P Q r ok) P r:= by
  classical
  rw [render,dite_eq_left ⟨on,hp,low,high⟩];exact CanDraw.paints _
end Boat
end OAI.NumberTheory.RankCircuits.Square
end
end
end
