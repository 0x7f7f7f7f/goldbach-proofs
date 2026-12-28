import Conjectures.Goldbach.Bsd386Dispersion.Volume053
import Conjectures.Goldbach.Bsd386Dispersion.Volume055
import Conjectures.Goldbach.Bsd386Dispersion.Volume056
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.NumberTheory.Padics.RingHoms
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
open World
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z} {L D:Type}
structure Ledger (v:View K z) where
 f (i:ι):Factor Point K (v.s i).L
def bg (v:View K z):Ledger v:=⟨fun i => (v.s i).bg⟩
def account (w:World v):Ledger v:=⟨w.joint⟩
def pull (r:Feed v D) (A:Reel ι K D):Ledger v:=
 ⟨fun i => Factor.pull (r i) (A i)⟩
namespace Ledger
instance:Mul (Ledger v) where mul A B:=⟨A.f*B.f⟩
@[simp] lemma f_mul (A B:Ledger v) (i):(A*B).f i=A.f i*B.f i:=rfl
def cost (A:Ledger v) (i:ι):EReal:=(A.f i).price (v.s i).p
def Clears (A:Ledger v):Prop := ∀ᶠ i in z.ul,(A.f i).Bdd (v.s i).p
def Logs (A B:Ledger v) (c:ι → ℝ):Prop:=
 ∀ᶠ i in z.ul,A.f i=B.f i*Factor.cash (c i)
def Upper (A B:Ledger v) (d:ℝ):Prop:=Cap z (A*B).cost A.cost 0 d
def Lower (A B:Ledger v):Prop:=Cap z A.cost (A*B).cost 0 0
variable {A B C:Ledger v} {b:ι → ℝ} {d:ℝ}
lemma Logs.mul_right (h:Logs A B b) (C:Ledger v):Logs (A*C) (B*C) b:=by
 filter_upwards [h] with i h
 rw [f_mul,h,f_mul,mul_right_comm]
lemma Logs.symm (h:Logs A B b):Logs B A (-b):=by
 filter_upwards [h] with i h
 rw [h,mul_assoc,← Factor.cash_add,Pi.neg_apply,add_neg_cancel,Factor.cash_zero,mul_one]
lemma Logs.clears (h:Logs A B b) (k:B.Clears):A.Clears:=by
 filter_upwards [h,k] with i h k
 rw [h]
 constructor
 · rw [Factor.price_mul_cash]
   simp [k.ne_bot]
 · rw [Factor.price_mul_cash]
   exact EReal.add_ne_top k.ne_top (EReal.coe_ne_top _)
lemma Logs.cap (h:Logs A B b):Cap z A.cost B.cost b 0:=by
 apply Cap.of_le_base
 filter_upwards [h] with i h
 rw [cost,h,Factor.price_mul_cash,cost]
lemma Upper.transfer (k:Upper A C d) (h:Logs A B b):Upper B C d:=by
 unfold Upper at *
 simpa using ((h.symm.mul_right C).cap.trans k).trans h.cap
variable {w s:World v}
lemma Logs.toll (h:(account (s ++ w)).Logs (account w*A) b):
  Toll w s b d ↔ (account w).Upper A d:=by
 change Cap z (account (s ++ w)).cost (account w).cost _ _ ↔ Cap z _ _ _ _
 constructor
 · intro k; simpa using h.symm.cap.trans k
 · intro k; simpa using h.cap.trans k
lemma Logs.lower (h:(account (s ++ w)).Logs (account w*A) b) (k:Bill w s b):
  (account w).Lower A:=by
 change Cap z (account w).cost _ _ _ at k
 simpa [Lower] using k.trans h.cap
end Ledger
@[simp] lemma account_bot:account (⊥:World v)=bg v:=
 congrArg Ledger.mk (funext fun _ => bot_joint _)
def showAt (c:ι → Base) (a:Archive K D) (z:Zoom ι):Reel ι K D:=
 Reel.shift c (fun i => a.factor (z.t i))
lemma centered_log (a:Archive K D) (c) (r:Feed v D)
  {off} {w:World v} (tr:Trim off w):
  (account (a.mount (.center c r off) ++ w)).Logs
   (account w*pull r (showAt c a z)) (a.base z):=by
 refine .of_forall fun i => (a.joint_mount (.center c r off) tr i).trans ?_
 simp [showAt,pull,Factor.pull_map,account,Plug.center,shift]
variable {c:ι → Base} {r:Feed v D} {w:World v} {b:ℝ} {t:TestWord K D}
def ping (z:Zoom ι) (c:ι → Base) (t:TestWord K D) (b:ℝ):=
 showAt c ((device t).probe b) z
lemma Pin.upper (h:Pin w c r t b) (ok:OnAir w c r) {a} (l:a<b):
  (account w).Upper (pull r (ping z c t a)) 0:=by
 obtain ⟨_,tr⟩:=Colors.exists_colors w.finite
 exact (centered_log _ c r tr).toll.mp ((device t).toll_pin ok tr h l)
lemma Pin.of_upper (ok:OnAir w c r)
  (h : ∀ a < b, ∀ s, w ≤ s → (account s).Upper (pull r (ping z c t a)) 0) :
  Pin w c r t b:=
 (device t).pin_of_toll ok fun a l s e _ tr =>
  (centered_log _ c r tr).toll.mpr (h a l s e)
open Factor (price_of)
open Flat
lemma bot_mul [Finite L] {A:Factor Point K L} (B:Factor Point K D)
  {p:TF Point K} {x} {s:L → D} (h:A.Holds x s)
  (k:A.price p=⊥):
  (A*Factor.pull s B).price p=⊥:=by
 induction A using Factor.induction; rename_i _ M a
 induction B using Factor.induction; rename_i _ _ b
 rw [Factor.holds_of] at h
 rw [price_of,TF.price_eq_bot] at k
 rw [Factor.pull_of,Factor.of_mul,price_of,TF.price_eq_bot]
 funext ⟨i,j⟩
 obtain ⟨c,hc⟩ : ∃ c, ∀ l,a l i≠0 → b (s l) j=c:=by
  by_cases e : ∃ l,a l i≠0
  · obtain ⟨m,hm⟩:=e
    refine ⟨b (s m) j,fun l hl => ?_⟩
    rw [h hl hm ((M.fmt.equivalence x).refl _)]
  · exact ⟨0,fun l hl => False.elim (e ⟨l,hl⟩)⟩
 let:=Fintype.ofFinite L
 have z : ∑ l,a l i=0:=by simpa [finsum_eq_sum_of_fintype] using congrFun k i
 simp only [finsum_eq_sum_of_fintype,Pi.zero_apply]
 rw [← zero_mul c, ← z,Finset.sum_mul]
 refine Finset.sum_congr rfl fun l _ => ?_
 by_cases e:a l i=0
 · simp [e]
 · rw [hc l e]
lemma Ledger.Upper.of_clears {A:Ledger v} {B} {p:ι → Point}
  (h : ∀ᶠ i in z.ul,(A.f i).Holds (p i) (r i))
  (k:A.Clears → A.Upper (pull r B) 0):
  A.Upper (pull r B) 0:=by
 by_cases e:A.Clears
 · exact k e
 apply Cap.of_le
 filter_upwards [h,Ultrafilter.eventually_not.mpr e] with i hi n
 by_cases top:A.cost i=⊤
 · exact le_top.trans_eq top.symm
 have bot:A.cost i=⊥:=by by_contra ne; exact n ⟨ne,top⟩
 exact (bot_mul (B i) hi bot).trans_le bot_le
def relight (A:Ledger v):View K z:=
 ⟨fun i => {v.s i with bg:=A.f i},v.ok⟩
def offer (r:Feed v L) (s:L → D):Feed v D:=fun i l => s (r i l)
lemma pull_offer (r:Feed v L) (s:L → D) (F):
  pull r (Reel.pull s F)=pull (offer (v:=v) r s) F:=
 congrArg Ledger.mk (funext fun _ => Factor.pull_pull ..)
namespace Trial
variable {F:Reel ι K L} (τ:Trial z F)
abbrev feed (s:L → D):Feed τ.v D:=offer τ.r s
def rebase (w:World τ.v):Trial z F:=
 ⟨relight (account w),τ.r,
  τ.dvd.mono fun _ d => d.trans (dvd_mul_right _ _)⟩
lemma feed_beam (s:L → D) (x:D → K):
  beam (v:=τ.v) (τ.feed s) x=τ.lamp (x∘s):=by
 funext i
 rw [lamp,beam_apply,beam_apply]; rfl
lemma air [Finite L] {s:L → D} {w:World τ.v}
  (held:z.Holds F (locs c) s):OnAir w c (τ.feed s):=by
 intro x
 rw [τ.feed_beam]
 exact τ.bounded (held.comp x)
end Trial
namespace Port
variable [Finite L] {F:Reel ι K L} {s:L → D} (M:Port z F)
lemma pins (live:z.Live F) (held:z.Holds F (locs c) s):
  Deep b (((M.eval c).comp s).hear t) ↔
   ∀ τ:Trial z F,Pin ⊥ c (τ.feed s) t b:=by
 rw [M.word live held]
 have e (τ:Trial z F):
   (beam (v:=τ.v) (τ.feed s):(D → K) → _)=fun x => τ.lamp (x∘s):=
  funext (τ.feed_beam s)
 simp only [Pin,e,bot_le,true_implies]
lemma criterion (live:z.Live F) (held:z.Holds F (locs c) s):
  Deep b (((M.eval c).comp s).hear t) ↔
   ∀ (τ:Trial z F),(bg τ.v).Clears → ∀ a<b,
    (bg τ.v).Upper (pull (τ.feed s) (ping z c t a)) 0:=by
 rw [M.pins live held]
 constructor
 · intro h τ _ a l
   simpa using (h τ).upper (τ.air held) l
 · intro h τ
   refine Pin.of_upper (τ.air held) ?_
   intro a l w _
   let σ:=τ.rebase w
   have eh:(bg σ.v).Upper (pull (σ.feed s) (ping z c t a)) 0:=
    .of_clears (σ.holds held) (fun k => h σ k a l)
   exact eh
end Port
lemma each_trial {F:Reel ι K L}
  (R:ι → (s:Shot K) → (s.L → L) → Prop):
  (∀ᶠ i in z.ul, ∀ (s:Shot K) (r:s.L → L),LocalTF (z.t i) s.p →
   Factor.pull r (F i)∣s.bg → s.bg.Bdd s.p → R i s r) ↔
  (∀ τ:Trial z F,(bg τ.v).Clears → ∀ᶠ i in z.ul,R i (τ.v.s i) (τ.r i)):=by
 constructor
 · intro h τ c
   filter_upwards [h,τ.v.ok,τ.dvd,c] with i h k d c using h _ _ k d c
 · intro h
   by_contra n
   have e:=Ultrafilter.eventually_not.mpr n
   push Not at e
   have eq : ∀ᶠ i in z.ul, ∃ q:Σ s:Shot K,(s.L → L),
     LocalTF (z.t i) q.1.p∧Factor.pull q.2 (F i)∣q.1.bg ∧
      q.1.bg.Bdd q.1.p ∧ ¬ R i q.1 q.2:=by simpa using e
   obtain ⟨q,k⟩:=ev_choose eq
   simp only [eventually_and] at k
   let τ:Trial z F:=⟨⟨fun i => (q i).1,k.1⟩,fun i => (q i).2,k.2.1⟩
   exact Ultrafilter.eventually_not.mp k.2.2.2 (h τ k.2.2.1)
lemma range_trials [Finite L] {F G:Reel ι K L} {l:Lens ι K} {d:ℝ}
  (good:l.Good F)
  (h : ∀ τ:Trial l.toZoom F,(bg τ.v).Clears →
   (bg τ.v).Lower (pull τ.r G)∧(bg τ.v).Upper (pull τ.r G) d):
  l.Range F G 0 d:=by
 have approx (a b:ℝ) (ha:a<0) (hb:d<b):l.Range F G a b:=by
  let R i (s:Shot K) (r:s.L → L):=
   (s.bg*Factor.pull r (G i)).price s.p ∈
    Set.Icc (s.bg.price s.p+a) (s.bg.price s.p+b)
  have all (τ:Trial l.toZoom F) (k:(bg τ.v).Clears):
    ∀ᶠ i in l.ul,R i (τ.v.s i) (τ.r i):=by
   obtain ⟨lo,hi⟩:=h τ k
   filter_upwards [lo _ (neg_pos.mpr ha),hi b hb] with i u v
   rw [Pi.zero_apply,zero_add] at u v
   have low:=add_le_add_left u (a:EReal)
   rw [add_assoc, ← EReal.coe_add,neg_add_cancel,EReal.coe_zero,add_zero] at low
   exact ⟨low,v⟩
  apply good.range tendsto_const_nhds tendsto_const_nhds
  filter_upwards [(each_trial R).mpr all,l.each_tf,good.bdd] with i e t k j
  let s:Shot K:={ L:=L,p:=(l.atStep i).p j,bg:=F i }
  have p:=e s id (t j) (by rw [Factor.pull_id]) (k j)
  unfold R at p
  rw [Factor.pull_id] at p
  exact p
 obtain ⟨a,ha⟩:=exists_lt (0:ℝ)
 obtain ⟨b,hb⟩:=exists_gt d
 exact ⟨(approx _ _ ha hb).good,le_of_forall_lt_imp_le_of_dense
  (fun _ x => (approx _ _ x hb).lo),
  le_of_forall_gt_imp_ge_of_dense (fun _ x => (approx _ _ ha x).hi)⟩
lemma range_offer [Finite L] {F:Reel ι K L} {G:Reel ι K D}
  {s:L → D} {l:Lens ι K} {d:ℝ}
  (good:l.Good F)
  (h : ∀ τ:Trial l.toZoom F,(⊥:World τ.v).Sound →
   ∃ w:World τ.v, ∃ b,
    (account w).Logs (bg τ.v*pull (τ.feed s) G) b ∧
    Bill ⊥ w b∧Toll ⊥ w b d):
  l.Range F (Reel.pull s G) 0 d:=by
 refine range_trials good ?_
 intro τ k
 have sound:(account (⊥:World τ.v)).Clears:=by simpa
 obtain ⟨w,b,e,u,t⟩:=h τ sound
 rw [← account_bot,← append_bot w] at e
 rw [pull_offer,← account_bot]
 exact ⟨e.lower u,e.toll.mp t⟩
end BSD.H.BN
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology Real Set
namespace BSD.P2.Profile
structure Wiggle (F:Level) (q p:Profile) (δ η:ℝ):Prop where
 pos:0<η
 slow:exp δ≤1+η
 room {z:TimeAxis}:0<q z → ∀ u:TimeAxis, |u.t| ≤ δ → F.res u.g=1 →
  (1+η)*(z.R*q z+δ)<z.R*p (z*u)
variable {p q f:Profile} {F:Level}
lemma StrictlyInside.wiggle (h:q.StrictlyInside p)
  (hq:q.Basic) (hF:p.AtLevel F):
  ∃ δ>0, ∃ η,Wiggle F q p δ η:=by
 obtain ⟨L,m⟩:=hq.compact
 obtain ⟨M,b⟩:=q.bounded
 obtain ⟨ε,e,g⟩:=h
 have lim:Tendsto (fun d:ℝ => (⟨d,1⟩:TimeAxis)) (𝓝 0) (𝓝 1):=
  (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => (1:GQ)) continuous_id continuous_const).tendsto _
 obtain ⟨r,hr,ng⟩:=Metric.nhds_basis_closedBall.mem_iff.mp (lim.eventually g)
 have e₀:0<exp (-L)*ε:=by positivity
 obtain ⟨η,hη,l⟩:=exists_pos_mul_lt e₀ (exp L*M)
 obtain ⟨d,hd,d₁,d₂,d₃⟩:=((eventually_mem_nhdsWithin : ∀ᶠ d:ℝ in 𝓝[>] 0,d∈Ioi 0).and
  (((show ∀ᶠ d in 𝓝 (0:ℝ),d≤r from ge_mem_nhds hr).and
   (((Real.continuous_exp.tendsto _).eventually (ge_mem_nhds
     (by simpa using hη:exp 0<1+η))).and
    ((tendsto_id.const_mul (1+η)).eventually (gt_mem_nhds
     (by simpa using l:(1+η)*0<exp (-L)*ε-exp L*M*η))))).filter_mono
   nhdsWithin_le_nhds)).exists
 rw [id_eq] at d₃
 refine ⟨d,hd,η,hη,d₂, ?_⟩
 intro z hz u s c
 rw [hF (show F.resTime (z*u)=F.resTime (z*⟨u.t,1⟩)
  from TimeType.ext rfl (by simp [c]))]
 have g := @ng u.t (by simpa [Metric.mem_closedBall] using s.trans d₁) z hz
 have mz:=abs_le.mp (m z hz.ne')
 have high:z.R*q z≤exp L*M:=
  mul_le_mul (exp_le_exp.mpr mz.2) (abs_le.mp (b z)).2 hz.le (exp_pos _).le
 have low:_≤z.R:=exp_le_exp.mpr mz.1
 have:0<z.R:=z.R_pos
 linear_combination d₃+z.R*g+η*high+ε*low
lemma Wiggle.test {δ η} (h:Wiggle F q p δ η) (hf:f.Within F 1 δ):
  p.TestPair f q:=by
 intro x y hx hy
 have d : |x.t| ≤ δ:=by simpa using hf.radius x hx.ne'
 have c:F.res x.g=1:=by simpa using hf.colour x hx.ne'
 have a:x.R≤1+η:=(exp_le_exp.mpr (abs_le.mp d).2).trans h.slow
 refine le_trans ?_ (h.room hy x⁻¹ (by simpa) (by simp [c])).le
 rw [mul_add,add_comm]
 exact add_le_add (le_mul_of_one_le_left (mul_nonneg y.R_pos.le hy.le)
  (le_add_of_nonneg_right h.pos.le))
   (mul_le_mul a (hf.height x) hx.le (x.R_pos.le.trans a))
lemma Wiggle.duration {δ η} (h:Wiggle F q p δ η) (hf:f.Within F 1 δ)
  {u v θ : TimeAxis} {t s : ℝ} (ht : 0 < t) (hs : 0 ≤ s)
  (a:u.R*t+v.R*s≤v.R*q (v*u⁻¹)) (b:0<f (u*θ)):
  (1+η)*(t+f (u*θ))*(u*θ).R<(v*θ).R*(p (v*θ)-s):=by
 let z:=v*u⁻¹
 have hz:0<q z:=pos_of_mul_pos_right
  ((add_pos_of_pos_of_nonneg (mul_pos u.R_pos ht) (mul_nonneg v.R_pos.le hs)).trans_le a)
  v.R_pos.le
 have r:=h.room hz (u*θ) (by simpa using hf.radius _ b.ne') (by simpa using hf.colour _ b.ne')
 have zm:z*u=v:=inv_mul_cancel_right ..
 rw [← mul_assoc,zm] at r
 have az:t+z.R*s≤z.R*q z:=by
  rw [← zm,TimeType.mul_R,mul_comm _ u.R,mul_assoc,← mul_add,mul_assoc,
   mul_le_mul_iff_right₀ u.R_pos] at a
  simpa using a
 have:=h.pos
 have:=z.R_pos
 have d:(1+η)*(t+f (u*θ))<z.R*(p (v*θ)-s):=by
  linear_combination r+(1+η)*az+(1+η)*hf.height (u*θ)+η*z.R*hs
 exact (mul_lt_mul_of_pos_right d (u*θ).R_pos).trans_eq (by
  rw [mul_right_comm,← TimeType.mul_R,← mul_assoc z,zm])
namespace StrictlyInside
lemma zero:StrictlyInside 0 p:=⟨1,one_pos,by simp⟩
lemma sup (hq:q.StrictlyInside p) (hf:f.StrictlyInside p):
  (q⊔f).StrictlyInside p:=by
 obtain ⟨a,ha,hq⟩:=hq
 obtain ⟨b,hb,hf⟩:=hf
 refine ⟨_,lt_min ha hb,?_⟩
 filter_upwards [hq,hf] with x h g z
 rw [sup_apply]
 rcases le_total (f z) (q z) with l|l
 · rw [max_eq_left l]
   exact fun hz => le_trans (add_le_add le_rfl (min_le_left ..)) (h z hz)
 · rw [max_eq_right l]
   exact fun hz => le_trans (add_le_add le_rfl (min_le_right ..)) (g z hz)
end StrictlyInside
private def Buttons (F:Level) (p:Profile):=
 {q:Profile | q.Lsc∧q.AtLevel F∧q.StrictlyInside p ∧
  (q=0 ∨ ∃ (B:FreqBox) (g:F.G),q=B.pulse F g)}
private lemma zero_mem:0∈Buttons F p:=
 ⟨.zero, .zero, .zero,Or.inl rfl⟩
private lemma button (hp:p.Lsc) (lp:p.AtLevel F)
  (z:TimeAxis) (t:ℝ) (h:t<p z):
  ∃ q∈Buttons F p,t<q z:=by
 rcases lt_or_ge t 0 with ht|ht
 · exact ⟨_,zero_mem,ht⟩
 obtain ⟨a,ta,ap⟩:=exists_between h
 obtain ⟨b,tb,ba⟩:=exists_between ta
 have c:Tendsto (fun u:ℝ => (⟨u,z.g⟩:TimeAxis)) (𝓝 z.t) (𝓝 z):=
  (TimeType.continuous_mk (f:=fun t:ℝ => t) (h:=fun _ => z.g) continuous_id continuous_const).tendsto _
 obtain ⟨r,hr,g⟩:=Metric.mem_nhds_iff.mp (c.eventually (hp.lsc z a ap))
 obtain ⟨d,d0,hd⟩:=exists_between (lt_min hr (show (0:ℝ)<1/4 by norm_num))
 obtain ⟨dr,h⟩:=lt_min_iff.mp hd
 let C:FreqBox:=
  ⟨z.t-d,z.t+d,a,by linarith,by linarith,ht.trans_lt ta⟩
 let B:FreqBox:=
  ⟨z.t-d/2,z.t+d/2,b,by linarith,by linarith,ht.trans_lt tb⟩
 have cp:C.pulse F (F.res z.g)≤p:=by
  intro x
  rw [FreqBox.pulse_apply]
  split
  · rename_i hx
    obtain ⟨⟨m,n⟩,e⟩:=hx
    rw [lp (show F.resTime x=F.resTime ⟨x.t,z.g⟩ from TimeType.ext rfl e)]
    exact le_of_lt (@g x.t (by
     rw [Metric.mem_ball,Real.dist_eq,abs_lt]
     dsimp [C] at m n
     constructor <;> linarith only [m,n,dr]))
  · exact hp.nonneg x
 refine ⟨B.pulse F (F.res z.g),⟨B.lsc_pulse .., B.atLevel_pulse .., ?_,Or.inr ⟨_,_,rfl⟩⟩, ?_⟩
 · obtain ⟨δ,e,k⟩:=FreqBox.strictlyInside_pulse F (F.res z.g) (B:=B) (C:=C)
    (by dsimp [B,C]; linarith) (by dsimp [B,C]; linarith) ba
   exact ⟨δ,e,k.mono fun _ g z h => (g z h).trans (cp _)⟩
 · rw [FreqBox.pulse_apply,ite_eq_left]
   · exact tb
   · exact ⟨⟨by dsimp [B]; linarith,by dsimp [B]; linarith⟩,rfl⟩
lemma Lsc.exhaust (hp:p.Lsc) (lp:p.AtLevel F):
  ∃ q:ℕ → Profile,Monotone q ∧
   (∀ n,(q n).Lsc∧(q n).AtLevel F∧(q n).StrictlyInside p) ∧
   ∀ z,Tendsto (fun n => q n z) atTop (𝓝 (p z)):=by
 let s (b:Buttons F p):={x:TimeAxis×ℝ | x.2<b.val x.1}
 obtain ⟨t,ct,e⟩:=TopologicalSpace.isOpen_iUnion_countable s (fun b => by
  simpa [s,Set.compl_ofPred] using b.property.1.lsc.isClosed_epigraph.isOpen_compl)
 have cover z a (h:a<p z) : ∃ b∈t,(z,a)∈s b:=by
  suffices (z,a) ∈ ⋃ i∈t,s i by simpa using this
  rw [e]
  obtain ⟨b,hb,d⟩:=button hp lp _ _ h
  exact mem_iUnion.mpr ⟨⟨b,hb⟩,d⟩
 obtain ⟨g,rfl⟩:=ct.exists_eq_range ((cover 1 _ (sub_one_lt _)).imp fun _ => And.left)
 let f n:=(g n).val
 let q:=partialSups f
 have h n:(q n).Lsc∧(q n).AtLevel F∧(q n).StrictlyInside p:=by
  have b n:(f n).Lsc∧(f n).AtLevel F∧(f n).StrictlyInside p:=
   let ⟨x,y,z,_⟩:=(g n).property; ⟨x,y,z⟩
  induction n with
  | zero => simpa [q] using b 0
  | succ n ih =>
    rw [show q (n+1)=q n⊔f (n+1) from partialSups_succ f n]
    obtain ⟨x,y,z⟩:=b (n+1)
    exact ⟨ih.1.sup x,ih.2.1.sup y,ih.2.2.sup z⟩
 refine ⟨q,q.monotone,h,fun z => tendsto_order.mpr ⟨fun a ha => ?_,fun a ha =>
  Eventually.of_forall fun n => ((h n).2.2.le hp.nonneg z).trans_lt ha⟩⟩
 obtain ⟨_,⟨n,rfl⟩,g⟩:=cover z a ha
 filter_upwards [eventually_ge_atTop n] with m hm
 exact lt_of_lt_of_le g (((le_partialSups f n).trans (q.monotone hm)) z)
end BSD.P2.Profile
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.P2.Score
section
open SharedCat MeasureTheory Set
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
def deg (f:Score L) (x:L):ℝ:=
 (f.restrict x).trace
variable {f g h:Score L}
@[simp] theorem deg_top (f:Score L):f.deg ⊤=f.trace:=by simp [deg,trace]
@[simp] theorem deg_bot (f:Score L):f.deg ⊥=0:=by simp [deg,trace]
@[simp] theorem deg_const (a:ℝ) (x:L):
  (const a).deg x=a*size x:=by
 simp [deg,restrict,size_Iic]
lemma deg_mono (hf:f.L1) (hg:g.L1) (hfg:f≤g) (x):
  f.deg x≤g.deg x:=
 trace_mono (hf.restrict x) (hg.restrict x) (map_mono _ _ hfg)
lemma deg_sub (hf:f.L1) (x y:L) [Fact (x≤y)]:
  f.deg y-f.deg x=(f.grade x y).trace:=
 (trace_grade hf x y).symm
lemma deg_shift (hf:f.L1) (c) (x:L):
  (f.shift c).deg x=f.deg x+c*size x:=
 trace_shift (hf.restrict x) _
lemma deg_scale (f:Score L) {a:ℝ} (ha:0≤a) (x):
  (f.scale a).deg x=a*f.deg x:=by
 rw [deg,restrict,map_scale,trace_scale _ ha]; rfl
lemma deg_add (hf:f.L1) (hg:g.L1) (x):
  f.deg x+g.deg x≤(f+g).deg x:=by
 rw [deg,deg, ← trace_add (hf.restrict x) (hg.restrict x)]
 refine trace_mono ((hf.restrict x).add (hg.restrict x)) ((hf.add hg).restrict x)
  (map_add_ge _ _ _ _ (fun y z => Subtype.ext ?_))
 change (y⊓z)⊓x=(y⊓x)⊓(z⊓x)
 rw [inf_inf_inf_comm y x z x,inf_idem]
lemma deg_delta_mono (hf:f.L1) (hg:g.L1) (hfg:f≤g)
  {x y:L} (hxy:x≤y):
  f.deg y-f.deg x≤g.deg y-g.deg x:=by
 have:Fact (x≤y):=⟨hxy⟩
 rw [deg_sub hf,deg_sub hg]
 exact trace_mono (hf.grade x y) (hg.grade x y) (map_mono _ _ hfg)
lemma deg_sub_le (hf:f.L1) (hg:g.L1) (hfg:f≤g) (x):
  g.deg x-f.deg x≤g.trace-f.trace:=by
 rw [← deg_top, ← deg_top]
 linarith [deg_delta_mono hf hg hfg (le_top (a:=x))]
lemma deg_delta_abs (hf:f.L1) {c} (ha:const (-c)≤f) (hb:f≤const c)
  {x y:L} (hxy:x≤y):
  |f.deg y-f.deg x| ≤ c*(size y-size x):=by
 have h₁:=deg_delta_mono (L1.const _) hf ha hxy
 have h₂:=deg_delta_mono hf (L1.const _) hb hxy
 rw [deg_const,deg_const] at h₁ h₂
 exact abs_le.mpr (by constructor <;> linarith)
lemma deg_layer (hf:f.L1) (x):
  f.deg x = ∫ a,size (f.level a⊓x)-if a≤0 then size x else 0:=
 trace_layer (hf.restrict x)
lemma L1.integrable_deg_layer (hf:f.L1) (x):
  Integrable (fun a => size (f.level a⊓x)-if a≤0 then size x else 0):=
 (hf.restrict x).integrable_layer
lemma deg_interval {a b} (hab:a≤b) (ha:const a≤f) (hb:f≤const b)
  (x:L):
  f.deg x=a*size x + ∫ t in a..b,size (f.level t⊓x):=by
 refine trace_interval hab (f:=f.restrict x) ?_ ?_
 · simpa [restrict] using map_mono _ (isMap_restrict x) ha
 · simpa [restrict] using map_mono _ (isMap_restrict x) hb
lemma deg_supermodular (hf:f.L1) (x y:L):
  f.deg x+f.deg y≤f.deg (x⊓y)+f.deg (x⊔y):=by
 simp_rw [deg_layer hf, ← integral_add (hf.integrable_deg_layer _)
  (hf.integrable_deg_layer _)]
 refine integral_mono ((hf.integrable_deg_layer _).add (hf.integrable_deg_layer _))
  ((hf.integrable_deg_layer _).add (hf.integrable_deg_layer _)) fun t => ?_
 let z:=f.level t
 have h : size (z ⊓ x) + size (z ⊓ y) ≤ size (z ⊓ (x ⊓ y)) + size (z ⊓ (x ⊔ y)) := by
  rw [← size_inf_add_size_sup,inf_inf_inf_comm,inf_idem]
  exact add_le_add le_rfl (size_mono
   (sup_le (inf_le_inf_left _ le_sup_left) (inf_le_inf_left _ le_sup_right)))
 dsimp only [Pi.add_apply]
 split <;> linarith [size_inf_add_size_sup x y]
lemma law_restrict_level (f g:Score L) (t:ℝ):
  (f.restrict (g.level t)).law =
   ((f.pair g).restrict {z | t≤z.2}).map Prod.fst:=by
 refine ext_real_Ici fun a => ?_
 rw [law_Ici,size_Iic,level_restrict,coe_restrictMap,measureReal_def,
  Measure.map_apply measurable_fst measurableSet_Ici,
  Measure.restrict_apply (measurableSet_Ici.preimage measurable_fst)]
 exact (f.pair_rect g a t).symm
lemma deg_level (f g:Score L) (t:ℝ):
  f.deg (g.level t) = ∫ z in {z | t≤z.2},z.1 ∂(f.pair g):=by
 rw [deg,trace,law_restrict_level,integral_map]
 all_goals fun_prop
lemma law_restrict_own (f:Score L) (t:ℝ):
  (f.restrict (f.level t)).law=f.law.restrict (Ici t):=by
 refine ext_real_Ici fun a => ?_
 rw [law_Ici,size_Iic,level_restrict,coe_restrictMap,measureReal_def,
  Measure.restrict_apply measurableSet_Ici,Ici_inter_Ici, ← measureReal_def,law_Ici]
 rcases le_total a t with h | h
 · rw [inf_eq_right.mpr (f.antitone h),max_eq_right h]
 · rw [inf_eq_left.mpr (f.antitone h),max_eq_left h]
lemma deg_own (hf:f.L1) (t:ℝ):
  f.deg (f.level t)-t*size (f.level t) = ∫ x,max (x-t) 0 ∂f.law:=by
 have h (x:ℝ):max (x-t) 0=(Ici t).indicator (fun y => y-t) x:=by
  by_cases hx:t≤x
  · simp [hx]
  · simp [hx,(not_le.mp hx).le]
 simp_rw [h,integral_indicator measurableSet_Ici]
 rw [integral_sub ((show Integrable (fun x => x) f.law from hf).restrict) (integrable_const _),
  setIntegral_const,smul_eq_mul,mul_comm _ t,law_Ici,
  deg,trace,law_restrict_own]
lemma deg_shift_max (hf:f.L1) (t:ℝ) (x:L):
  f.deg x-t*size x≤f.deg (f.level t)-t*size (f.level t):=by
 rw [deg_own hf,sub_eq_add_neg, ← neg_mul, ← deg_shift hf,deg,trace,restrict,
  map_shift,law_shift,integral_map (by fun_prop) (by fun_prop)]
 have hi:Integrable (fun y => y-t) f.law:=(show Integrable id f.law from hf).sub
  (integrable_const _)
 have hj:=hi.sup (integrable_const 0)
 apply le_trans (integral_mono (hi.mono_measure (f.law_restrict_le x))
  (hj.mono_measure (f.law_restrict_le x)) (fun _ => le_max_left _ _))
 exact integral_mono_measure (f.law_restrict_le x)
  (Filter.Eventually.of_forall fun _ => le_max_right _ _) hj
lemma inner_comm (f g:Score L):f.inner g=g.inner f:=by
 rw [inner,inner, ← pair_swap,integral_map]
 · simp [mul_comm]
 all_goals fun_prop
lemma inner_self (f:Score L):
  f.inner f = ∫ x,x^2 ∂f.law:=by
 rw [inner,pair_self,integral_map]
 · simp [sq]
 all_goals fun_prop
@[simp] theorem inner_const (f:Score L) (a):
  f.inner (const a)=f.trace*a:=by
 rw [inner,pair_const,integral_map,integral_mul_const]
 · rfl
 all_goals fun_prop
@[simp] theorem const_inner (f:Score L) (a):
  (const a).inner f=a*f.trace:=by
 rw [inner_comm,inner_const,mul_comm]
@[simp] theorem inner_zero (f:Score L):f.inner 0=0:=by simp [zero_eq]
@[simp] theorem zero_inner (f:Score L):(0:Score L).inner f=0:=by simp [zero_eq]
@[simp] theorem inner_op (f g:Score L):f.op.inner g.op=f.inner g:=by
 rw [inner,pair_op,integral_map]
 · simp [inner]
 all_goals fun_prop
lemma inner_self_nonneg (f:Score L):0≤f.inner f:=by
 rw [inner_self]; exact integral_nonneg (fun x => sq_nonneg x)
lemma scale_inner (f g:Score L) {a} (ha:0≤a):
  (f.scale a).inner g=a*f.inner g:=by
 rw [inner,inner,pair_scale _ _ ha,integral_map]
 · simp [mul_assoc,integral_const_mul]
 all_goals fun_prop
lemma inner_scale (f g:Score L) {a} (ha:0≤a):
  f.inner (g.scale a)=a*f.inner g:=by
 rw [inner_comm,scale_inner _ _ ha,inner_comm]
lemma L2.integrable_mul (hf:f.L2) (hg:g.L2):
  Integrable (fun z => z.1*z.2) (f.pair g):=
 (hf.fst g).integrable_mul (hg.snd f)
lemma shift_inner (hf:f.L2) (hg:g.L2) (a):
  (f.shift a).inner g=f.inner g+a*g.trace:=by
 rw [inner,pair_shift,integral_map]
 · dsimp
   simp_rw [add_mul]
   rw [integral_add (hf.integrable_mul hg) ((hg.l1.snd f).const_mul _),
    integral_const_mul, ← trace_snd]
   rfl
 all_goals fun_prop
lemma inner_scale_sq (f:Score L) {a} (ha:0≤a):
  (f.scale a).inner (f.scale a)=a^2*f.inner f:=by
 rw [scale_inner _ _ ha,inner_scale _ _ ha,sq,mul_assoc]
private lemma inner_layer_both (hf:f.L2) (hg:g.L2):
  Integrable (fun a => f.deg (g.level a)-if a≤0 then f.trace else 0) ∧
  f.inner g = ∫ a,f.deg (g.level a)-if a≤0 then f.trace else 0:=by
 simp_rw [deg_level,f.trace_fst g]
 exact Layer.integral_mul measurable_snd measurable_fst (hf.l1.fst g)
  (hf.integrable_mul hg)
lemma L2.integrable_layer (hf:f.L2) (hg:g.L2):
  Integrable (fun a => f.deg (g.level a)-if a≤0 then f.trace else 0):=
 (inner_layer_both hf hg).1
lemma inner_layer (hf:f.L2) (hg:g.L2):
  f.inner g = ∫ a,f.deg (g.level a)-if a≤0 then f.trace else 0:=
 (inner_layer_both hf hg).2
lemma add_inner (hf:f.L2) (hg:g.L2) (hh:h.L2):
  f.inner h+g.inner h≤(f+g).inner h:=by
 rw [inner_layer hf hh,inner_layer hg hh,inner_layer (hf.add hg) hh,
  ← integral_add (hf.integrable_layer hh) (hg.integrable_layer hh)]
 refine integral_mono ((hf.integrable_layer hh).add (hg.integrable_layer hh))
  ((hf.add hg).integrable_layer hh) fun t => ?_
 dsimp
 rw [trace_add hf.l1 hg.l1]
 split <;> linarith [deg_add hf.l1 hg.l1 (h.level t)]
lemma inner_add (hf:f.L2) (hg:g.L2) (hh:h.L2):
  f.inner g+f.inner h≤f.inner (g+h):=by
 simpa only [inner_comm _ f] using add_inner hg hh hf
private lemma inner_interval_both (hf:f.L2) {a b} (hab:a≤b)
  (ha:const a≤g) (hb:g≤const b):
  IntervalIntegrable (fun t => f.deg (g.level t)) volume a b ∧
   f.inner g=a*f.trace + ∫ t in a..b,f.deg (g.level t):=by
 have hg:=Bounded.l2 ⟨a,b,ha,hb⟩
 rw [inner_layer hf hg,add_comm]
 exact Layer.on_interval _ _ hab
  (fun _ ht => by rw [level_top_of_le ha ht,deg_top])
  (fun _ ht => by rw [level_bot_of_lt hb ht,deg_bot])
  (hf.integrable_layer hg)
lemma inner_interval (hf:f.L2) {a b} (hab:a≤b)
  (ha:const a≤g) (hb:g≤const b):
  f.inner g=a*f.trace + ∫ t in a..b,f.deg (g.level t):=
 (inner_interval_both hf hab ha hb).2
lemma L2.intervalIntegrable_deg (hf:f.L2) {a b} (hab:a≤b)
  (ha:Score.const a≤g) (hb:g≤Score.const b):
  IntervalIntegrable (fun t => f.deg (g.level t)) volume a b:=
 (inner_interval_both hf hab ha hb).1
lemma inner_mono (hf:f.L2) (hg:g.L2) (hh:h.L2)
  (hfg:f≤g) (hh₀:0≤h):
  f.inner h≤g.inner h:=by
 rw [inner_layer hf hh,inner_layer hg hh]
 refine integral_mono (hf.integrable_layer hh) (hg.integrable_layer hh) fun t => ?_
 dsimp
 split
 · rename_i ht; rw [level_top_of_le hh₀ ht]; simp
 · exact sub_le_sub (deg_mono hf.l1 hg.l1 hfg _) le_rfl
lemma mul_le_inner_sub (hf:f.L2) (hg:g.L2) (hh:h.L2) (hfg:f≤g)
  {a} (ha:const a≤h):
  a*(g.trace-f.trace)≤g.inner h-f.inner h:=by
 have hm:=inner_mono hf hg (hh.shift (-a)) hfg (by
  simpa [zero_eq] using shift_mono ha (le_refl (-a)))
 rw [inner_comm,shift_inner hh hf,inner_comm g,shift_inner hh hg] at hm
 rw [inner_comm,inner_comm f]
 linarith
lemma inner_sub_le_mul (hf:f.L2) (hg:g.L2) (hh:h.L2) (hfg:f≤g)
  {b} (hb:h≤const b):
  g.inner h-f.inner h≤b*(g.trace-f.trace):=by
 have hm:=mul_le_inner_sub hg.op hf.op hh.op ((op_le_op ..).mpr hfg)
  (by simpa using (op_le_op ..).mpr hb)
 simp only [trace_op,inner_op] at hm
 linarith
lemma abs_inner_sub_le_d₁ (hf:f.L2) (hg:g.L2) {b}
  (ha:const (-b)≤h) (hb:h≤const b):
  |f.inner h-g.inner h| ≤ b*f.d₁ g:=by
 have hh:=Bounded.l2 ⟨_,_,ha,hb⟩
 have hc {k:Score L} (hk:k.L2) (hk':k≤f⊔g):
   |(f⊔g).inner h-k.inner h| ≤ b*((f⊔g).trace-k.trace):=
  abs_le.mpr ⟨by rw [← neg_mul]; exact mul_le_inner_sub hk (hf.sup hg) hh hk' ha,
   inner_sub_le_mul hk (hf.sup hg) hh hk' hb⟩
 calc
  _ ≤ |(f⊔g).inner h-f.inner h| + |(f⊔g).inner h-g.inner h| :=
   by simpa [abs_sub_comm] using abs_sub_le (f.inner h) ((f⊔g).inner h) (g.inner h)
  _≤_:=add_le_add (hc hf le_sup_left) (hc hg le_sup_right)
  _=_:=by
   rw [← mul_add,d₁_trace hf.l1 hg.l1]
   congr 1
   linarith [trace_sup_add_inf hf.l1 hg.l1]
end
section
open MeasureTheory SharedCat Set
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  {f g h u v:Score L}
omit [CompleteSpace L] in
lemma d₂_nonneg (f g:Score L):0≤f.d₂ g:=Real.sqrt_nonneg _
omit [CompleteSpace L] in
lemma d₂_sq (f g:Score L):
  f.d₂ g^2 = ∫ z,(z.1-z.2)^2 ∂(f.pair g):=
 Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)
lemma d₂_comm (f g:Score L):f.d₂ g=g.d₂ f:=by
 rw [d₂,d₂, ← pair_swap,integral_map]
 · simp [sub_sq_comm]
 all_goals fun_prop
@[simp] theorem d₂_self (f:Score L):f.d₂ f=0:=by
 rw [d₂,pair_self,integral_map]
 · simp
 all_goals fun_prop
lemma d₂_zero_sq (f:Score L):f.d₂ 0^2=f.inner f:=by
 rw [d₂_sq,zero_eq,pair_const,integral_map]
 · simp [inner_self]
 all_goals fun_prop
@[simp] theorem d₂_op (f g:Score L):f.op.d₂ g.op=f.d₂ g:=by
 rw [d₂,d₂,pair_op,integral_map]
 · simp [neg_add_eq_sub,sub_sq_comm]
 all_goals fun_prop
def excess (f g:Score L) (r:ℝ):ℝ:=
 (f⊔g.shift r).trace-(g.shift r).trace
lemma excess_nonneg (hf:f.L1) (hg:g.L1) (r):0≤f.excess g r:=
 sub_nonneg.mpr (trace_mono (hg.shift _) (hf.sup (hg.shift _)) le_sup_right)
lemma excess_pair (hf:f.L1) (hg:g.L1) (r):
  f.excess g r = ∫ z,((z.1-z.2)-r)⁺ ∂(f.pair g):=by
 have hi:Integrable (fun z => max z.1 z.2) ((g.shift r).pair f):=
  ((hg.shift r).fst f).sup (hf.snd (g.shift r))
 rw [excess,sup_comm,trace_fst (g.shift r) f,trace,law_sup,integral_map,
  ← integral_sub hi ((hg.shift r).fst f),
  pair_shift,integral_map, ← pair_swap,integral_map]
 · refine integral_congr_ae ?_
   filter_upwards with z
   simp [posPart_def]
   grind
 all_goals fun_prop
private lemma excess_pair' (hf:f.L1) (hg:g.L1) {r} (hr:0≤r):
  f.excess g r+g.excess f r=Layer.tail (f.pair g) (fun z => z.1-z.2) r:=by
 rw [excess_pair hf hg,excess_pair hg hf, ← f.pair_swap g,integral_map, ← integral_add,
  Layer.tail]
 · refine integral_congr_ae ?_
   filter_upwards with z
   simp only [Prod.fst_swap,Prod.snd_swap,posPart_def,abs_eq_max_neg]
   grind
 · exact (((hf.fst g).sub (hg.snd f)).sub (integrable_const r)).pos_part
 · exact (((hg.snd f).sub (hf.fst g)).sub (integrable_const r)).pos_part
 · fun_prop
 · fun_prop
private lemma diffLp (hf:f.L2) (hg:g.L2):
  MemLp (fun z => z.1-z.2) 2 (f.pair g):=
 (hf.fst g).sub (hg.snd f)
lemma d₂_excess (hf:f.L2) (hg:g.L2):
  f.d₂ g^2=2 * ∫ r in Ioi 0,(f.excess g r+g.excess f r):=by
 rw [d₂_sq,(Layer.tail_sq (diffLp hf hg)).2]
 exact congrArg (2 * ·) (setIntegral_congr_fun measurableSet_Ioi (fun r hr =>
  (excess_pair' hf.l1 hg.l1 (mem_Ioi.mp hr).le).symm))
lemma integrableOn_excess_add (hf:f.L2) (hg:g.L2):
  IntegrableOn (fun r => f.excess g r+g.excess f r) (Ioi 0):=
 (Layer.tail_sq (diffLp hf hg)).1.congr_fun (fun _ hr =>
  (excess_pair' hf.l1 hg.l1 (mem_Ioi.mp hr).le).symm) measurableSet_Ioi
lemma d₁_excess (hf:f.L1) (hg:g.L1):
  f.d₁ g=f.excess g 0+g.excess f 0:=by
 rw [excess_pair' hf hg le_rfl,Layer.tail_zero,d₁_pair hf hg]
lemma loss_of_excess_le
  {M:Type*} [CompleteLattice M] [MetricSpace M] [LengthLattice M] [CompleteSpace M]
  {s t:Score M} (hf:f.L2) (hg:g.L2) (hs:s.L2) (ht:t.L2)
  (h : ∀ r,0≤r → s.excess t r+t.excess s r≤f.excess g r+g.excess f r):
  s.d₂ t≤f.d₂ g∧s.d₁ t≤f.d₁ g ∧
   (f.d₁ g - s.d₁ t) ^ 2 ≤ size (⊤ : L) * (f.d₂ g ^ 2 - s.d₂ t ^ 2) := by
 constructor
 · apply le_of_sq_le_sq _ (d₂_nonneg ..)
   rw [d₂_excess hf hg,d₂_excess hs ht]
   gcongr 1
   exact setIntegral_mono_on (integrableOn_excess_add hs ht) (integrableOn_excess_add hf hg)
    measurableSet_Ioi (fun r hr => h _ (mem_Ioi.mp hr).le)
 rw [d₁_excess hs.l1 ht.l1,d₁_excess hf.l1 hg.l1]
 refine ⟨h _ le_rfl, ?_⟩
 rw [excess_pair' hs.l1 ht.l1 le_rfl,excess_pair' hf.l1 hg.l1 le_rfl,
  ← f.pair_univ g,d₂_sq,d₂_sq]
 exact Layer.tail_loss (diffLp hf hg) (diffLp hs ht) fun r hr => by
  simpa only [excess_pair' hs.l1 ht.l1 hr,excess_pair' hf.l1 hg.l1 hr] using h r hr
lemma excess_eq_zero {r} (h:f≤g.shift r):f.excess g r=0:=by
 rw [excess,sup_eq_right.mpr h,sub_self]
lemma d₁_sq_le (hf:f.L2) (hg:g.L2):
  f.d₁ g ^ 2 ≤ size (⊤ : L) * f.d₂ g ^ 2 := by
 simpa using (loss_of_excess_le hf hg hf hf (fun r hr => by
  rw [excess_eq_zero (by simpa using shift_mono (le_refl f) hr),add_zero]
  exact add_nonneg (excess_nonneg hf.l1 hg.l1 _) (excess_nonneg hg.l1 hf.l1 _))).2.2
lemma d₂_eq_zero (hf:f.L2) (hg:g.L2):f.d₂ g=0 ↔ f=g:=by
 refine ⟨fun h => (d₁_eq_zero hf.l1 hg.l1).mp ?_,by rintro rfl; exact d₂_self _⟩
 have hh:=d₁_sq_le hf hg
 rw [h] at hh
 nlinarith
lemma excess_add_le (hf:f.L1) (hg:g.L1) (hh:h.L1) (r):
  (f+h).excess (g+h) r≤f.excess g r:=by
 have hi:=trace_mono ((hf.add hh).sup ((hg.shift r).add hh))
  ((hf.sup (hg.shift r)).add hh)
  (sup_le (add_mono le_sup_left le_rfl) (add_mono le_sup_right le_rfl))
 rw [trace_add (hf.sup (hg.shift r)) hh] at hi
 rw [excess,excess, ← shift_add,trace_add (hg.shift r) hh]
 linarith
lemma d₂_add (hf:f.L2) (hg:g.L2) (hh:h.L2):
  (f+h).d₂ (g+h)≤f.d₂ g:=
 (loss_of_excess_le hf hg (hf.add hh) (hg.add hh) fun r _ => add_le_add (excess_add_le hf.l1 hg.l1 hh.l1 r)

   (excess_add_le hg.l1 hf.l1 hh.l1 r)).1
private lemma square (hf:f.L2) (hg:g.L2) (c:ℝ) (hc:c^2=1):
  (∫ z,(z.1+c*z.2)^2 ∂(f.pair g))=f.inner f+g.inner g+(2*c)*f.inner g:=by
 rw [inner_self,inner_self,inner, ← f.pair_fst g, ← f.pair_snd g,
  integral_map (by fun_prop) (by fun_prop),integral_map (by fun_prop) (by fun_prop),
  ← integral_const_mul,
  ← integral_add (hf.fst g).integrable_sq (hg.snd f).integrable_sq,
  ← integral_add (f:=fun z => z.1^2+z.2^2)
   ((hf.fst g).integrable_sq.add (hg.snd f).integrable_sq)
   ((hf.integrable_mul hg).const_mul _)]
 refine integral_congr_ae (Filter.Eventually.of_forall ?_)
 intro z
 dsimp
 rw [add_sq,mul_pow,hc]
 ring
lemma d₂_sq_inner (hf:f.L2) (hg:g.L2):
  f.d₂ g^2=f.inner f+g.inner g-2*f.inner g:=by
 rw [d₂_sq]
 simpa [sub_eq_add_neg] using square hf hg (-1) (by norm_num)
lemma inner_add_self (hf:f.L2) (hg:g.L2):
  (f+g).inner (f+g)=f.inner f+g.inner g+2*f.inner g:=by
 rw [inner_self,law_add,integral_map (by fun_prop) (by fun_prop)]
 simpa using square hf hg 1 (by norm_num)
lemma eq_of_inner (hf:f.L2) (hg:g.L2)
  (h:f.inner f+g.inner g≤2*f.inner g):f=g:=by
 apply (d₂_eq_zero hf hg).mp
 nlinarith [d₂_sq_inner hf hg]
lemma add_eq_iff_inner (hf:f.L2) (hg:g.L2) (hh:h.L2):
  f+g=h ↔
   f.inner f+g.inner g+2*f.inner g+h.inner h≤2*(f.inner h+g.inner h):=by
 rw [← inner_add_self hf hg]
 refine ⟨?_,fun hi => eq_of_inner (hf.add hg) hh ?_⟩
 · rintro rfl
   linarith [inner_add hf hf hg,inner_add hg hf hg,
    inner_comm f g,inner_add_self hf hg]
 · linarith [add_inner hf hg hh]
lemma d₂_add_sq (hf:f.L2) (hg:g.L2) (hu:u.L2) (hv:v.L2):
  (f+v).d₂ (g+u)^2≤f.d₂ g^2+u.d₂ v^2 -
   2*((f.inner u-g.inner u)-(f.inner v-g.inner v)):=by
 rw [d₂_sq_inner (hf.add hv) (hg.add hu),inner_add_self hf hv,inner_add_self hg hu,
  d₂_sq_inner hf hg,d₂_sq_inner hu hv]
 linarith [inner_add hf hg hu,inner_add hv hg hu,add_inner hf hv (hg.add hu),
  inner_comm u v,inner_comm g v]
lemma d₂_scale (hf:f.L2) (hg:g.L2) {a} (ha:0≤a):
  (f.scale a).d₂ (g.scale a)=a*f.d₂ g:=by
 apply (sq_eq_sq₀ (d₂_nonneg ..) (mul_nonneg ha (d₂_nonneg ..))).mp
 rw [d₂_sq_inner (hf.scale a) (hg.scale a),inner_scale_sq _ ha,inner_scale_sq _ ha,
  scale_inner _ _ ha,inner_scale _ _ ha,mul_pow,d₂_sq_inner hf hg]
 ring
lemma d₂_four_point (hf:f.L2) (hg:g.L2) (hu:u.L2) (hv:v.L2):
  (f.inner u-g.inner u)-(f.inner v-g.inner v)≤f.d₂ g*u.d₂ v:=by
 rcases (d₂_nonneg f g).eq_or_lt with e | a
 · cases (d₂_eq_zero hf hg).mp e.symm; simp
 rcases (d₂_nonneg u v).eq_or_lt with e | b
 · cases (d₂_eq_zero hu hv).mp e.symm; simp
 have h:=(sq_nonneg _).trans (d₂_add_sq
  (hf.scale (u.d₂ v)) (hg.scale (u.d₂ v)) (hu.scale (f.d₂ g)) (hv.scale (f.d₂ g)))
 rw [d₂_scale hf hg b.le,d₂_scale hu hv a.le] at h
 simp only [scale_inner _ _ b.le,inner_scale _ _ a.le] at h
 apply le_of_mul_le_mul_left _ (mul_pos a b)
 linarith only [h]
lemma d₂_triangle (hf:f.L2) (hg:g.L2) (hh:h.L2):
  f.d₂ h≤f.d₂ g+g.d₂ h:=by
 apply le_of_sq_le_sq _ (add_nonneg (d₂_nonneg ..) (d₂_nonneg ..))
 rw [d₂_sq_inner hf hh,add_sq,d₂_sq_inner hf hg,d₂_sq_inner hg hh]
 linarith [d₂_four_point hf hg hg hh]
lemma abs_inner_sub (hf:f.L2) (hg:g.L2) (hh:h.L2):
  |f.inner h-g.inner h| ≤ f.d₂ g*h.d₂ 0:=by
 have h₁:=d₂_four_point hf hg hh L2.zero
 have h₂:=d₂_four_point hg hf hh L2.zero
 rw [d₂_comm g] at h₂
 simp only [inner_zero] at h₁ h₂
 exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma abs_inner (hf:f.L2) (hg:g.L2):
  |f.inner g| ≤ f.d₂ 0*g.d₂ 0:=by
 simpa using abs_inner_sub hf L2.zero hg
lemma cat (hf:f.L2) (hg:g.L2) (hh:h.L2) {t} (ht:t∈Icc (0:ℝ) 1):
  (f.scale (1-t)+g.scale t).d₂ h^2 ≤
   (1-t)*f.d₂ h^2+t*g.d₂ h^2-t*(1-t)*f.d₂ g^2:=by
 have ha:0≤1-t:=sub_nonneg.mpr ht.2
 have hi:=add_inner (hf.scale (1-t)) (hg.scale t) hh
 rw [scale_inner _ _ ha,scale_inner _ _ ht.1] at hi
 rw [d₂_sq_inner ((hf.scale (1-t)).add (hg.scale t)) hh,d₂_sq_inner hf hh,
  d₂_sq_inner hg hh,d₂_sq_inner hf hg,
  inner_add_self (hf.scale _) (hg.scale _),inner_scale_sq _ ha,inner_scale_sq _ ht.1,
  scale_inner _ _ ha,inner_scale _ _ ht.1]
 linarith only [hi]
end
end CurveBSD.BSD.P2.Score
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
namespace LineBundle
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y:Sch R} {L M:LineBundle X} {f:R →+* S} {g:R →+* T}
variable {ι κ:Type*} {s:ι → L.Section}
lemma Generated.of_iso (h:Generated s) (e:Iso L M):
  Generated (e.sections∘s):=by
 refine Generated.of_field _ fun x => ?_
 obtain ⟨i,hi⟩:=h.field x
 exact ⟨i,fun hz => hi ((e.app x).injective (hz.trans (map_zero _).symm))⟩
lemma Separates.of_iso (h:Separates s) (e:Iso L M):
  Separates (e.sections∘s) where
 generated:=Generated.of_iso h.generated e
 separate u v he:=by
  obtain ⟨u,rfl⟩:=e.total.surjective u
  obtain ⟨v,rfl⟩:=e.total.surjective v
  exact h.separate u v fun i => by simpa using he i
lemma Generated.of_span (h:Generated s) (t:κ → L.Section)
  (ht : ∀ i,s i∈Submodule.span R (Set.range t)):Generated t:=by
 refine Generated.of_field t fun x => ?_
 obtain ⟨i,hi⟩:=h.field x
 by_contra! hz
 have le:Submodule.span R (Set.range t)≤LinearMap.ker (L.evalSection x):=
  Submodule.span_le.mpr (by rintro _ ⟨j,rfl⟩; exact hz j)
 exact hi (le (ht i))
lemma Separates.of_span (h:Separates s) (t:κ → L.Section)
  (ht : ∀ i,s i∈Submodule.span R (Set.range t)):Separates t where
 generated:=Generated.of_span h.generated t ht
 separate u v e:=
  h.separate u v fun i => LinearMap.eqOn_span (f:=u.coordLinear) (g:=v.coordLinear)
   (by rintro _ ⟨j,rfl⟩; exact e j) (ht i)
lemma Generated.of_bc (hf:f.FaithfullyFlat)
  (h:Generated (fun i => (s i).bc f)):Generated s:=by
 apply Generated.of_field s
 intro K _ k x
 obtain ⟨A,_,i,j,hi,e⟩:=ff_square hf k
 let u:L.Total k:=⟨x,Classical.ofNonempty⟩
 by_contra! hz
 have le:(⊤:Ideal A)≤⊥:=by
  rw [← h.coords (f:=j) (L.mapTotal i e u),Ideal.span_le]
  rintro _ ⟨n,rfl⟩
  change (L.mapTotal i e u).coord (s n)=0
  simp [show u.coord (s n)=0 by simp [Total.coord,u,hz]]
 exact one_ne_zero (hi.injective (by rw [map_one,map_zero]; exact le (by trivial)))
lemma Separates.of_bc (hf:f.FaithfullyFlat)
  (h:Separates (fun i => (s i).bc f)):Separates s where
 generated:=Generated.of_bc hf h.generated
 separate {_} _ _ {k} u v e:=by
  obtain ⟨A,_,i,j,hi,hi'⟩:=ff_square hf k
  apply X.map_injective_ff hi hi'
  apply h.point (f:=j) (L.mapTotal i hi' u) (L.mapTotal i hi' v)
  intro n
  change (L.mapTotal i hi' u).coord (s n)=(L.mapTotal i hi' v).coord (s n)
  simp [e]
variable {t:κ → M.Section}
lemma Generated.mul (h:Generated s) (ht:Generated t):
  Generated (fun ij:ι×κ => (s ij.1).mul (t ij.2)):=by
 apply Generated.of_field
 intro K _ k x
 obtain ⟨i,hi⟩:=h.field x
 obtain ⟨j,hj⟩:=ht.field x
 exact ⟨(i,j),mt (LineMod.tmul_eq_zero _ _).mp (not_or_intro hi hj)⟩
lemma Total.cross (u v:L.Total f) (e:u.point=v.point) (s t:L.Section):
  u.coord s*v.coord t=u.coord t*v.coord s:=by
 obtain ⟨x,a⟩:=u
 obtain ⟨y,b⟩:=v
 change x=y at e
 subst y
 obtain ⟨r,rfl⟩ : ∃ r:Sˣ,r•a=b:=⟨_,LineMod.Frame.ratio_smul ..⟩
 simp [Total.coord,LineMod.Frame.coord_smul]
 ring
lemma segre_split [IsLocalRing S] (u:(L*M).Total f)
  (s:L.Section) (t:M.Section) (h:IsUnit (u.coord (s.mul t))):
  ∃ (a:L.Total f) (b:M.Total f),a.point=u.point∧b.point=u.point ∧
   (∀ z,u.coord (s.mul t)*a.coord z=u.coord (z.mul t)) ∧
   (∀ z,u.coord (s.mul t)*b.coord z=u.coord (s.mul z)):=by
 have hab:s.SpansAt u.point∧t.SpansAt u.point:=by
  let a:(L.fiber u.point).Frame:=Classical.ofNonempty
  let b:(M.fiber u.point).Frame:=Classical.ofNonempty
  have k:=(LineMod.Generates.iff_coord (a.mul b)).mp
   ((LineMod.Generates.iff_coord u.frame).mpr h)
  change IsUnit ((a.mul b).coord (LineMod.tmul (s.app _) (t.app _))) at k
  rw [LineMod.Frame.coord_mul] at k
  rw [Section.SpansAt,Section.SpansAt,LineMod.Generates.iff_coord a,
   LineMod.Generates.iff_coord b]
  exact ⟨isUnit_of_mul_isUnit_left k,isUnit_of_mul_isUnit_right k⟩
 let v:(L*M).Total f:=⟨_,hab.1.frame.mul hab.2.frame⟩
 have kv (x:L.Section) (y:M.Section):
   v.coord (x.mul y)=hab.1.total.coord x*hab.2.total.coord y:=
  LineMod.Frame.coord_mul ..
 refine ⟨hab.1.total,hab.2.total,rfl,rfl,fun z => ?_,fun z => ?_⟩
 · simpa [kv] using u.cross v rfl (s.mul t) (z.mul t)
 · simpa [kv] using u.cross v rfl (s.mul t) (s.mul z)
def Matches (s:ι → L.Section) (x y:X.pt f):Prop:=
 ∃ u v:L.Total f,u.point=x∧v.point=y ∧ ∀ i,u.coord (s i)=v.coord (s i)
lemma Separates.eq_of_matches (h:Separates s) {x y:X.pt f}
  (hxy:Matches s x y):x=y:=by
 obtain ⟨u,v,rfl,rfl,e⟩:=hxy
 exact h.point u v e
lemma Generated.matches_of_mul [IsLocalRing S] (h:Generated s) (ht:Generated t)
  (u v:(L*M).Total f)
  (e : ∀ i j,u.coord ((s i).mul (t j))=v.coord ((s i).mul (t j))):
  Matches s u.point v.point∧Matches t u.point v.point:=by
 obtain ⟨⟨i,j⟩,hij⟩:=Generated.exists_spansAt (h.mul ht) u.point
 have k:IsUnit (u.coord ((s i).mul (t j))):=
  (LineMod.Generates.iff_coord u.frame).mp hij
 obtain ⟨a,b,ea,eb,ha,hb⟩:=segre_split u _ _ k
 obtain ⟨c,d,ec,ed,hc,hd⟩:=segre_split v (s i) (t j) (by rwa [← e])
 refine ⟨⟨a,c,ea,ec,fun _ => k.mul_left_cancel ?_⟩,⟨b,d,eb,ed,fun _ => k.mul_left_cancel ?_⟩⟩
 · rw [ha,e,e,hc]
 · rw [hb,e,e,hd]
lemma Separates.mul (h:Separates s) (ht:Generated t):
  Separates (fun ij:ι×κ => (s ij.1).mul (t ij.2)) where
 generated:=Generated.mul h.generated ht
 separate u v e:=h.eq_of_matches
  (Generated.matches_of_mul h.generated ht u v fun i j => e (i,j)).1
namespace IsVeryAmpleClosed
lemma of_iso (h:L.IsVeryAmpleClosed) (e:Iso L M):M.IsVeryAmpleClosed:=by
 have:=h.isProper
 obtain ⟨_,_,hs⟩:=h.exists_separates
 exact (hs.of_iso e).isVeryAmpleClosed
lemma of_cl_eq (h:L.IsVeryAmpleClosed) (e:L.cl=M.cl):M.IsVeryAmpleClosed:=
 h.of_iso (cl_eq.mp e).some
lemma pull (h:L.IsVeryAmpleClosed) (a:Y ⟶ X) (ha:IsClosedImmersion a.scheme.left):
  (L.pull a).IsVeryAmpleClosed:=by
 obtain ⟨_,_,_,e⟩:=h
 apply Generated.isVeryAmpleClosed (Generated.pull e.generated a)
 rw [Generated.toPS_pull e.generated,Sch.scheme_comp,Over.comp_left]
 have:=e.closed
 infer_instance
lemma pull_iso (h:L.IsVeryAmpleClosed) (a:Y ⟶ X) [IsIso a]:
  (L.pull a).IsVeryAmpleClosed:=by
 have:=(Sch.isIso_scheme_iff a).mpr inferInstance
 exact h.pull a (by infer_instance)
lemma mul_generated [Finite κ] (h:L.IsVeryAmpleClosed) (ht:Generated t):
  (L*M).IsVeryAmpleClosed:=by
 have:=h.isProper
 obtain ⟨_,_,a⟩:=h.exists_separates
 exact (a.mul ht).isVeryAmpleClosed
lemma mul (h:L.IsVeryAmpleClosed) (h':M.IsVeryAmpleClosed):
  (L*M).IsVeryAmpleClosed:=by
 obtain ⟨_,_,_,a⟩:=h'
 exact h.mul_generated a.generated
lemma pow (h:L.IsVeryAmpleClosed) (n:ℕ) (hn:0<n):
  (L^n).IsVeryAmpleClosed:=by
 induction n with
 | zero => omega
 | succ n ih =>
   by_cases e:n=0
   · subst n; exact h.of_iso (Iso.lid L).symm
   · exact (ih (by omega)).mul h
lemma isAmpleClosed (h:L.IsVeryAmpleClosed):L.IsAmpleClosed:=
 ⟨1,by decide,h.pow 1 (by decide)⟩
end IsVeryAmpleClosed
namespace IsAmpleClosed
lemma of_iso (h:L.IsAmpleClosed) (e:Iso L M):M.IsAmpleClosed:=by
 obtain ⟨n,hn,a⟩:=h
 exact ⟨n,hn,a.of_iso (e.pow n)⟩
lemma of_cl_eq (h:L.IsAmpleClosed) (e:L.cl=M.cl):M.IsAmpleClosed:=
 h.of_iso (cl_eq.mp e).some
lemma pull_iso (h:L.IsAmpleClosed) (a:Y ⟶ X) [IsIso a]:
  (L.pull a).IsAmpleClosed:=by
 obtain ⟨n,hn,e⟩:=h
 exact ⟨n,hn,e.pull_iso a⟩
lemma of_pow (n:ℕ) (hn:0<n) (h:(L^n).IsAmpleClosed):L.IsAmpleClosed:=by
 obtain ⟨m,hm,e⟩:=h
 exact ⟨_,Nat.mul_pos hn hm,e.of_iso (Iso.powMul L n m)⟩
lemma common {M:LineBundle Y} (h:L.IsAmpleClosed) (h':M.IsAmpleClosed):
  ∃ n:ℕ,0<n∧(L^n).IsVeryAmpleClosed∧(M^n).IsVeryAmpleClosed:=by
 obtain ⟨m,hm,a⟩:=h
 obtain ⟨n,hn,b⟩:=h'
 refine ⟨_,Nat.mul_pos hm hn,(a.pow n hn).of_iso (Iso.powMul ..), ?_⟩
 rw [Nat.mul_comm]
 exact (b.pow m hm).of_iso (Iso.powMul ..)
lemma mul (h:L.IsAmpleClosed) (h':M.IsAmpleClosed):
  (L*M).IsAmpleClosed:=by
 obtain ⟨n,hn,a,b⟩:=h.common h'
 exact ⟨n,hn,(a.mul b).of_cl_eq <| by simp [smul_add]⟩
end IsAmpleClosed
end LineBundle
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y:Sch R} {f:R →+* S} {ι:Type*}
namespace RingNet
variable {J:Type} [Preorder J] [IsDirectedOrder J] [Nonempty J]
variable (a:J → Ideal S) (ha:Monotone a)
open Ideal.Quotient
abbrev ideals:RingNet J (S ⧸ iSup a) where
 obj i:=S ⧸ a i
 map h:=factor (ha h)
 ι i:=factor (le_iSup a i)
 map_refl i:=by
  refine RingHom.ext fun x => ?_
  obtain ⟨x,rfl⟩:=mk_surjective x
  exact factor_mk ..
 map_trans _ _:=factor_comp ..
 ι_map _:=factor_comp ..
 surj x:=by
  obtain ⟨x,rfl⟩:=mk_surjective x
  exact ⟨Classical.ofNonempty,Ideal.Quotient.mk _ x,factor_mk ..⟩
 inj {i x y}:=by
  obtain ⟨x,rfl⟩:=mk_surjective x
  obtain ⟨y,rfl⟩:=mk_surjective y
  rw [factor_mk,factor_mk,Ideal.Quotient.eq,Submodule.mem_iSup_of_directed _ ha.directed_le]
  rintro ⟨j,hj⟩
  obtain ⟨k,hik,hjk⟩:=directed_of (· ≤ ·) i j
  exact ⟨k,hik,Ideal.Quotient.eq.mpr (ha hjk hj)⟩
include ha
lemma pt_eq_of_iSup [LocallyOfFiniteType X.scheme.hom] (x y:X.pt f)
  (e:X.map (Ideal.Quotient.mk (iSup a)) rfl x=X.map (Ideal.Quotient.mk _) rfl y):
  ∃ i,X.map (Ideal.Quotient.mk (a i)) rfl x=X.map (Ideal.Quotient.mk _) rfl y:=by
 let b:(ideals a ha).Base ((Ideal.Quotient.mk _).comp f):=
  { of:=fun i => (Ideal.Quotient.mk _).comp f
    map_of:=fun _ => rfl
    ι_of:=fun _ => rfl }
 obtain ⟨i⟩ := ‹Nonempty J›
 obtain ⟨j,_,e'⟩:=b.exists_pt_eq (X:=X) (i:=i)
  (x:=X.map (Ideal.Quotient.mk (a i)) rfl x)
  (y:=X.map (Ideal.Quotient.mk (a i)) rfl y)
  (by rw [X.map_map,X.map_map]; exact e)
 rw [X.map_map,X.map_map] at e'
 exact ⟨j,e'⟩
end RingNet
namespace LineBundle
variable {L:LineBundle X} {s:ι → L.Section}
private lemma separates_finite_pair [LocallyOfFiniteType X.scheme.hom]
  (h:Separates s) (u v:L.Total f):
  ∃ t:Finset ι, ∀ {T:Type} [CommRing T] {g:R →+* T} (k:S →+* T) (hk:k.comp f=g),
   (∀ i∈t,(L.mapTotal k hk u).coord (s i)=(L.mapTotal k hk v).coord (s i)) →
   X.map k hk u.point=X.map k hk v.point:=by
 classical
 let d (i:ι):=u.coord (s i)-v.coord (s i)
 let J:=Set.range d
 let a (t:Finset J):=Ideal.span (Subtype.val '' (t:Set J))
 have ha:Monotone a:=fun _ _ e => Ideal.span_mono (Set.image_mono e)
 let p:=Ideal.Quotient.mk (iSup a)
 have e:X.map p rfl u.point=X.map p rfl v.point:=by
  apply h.point (L.mapTotal p rfl u) (L.mapTotal p rfl v)
  intro i
  rw [mapTotal_coord,mapTotal_coord]
  let j:J:=⟨d i,i,rfl⟩
  exact Ideal.Quotient.eq.mpr (show d i∈_ from le_iSup a {j}
   (Ideal.subset_span (Set.mem_image_of_mem _ (Finset.mem_singleton_self j))))
 obtain ⟨t,ht⟩:=RingNet.pt_eq_of_iSup a ha _ _ e
 choose r hr using fun j:J => (show ∃ i,d i=j from j.property)
 refine ⟨t.image r,fun k hk he => ?_⟩
 simp only [mapTotal_coord] at he
 have le:a t≤RingHom.ker k:=by
  apply Ideal.span_le.mpr
  rintro _ ⟨j,hj,rfl⟩
  rw [← hr j]
  change k (_-_)=0
  rw [map_sub,he _ (Finset.mem_image_of_mem _ hj),sub_self]
 have he':=congrArg (X.map (Ideal.Quotient.lift (a t) k le) hk) ht
 erw [X.map_map,X.map_map] at he'
 exact he'
lemma generated_iff_cover:
  Generated s ↔ ∀ p:X.scheme.left, ∃ i,p∈(s i).basicOpen.opens:=by
 constructor
 · intro h p
   obtain ⟨K,_,_,x,rfl⟩:=Sch.exists_support_field p
   obtain ⟨i,hi⟩:=h.exists_spansAt x
   exact ⟨i,((s i).basicOpen.contains_local x).mp hi⟩
 · intro h
   refine Generated.of_field s fun x => ?_
   obtain ⟨i,hi⟩:=h (X.support x)
   exact ⟨i,((s i).mem_basicOpen_field x).mp (((s i).basicOpen.contains_local x).mpr hi)⟩
lemma Generated.exists_finite [QuasiCompact X.scheme.hom] (h:Generated s):
  ∃ t:Finset ι,Generated (fun i:t => s i):=by
 have:=(quasiCompact_iff_compactSpace X.scheme.hom).mp inferInstance
 obtain ⟨t,ht⟩:=isCompact_univ.elim_finite_subcover
  (fun i => ((s i).basicOpen.opens:Set X.scheme.left))
  (fun _ => TopologicalSpace.Opens.isOpen _)
  (fun p _ => Set.mem_iUnion.mpr (generated_iff_cover.mp h p))
 refine ⟨t,generated_iff_cover.mpr fun p => ?_⟩
 obtain ⟨i,hi,e⟩:=Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
 exact ⟨⟨i,hi⟩,e⟩
lemma Separates.exists_finite [LocallyOfFiniteType X.scheme.hom] [QuasiCompact X.scheme.hom]
  (h:Separates s):
  ∃ t:Finset ι,Separates (fun i:t => s i):=by
 have hqc:QuasiCompact L.frames.scheme.hom:=by
  rw [← Over.w L.framesProj.scheme]
  infer_instance
 let P:=L.frames.prod L.frames
 have:QuasiCompact P.scheme.hom:=by
  have:=Sch.prodFst_prop (X:=L.frames) _ hqc
  rw [← Over.w (Sch.prodFst L.frames L.frames).scheme]
  infer_instance
 obtain ⟨J,_,c,hc⟩:=P.exists_finite_atlas
 choose a ha using fun j => separates_finite_pair h (c j).pt.1 (c j).pt.2
 obtain ⟨b,hb⟩:=Generated.exists_finite h.generated
 classical
 let:=Fintype.ofFinite J
 refine ⟨b∪Finset.univ.biUnion a,Generated.of_subset hb _ (fun i => ⟨⟨i,
  Finset.mem_union_left _ i.property⟩,rfl⟩), ?_⟩
 intro S _ _ f u v e
 obtain ⟨j,hj⟩:=hc.exists_contains (show P.pt f from (u,v))
 obtain ⟨k,hk,hk'⟩:=(c j).exists_lift hj
 have ⟨hu,hv⟩:=Prod.mk.inj hk'
 change L.mapTotal _ _ _=_ at hu hv
 subst u v
 exact ha j k hk fun i hi => e ⟨i,Finset.mem_union_right _
  (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩)⟩
lemma Separates.veryAmple [IsProper X.scheme.hom] (h:Separates s):L.IsVeryAmpleClosed:=by
 obtain ⟨_,a⟩:=h.exists_finite
 exact a.isVeryAmpleClosed
lemma isVeryAmpleClosed_iff [IsProper X.scheme.hom]:
  L.IsVeryAmpleClosed ↔ Separates (L:=L) id:=
 ⟨fun h => h.separates,fun h => h.veryAmple⟩
section bc
variable [QuasiCompact X.scheme.hom] [Algebra R S]
lemma Coeff.finite_qc (b:Module.Basis ι R S) (s:(L.bc (algebraMap R S)).Section):
  (Function.support (Coeff.coeff b s)).Finite:=by
 obtain ⟨J,_,c,hc⟩:=X.exists_finite_atlas
 refine (Set.finite_iUnion (fun j => (Coeff.atPoint b s (c j).pt).support.finite_toSet)).subset ?_
 intro i hi
 by_contra hz
 apply hi
 refine Section.ext_local fun x => ?_
 obtain ⟨j,hj⟩:=hc.exists_contains x
 rw [← (Coeff.coeff b s i).naturality _ _ ((c j).map_lift hj)]
 have e:(Coeff.coeff b s i).app (c j).pt=0:=
  not_not.mp fun h => hz (Set.mem_iUnion.mpr ⟨j,Finsupp.mem_support_iff.mpr h⟩)
 simp [e]
variable (L S) [Module.Free R S]
open TensorProduct in
lemma bcLinear_surjective_qc:Function.Surjective (L.bcLinear S):=by
 intro s
 let b:=Module.Free.chooseBasis R S
 let t:=(Coeff.finite_qc b s).toFinset
 exact ⟨∑ j∈t,b j ⊗ₜ[R] Coeff.coeff b s j,by
  simpa only [map_sum,bcLinear_tmul] using
   (Coeff.reconstruct b s t (by simp [t])).symm⟩
lemma span_bc_qc:Submodule.span S (Set.range (L.bcSection (algebraMap R S)))=⊤:=by
 rw [eq_top_iff]
 rintro s -
 obtain ⟨x,rfl⟩:=L.bcLinear_surjective_qc S s
 induction x with
 | add _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
 | tmul _ t =>
   rw [bcLinear_tmul]
   exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t,rfl⟩)
end bc
lemma IsVeryAmpleClosed.of_bc_free [Algebra R S] [Module.Free R S]
  (hf:(algebraMap R S).FaithfullyFlat)
  (h:(L.bc (algebraMap R S)).IsVeryAmpleClosed):L.IsVeryAmpleClosed:=by
 have:=Sch.descend_hom (@IsProper) hf h.isProper
 apply isVeryAmpleClosed_iff.mpr
 exact Separates.of_bc hf (h.separates.of_span (L.bcSection _) fun _ => by
  rw [span_bc_qc]; trivial)
lemma IsAmpleClosed.of_bc_free [Algebra R S] [Module.Free R S]
  (hf:(algebraMap R S).FaithfullyFlat)
  (h:(L.bc (algebraMap R S)).IsAmpleClosed):L.IsAmpleClosed:=by
 obtain ⟨n,hn,a⟩:=h
 exact ⟨n,hn,IsVeryAmpleClosed.of_bc_free hf a⟩
section
variable {K K':Type} [Field K] [Field K'] {X:Sch K} {L:LineBundle X}
lemma IsAmpleClosed.of_bc (f:K →+* K') (h:(L.bc f).IsAmpleClosed):
  L.IsAmpleClosed:=by
 let:=f.toAlgebra
 exact of_bc_free (ff_field (algebraMap K K')) h
end
lemma openPS {ι:Type} (i:ι):
  (PS.coord R i).basicOpen.opens=(PS.aff R i).opens:=
 Sch.OpenSub.opens_eq _ _ fun x => (PS.aff_contains R i x).symm
lemma Section.basicOpen_pow_pos (s:L.Section) (n:ℕ) (hn:0<n):
  (s.pow n).basicOpen=s.basicOpen:=by
 induction n with
 | zero => omega
 | succ n ih =>
   change ((s.pow n).mul s).basicOpen=_
   rw [Section.basicOpen_mul]
   by_cases hz:n=0
   · subst n
     have ht:(s.pow 0).basicOpen=⊤:=
      top_unique (Sch.OpenSub.le_of_field fun _ => (Section.mem_basicOpen_one _ _).mpr isUnit_one)
     rw [ht,top_inf_eq]
   · rw [ih (by omega),inf_idem]
end LineBundle
lemma Sch.OpenSub.isAffineOpen_opens (P:X.OpenSub):
  IsAffineOpen P.opens ↔ IsAffine P.obj.scheme.left:=by
 rw [← P.opensRange_ι,IsAffineOpen]
 let e:=P.ι.scheme.left.isoOpensRange
 constructor
 · intro _; exact isAffine_of_isAffineHom e.hom
 · intro _; exact isAffine_of_isAffineHom e.inv
end CurveBSD.BSD.Common
end
end
section
open CurveBSD
namespace CurveBSD.BSD.P1
open CurveBSD
open Set MeasureTheory Common
open scoped ComplexConjugate
variable {θ:ℝ} {s:ℂ}
lemma bandEnds_lt (hθ : |θ| ≤ 1/100):
  Real.log (1-θ)<Real.log (3/2+θ):=
 Real.log_lt_log (by linarith [(abs_le.mp hθ).2]) (by linarith [(abs_le.mp hθ).1])
lemma bandEnds_lower (hθ : |θ| ≤ 1/100):
  -1≤Real.log (1-θ):=by
 have hl:=(abs_le.mp hθ).2
 rw [Real.le_log_iff_exp_le (by linarith),Real.exp_neg,inv_eq_one_div]
 exact (one_div_le_one_div_of_le (by norm_num) Real.exp_one_gt_two.le).trans (by linarith)
lemma bandEnds_upper (hθ : |θ| ≤ 1/100):
  Real.log (3/2+θ)≤1:=by
 obtain ⟨_,_⟩:=abs_le.mp hθ
 rw [Real.log_le_iff_le_exp (by linarith)]
 linarith [Real.exp_one_gt_two]
lemma bandMellin_interval (hθ : |θ| ≤ 1/100) (s:ℂ):
  bandMellin θ s =
   ∫ x:ℝ in Real.log (1-θ)..Real.log (3/2+θ),Complex.exp ((s-1)*x):=by
 rw [intervalIntegral.integral_of_le (bandEnds_lt hθ).le,integral_Ioc_eq_integral_Ioo]
 rfl
lemma bandMellin_eq (hθ : |θ| ≤ 1/100) (hs:s≠1):
  bandMellin θ s =
   (Complex.exp ((s-1)*Real.log (3/2+θ)) -
    Complex.exp ((s-1)*Real.log (1-θ)))/(s-1):=by
 rw [bandMellin_interval hθ,integral_exp_mul_complex (sub_ne_zero.mpr hs)]
lemma bandMellin_ne_zero (hθ : |θ| ≤ 1/100) (hs:s.re<1):
  bandMellin θ s≠0:=by
 have h:s≠1:=by rintro rfl; simp at hs
 rw [bandMellin_eq hθ h]
 refine div_ne_zero (sub_ne_zero.mpr (ne_of_apply_ne norm (ne_of_lt ?_))) (sub_ne_zero.mpr h)
 simpa [Complex.norm_exp] using
  mul_lt_mul_of_neg_left (bandEnds_lt hθ) (sub_neg.mpr hs)
lemma bandMellin_conj (θ:ℝ) (s:ℂ):
  bandMellin θ (conj s)=conj (bandMellin θ s):=by
 simp [bandMellin, ← integral_conj, ← Complex.exp_conj]
lemma norm_bandMellin_le (hθ : |θ| ≤ 1/100) (hs:s.re∈Icc (-1) 2):
  ‖bandMellin θ s‖ ≤ 36/(1 + |s.im|):=by
 have ht:=(bandEnds_lt hθ).le
 have hl:=bandEnds_lower hθ
 have hu:=bandEnds_upper hθ
 have h (x:ℝ) (hx:x∈Icc (Real.log (1-θ)) (Real.log (3/2+θ))):
   ‖Complex.exp ((s-1)*x)‖ ≤ 9:=by
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_im,mul_zero,sub_zero,
   Complex.sub_re,Complex.one_re,Complex.ofReal_re]
  have hab:(s.re-1)*x≤1+1:=by
   apply (le_abs_self _).trans
   rw [abs_mul]
   rw [← mul_one (1+1:ℝ)]
   gcongr
   · exact abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
   · exact abs_le.mpr ⟨hl.trans hx.1,hx.2.trans hu⟩
  refine (Real.exp_le_exp.mpr hab).trans ?_
  rw [Real.exp_add]
  nlinarith [Real.exp_pos 1,Real.exp_one_lt_three]
 rw [le_div_iff₀ (by positivity),mul_add,mul_one]
 rw [show (36:ℝ)=18+18 by norm_num]
 apply add_le_add
 · rw [bandMellin_interval hθ]
   refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=9) ?_).trans ?_
   · intro x hx
     rw [uIoc_of_le ht] at hx
     exact h x ⟨hx.1.le,hx.2⟩
   · rw [abs_of_nonneg (by linarith)]
     linarith
 · by_cases he:s=1
   · subst s; norm_num
   have hi : |s.im| ≤ ‖s-1‖ := by simpa using Complex.abs_im_le_norm (s-1)
   apply (mul_le_mul_of_nonneg_left hi (norm_nonneg _)).trans
   rw [← norm_mul,bandMellin_eq hθ he,div_mul_cancel₀ _ (sub_ne_zero.mpr he)]
   apply (norm_sub_le ..).trans
   linarith [h _ ⟨ht,le_rfl⟩,h _ ⟨le_rfl,ht⟩]
lemma continuousAt_bandMellin (s:ℂ):
  ContinuousAt (fun θ ↦ bandMellin θ s) 0:=by
 have hev : ∀ᶠ θ:ℝ in nhds 0, |θ| ≤ 1/100:=by
  exact continuous_abs.continuousAt.eventually (ge_mem_nhds (by norm_num))
 by_cases hs:s=1
 · subst s
   have h:ContinuousAt (fun θ:ℝ ↦
     (Real.log (3/2+θ):ℂ)-Real.log (1-θ)) 0:=by fun_prop (disch:=norm_num)
   apply h.congr_of_eventuallyEq
   filter_upwards [hev] with θ hθ
   simp [bandMellin_interval hθ,Complex.real_smul]
 have h:ContinuousAt (fun θ:ℝ ↦
   (Complex.exp ((s-1)*Real.log (3/2+θ)) -
    Complex.exp ((s-1)*Real.log (1-θ)))/(s-1)) 0:=by fun_prop (disch:=norm_num)
 apply h.congr_of_eventuallyEq
 filter_upwards [hev] with θ hθ
 exact bandMellin_eq hθ hs
variable {G:Type*} {g g':G}
lemma unitBand_eq_zero (θ t:ℝ) (h:g'≠g):unitBand θ t g g'=0:=
 indicator_of_notMem (by simpa using h) _
lemma unitBand_self (θ t:ℝ) (g:G) (x:ℝ):
  unitBand θ t g g x =
   (bandSet θ).indicator (fun y:ℝ ↦ Real.exp (-y/2)) (x-t):=by
 simp [unitBand]
lemma unitBand_bvTest (θ t:ℝ) (g:G):BVTest (unitBand θ t g):=by
 classical
 let f (a:G):=(bandSet θ).indicator (fun _ ↦ if a=g then (1:ℝ) else 0)
 have hf:BVTest f:=
  ⟨fun _ ↦ HasCompactSupport.of_support_subset_isCompact isCompact_Icc
    (support_indicator_subset.trans Ioo_subset_Icc_self),
   fun _ ↦ .indicator_const (by unfold bandSet; infer_instance) _⟩
 convert! (hf.exp_mul (-1/2)).comp_add (-t) using 1
 ext a x
 rw [← sub_eq_add_neg]
 by_cases h:a=g
 · subst a
   rw [unitBand_self]
   by_cases hx:x-t∈bandSet θ
   · simp only [f, ↓reduceIte,indicator_of_mem hx,mul_one]
     congr 1
     ring
   · simp [f,hx]
 · rw [unitBand_eq_zero _ _ h]
   simp [f,h]
lemma fourier_unitBand {G:Type} [Group G] [Finite G]
  (r:Irr G) (θ t:ℝ) (g:G) (s:ℂ):
  fourier r (unitBand θ t g) s =
   ((Nat.card G:ℂ)⁻¹*Complex.exp ((s-1/2)*t)*bandMellin θ s)•r.matrix (g⁻¹):=by
 rw [fourier_single r g (fun _ h ↦ unitBand_eq_zero θ t h)]
 simp only [unitBand_self]
 rw [laplace_shift (fun x ↦ ↑((bandSet θ).indicator (fun y ↦ Real.exp (-y/2)) x)),mul_assoc]
 congr 3
 rw [bandMellin, ← integral_indicator (show MeasurableSet (bandSet θ) from measurableSet_Ioo)]
 unfold laplace
 congr 1
 ext1 x
 by_cases hx:x∈bandSet θ
 · simp only [indicator_of_mem hx,Complex.ofReal_exp, ← Complex.exp_add]
   push_cast
   congr 1
   ring
 · simp [hx]
end CurveBSD.BSD.P1
end
section
section
noncomputable section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Tape
open CurveBSD
open H SharedCat Film
namespace Rest
open CategoryTheory CategoryTheory Real Set OrderDual
variable {A:Arith} {T:Tape A}
variable {σ:Shift A} {D w:ℝ} {p:Nat.Primes} {F:Level}
variable {I J:Stripe F} {H a b η l t:ℝ}
section
open H.Depth
variable {d e:Depth A} {X:A.C}
lemma pull_down_red (h:e≤d) (X:A.C):(e.down (d.red X)).pull (d.π X)=e.down X:=by
 rw [← push_down_of_epi e (d.π X),Subobject.pull_push,kernel_π]
 exact sup_eq_right.mpr (down_mono h _)
lemma spec_suffix (h:e≤d) (S:Cut X):
  d.spec S⊔e.down (d.red X)=(e.spec S).pull (proj h X):=by
 apply Subobject.pull_injective (d.π X)
 rw [Subobject.pull_sup,pull_down_red h, ← Subobject.pull_comp,π_proj]
 simp only [spec,Subobject.pull_push,kernel_π]
 rw [sup_comm (d.down X),sup_assoc,sup_eq_right.mpr (down_mono h _),sup_comm]
lemma spec_prefix_le [Bundle X] (h:e≤d) (f:Depth A) {S T:Cut X}
  (hle:f.spec S≤f.spec T):
  d.spec S⊓e.down (d.red X)≤d.spec T⊔(f+e).down (d.red X):=by
 rw [spec, ← Subobject.push_inf_pull,pull_down_red h,inf_comm,
   ← onSub_of_saturated _ _ (saturated_sat _),
   spec, ← push_down_of_epi _ (d.π X), ← Subobject.push_sup]
 apply Subobject.push_mono
 refine (e.onSub_mono ((spec_le_iff _).mp hle)).trans ?_
 rw [onSub_sup,add_down]
 exact sup_le_sup (onSub_le ..) le_rfl
end
section
variable (T σ D w)
abbrev Box:=(Subobject ((σ D).red (T.obj w)))ᵒᵈ
noncomputable scoped instance projection1472L70p1:BsdAux.TypeOf (@CurveBSD.BSD.P2.H.torsion_complete) := @CurveBSD.BSD.P2.H.torsion_complete
scoped instance [ChainComplete A] (U:A.C) [Torsion U]:
  CompleteLattice (Subobject U):=
 LengthLattice.completeLattice
def P (d:ℝ):Box T σ D w:=
 toDual ((σ d).down _)
def X (I:Stripe F) (x:ℝ):Box T σ D w:=
 toDual ((σ D).spec (T.K w I x))
def digit (p:Nat.Primes) (x:ℝ):=
 (x*logPeriod p)•Pole.atBase (.finite p)
def Y (p:Nat.Primes) (x:ℝ):Box T σ D w:=
 toDual ((σ D).spec (T.cut w (digit p x)))
structure Active [Shifts A] (_T:Tape A) (σ:Shift A) (D w:ℝ) (p:Nat.Primes)
  (F:Level) (H:ℝ):Prop where
 time:0≤D
 at_p : ∀ d,σ d≤A.shiftP p d
 unram:F.Unram p
 height:0≤H
 fit:H*logPeriod p≤w
lemma Pm:Monotone (P T σ D w):=
 fun _ _ h => Depth.down_mono (σ.monotone h) _
lemma P_zero:P T σ D w 0=⊥:=by simp [P]
lemma P_full:P T σ D w D=⊤:=
 congrArg toDual ((σ D).kills_iff_down.mp ((σ D).kills_red _))
end
lemma digit_nonneg (p) {x} (h:0≤x):0≤digit p x:=
 smul_nonneg (mul_nonneg h (logPeriod_pos p).le) (Pole.atBase_nonneg _)
lemma digit_mono (p):Monotone (digit p):=
 fun _ _ h => smul_le_smul_of_nonneg_right
  (mul_le_mul_of_nonneg_right h (logPeriod_pos p).le) (Pole.atBase_nonneg _)
lemma width_digit (p x):(digit p x).width=x*logPeriod p:=by
 rw [digit,Pole.width_smul,Pole.width_atBase,mul_one]
private lemma tile [T.Base] {S R:Cut (T.obj w)} {d e:ℝ} (hd:0≤d) (hde:d≤e)
  (he:e≤D) (h:(σ (e-d)).spec R≤(σ (e-d)).spec S):
  toDual ((σ D).spec S)⊓P T σ D w e ≤
   toDual ((σ D).spec R)⊔P T σ D w d:=by
 have k:=spec_prefix_le (σ.monotone (hde.trans he)) _ h
 rw [← σ.map_add (sub_nonneg.mpr hde) hd,sub_add_cancel] at k
 exact k
lemma X_mono [T.Base] (h:I≤J) (ha:0≤a) (hb:a≤b):
  X T σ D w I a≤X T σ D w J b:=
 (σ D).spec_mono (T.K_rat _ w (ha.trans hb)) (T.K_rat _ w ha) (T.K_anti w h ha hb)
lemma X_prefix {d} (h:σ d≤σ D):
  X T σ D w I a⊓P T σ D w d =
   toDual (((σ d).spec (T.K w I a)).pull (Depth.proj h _)):=
 congrArg toDual (spec_suffix h _)
namespace Active
variable [Shifts A]
variable (h:Active T σ D w p F H)
include h
lemma fits (ha:a≤H):a*logPeriod p≤w:=
 (mul_le_mul_of_nonneg_right ha (logPeriod_pos p).le).trans h.fit
lemma bound:H∈Icc 0 H:=⟨h.height,le_rfl⟩
lemma larger {w':ℝ} (hw:w≤w'):Active T σ D w' p F H:=
 { h with fit:=h.fit.trans hw }
variable [T.Good] [ChainComplete A]
lemma cross_jump {v:FPlace F} (hp:v.p=p)
  (hv : ∀ d,σ d≤A.shiftAt F (.finite v) d) {i:ℤ}
  (hJ:I.shift (F.jump v i)=J)
  (hη : η ≤ min (exp I.x) (exp J.x) * logPeriod p) :
  Cross D (P T σ D w) (X T σ D w I) (X T σ D w J) H η:=by
 subst p J
 intro d e hd hde he x y hx hxy hy tim
 refine tile (T := T) (σ := σ) (w := w) (S := T.K w I x) (R := T.K w (I.shift (F.jump v i)) y) hd hde.le he ?_
 apply T.K_cross I h.unram i hx hxy (h.fits hy)
 exact (hv _).trans (Shift.monotone _
   (tim.trans (mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hxy))))
lemma cross_digit (hη:η≤exp I.x*logPeriod p):
  Cross D (P T σ D w) (X T σ D w I) (Y T σ D w p) H η:=by
 intro d e hd hde he x y hx hxy hy tim
 refine tile (T:=T) (σ:=σ) (w:=w) (S:=T.K w I x) (R:=T.cut w (digit p y)) hd hde.le he ?_
 apply T.K_digit I p hx (h.fits hy)
 refine (h.at_p _).trans (Shift.monotone _
  ((tim.trans (mul_le_mul_of_nonneg_right hη (sub_nonneg.mpr hxy))).trans_eq ?_))
 ring
lemma grid (I:Stripe F):Grid D (P T σ D w) (X T σ D w I) H (σ.weight*I.κ):=by
 refine ⟨h.time,P_zero ..,P_full ..,(Pm ..).monotoneOn _,
  fun _ hx _ _ => X_mono le_rfl hx.1,
  mul_nonneg σ.weight_pos.le I.κ_pos.le, ?_⟩
 intro x hx d hd
 rw [X_prefix (σ.monotone hd.2),size_toDual, ← colen_eq,colen_pull,
  T.K_spec_colen_of_active _ _ hx.1 (h.fits hx.2),σ.cost_apply hd.1]
 ring
lemma digits:Grid D (P T σ D w) (Y T σ D w p) H (σ.weight*logPeriod p):=by
 refine ⟨h.time,P_zero ..,P_full ..,(Pm ..).monotoneOn _,
  fun _ hx _ _ hxy => T.spec_cut_antitone _ _ (digit_nonneg p hx.1) (digit_mono p hxy),
  mul_nonneg σ.weight_pos.le (logPeriod_pos p).le, ?_⟩
 intro x hx d hd
 change size (toDual ((σ D).spec (T.cut w (digit p x))⊔(σ d).down _))=_
 rw [spec_suffix (σ.monotone hd.2),size_toDual, ← colen_eq,colen_pull,
  T.colen_spec_cut _ (digit_nonneg p hx.1)
   ((width_digit ..).trans_le (h.fits hx.2)),width_digit,σ.cost_apply hd.1]
 ring
end Active
section
variable [Shifts A] [ChainComplete A] (T) [T.Good]
lemma deficit_many (v:FPlace F)
  (hu:F.Unram v.p) (U:Stripe F)
  {ι:Type} (s:Finset ι) (k:ι → ℤ) (hk : ∀ i∈s,k i≤0)
  (a:ι → ℝ) (ha : ∀ i∈s,0≤a i)
  (w) (hw:(∑ i∈s,a i)*logPeriod v.p≤w) (D):
  let η i:=Real.exp U.x*(F.jump v (k i)).R*logPeriod v.p
  let d:=A.shiftAt F (.finite v) D
  let X i:=d.spec (T.K w (U.shift (F.jump v (k i))) (a i))
  ∑ i∈s,η i*a i≤D →
   F.mass (.finite v)*U.κ *
    (∑ i∈s, ∑ j∈s,if k i<k j then η i*a i*a j else 0) ≤
    (∑ i∈s,colen (X i))-colen (s.inf X):=by
 intro r d Z hD
 let J i:=U.shift (F.jump v (k i))
 let σ:=A.shiftAt F (.finite v)
 have hp:=logPeriod_pos v.p
 have rr (i):r i=exp (J i).x*logPeriod v.p:=by
  unfold J; rw [Stripe.shift_x,exp_add]; rfl
 have hr (i):0<r i:=(rr i).symm ▸ mul_pos (exp_pos _) hp
 have cmp (i j):r i<r j ↔ k i<k j:=by
  rw [rr,rr,mul_lt_mul_iff_left₀ hp,exp_lt_exp]
  simp [J,mul_lt_mul_iff_left₀ hp]
 have h:Active T σ D w v.p F (∑ i∈s,a i):=
  ⟨le_trans (Finset.sum_nonneg (fun i hi => mul_nonneg (hr i).le (ha i hi))) hD,
   A.shiftAt_le_shiftP F v,hu,Finset.sum_nonneg ha,hw⟩
 have q:=deficit (A:=fun i => X T σ D w (J i)) (fun i _ => hr i) ha le_rfl hD
  (h.grid U)
  (fun i _ => by
   have g:=h.grid (J i)
   rwa [show (J i).κ=U.κ from U.shift_κ _] at g)
  (fun i hi => by
   apply h.cross_jump (I:=J i) (J:=U) (v:=v) rfl (fun _ => le_rfl) (i := -k i) (by simp [J])
   rw [rr,min_eq_left (exp_le_exp.mpr (by
    unfold J; rw [Stripe.shift_x,Level.jump_t]
    exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg
     (by exact_mod_cast hk i hi) hp.le)))])
 simp only [cmp,show σ.weight=_ from A.weight_shiftAt ..] at q
 apply q.trans_eq
 change (∑ i∈s,size (toDual (Z i)))-size (toDual (s.inf Z))=_
 simp only [size_toDual,colen_eq]
end
def φ (p:Nat.Primes) (w:ℝ) {u:ℝ} (Z:Box T σ D u):Box T σ D w:=
 toDual ((ofDual Z).pull ((σ D).redMap (T.radix p w u)))
variable {u s:ℝ}
lemma φ_gc:GaloisConnection (φ (T:=T) (σ:=σ) (D:=D) (u:=u) p w)
  (fun Z => toDual ((ofDual Z).push ((σ D).redMap (T.radix p w u)))):=
 fun _ _ => Subobject.push_le_iff_le_pull.symm
lemma φ_mono:Monotone (φ (T:=T) (σ:=σ) (D:=D) (u:=u) p w):=
 φ_gc.monotone_l
lemma φ_loss_mono (p) (w) {Z Z':Box T σ D u} (h:Z≤Z'):
  size Z - size (φ p w Z) ≤ size Z' - size (φ p w Z') := by
 have he:dist (φ p w Z') (φ p w Z)≤dist Z' Z:=Torsion.dist_pull_le ..
 rw [dist_eq_size_sub (φ_mono h),dist_eq_size_sub h] at he
 linarith only [he]
lemma φ_pref (d):
  φ p w (P T σ D u d)≤P T σ D w d:=by
 change (σ d).down _≤((σ d).down _).pull _
 rw [← Depth.redMap_pull_kernel]
 exact le_trans (by rw [Subobject.pull_bot,Depth.kernel_π]) (Subobject.pull_mono _ bot_le)
variable [T.Base]
lemma φ_packet (h:w≤u) (ha:0≤a):
  φ p w (X T σ D u I a)≤X T σ D w I a:=
 (φ_gc _ _).mpr (((σ D).spec_push_le (T.K_rat I w ha) _).trans
  ((σ D).spec_mono ((T.K_rat I w ha).push _) (T.K_rat I u ha)
   (T.push_radix_cut_le p h (I.pole_nonneg ha))))
lemma φ_digit (h:w≤u) (he:u-w=s*logPeriod p)
  (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ s + b) :
  φ p w (Y T σ D u p a)≤Y T σ D w p b:=by
 apply (φ_gc _ _).mpr
 refine ((σ D).spec_push_le (T.rational_cut w (digit_nonneg p hb)) _).trans ?_
 rw [T.push_radix_cut p h (digit_nonneg p hb)]
 apply T.spec_cut_antitone _ _ (digit_nonneg p ha)
 rw [he,digit,digit,← add_smul,← add_mul]
 exact digit_mono p hab
end Rest
end CurveBSD.BSD.P2.Tape
end
end
end
noncomputable section
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD
open SharedCat Filter Topology Set
namespace Tape.K10.Far
lemma tendsto_lim {ι:Type*} (u:Ultrafilter ι) (f:ι → ℝ) (a b:ℝ)
  (h : ∀ i,f i∈Icc a b):
  Tendsto f u.toFilter (𝓝 (u.toFilter.limUnder f)):=by
 obtain ⟨x,_,hx⟩:=(@isCompact_Icc ℝ _ _ _ a b).ultrafilter_le_nhds
  (u.map f) (le_principal_iff.mpr
   (show ∀ᶠ i in u.toFilter,f i∈Icc a b from Eventually.of_forall h))
 change Tendsto f u.toFilter (𝓝 x) at hx
 rwa [hx.limUnder_eq]
variable {ι:Type*} {L:ι → Type*}
 [∀ i,Lattice (L i)] [∀ i,BoundedOrder (L i)] [∀ i,MetricSpace (L i)]
 [∀ i,LengthLattice (L i)]
structure Normalization (L:ι → Type*)
  [∀ i,Lattice (L i)] [∀ i,BoundedOrder (L i)] [∀ i,MetricSpace (L i)]
  [∀ i,LengthLattice (L i)] where
 u:Ultrafilter ι
 scale:ι → ℝ
 pos i:0<scale i
 bound : ∃ b, ∀ i,size (⊤:L i)/scale i≤b
namespace Normalization
variable (N:Normalization L) (x y z : ∀ i,L i)
abbrev Near (x y : ∀ i,L i):=
 Tendsto (fun i => dist (x i) (y i)/N.scale i) N.u.toFilter (𝓝 0)
lemma combine {a b c d x y} (h:N.Near a b) (k:N.Near c d)
  (l : ∀ i,dist (x i) (y i)≤dist (a i) (b i)+dist (c i) (d i)):
  N.Near x y:=by
 have t:=h.add k
 rw [add_zero] at t
 exact squeeze_zero (fun i => div_nonneg dist_nonneg (N.pos _).le)
  (fun i => (div_le_div_of_nonneg_right (l i) (N.pos _).le).trans_eq (add_div ..)) t
def nearSetoid:Setoid (∀ i,L i) where
 r:=N.Near
 iseqv.refl x:=by simp [Near]
 iseqv.symm h:=by simpa only [Near,dist_comm] using h
 iseqv.trans h k:=N.combine h k (fun _ => dist_triangle ..)
def Limit:=Quotient N.nearSetoid
def ofFam:N.Limit:=Quotient.mk _ x
lemma onto:Function.Surjective N.ofFam:=Quotient.mk_surjective
section
local instance:Min N.Limit:=
 ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ k =>
  N.combine h k (fun _ => dist_inf_le_add ..)⟩
local instance:Max N.Limit:=
 ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ k =>
  N.combine h k (fun _ => dist_sup_le_add ..)⟩
lemma of_inf':N.ofFam (x⊓y)=N.ofFam x⊓N.ofFam y:=rfl
lemma of_sup':N.ofFam (x⊔y)=N.ofFam x⊔N.ofFam y:=rfl
instance:Lattice N.Limit:=by
 apply Lattice.mk'
 all_goals simp only [N.onto.forall, ← of_inf', ← of_sup']
 · exact fun _ _ => congrArg _ (sup_comm ..)
 · exact fun _ _ _ => congrArg _ (sup_assoc ..)
 · exact fun _ _ => congrArg _ (inf_comm ..)
 · exact fun _ _ _ => congrArg _ (inf_assoc ..)
 · simp
 · simp
end
lemma of_inf:N.ofFam (x⊓y)=N.ofFam x⊓N.ofFam y:=rfl
lemma mono:Monotone N.ofFam:=by
 intro x y h
 rw [← inf_eq_left, ← of_inf,inf_eq_left.mpr h]
instance:BoundedOrder N.Limit where
 top:=N.ofFam ⊤
 le_top a:=by obtain ⟨_,rfl⟩:=N.onto a; exact N.mono le_top
 bot:=N.ofFam ⊥
 bot_le a:=by obtain ⟨_,rfl⟩:=N.onto a; exact N.mono bot_le
def raw:=N.u.toFilter.limUnder fun i => size (x i)/N.scale i
lemma lim_raw:
  Tendsto (fun i => size (x i)/N.scale i) N.u.toFilter (𝓝 (N.raw x)):=by
 obtain ⟨b,h⟩:=N.bound
 exact tendsto_lim _ _ 0 b fun i => ⟨div_nonneg (size_nonneg _) (N.pos _).le,
  (div_le_div_of_nonneg_right (size_mono le_top) (N.pos _).le).trans (h i)⟩
lemma raw_le {x y} (h:N.Near x y):N.raw x≤N.raw y:=
 sub_nonpos.mp (le_of_tendsto_of_tendsto' ((N.lim_raw x).sub (N.lim_raw y)) h (fun _ =>
  (sub_div ..).symm.trans_le (div_le_div_of_nonneg_right (size_sub_le_dist ..) (N.pos _).le)))
def length:N.Limit → ℝ:=
 Quotient.lift N.raw (fun _ _ h => le_antisymm (N.raw_le h) (N.raw_le (N.nearSetoid.symm h)))
lemma lim_dist:
  Tendsto (fun i => dist (x i) (y i)/N.scale i) N.u.toFilter
   (𝓝 (N.length (N.ofFam x⊔N.ofFam y)-N.length (N.ofFam x⊓N.ofFam y))):=
 ((N.lim_raw (x⊔y)).sub (N.lim_raw (x⊓y))).congr' (Eventually.of_forall fun _ => by
  simp only [Pi.sup_apply,Pi.inf_apply,LengthLattice.dist_eq,sub_div])
lemma isSize:IsSize N.length where
 bot:=tendsto_nhds_unique (N.lim_raw ⊥) (by simp)
 strictMono:=by
  intro a b h
  obtain ⟨x,rfl⟩:=N.onto a
  obtain ⟨y,rfl⟩:=N.onto b
  have t:=N.lim_dist x y
  rw [inf_eq_left.mpr h.le,sup_eq_right.mpr h.le] at t
  refine sub_pos.mp (lt_of_le_of_ne (ge_of_tendsto' t
   (fun _ => div_nonneg dist_nonneg (N.pos _).le)) (fun e => h.ne (Quotient.sound ?_)))
  rwa [← e] at t
 modular:=by
  intro a b
  obtain ⟨x,rfl⟩:=N.onto a
  obtain ⟨y,rfl⟩:=N.onto b
  exact tendsto_nhds_unique ((N.lim_raw (x⊓y)).add (N.lim_raw (x⊔y)))
   (((N.lim_raw x).add (N.lim_raw y)).congr' (Eventually.of_forall fun _ => by
    simp only [← add_div,Pi.inf_apply,Pi.sup_apply,size_inf_add_size_sup]))
instance:MetricSpace N.Limit:=N.isSize.metricSpace
instance:LengthLattice N.Limit:=N.isSize.lengthLattice
lemma size_ofFam:
  Tendsto (fun i => size (x i)/N.scale i) N.u.toFilter (𝓝 (size (N.ofFam x))):=
 N.lim_raw x
lemma dir_ofFam:
  Tendsto (fun i => dirDist (x i) (y i)/N.scale i) N.u.toFilter
   (𝓝 (dirDist (N.ofFam x) (N.ofFam y))):=
 ((N.size_ofFam x).sub (N.size_ofFam (x⊓y))).congr' (Eventually.of_forall fun _ =>
  (sub_div ..).symm)
end Normalization
namespace Germ
open CategoryTheory CategoryTheory H
variable (G:Germ) {A:Arith} [Shifts A]
abbrev fiber (b:ℝ) (X:A.C) (i:ℝ×Chair):=
 Subobject ((i.2.slice A b).red X)
variable (b:ℝ) (X:A.C) [Bundle X]
lemma chamber_bound:
  ∃ r, ∀ i:ℝ×Chair,size (⊤:fiber b X i)/i.2.σ≤r:=by
 refine ⟨size (⊤:Cut X)*max b 0,fun i => ?_⟩
 have top:=(i.2.slice A b).size_spec (rational_top X)
 rw [Depth.spec_top] at top
 rw [div_le_iff₀ i.2.σ_pos,top,mul_assoc,
  ← i.2.slice_cost A (le_max_right b 0)]
 exact mul_le_mul_of_nonneg_left (Depth.cost_mono (i.2.slice_mono A (le_max_left b 0)))
  (size_nonneg _)
def chamber:Normalization (fiber b X):=
 ⟨G.ultra,fun i => i.2.σ,fun _ => Chair.σ_pos _,chamber_bound b X⟩
abbrev Stage:=(G.chamber b X).Limit
variable {b X}
def lift (f : ∀ i,fiber b X i):G.Stage b X:=(G.chamber b X).ofFam f
variable (f g : ∀ i,fiber b X i)
lemma onto:Function.Surjective (G.lift (b:=b) (X:=X)):=
 (G.chamber b X).onto
lemma len_lift:
  Tendsto (fun i => size (f i)/i.2.σ) G.ultra.toFilter (𝓝 (size (G.lift f))):=
 (G.chamber b X).size_ofFam f
lemma dir_lift:
  Tendsto (fun i => dirDist (f i) (g i)/i.2.σ) G.ultra.toFilter
   (𝓝 (dirDist (G.lift f) (G.lift g))):=
 (G.chamber b X).dir_ofFam f g
lemma lift_inf:G.lift (fun i => f i⊓g i)=G.lift f⊓G.lift g:=rfl
lemma lift_sup:G.lift (fun i => f i⊔g i)=G.lift f⊔G.lift g:=rfl
variable {f g}
lemma lift_le (h : ∀ᶠ i in G.ultra.toFilter,f i≤g i):G.lift f≤G.lift g:=by
 rw [← dirDist_eq_zero]
 apply tendsto_nhds_unique (G.dir_lift _ _)
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [h] with i hi
 rw [dirDist_eq_zero.mpr hi,zero_div]
lemma lift_eq (h:Tendsto (fun i => dist (f i) (g i)/i.2.σ)
  G.ultra.toFilter (𝓝 0)):G.lift f=G.lift g:=
 Quotient.sound h
variable {d:ℝ}
omit [Bundle X] in
def project (h:d≤b) (f : ∀ i,fiber b X i) : ∀ i,fiber d X i:=
 fun i => (f i).push (Depth.proj (i.2.slice_mono A h) X)
lemma project_near (h:d≤b):
  (G.chamber b X).Near f g → (G.chamber d X).Near (project h f) (project h g):=
 squeeze_zero (fun i => div_nonneg dist_nonneg ((G.chamber d X).pos i).le)
  (fun i => div_le_div_of_nonneg_right (Torsion.dist_push_le ..) ((G.chamber d X).pos i).le)
def π (h:d≤b):G.Stage b X → G.Stage d X:=
 Quotient.map (project h) (fun _ _ => G.project_near h)
lemma π_lift (h:d≤b) (f : ∀ i,fiber b X i):
  G.π h (G.lift f)=G.lift (project h f):=rfl
lemma dir_π (h:d≤b) (x y:G.Stage b X):
  dirDist (G.π h x) (G.π h y)≤dirDist x y:=by
 obtain ⟨f,rfl⟩:=G.onto x
 obtain ⟨g,rfl⟩:=G.onto y
 rw [π_lift,π_lift]
 exact le_of_tendsto_of_tendsto' (G.dir_lift ..) (G.dir_lift ..) fun i =>
  div_le_div_of_nonneg_right (Torsion.dirDist_push_le ..) i.2.σ_pos.le
lemma π_mono (h:d≤b):Monotone (G.π (X:=X) h):=by
 intro x y e
 rw [← dirDist_eq_zero]
 exact le_antisymm ((G.dir_π h x y).trans_eq (dirDist_eq_zero.mpr e)) (dirDist_nonneg ..)
end Germ
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2.Tape.K10.Far.Air
open Filter Topology Set MeasureTheory
variable {F:Level} (C:TimeCell)
private lemma lifts (p:Nat.Primes) (h:F≤level p) (v:FPlace F) (e:v.p=p):
  ∃ S:Finset Chair,(∀ s,s∈S ↔ ∃ h₀:F≤level s.p,lower h₀ s.v=v) ∧
   ∑ s∈S,s.σ=F.mass (.finite v)*tick v.p:=by
 let:Algebra F (level p):=(Level.incl h).toAlgebra
 letI:Module.Free (F:Type) (level p:Type):=Module.Free.of_divisionRing _ _
 let D:={w:FPlace (level p) // w.below F=v}
 have hPrime (u:D):u.1.p=p:=by rw [← u.1.p_below F,u.2,e]
 let:Fintype D:=Fintype.ofFinite _
 let f:D ↪ Chair:=⟨fun u => ⟨p,u.1,hPrime u⟩,by rintro ⟨_,_⟩ ⟨_,_⟩ eq; cases eq; rfl⟩
 refine ⟨Finset.univ.map f,fun s => ?_,?_⟩
 · rw [Finset.mem_map]
   constructor
   · rintro ⟨u,-,rfl⟩
     exact ⟨h,u.2⟩
   · rintro ⟨h',hs⟩
     have e':s.p=p:=by rw [← e,← hs,lower_p,s.over]
     rcases s with ⟨p',w,how⟩
     change p'=p at e'
     subst p'
     exact ⟨⟨w,hs⟩,Finset.mem_univ _,rfl⟩
 rw [Finset.sum_map]
 change (∑ u:D,(u.1.localDegree/(Module.finrank ℚ (level p):ℝ))*tick u.1.p) =
  v.localDegree/(Module.finrank ℚ F:ℝ)*tick v.p
 simp_rw [hPrime]
 rw [e,← Finset.sum_mul,← Finset.sum_div,← Nat.cast_sum,v.sum_localDegree (level p),
  ← Module.finrank_mul_finrank ℚ F (level p),Nat.cast_mul,Nat.cast_mul,mul_div_mul_right]
 exact_mod_cast Module.finrank_pos.ne'
private def good (F:Level):={p:Nat.Primes | F≤level p∧F.Unram p}
private def places (n:ℝ):={v:FPlace C.F |
 v.p∈good C.F∧v.frobOver ℚ=C.g∧Real.log v.p-n∈Ico C.a C.b}
private lemma mem_places (n:ℝ) (v:FPlace C.F):
  v∈places C n ↔ v.p∈good C.F∧C.F.θ n v∈C.localSet:=by
 simp only [places,TimeCell.localSet,Set.mem_ofPred_eq,Level.θ_t,Level.θ_g]
 exact and_congr_right' and_comm
lemma sectors_chebotarev:
  Tendsto (fun n => ∑ s∈C.sectors n,s.σ) atTop (𝓝 C.mass):=by
 classical
 have hg:good C.F∈cofinite:=
  (tendsto_level.eventually (eventually_ge_atTop C.F)).and C.F.eventually_unram
 apply (P1.chebotarev_log hg C.g C.lt.le).congr'
 filter_upwards [C.sectors_eventually (Chair.tendsto_p.eventually hg)] with n hn
 have hf:(places C n).Finite:=
  (P1.finite_place_log_le C.F (C.b+n)).subset fun v hv =>
   (sub_lt_iff_lt_add.mp hv.2.2.2).le
 let V:=hf.toFinset
 have e:(places C n)=(V:Set _):=hf.coe_toFinset.symm
 have mem v:v∈V ↔ v.p∈good C.F∧C.F.θ n v∈C.localSet:=by
  rw [← Finset.mem_coe,← e,mem_places]
 choose! S hS hm using fun v (hv:v∈V) => lifts _ ((mem v).mp hv).1.1 v rfl
 have cov:V.biUnion S=C.sectors n:=by
  ext s
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨v,hv,hs⟩
    obtain ⟨hl,rfl⟩:=(hS v hv s).mp hs
    obtain ⟨hu,hθ⟩:=(mem _).mp hv
    rw [lower_p,s.over] at hu
    rwa [C.mem_sectors,← C.resTime_mem_iff,s.lower_θ hl hu.2]
  · intro hs
    have h:s.p∈good C.F:=hn s hs
    have hv:lower h.1 s.v∈V:=by
     rwa [mem,lower_p,s.over,and_iff_right h,← s.lower_θ _ h.2,
      C.resTime_mem_iff,← C.mem_sectors]
    exact ⟨_,hv,(hS _ hv s).mpr ⟨h.1,rfl⟩⟩
 have hd:(V:Set _).PairwiseDisjoint S:=by
  intro v hv w hw hne
  refine Finset.disjoint_left.mpr fun s h₁ h₂ => ?_
  obtain ⟨_,rfl⟩:=(hS v hv s).mp h₁
  obtain ⟨_,rfl⟩:=(hS w hw s).mp h₂
  exact hne rfl
 unfold places at e
 rw [e,tsum_eq_sum (s:=V),Finset.sum_indicator_subset _ subset_rfl,← cov,
  Finset.sum_biUnion hd]
 · refine Finset.sum_congr rfl fun v hv => ?_
   rw [hm v hv,mul_div_assoc]
   rfl
 · exact fun _ h => indicator_of_notMem h _
private lemma mesh (f:TimeAxis → ℝ) (hf:Continuous f) {ε:ℝ} (hε:0<ε):
  ∃ t:Finset TimeCell,(⋃ d∈t,d.set)=C.set ∧
   (t:Set TimeCell).PairwiseDisjoint TimeCell.set ∧
   ∀ d∈t, ∀ x∈d.set, ∀ y∈d.set,f x-ε≤f y:=by
 let S:={p:TimeAxis×TimeAxis | f (p.2*p.1)-ε<f p.1}
 have ho:IsOpen S:=isOpen_lt (by fun_prop) (by fun_prop)
 have hi:closure C.set ×ˢ {1}⊆S:=by
  rintro ⟨x,_⟩ ⟨-,rfl⟩
  simpa only [S,Set.mem_ofPred_eq,one_mul] using sub_lt_self (f x) hε
 obtain ⟨U,V,_,hV,hC,h1,h⟩:=generalized_tube_lemma C.isCompact_closure_set
  isCompact_singleton ho hi
 let g (p:ℝ×GQ):TimeAxis:=⟨p.1,p.2⟩
 have gv:g ⁻¹' V∈𝓝 (0,1):=
  (show Continuous g from TimeType.continuous_mk continuous_fst continuous_snd).continuousAt (hV.mem_nhds (h1 rfl))
 rw [nhds_prod_eq] at gv
 obtain ⟨A,a,B,b,k⟩:=mem_prod_iff.mp gv
 obtain ⟨δ,hδ,hA⟩:=Metric.mem_nhds_iff.mp a
 obtain ⟨F,hB⟩:=Level.exists_ker_res_subset b
 obtain ⟨t,ht,hd,hu⟩:=C.exists_refine (show C.F≤C.F⊔F from le_sup_left) hδ
 refine ⟨t,hu,hd,fun d hdt x hx y hy => ?_⟩
 obtain ⟨e,hw,hr⟩:=ht d hdt
 have l:F≤d.F:=by rw [e]; exact le_sup_right
 have hv:x/y∈V:=by
  apply k (a:=(x.t-y.t,x.g/y.g))
  refine ⟨hA ?_,hB ?_⟩
  · rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_lt]
    unfold TimeCell.dur at hw
    constructor <;> linarith [hx.1.1,hx.1.2,hy.1.1,hy.1.2]
  · change F.res (x.g/y.g)=1
    rw [← Level.restr_res l,map_div,hx.2,hy.2,div_self',map_one]
 have h₀:f (x/y*y)-ε<f y:=
  h (mk_mem_prod (hC (subset_closure (hr.subset hy))) hv)
 simpa using h₀.le
private lemma distribute_lt (f:TimeAxis → ℝ) (hf:Continuous f)
  {z:ℝ} (hz:(∫ x in C.set,f x)<z):
  ∀ᶠ n in atTop, ∑ s∈C.sectors n,s.σ*f (s.θ n)<z:=by
 classical
 obtain ⟨ε,hε,m⟩:=exists_between (div_pos (sub_pos.mpr hz) C.mass_pos)
 obtain ⟨t,hu,hd,hw⟩:=mesh C f hf hε
 let upper (d:TimeCell):=(∫ x in d.set,f x)/d.mass+ε
 have i (d:TimeCell):IntegrableOn f d.set:=
  (hf.continuousOn.integrableOn_compact d.isCompact_closure_set).mono_set subset_closure
 have u : ∑ d∈t,d.mass*upper d<z:=by
  have e (d:TimeCell):d.mass*upper d=(∫ x in d.set,f x)+d.mass*ε:=by
   rw [mul_add,mul_div_cancel₀ _ d.mass_pos.ne']
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← integral_biUnion_finset _ (fun d _ => d.measurableSet_set) hd
    (fun d _ => i d),hu,← Finset.sum_mul,C.sum_mass hd hu]
  linarith [(lt_div_iff₀ C.mass_pos).mp m]
 have h:=tendsto_finsetSum t fun d _ => (sectors_chebotarev d).mul_const (upper d)
 filter_upwards [h.eventually (gt_mem_nhds u)] with n hn
 have sd:(t:Set TimeCell).PairwiseDisjoint (fun d => d.sectors n):=
  fun d hd' d' hd'' hne => Finset.disjoint_left.mpr fun s hs hs' =>
   Set.disjoint_left.mp (hd hd' hd'' hne) ((d.mem_sectors _ _).mp hs)
    ((d'.mem_sectors _ _).mp hs')
 have e:C.sectors n=t.biUnion (fun d => d.sectors n):=by
  ext s; simp_rw [Finset.mem_biUnion,TimeCell.mem_sectors,← hu,mem_iUnion₂,exists_prop]
 rw [e,Finset.sum_biUnion sd]
 apply lt_of_le_of_lt _ hn
 refine Finset.sum_le_sum fun d hd' => ?_
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum fun s hs => mul_le_mul_of_nonneg_left ?_ s.σ_pos.le
 unfold upper
 rw [← sub_le_iff_le_add,le_div_iff₀ d.mass_pos,← d.volumeReal_set]
 exact setIntegral_ge_of_const_le_real d.measurableSet_set d.measure_lt_top.ne
  (hw d hd' _ ((d.mem_sectors _ _).mp hs)) (i d)
lemma distribute (f:TimeAxis → ℝ) (hf:Continuous f):
  Tendsto (fun n => ∑ s∈C.sectors n,s.σ*f (s.θ n)) atTop (𝓝 (∫ x in C.set,f x)):=by
 apply tendsto_order.2
 refine ⟨fun z hz => ?_,fun z hz => distribute_lt C f hf hz⟩
 simpa only [mul_neg,Finset.sum_neg_distrib,neg_lt_neg_iff] using
  distribute_lt C (fun x => -f x) hf.neg (z := -z) (by rwa [integral_neg,neg_lt_neg_iff])
end CurveBSD.BSD.P2.Tape.K10.Far.Air
end
section
open Filter
namespace CurveBSD.BSD.P2.Tape.K10.Far.Air
open Filter Topology Set MeasureTheory
structure Test where
 f:ℝ×Chair → ℝ
 k:ℝ
 bound : ∀ i, |f i| ≤ k
structure Album (c:TimeCell) where
 label:closure c.set
 data (o:Test):Icc (-o.k) o.k
namespace Album
def equiv (c:TimeCell):
  Album c ≃ (closure c.set)×((o:Test) → Icc (-o.k) o.k):=
 ⟨fun a => (a.label,a.data),fun b => ⟨b.1,b.2⟩,fun _ => rfl,fun _ => rfl⟩
instance (c:TimeCell):TopologicalSpace (Album c):=(equiv c).topologicalSpace
instance (c:TimeCell):T2Space (Album c):=(equiv c).homeomorph.symm.t2Space
instance (c:TimeCell):MeasurableSpace (Album c):=borel _
instance (c:TimeCell):BorelSpace (Album c):=⟨rfl⟩
instance (c:TimeCell):CompactSpace (Album c):=
 haveI:=isCompact_iff_compactSpace.mp c.isCompact_closure_set
 (equiv c).homeomorph.symm.compactSpace
variable (c:TimeCell)
def labelMap:C(Album c,TimeAxis):=
 ⟨fun a => a.label,(equiv c).homeomorph.continuous.fst.subtype_val⟩
def track (o:Test):C(Album c,ℝ):=
 ⟨fun a => a.data o,
  ((continuous_apply o).comp (equiv c).homeomorph.continuous.snd).subtype_val⟩
def cylinders:Subalgebra ℝ C(Album c,ℝ):=by
 classical
 exact
  { carrier:={f | ∃ s:Finset Test, ∀ a b,labelMap c a=labelMap c b →
       (∀ o∈s,track c o a=track c o b) → f a=f b}
    , add_mem':=fun ⟨s,h⟩ ⟨t,g⟩ =>
       ⟨s∪t,fun a b e w => congrArg₂ (· + ·)
        (h a b e (fun o ho => w o (Finset.mem_union_left t ho)))
        (g a b e (fun o ho => w o (Finset.mem_union_right s ho)))⟩
    , mul_mem':=fun ⟨s,h⟩ ⟨t,g⟩ =>
       ⟨s∪t,fun a b e w => congrArg₂ (· * ·)
        (h a b e (fun o ho => w o (Finset.mem_union_left t ho)))
        (g a b e (fun o ho => w o (Finset.mem_union_right s ho)))⟩
    , algebraMap_mem':=fun _ => ⟨∅,fun _ _ _ _ => rfl⟩ }
lemma clip (f) (hf:f∈cylinders c):f⊔0∈cylinders c:=
 let ⟨s,h⟩:=hf
 ⟨s,fun a b e w => congrArg (· ⊔ 0) (h a b e w)⟩
lemma label_mem (f:C(TimeAxis,ℝ)):f.comp (labelMap c)∈cylinders c:=
 ⟨∅,fun _ _ h _ => congrArg f h⟩
lemma track_mem (o:Test):track c o∈cylinders c:=
 ⟨{o},fun _ _ _ h => h _ (Finset.mem_singleton_self _)⟩
lemma sep:(cylinders c).SeparatesPoints:=by
 intro a b h
 by_cases e:labelMap c a=labelMap c b
 · have : ∃ o,track c o a≠track c o b:=by
    by_contra! g
    exact h ((equiv c).injective (Prod.ext (Subtype.ext e) (funext fun o => Subtype.ext (g o))))
   obtain ⟨o,h₀⟩:=this
   exact ⟨_,⟨_,track_mem c o,rfl⟩,h₀⟩
 · obtain ⟨f,h₀,h₁,-⟩:=exists_continuous_zero_one_of_isClosed
    isClosed_singleton isClosed_singleton (Set.disjoint_singleton.mpr e)
   refine ⟨_,⟨_,label_mem c f,rfl⟩,?_⟩
   change f (labelMap c a)≠f (labelMap c b)
   rw [h₀ rfl,h₁ rfl]
   exact zero_ne_one
open Classical in
def record (i:ℝ×Chair):Album c where
 data o:=⟨o.f i,abs_le.mp (o.bound i)⟩
 label:=if h:i.2.θ i.1∈c.set then ⟨_,subset_closure h⟩
  else ⟨_,subset_closure c.center_mem⟩
lemma record_label (i:ℝ×Chair) (h:i.2∈c.sectors i.1):
  labelMap c (record c i)=i.2.θ i.1:=by
 change (record c i).label.1=_
 simp [record,(c.mem_sectors _ _).mp h]
end Album
open Album
def Law (c:TimeCell) (ω:Ultrafilter ℝ) (μ:Measure (Album c)):Prop:=
 Joint (cylinders c) (record c) ω c.sectors Chair.σ μ
lemma exists_law (c:TimeCell) (ω:Ultrafilter ℝ) (hω:ω.toFilter≤atTop):
  ∃ μ,Law c ω μ:=
 exists_joint _ (sep c) (clip c) _ _ _ _ (fun i => i.σ_pos.le)
  _ ((sectors_chebotarev c).mono_left hω)
variable {c:TimeCell} {ω:Ultrafilter ℝ} {μ:Measure (Album c)}
private lemma viaLabel (h:Law c ω μ) (f:C(TimeAxis,ℝ)):
  Tendsto (fun n => ∑ s∈c.sectors n,s.σ*f (s.θ n)) ω.toFilter
   (𝓝 (∫ a,f (labelMap c a) ∂μ)):=by
 refine (h.tendsto _ (label_mem c f)).congr fun n =>
  Finset.sum_congr rfl fun s hs => ?_
 rw [ContinuousMap.comp_apply,record_label c (n,s) hs]
private lemma lawMap (h:Law c ω μ) (hω:ω.toFilter≤atTop)
  (f:TimeAxis → ℝ) (hf:Continuous f):
  (∫ x,f x ∂μ.map (labelMap c)) = ∫ x in c.set,f x:=by
 rw [integral_map (labelMap c).continuous.measurable.aemeasurable hf.aestronglyMeasurable]
 exact tendsto_nhds_unique ((distribute c f hf).mono_left hω)
  (viaLabel h ⟨f,hf⟩) |>.symm
lemma Law.marginal (h:Law c ω μ) (hω:ω.toFilter≤atTop):
  μ.map (labelMap c)=volume.restrict c.set:=by
 haveI:μ.Regular:=h.regular
 haveI:IsFiniteMeasure μ:=inferInstance
 haveI:(μ.map (labelMap c)).InnerRegularCompactLTTop:=
  Measure.InnerRegularCompactLTTop.map_of_continuous (labelMap c).continuous
 haveI:IsFiniteMeasure (volume.restrict c.set):=by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact (measure_mono subset_closure).trans_lt c.isCompact_closure_set.measure_lt_top
 haveI:(volume.restrict c.set).Regular:=
  Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
 exact Measure.ext_of_integral_eq_on_compactlySupported fun f => lawMap h hω f f.continuous
lemma Law.germ (h:Law c ω μ) (hω:ω.toFilter≤atTop)
  {a:Album c} (ha:a∈μ.support):
  ∃ G:Germ,G.θ=labelMap c a∧G.ω=ω ∧
   ∀ o:Test,Tendsto o.f G.ultra.toFilter (𝓝 (track c o a)):=by
 obtain ⟨u,e,mem,t,avoid⟩:=h.lift ha
 refine ⟨⟨u,?_,_,?_,?_⟩,rfl,e,fun o => ((track c o).continuous.tendsto a).comp t⟩
 · exact show (u.map Prod.fst).toFilter≤atTop by rwa [e]
 · refine (((labelMap c).continuous.tendsto a).comp t).congr' ?_
   exact mem.mono (record_label c)
 · rwa [e]
lemma exists_germ (θ:TimeAxis) (ω:Ultrafilter ℝ) (hω:ω.toFilter≤atTop):
  ∃ G:Germ,G.θ=θ∧G.ω=ω:=by
 obtain ⟨F⟩:Nonempty Level:=inferInstance
 let c:TimeCell:=⟨F,F.res θ.g,θ.t-1,θ.t+1,by linarith⟩
 obtain ⟨μ,h⟩:=exists_law c ω hω
 have θs:θ∈(μ.map (labelMap c)).support:=by
  rw [h.marginal hω]
  refine Measure.interior_inter_support ⟨(c.mem_interior_set θ).mpr
   ⟨⟨sub_lt_self _ zero_lt_one,lt_add_one _⟩,rfl⟩,?_⟩
  rw [Measure.support_eq_univ]
  trivial
 obtain ⟨a,ha,e⟩:=h.marginal_support (labelMap c).continuous θs
 obtain ⟨G,t,u,-⟩:=h.germ hω ha
 exact ⟨G,t.trans e,u⟩
lemma Law.mean_ge (h:Law c ω μ) (hω:ω.toFilter≤atTop) (o:Test)
  (z:TimeAxis → ℝ) (hz:IntegrableOn z c.set)
  (bound : ∀ G:Germ,G.ω=ω → G.θ∈c.set →
   ∃ x,Tendsto o.f G.ultra.toFilter (𝓝 x)∧z G.θ≤x):
  (∫ x in c.set,z x) ≤ ∫ a,track c o a ∂μ:=by
 have:=h.regular
 have m:=(labelMap c).continuous.measurable
 have i:Integrable z (μ.map (labelMap c)):=by rwa [h.marginal hω]
 rw [← h.marginal hω,integral_map m.aemeasurable i.aestronglyMeasurable]
 refine integral_mono_ae (i.comp_measurable m)
  ((track c o).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)) ?_
 have ae : ∀ᵐ x ∂μ.map (labelMap c),x∈c.set:=by
  rw [h.marginal hω]
  exact ae_restrict_mem c.measurableSet_set
 filter_upwards [h.support,ae_of_ae_map m.aemeasurable ae] with a ha ha'
 obtain ⟨G,e,u,t⟩:=h.germ hω ha
 obtain ⟨x,lim,b⟩:=bound G u (e.symm ▸ ha')
 rwa [tendsto_nhds_unique lim (t o),e] at b
lemma mean_ge (c:TimeCell) (ω:Ultrafilter ℝ) (hω:ω.toFilter≤atTop)
  (f:ℝ×Chair → ℝ) (hf : ∃ K, ∀ i, |f i| ≤ K)
  (z:TimeAxis → ℝ) (hz:IntegrableOn z c.set)
  (h : ∀ G:Germ,G.ω=ω → G.θ∈c.set →
   ∃ x,Tendsto f G.ultra.toFilter (𝓝 x)∧z G.θ≤x)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in ω.toFilter,
   (∫ x in c.set,z x)≤(∑ s∈c.sectors n,s.σ*f (n,s))+ε:=by
 obtain ⟨μ,hμ⟩:=exists_law c ω hω
 obtain ⟨K,hK⟩:=hf
 let o:Test:=⟨f,K,hK⟩
 have t:Tendsto (fun n => ∑ s∈c.sectors n,s.σ*f (n,s)) ω.toFilter
   (𝓝 (∫ a,track c o a ∂μ)):=hμ.tendsto _ (track_mem c o)
 filter_upwards [t.eventually (lt_mem_nhds (sub_lt_self _ hε))] with n hn
 exact (hμ.mean_ge hω o z hz h).trans (sub_le_iff_le_add.mp hn.le)
end CurveBSD.BSD.P2.Tape.K10.Far.Air
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H
namespace Tape.K10.Far
section
variable {A:Arith} {X:A.C} (ω:Ultrafilter ℝ) (u v:ℝ → Cut X)
def meanRank:=ω.toFilter.limUnder (fun n => size (u n))
def meanDir:=ω.toFilter.limUnder (fun n => dirDist (u n) (v n))
lemma lim_rank:
  Tendsto (fun n => size (u n)) ω.toFilter (𝓝 (meanRank ω u)):=
 tendsto_lim _ _ _ _ fun _ => ⟨size_nonneg _,size_mono le_top⟩
lemma lim_dir:
  Tendsto (fun n => dirDist (u n) (v n)) ω.toFilter (𝓝 (meanDir ω u v)):=
 tendsto_lim _ _ _ _ fun _ => ⟨dirDist_nonneg ..,(dirDist_le_size ..).trans (size_mono le_top)⟩
lemma meanRank_nonneg : 0 ≤ meanRank ω u :=
 ge_of_tendsto' (lim_rank ..) fun _ => size_nonneg _
end
namespace Germ
variable (G:Germ) {A:Arith} [Shifts A] {X Y:A.C} [Bundle X]
def bar (b:ℝ) (u:ℝ → Cut X):G.Stage b X:=
 G.lift (fun i => (i.2.slice A b).sp (u i.1))
lemma dir_bar (b) (u v:ℝ → Cut X):
  Tendsto (fun i:ℝ×Chair => (i.2.slice A b).fee (u i.1) (v i.1)/i.2.σ) G.ultra.toFilter
   (𝓝 (dirDist (G.bar b u) (G.bar b v))):=
 G.dir_lift ..
variable [H.Good A]
variable {b:ℝ} {u v:ℝ → Cut X}
lemma bar_top (b:ℝ):G.bar b (fun _ => (⊤:Cut X))=⊤:=by
 simp only [bar,Depth.sp_top]
 rfl
lemma π_bar {d} (h:d≤b) (hu : ∀ n,Visible (u n)):
  G.π h (G.bar b u)=G.bar d u:=by
 rw [bar,π_lift]
 exact congrArg G.lift (funext fun _ => Depth.project_sp _ (hu _))
lemma bar_mono (b:ℝ) (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)) (h:u≤v):
  G.bar b u≤G.bar b v:=
 G.lift_le (Eventually.of_forall fun _ => Depth.sp_mono _ (hu _) (hv _) (h _))
lemma size_bar (hb:0≤b) (hu : ∀ n,Visible (u n)) {r:ℝ}
  (h:Tendsto (fun n => size (u n)) G.ω.toFilter (𝓝 r)):
  size (G.bar b u)=b*r:=by
 refine tendsto_nhds_unique (G.len_lift _)
  (((tendsto_map'_iff.mp h).const_mul b).congr' (Eventually.of_forall fun i => ?_))
 dsimp only
 rw [Depth.size_sp _ (hu _),Chair.slice_cost _ _ hb, ← mul_assoc,
  mul_div_cancel_right₀ _ i.2.σ_pos.ne',Function.comp_apply,mul_comm]
lemma dir_bar_le (hb:0≤b) (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  {r:ℝ} (h : ∀ n,dirDist (u n) (v n)≤r):
  dirDist (G.bar b u) (G.bar b v)≤b*r:=
 le_of_tendsto' (G.dir_bar ..) fun i => by
  rw [div_le_iff₀ i.2.σ_pos,mul_comm b r,mul_assoc, ← Chair.slice_cost _ A hb]
  exact (Depth.fee_le _ (hu _) (hv _)).trans
   (mul_le_mul_of_nonneg_right (h _) (Depth.cost_nonneg _))
section
variable [Bundle Y]
lemma dir_bar_push (b:ℝ) (f:X ⟶ Y) [Mono f] (hs:Saturated (imageSubobject f))
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)):
  dirDist (G.bar b (fun n => pushCut f (u n))) (G.bar b (fun n => pushCut f (v n))) =
   dirDist (G.bar b u) (G.bar b v):=
 tendsto_nhds_unique (G.dir_bar ..) ((G.dir_bar b u v).congr' (Eventually.of_forall fun i => by
  dsimp only
  rw [Depth.fee_push _ _ hs (hu _) (hv _)]))
lemma dir_bar_pull (b:ℝ) (f:Y ⟶ X) [Epi f]
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)):
  dirDist (G.bar b (fun n => pullCut f (u n))) (G.bar b (fun n => pullCut f (v n))) =
   dirDist (G.bar b u) (G.bar b v):=
 tendsto_nhds_unique (G.dir_bar ..) ((G.dir_bar b u v).congr' (Eventually.of_forall fun i => by
  dsimp only
  rw [Depth.fee_pull _ _ (hu _) (hv _)]))
variable {s t:ℝ → Cut Y}
lemma dir_bar_box_left (b:ℝ)
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)) (hs : ∀ n,Visible (s n)):
  dirDist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (v n) (s n))) =
   dirDist (G.bar b u) (G.bar b v)*(P2.H.mass Y-meanRank G.ω s):=by
 refine tendsto_nhds_unique (G.dir_bar ..)
  (((G.dir_bar b u v).mul
   (tendsto_const_nhds.sub (tendsto_map'_iff.mp (lim_rank G.ω s)))).congr'
   (Eventually.of_forall fun _ => ?_))
 dsimp only [Function.comp_apply]
 rw [Depth.fee_box_left _ (hu _) (hv _) (hs _),div_mul_eq_mul_div]
lemma dir_bar_box_right (b:ℝ)
  (hu : ∀ n,Visible (u n)) (hs : ∀ n,Visible (s n)) (ht : ∀ n,Visible (t n)):
  dirDist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (u n) (t n))) =
   (P2.H.mass X-meanRank G.ω u)*dirDist (G.bar b s) (G.bar b t):=by
 refine tendsto_nhds_unique (G.dir_bar ..)
  (((tendsto_const_nhds.sub (tendsto_map'_iff.mp (lim_rank G.ω u))).mul
   (G.dir_bar b s t)).congr' (Eventually.of_forall fun _ => ?_))
 dsimp only [Function.comp_apply]
 rw [Depth.fee_box_right _ (hu _) (hs _) (ht _),mul_div_assoc]
lemma dir_bar_box_left_le (b:ℝ)
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)) (hs : ∀ n,Visible (s n)):
  dirDist (G.bar b (fun n => box (u n) (s n))) (G.bar b (fun n => box (v n) (s n))) ≤
   dirDist (G.bar b u) (G.bar b v)*P2.H.mass Y:=by
 rw [G.dir_bar_box_left b hu hv hs]
 exact mul_le_mul_of_nonneg_left (sub_le_self _ (meanRank_nonneg ..)) (dirDist_nonneg ..)
end
omit [H.Good A] in
lemma lim_runoff {d} (h:d≤b) (u v p:ℝ → Cut X):
  Tendsto (fun i:ℝ×Chair =>
   runoff (i.2.slice_mono A h) (u i.1) (v i.1) (p i.1)/i.2.σ) G.ultra.toFilter
   (𝓝 (dirDist (G.π h (G.bar b u⊓G.bar b v)) (G.bar d p))):=
 G.dir_lift ..
lemma π_inf_box [Bundle Y] {d} (h:d≤b) {p:ℝ → Cut X} {s:ℝ → Cut Y}
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (hp : ∀ n,Visible (p n)) (hs : ∀ n,Visible (s n))
  (le:G.π h (G.bar b u⊓G.bar b v)≤G.bar d p):
  G.π h (G.bar b (fun n => box (u n) (s n))⊓G.bar b (fun n => box (v n) (s n))) ≤
   G.bar d (fun n => box (p n) (s n)):=by
 have t:=(G.lim_runoff h u v p).mul ((tendsto_const_nhds (x:=P2.H.mass Y)).sub
  (tendsto_map'_iff.mp (lim_rank G.ω s)))
 rw [dirDist_eq_zero.mpr le,zero_mul] at t
 rw [← dirDist_eq_zero]
 refine tendsto_nhds_unique (G.lim_runoff ..) (t.congr' (Eventually.of_forall fun _ => ?_))
 dsimp only [Function.comp_apply]
 rw [runoff_box _ (hu _) (hv _) (hp _) (hs _),div_mul_eq_mul_div]
def excess (b:ℝ) (u v:ℝ → Cut X):=
 meanDir G.ω u v*b-dirDist (G.bar b u) (G.bar b v)
omit [H.Good A] in
lemma lim_excess (hb:0≤b) (u v:ℝ → Cut X):
  Tendsto (fun i:ℝ×Chair => (i.2.slice A b).excess (u i.1) (v i.1)/i.2.σ)
   G.ultra.toFilter (𝓝 (G.excess b u v)):=by
 refine (((tendsto_map'_iff.mp (lim_dir G.ω u v)).mul_const b).sub (G.dir_bar ..)).congr'
  (Eventually.of_forall fun i => ?_)
 dsimp only [Function.comp_apply]
 rw [Depth.excess,sub_div,Chair.slice_cost _ _ hb, ← mul_assoc,
  mul_div_cancel_right₀ _ i.2.σ_pos.ne']
lemma excess_nonneg (hb:0≤b) (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)):
  0≤G.excess b u v:=
 ge_of_tendsto' (G.lim_excess hb ..) fun i =>
  div_nonneg (Depth.excess_nonneg _ (hu _) (hv _)) i.2.σ_pos.le
lemma excess_mono {d} (hd:0≤d) (h:d≤b)
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)):
  G.excess d u v≤G.excess b u v:=
 le_of_tendsto_of_tendsto' (G.lim_excess hd ..) (G.lim_excess (hd.trans h) ..) fun i =>
  div_le_div_of_nonneg_right (Depth.excess_mono (i.2.slice_mono A h) (hu _) (hv _)) i.2.σ_pos.le
lemma dir_bar_le_of_tendsto (hb:0≤b)
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n)) {r:ℝ}
  (h:Tendsto (fun n => dirDist (u n) (v n)) G.ω.toFilter (𝓝 r)):
  dirDist (G.bar b u) (G.bar b v)≤b*r:=by
 rw [mul_comm,tendsto_nhds_unique h (lim_dir ..)]
 exact sub_nonneg.mp (G.excess_nonneg hb hu hv)
lemma dist_bar_le (hb:0≤b)
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  {r:ℝ} (h : ∀ n,dist (u n) (v n)≤r):
  dist (G.bar b u) (G.bar b v)≤b*r:=by
 rw [dist_eq_dirDist_add]
 refine (add_le_add (G.dir_bar_le_of_tendsto hb hu hv (lim_dir ..))
  (G.dir_bar_le_of_tendsto hb hv hu (lim_dir ..))).trans ?_
 rw [← mul_add]
 exact mul_le_mul_of_nonneg_left (le_of_tendsto' ((lim_dir ..).add (lim_dir ..))
  (fun n => (dist_eq_dirDist_add ..).symm.trans_le (h n))) hb
lemma bar_eq_of_tendsto (b)
  (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (h:Tendsto (fun n => dist (u n) (v n)) G.ω.toFilter (𝓝 0))
  (hb:0≤b):
  G.bar b u=G.bar b v:=by
 rw [← dist_le_zero,dist_eq_dirDist_add]
 refine (add_le_add (G.dir_bar_le_of_tendsto hb hu hv (lim_dir ..))
  (G.dir_bar_le_of_tendsto hb hv hu (lim_dir ..))).trans ?_
 rw [← mul_add,tendsto_nhds_unique ((lim_dir G.ω u v).add (lim_dir G.ω v u))
  (h.congr' (Eventually.of_forall fun _ => dist_eq_dirDist_add ..)),mul_zero]
lemma bar_inf_of_excess (hb:0≤b) (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (hex:G.excess b u v=0):
  G.bar b (fun n => u n⊓v n)=G.bar b u⊓G.bar b v:=by
 have hi : ∀ n,Visible (u n⊓v n):=fun _ => (hu _).inf (hv _)
 refine le_antisymm (le_inf (G.bar_mono b hi hu (fun _ => inf_le_left))
  (G.bar_mono b hi hv (fun _ => inf_le_right))) ?_
 simp only [bar, ← lift_inf, ← dirDist_eq_zero]
 rw [← hex]
 exact tendsto_nhds_unique (G.dir_lift ..)
  ((G.lim_excess hb u v).congr' (Eventually.of_forall fun _ =>
   congrArg (· / _) (Depth.excess_inf _ (hu _) (hv _))))
lemma bar_sup_of_excess (hb:0≤b) (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (hex:G.excess b u v=0):
  G.bar b (fun n => u n⊔v n)=G.bar b u⊔G.bar b v:=by
 have hi : ∀ n,Visible (u n⊔v n):=fun _ => (hu _).sup (hv _)
 refine le_antisymm ?_ (sup_le (G.bar_mono b hu hi (fun _ => le_sup_left))
  (G.bar_mono b hv hi (fun _ => le_sup_right)))
 simp only [bar, ← lift_sup, ← dirDist_eq_zero]
 rw [← hex]
 exact tendsto_nhds_unique (G.dir_lift ..)
  ((G.lim_excess hb u v).congr' (Eventually.of_forall fun _ =>
   congrArg (· / _) (Depth.excess_sup _ (hu _) (hv _))))
end Germ
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Set Film SharedCat H
namespace Tape.K10.Far
open MeasureTheory
lemma sectors_chebotarev (C:TimeCell):
  Tendsto (fun n => ∑ s∈C.sectors n,s.σ) atTop (𝓝 C.mass):=by
 exact Air.sectors_chebotarev C
lemma exists_germ (θ:TimeAxis) (ω:Ultrafilter ℝ) (hω:ω.toFilter≤atTop):
  ∃ G:Germ,G.θ=θ∧G.ω=ω:=by
 exact Air.exists_germ θ ω hω
lemma mean_ge (C:TimeCell) (ω:Ultrafilter ℝ) (hω:ω.toFilter≤atTop)
  (f:ℝ×Chair → ℝ) (hf : ∃ K, ∀ i, |f i| ≤ K)
  (z:TimeAxis → ℝ) (hz:IntegrableOn z C.set)
  (h : ∀ G:Germ,G.ω=ω → G.θ∈C.set →
   ∃ x,Tendsto f G.ultra.toFilter (𝓝 x)∧z G.θ≤x)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in ω.toFilter,
   (∫ x in C.set,z x)≤(∑ s∈C.sectors n,s.σ*f (n,s))+ε:=by
 exact Air.mean_ge C ω hω f hf z hz h hε
end Tape.K10.Far
end CurveBSD.BSD.P2
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Filter MeasureTheory
open scoped Topology
namespace BSD.P2.Tape
open H SharedCat
variable {A:Arith}
variable {d:Depth A}
def muted (T:Tape A) (d:Depth A) (w:ℝ) (p:Profile):
  Subobject (d.red (T.obj w)):=
 Subobject.pull (d.redMap (T.eval w p)) ⊥
variable {T:Tape A} {p q:Profile} {w v:ℝ}
lemma muted_pull:
  T.muted d w p =
   (kernelSubobject (d.redMap (T.toSlot w p))).pull (d.redMap (faceπ _)):=by
 rw [muted,eval,d.redMap_comp,Subobject.pull_comp,Subobject.pull_bot]
private lemma spec (T:Tape A) (p:Profile) (d:Depth A) (w):
  d.spec (T.kernel w p)=Subobject.pull (d.redMap (faceπ (T.kernel w p))) ⊥:=by
 rw [Subobject.pull_bot,d.redMap_kernel_epi,faceπ,Subobject.kernel_proj]
 rfl
lemma spec_le_muted (T:Tape A) (d:Depth A) (w p):
  d.spec (T.kernel w p)≤T.muted d w p:=by
 rw [spec,muted_pull]
 exact Subobject.pull_mono _ bot_le
lemma muted_eq_spec (h:IsIso (d.redMap (T.toSlot w p))):
  T.muted d w p=d.spec (T.kernel w p):=by
 rw [muted_pull,Subobject.kernel_eq_bot_iff.mpr inferInstance, ← spec]
lemma dist_muted_spec:
  dist (T.muted d w p) (d.spec (T.kernel w p)) =
   deg (Limits.kernel (d.redMap (T.toSlot w p))):=by
 rw [muted_pull,spec,(Torsion.isometry_pull _).dist_eq]
 rw [dist_bot_eq_size]
 exact deg_iso (kernelSubobjectIso _)
variable [Shifts A] [H.Good A] [T.Good]
lemma Echo.muted_anti (hp:T.Echo p) (hq:T.Echo q) (le:q ≤ᵐ[volume] p):
  T.muted d w p≤T.muted d w q:=by
 rw [muted,muted, ← hp.eval_restrict hq le,d.redMap_comp,Subobject.pull_comp]
 exact Subobject.pull_mono _ bot_le
lemma Echo.muted_congr (hp:T.Echo p) (hq:T.Echo q) (eq:p =ᵐ[volume] q):
  T.muted d w p=T.muted d w q:=
 le_antisymm (hp.muted_anti hq eq.ge) (hq.muted_anti hp eq.le)
lemma Echo.sum_dist_muted (hp:T.Echo p) (hw:p.mu≤w)
  {ι:Type*} {s:Finset ι} {D:ι → Depth A}
  (dis:(s:Set ι).Pairwise (fun i j => (D i).Coprm (D j))):
  ∑ i∈s,dist (T.muted (D i) w p) ((D i).spec (T.kernel w p)) ≤
   deg (T.slot w p):=by
 have:=hp.iso_generic_toSlot hw
 have:=(hp.rational w).bundle_face
 simp only [dist_muted_spec]
 apply (Depth.sum_isogeny_loss _ dis).trans
 exact sub_le_self _ (by rw [deg_face]; exact neg_nonneg.mpr (cutDeg_nonpos _))
lemma Spoken.pull_radix_muted (hp:T.Spoken p) (r) (h:w≤v)
  (off : ∀ D,d.Coprm (A.shiftP r D)):
  (T.muted d v p).pull (d.redMap (T.radix r w v))=T.muted d w p:=by
 have:=hp.iso_red_slotRadix r h off
 rw [muted,muted, ← Subobject.pull_comp, ← d.redMap_comp, ← hp.eval_slotRadix r h,
  d.redMap_comp,Subobject.pull_comp,Subobject.pull_bot (d.redMap (T.slotRadix ..)),
  Subobject.kernel_eq_bot_iff.mpr inferInstance]
lemma Spoken.dist_muted_le (hp:T.Spoken p) (hq:T.Echo q) (le:q ≤ᵐ[volume] p) (d w):
  dist (T.muted d w p) (T.muted d w q)≤(p.mu-q.mu)*d.cost:=by
 have:=hp.epi_slotRestrict hq le w
 rw [muted,muted, ← hp.eval_restrict hq le,d.redMap_comp,Subobject.pull_comp]
 apply (Torsion.dist_pull_le ..).trans
 rw [Subobject.pull_bot,dist_bot_eq_size',size_eq_subdeg,subdeg,
  deg_iso (kernelSubobjectIso _),deg_kernel,
  Subobject.image_eq_top_iff.mpr inferInstance,subdeg_top,d.deg_red,d.deg_red,
  hp.mass_slot,hq.mass_slot,sub_mul]
end BSD.P2.Tape
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD.BSD.P2
open CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H MeasureTheory
open Tape.K10.Far
namespace Tape.K10.Far
namespace Germ
variable (G:Germ)
lemma in_window : ∃ C:TimeCell, ∀ᶠ i in G.ultra.toFilter,i.2∈C.sectors i.1:=by
 let F:=Classical.ofNonempty (α:=Level)
 obtain ⟨a,ha⟩:=exists_lt G.θ.t
 obtain ⟨b,hb⟩:=exists_gt G.θ.t
 let C:TimeCell:=⟨F,F.res G.θ.g,a,b,ha.trans hb⟩
 refine ⟨C, ?_⟩
 have hC:C.set∈𝓝 G.θ:=inter_mem
  (Filter.mem_map.mp (TimeType.continuous_t.tendsto G.θ (Ico_mem_nhds ha hb)))
  (Filter.mem_map.mp ((F.continuous_res.comp TimeType.continuous_g).tendsto G.θ
   (show {F.res G.θ.g}∈𝓝 (F.res G.θ.g) by simp)))
 filter_upwards [G.tendsto.eventually (eventually_mem_set.mpr hC)] with i hi
 exact (C.mem_sectors ..).mpr hi
lemma tendsto_cofinite:Tendsto Prod.snd G.ultra.toFilter cofinite:=by
 obtain ⟨C,hC⟩:=G.in_window
 apply tendsto_def.2
 intro B h
 filter_upwards [hC,G.high.eventually (C.sectors_eventually (eventually_mem_set.mpr h))]
  with i hi h'
 exact h' i.2 hi
lemma vanish {f:ℝ×Chair → ℝ} (hf : ∀ i,0≤f i)
  (h : ∀ C:TimeCell,Tendsto (fun n => ∑ s∈C.sectors n,f (n,s)) atTop (𝓝 0)):
  Tendsto (fun i => f i/i.2.σ) G.ultra.toFilter (𝓝 0):=by
 obtain ⟨C,hC⟩:=G.in_window
 apply tendsto_order.2
 refine ⟨fun _ hr => Eventually.of_forall (fun _ => hr.trans_le
  (div_nonneg (hf _) (Chair.σ_pos _).le)), ?_⟩
 intro ε hε
 let B (n):=(C.sectors n).filter (fun s => ε*s.σ≤f (n,s))
 have t:Tendsto (fun n => ∑ s∈B n,s.σ) atTop (𝓝 0):=by
  have hd:=(h C).div_const ε
  rw [zero_div] at hd
  refine squeeze_zero (fun _ => Finset.sum_nonneg fun s _ => s.σ_pos.le)
   (fun n => ?_) hd
  rw [le_div_iff₀' hε,Finset.mul_sum]
  exact (Finset.sum_le_sum (fun _ hs => (Finset.mem_filter.mp hs).2)).trans
   (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..)
    (fun _ _ _ => hf _))
 filter_upwards [hC,G.avoid B (t.mono_left G.ω_top)] with i hi hj
 exact (div_lt_iff₀ i.2.σ_pos).mpr (lt_of_not_ge fun bad =>
  hj (Finset.mem_filter.mpr ⟨hi,bad⟩))
variable {A:Arith} [Shifts A] [H.Good A] {X:A.C}
variable {b:ℝ}
section
variable [Bundle X] {U V:Cut X}
private lemma excess_rat (hb:0≤b) (hu:Rational U) (hv:Rational V):
  G.excess b (fun _ => U) (fun _ => V)=0:=by
 refine tendsto_nhds_unique (G.lim_excess hb ..) (G.vanish (f:=fun i => (i.2.slice A b).excess U V)
  (fun _ => Depth.excess_nonneg _ hu.visible hv.visible) (fun C => ?_))
 refine C.sectors_sum_vanish (f:=fun s => (s.slice A b).excess U V) (summable_of_sum_le
  (c:=cutDeg (U⊔V)+cutDeg (U⊓V)-cutDeg U-cutDeg V)
  (fun _ => Depth.excess_nonneg _ hu.visible hv.visible) (fun s => ?_))
 rw [← Depth.excess_sum hu.visible hv.visible]
 · exact Depth.excess_le _ hu hv
 · exact fun _ _ _ _ h => Chair.slice_coprm A h _ _
lemma lim_bar_const (hb:0≤b) (hu:Visible U) {ι:Type*} {l:Filter ι} {u:ι → Cut X}
  (hv : ∀ i,Visible (u i)) (h:Tendsto u l (𝓝 U)):
  Tendsto (fun i => G.bar b (fun _ => u i)) l (𝓝 (G.bar b (fun _ => U))):=by
 rw [tendsto_iff_dist_tendsto_zero]
 have t:=(tendsto_iff_dist_tendsto_zero.mp h).const_mul b
 rw [mul_zero] at t
 exact squeeze_zero (fun _ => dist_nonneg)
  (fun _ => G.dist_bar_le hb (fun _ => hv _) (fun _ => hu) (fun _ => le_rfl)) t
omit [H.Good A] in
lemma excess_const_eq (U V:Cut X) (b):
  G.excess b (fun _ => U) (fun _ => V)=b*dirDist U V -
   dirDist (G.bar b (fun _ => U)) (G.bar b (fun _ => V)):=by
 rw [excess,tendsto_nhds_unique (lim_dir ..) tendsto_const_nhds,mul_comm]
lemma excess_fixed (hb:0≤b) (hu:Visible U) (hv:Visible V):
  G.excess b (fun _ => U) (fun _ => V)=0:=by
 obtain ⟨u,ru,tu⟩:=hu.approx
 obtain ⟨v,rv,tv⟩:=hv.approx
 rw [excess_const_eq]
 refine tendsto_nhds_unique
  (((binary_tendsto dirDist continuous_dirDist tu tv).const_mul b).sub
   (binary_tendsto dirDist continuous_dirDist
    (G.lim_bar_const hb hu (fun _ => (ru _).visible) tu)
    (G.lim_bar_const hb hv (fun _ => (rv _).visible) tv)))
  (tendsto_const_nhds.congr' (Eventually.of_forall fun i =>
   (G.excess_rat hb (ru i) (rv i)).symm.trans (G.excess_const_eq ..)))
lemma dir_bar_const (hb:0≤b) (hu:Visible U) (hv:Visible V):
  dirDist (G.bar b (fun _ => U)) (G.bar b (fun _ => V))=b*dirDist U V:=
 (sub_eq_zero.mp ((G.excess_const_eq ..).symm.trans (G.excess_fixed hb hu hv))).symm
lemma bar_const_inf (hb:0≤b) (hu:Visible U) (hv:Visible V):
  G.bar b (fun _ => U⊓V)=G.bar b (fun _ => U)⊓G.bar b (fun _ => V):=
 G.bar_inf_of_excess hb (fun _ => hu) (fun _ => hv) (G.excess_fixed hb hu hv)
lemma bar_const_sup (hb:0≤b) (hu:Visible U) (hv:Visible V):
  G.bar b (fun _ => U⊔V)=G.bar b (fun _ => U)⊔G.bar b (fun _ => V):=
 G.bar_sup_of_excess hb (fun _ => hu) (fun _ => hv) (G.excess_fixed hb hu hv)
end
variable [Neutral X] {u v:ℝ → Cut X}
lemma excess_free (hb:0≤b) (hu:Free u) (hv:Free v):
  G.excess b u v=0:=by
 refine tendsto_nhds_unique (G.lim_excess hb ..) (G.vanish
  (fun _ => Depth.excess_nonneg _ (hu.rat _).visible (hv.rat _).visible)
  (fun C => ?_))
 have t:=(((tendsto_const_nhds (x:=(0:ℝ)))).sub hu.cheap).sub hv.cheap
 rw [sub_zero,sub_zero] at t
 refine squeeze_zero (fun _ => Finset.sum_nonneg fun _ _ =>
  Depth.excess_nonneg _ (hu.rat _).visible (hv.rat _).visible) (fun n => ?_) t
 simp only
 rw [← Depth.excess_sum (hu.rat _).visible (hv.rat _).visible (C.slice_pairwise A b n)]
 exact (Depth.excess_le _ (hu.rat _) (hv.rat _)).trans (sub_le_sub
  (sub_le_sub (add_nonpos (cutDeg_nonpos _) (cutDeg_nonpos _)) le_rfl) le_rfl)
lemma excess_cheap (hb:0≤b) (hu:Cheap u) (hv:Cheap v):
  G.excess b u v=0:=by
 obtain ⟨x,hx,tx⟩:=hu.approx
 obtain ⟨y,hy,ty⟩:=hv.approx
 have X:=tx.mono_left G.ω_top
 have Y:=ty.mono_left G.ω_top
 refine le_antisymm (le_trans ?_ (G.excess_free hb hx hy).le)
  (G.excess_nonneg hb hu.visible hv.visible)
 rw [excess,excess,G.bar_eq_of_tendsto b hu.visible hx.toCheap.visible X hb,
  G.bar_eq_of_tendsto b hv.visible hy.toCheap.visible Y hb]
 refine sub_le_sub (mul_le_mul_of_nonneg_right ?_ hb) le_rfl
 have t:=X.add ((lim_dir G.ω x y).add Y)
 rw [zero_add,add_zero] at t
 exact le_of_tendsto_of_tendsto' (lim_dir ..) t fun _ =>
  (dirDist_triangle ..).trans (add_le_add (dirDist_le_dist ..)
   ((dirDist_triangle ..).trans (add_le_add le_rfl
    ((dirDist_le_dist ..).trans_eq (dist_comm ..)))))
lemma bar_cheap_inf (hb:0≤b) (hu:Cheap u) (hv:Cheap v):
  G.bar b (fun n => u n⊓v n)=G.bar b u⊓G.bar b v:=
 G.bar_inf_of_excess hb hu.visible hv.visible (G.excess_cheap hb hu hv)
lemma bar_cheap_sup (hb:0≤b) (hu:Cheap u) (hv:Cheap v):
  G.bar b (fun n => u n⊔v n)=G.bar b u⊔G.bar b v:=
 G.bar_sup_of_excess hb hu.visible hv.visible (G.excess_cheap hb hu hv)
end Germ
lemma mean_net (C:TimeCell) (ω:Ultrafilter ℝ) (hω:ω.toFilter≤atTop)
  (f:ℝ×Chair → ℝ) (hf : ∃ K, ∀ i, |f i| ≤ K * i.2.σ)
  (z:TimeAxis → ℝ) (hz:IntegrableOn z C.set)
  (h : ∀ G:Germ,G.ω=ω → G.θ∈C.set →
   ∃ x,Tendsto (fun i => f i/i.2.σ) G.ultra.toFilter (𝓝 x)∧z G.θ≤x)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in ω.toFilter,(∫ x in C.set,z x)≤(∑ s∈C.sectors n,f (n,s))+ε:=by
 obtain ⟨K,hK⟩:=hf
 refine (mean_ge C ω hω (fun i => f i/i.2.σ) ⟨K,?_⟩ z hz h hε).mono ?_
 · intro i
   rw [abs_div,abs_of_pos i.2.σ_pos,div_le_iff₀ i.2.σ_pos]
   exact hK i
 · intro n e
   exact e.trans_eq (congrArg (· + ε) (Finset.sum_congr rfl fun s _ =>
    mul_div_cancel₀ _ s.σ_pos.ne'))
end Tape.K10.Far
variable {A:Arith} [Shifts A] [H.Good A] {X:A.C} [Bundle X]
variable {b:ℝ}
namespace Film.Stripe
variable {F:Level} (W:Stripe F)
lemma tendsto_cost (A:Arith) [Shifts A] (hb:0≤b):
  Tendsto (fun n => (W.depth A b n).cost) atTop (𝓝 (b*W.κ)):=by
 simp only [depth,TimeCell.depth,Depth.cost_sum,Chair.slice_cost _ _ hb, ← Finset.mul_sum]
 exact (sectors_chebotarev _).const_mul _
variable {u v:ℝ → Cut X} {r ε:ℝ}
private lemma signed (hb:0≤b) (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (m : ℝ) (h : ∀ G : Germ, G.θ ∈ W.set → r ≤ m * dirDist (G.bar b u) (G.bar b v)) (hε : 0 < ε) :
  ∀ᶠ n in atTop, W.κ * r ≤ m * (W.depth A b n).fee (u n) (v n) + ε := by
 have hf (i:ℝ×Chair) : |m*(i.2.slice A b).fee (u i.1) (v i.1)| ≤
   (|m| * (size (⊤:Cut X)*b))*i.2.σ:=by
  rw [abs_mul,mul_assoc,mul_assoc (size (⊤:Cut X)), ← Chair.slice_cost _ A hb]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [Depth.fee,abs_of_nonneg (show 0≤_ from dirDist_nonneg ..)]
  exact (Depth.fee_le _ (hu _) (hv _)).trans (mul_le_mul_of_nonneg_right
   ((dirDist_le_size ..).trans (size_mono le_top)) (Depth.cost_nonneg _))
 apply mem_iff_ultrafilter.mpr
 intro ω hω
 refine (mean_net W.cell ω hω
  (fun i => m*(i.2.slice A b).fee (u i.1) (v i.1)) ⟨_,hf⟩ (fun _ => r)
  (integrableOn_const W.cell.measure_lt_top.ne)
  (fun G _ hg => ⟨_,?_,h G hg⟩) hε).mono ?_
 · simpa only [mul_div_assoc] using (G.dir_bar b u v).const_mul m
 · intro n e
   rw [setIntegral_const,W.cell.volumeReal_set] at e
   rw [depth,TimeCell.depth,Depth.fee_sum (hu _) (hv _) (W.cell.slice_pairwise A b n),
    Finset.mul_sum]
   exact e
lemma mean_fee_ge (hb:0≤b) (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (h : ∀ G:Germ,G.θ∈W.set → r≤dirDist (G.bar b u) (G.bar b v)) (hε:0<ε):
  ∀ᶠ n in atTop,W.κ*r≤(W.depth A b n).fee (u n) (v n)+ε:=by
 simpa only [one_mul] using W.signed hb hu hv (r:=r) 1 (by simpa) hε
lemma mean_fee_le (hb:0≤b) (hu : ∀ n,Visible (u n)) (hv : ∀ n,Visible (v n))
  (h : ∀ G:Germ,G.θ∈W.set → dirDist (G.bar b u) (G.bar b v)≤r) (hε:0<ε):
  ∀ᶠ n in atTop,(W.depth A b n).fee (u n) (v n)≤W.κ*r+ε:=by
 filter_upwards [W.signed hb hu hv (r := -r) (-1) (by simpa) hε] with n hn
 linarith only [hn]
lemma fee_const (hb:0≤b) {U V:Cut X} (hu:Visible U) (hv:Visible V):
  Tendsto (fun n => (W.depth A b n).fee U V) atTop (𝓝 (W.κ*(b*dirDist U V))):=by
 apply Metric.tendsto_nhds.mpr
 intro ε hε
 filter_upwards [
  W.mean_fee_ge hb (fun _ => hu) (fun _ => hv) (fun G _ => (G.dir_bar_const hb hu hv).ge)
   (half_pos hε),
  W.mean_fee_le hb (fun _ => hu) (fun _ => hv) (fun G _ => (G.dir_bar_const hb hu hv).le)
   (half_pos hε)] with n l u
 rw [Real.dist_eq,abs_lt]
 constructor <;> linarith only [l,u,hε]
end Film.Stripe
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P2.Wild
open MeasureTheory ProbabilityTheory Set
open scoped Pointwise
abbrev Sample:=ℕ → Bool
structure Casting where
 P:Measure Sample
 prob:IsProbabilityMeasure P
 e (F:Level) (w:Place F):Sample → ℝ
 xi (F:Level):Kernel Sample F.Time
 e_nonneg (F w ω):0≤e F w ω
 e_measurable (F w):Measurable (e F w)
 e_integrable (F w):Integrable (e F w) P
 e_mean (F w) : ∫ ω,e F w ω ∂P=F.mass w
 e_disjoint {F v w} (h:v≠w) (ω):e F v ω⊓e F w ω=0
 e_below {F L:Level} (h:F≤L) (w:Place F) (ω):
  e F w ω = ∑ᶠ v∈{v | Level.below h v=w},e L v ω
 xi_finite {F} (ω) {I:Set F.Time}:Good I → xi F ω I<⊤
 xi_one (F ω):xi F ω {1}=0
 mean (F):xi F ∘ₘ P=gammaTotal F
noncomputable instance projection1797L33p1:BsdAux.TypeOf (@Casting.prob) := @Casting.prob
namespace Casting
variable (C:Casting)
def event (F:Level) (w:Place F):Set Sample:={ω | 0<C.e F w ω}
def OnLine (F:Level) (w:Place F) (ω:Sample) (a:ℝ):Prop:=
 (C.xi F ω).restrict {x | x.g=1} =
  ENNReal.ofReal a•(gamma F w).restrict {x | x.g=1}
def Literal:Prop:=
 ∀ F:Level, ∀ᵐ ω ∂C.P,
  C.xi F ω=Measure.sum fun w => ENNReal.ofReal (C.e F w ω)•gamma F w
def Grouped {F L:Level} (h:F≤L) (J:Set L.Time):Prop:=
 ∀ k,Level.restr h k=1 → ∀ x∈J,(⟨x.t,k*x.g*k⁻¹⟩:L.Time)∈J
structure Law:Prop where
 project {F L:Level} (h:F≤L):
  ∀ᵐ ω ∂C.P, ∀ I,MeasurableSet I → 1∉I →
   C.xi L ω ((Level.restrTime h) ⁻¹' I)=C.xi F ω I
 support (F:Level) (w:Place F):
  ∀ᵐ ω ∂C.P,ω∈C.event F w → ∀ᵐ x ∂(C.xi F ω),x.g•w=w
 inversion (F:Level):
  ∀ᵐ ω ∂C.P,(C.xi F ω).map (·⁻¹) =
   (C.xi F ω).withDensity fun x => ENNReal.ofReal x⁻¹.R
 compose {F:Level} (I J:Set F.Time) (r:ℝ):
  Good I → Good J → Good (I*J) → Disjoint I (I*J) →
  0<r → (∀ x∈I,r≤x.R) →
  ∀ᵐ ω ∂C.P,
   min ((C.xi F ω).real I) (r*(C.xi F ω).real J)≤(C.xi F ω).real (I*J)
 pressure (F:Level) (w:Place F) (c:Sample → ℝ):
  0≤c → Measurable c → Integrable c C.P →
  (∀ᵐ ω ∂C.P,ω∈C.event F w → C.OnLine F w ω (c ω)) →
  ∀ᵐ ω ∂C.P,C.e F w ω≤c ω
 pressure_zero {F L:Level} (h:F≤L) (v:FPlace F) (J:Set L.Time) (s:Set Sample):
  let w:=Place.finite v
  Good J → (∀ x∈J,x.t=0) → Grouped h J → MeasurableSet s →
  (∀ᵐ ω ∂C.P,ω∈s → C.OnLine F w ω (C.e F w ω)) →
  ∀ᵐ ω ∂C.P,ω∈s →
   (C.xi L ω).real J≤(gammaTotal L).real J/F.mass w*C.e F w ω
end Casting
structure Scores (E:Type*) [CostSpace E] where
 D (F:Level):Lp ℝ 1 (gammaTotal F) →L[ℝ] E
 coin (F:Level) (w:Place F):E
 D_mono (F):Monotone (D F)
 D_cost (F f):cost (D F f) = ∫ x,f x ∂gammaTotal F
 coin_nonneg (F w):0≤coin F w
 coin_cost (F w):cost (coin F w)=F.mass w
 coin_disjoint {F v w} (h:v≠w):coin F v⊓coin F w=0
 coin_below {F L:Level} (h:F≤L) (w:Place F):
  coin F w = ∑ᶠ v∈{v | Level.below h v=w},coin L v
namespace Casting
variable (C:Casting)
lemma measurable_event (F w):MeasurableSet (C.event F w):=
 measurableSet_lt measurable_const (C.e_measurable F w)
lemma lintegral_xi (F) {I:Set F.Time} (hI:MeasurableSet I):
  ∫⁻ ω,C.xi F ω I ∂C.P=gammaTotal F I:=by
 rw [← C.mean F]
 exact (Measure.bind_apply hI (C.xi F).aemeasurable).symm
variable {F:Level} {g:F.Time → ℝ}
lemma integrable_xi (hg:Integrable g (gammaTotal F)):
  Integrable (fun ω => ∫ x,g x ∂C.xi F ω) C.P:=by
 rw [← C.mean F,Measure.comp_eq_comp_const_apply] at hg
 exact hg.integral_comp
lemma integral_xi (hg:Integrable g (gammaTotal F)):
  ∫ ω, ∫ x,g x ∂C.xi F ω ∂C.P = ∫ x,g x ∂gammaTotal F:=by
 rw [← C.mean F,Measure.comp_eq_comp_const_apply] at hg ⊢
 exact (Kernel.integral_comp hg).symm
end Casting
variable {E:Type*} [CostSpace E]
structure Record (S:Scores E) (C:Casting) where
 read:Lp ℝ 1 C.P →ₗᵢ[ℝ] E
 read_pos (f):read f⁺ = (read f)⁺
 read_cost (f):cost (read f) = ∫ ω,f ω ∂C.P
 read_e (F w):read ((C.e_integrable F w).toL1 _)=S.coin F w
 read_xi {F:Level} {g:F.Time → ℝ} (hg:Integrable g (gammaTotal F)):
  read ((C.integrable_xi hg).toL1 _)=S.D F (hg.toL1 _)
namespace Record
variable {S:Scores E} {C:Casting} (R:Record S C)
lemma read_nonneg_iff {f}:0≤R.read f ↔ 0≤f:=by
 rw [← posPart_eq_self, ← R.read_pos,R.read.injective.eq_iff,posPart_eq_self]
lemma read_le_iff {f g}:R.read f≤R.read g ↔ f≤g:=by
 rw [← sub_nonneg, ← map_sub,read_nonneg_iff,sub_nonneg]
lemma read_inf (f g):R.read (f⊓g)=R.read f⊓R.read g:=by
 rw [inf_eq_sub_posPart_sub,map_sub,R.read_pos,map_sub,inf_eq_sub_posPart_sub (R.read f)]
end Record
end CurveBSD.BSD.P2.Wild
end
namespace CurveBSD.BSD.H2
variable (F:Type) [Field F] [NumberField F] [BSD.Places F]
noncomputable abbrev places:H2.Places:=
 ⟨FPlace F,H.wf,H.wf_pos⟩
end CurveBSD.BSD.H2
noncomputable section
section
namespace CurveBSD.BSD.P2
namespace Count.Proof
open scoped LocalIntAlgebra
variable (F:Level) (v:FPlace F) (m:ℕ)
private lemma coordinateIso:
  Nonempty (LocalInt v.Completion ≃+ (Fin v.localDegree → ℤ_[v.p])):=
 ⟨(Module.finBasisOfFinrankEq (LocalInt ℚ_[v.p]) (LocalInt v.Completion)
  (LocalInt.finrank ..)).equivFun.toAddEquiv⟩
private lemma tail_iff (x:LocalInt v.Completion):
  x∈tail F v m ↔ ∃ y,x=(v.p.val^m)•y:=by
 simp only [nsmul_eq_mul, ← dvd_def,LocalInt.dvd_iff]
 rw [← LocalInt.norm_coe (x:=((v.p.val^m:ℕ):LocalInt v.Completion))]
 change _ ↔ _ ≤ ‖algebraMap (LocalInt v.Completion) v.Completion (v.p.val^m:ℕ)‖
 rw [map_natCast,Nat.cast_pow,norm_pow, ← map_natCast (algebraMap ℚ_[v.p] v.Completion),
   norm_algebraMap',Padic.norm_p]
 rfl
lemma residue_equiv:
  Nonempty (residue F v m ≃+ (Fin v.localDegree → ZMod (v.p.val^m))):=by
 obtain ⟨e⟩:=coordinateIso F v
 let f:=(AddMonoidHom.piMap (fun _ => (PadicInt.toZModPow m).toAddMonoidHom)).comp e.toAddMonoidHom
 have hf:Function.Surjective f:=by
  intro x
  refine ⟨e.symm fun i => (x i).val, ?_⟩
  funext i
  change PadicInt.toZModPow m (e (e.symm _) i)=_
  rw [AddEquiv.apply_symm_apply,map_natCast,ZMod.natCast_zmod_val]
 suffices tail F v m=f.ker by
  unfold residue
  rw [this]
  exact ⟨QuotientAddGroup.quotientKerEquivOfSurjective f hf⟩
 ext x
 rw [tail_iff,AddMonoidHom.mem_ker]
 constructor
 · rintro ⟨y,rfl⟩
   rw [map_nsmul]
   ext; simp [nsmul_eq_mul]
 · intro h
   have hi (i):((v.p.val^m:ℕ):ℤ_[v.p])∣e x i:=by
    rw [Nat.cast_pow, ← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow]
    exact congrFun h i
   choose y hy using hi
   refine ⟨e.symm y,e.injective ?_⟩
   rw [map_nsmul,AddEquiv.apply_symm_apply]
   funext i
   simpa only [Pi.smul_apply,nsmul_eq_mul] using hy i
end CurveBSD.BSD.P2.Count.Proof
end
namespace CurveBSD.BSD.P2.Score
open SharedCat MeasureTheory Set
variable {L:Type*} [CompleteLattice L]
namespace IsFlatSet
variable {s:Set L}
lemma const (h:IsFlatSet s) (a:ℝ):RunsIn s (Score.const a):=by
 intro t
 rw [level_const]
 split
 · exact h.top_mem
 · exact h.bot_mem
lemma zero (h:IsFlatSet s):RunsIn s 0:=h.const 0
lemma scale (h:IsFlatSet s) {f:Score L} (hf:RunsIn s f) (a:ℝ):
  RunsIn s (f.scale a):=by
 rcases le_or_gt a 0 with h'|h'
 · rw [scale_of_nonpos _ h']
   exact h.zero
 · intro t
   rw [level_scale _ h']
   exact hf _
variable [MetricSpace L] [LengthLattice L]
lemma closure (h:IsFlatSet s):IsFlatSet (closure s) where
 top_mem:=subset_closure h.top_mem
 bot_mem:=subset_closure h.bot_mem
 inf_mem hx hy:=by
  obtain ⟨_,hx,tx⟩:=mem_closure_iff_seq_limit.mp hx
  obtain ⟨_,hy,ty⟩:=mem_closure_iff_seq_limit.mp hy
  exact mem_closure_iff_seq_limit.mpr ⟨_,fun n => h.inf_mem (hx n) (hy n),tx.inf_nhds ty⟩
 sup_mem hx hy:=by
  obtain ⟨_,hx,tx⟩:=mem_closure_iff_seq_limit.mp hx
  obtain ⟨_,hy,ty⟩:=mem_closure_iff_seq_limit.mp hy
  exact mem_closure_iff_seq_limit.mpr ⟨_,fun n => h.sup_mem (hx n) (hy n),tx.sup_nhds ty⟩
 dist hx hy hz:=by
  obtain ⟨_,hx,tx⟩:=mem_closure_iff_seq_limit.mp hx
  obtain ⟨_,hy,ty⟩:=mem_closure_iff_seq_limit.mp hy
  obtain ⟨_,hz,tz⟩:=mem_closure_iff_seq_limit.mp hz
  exact tendsto_nhds_unique_of_eventuallyEq (tx.inf_nhds (ty.sup_nhds tz))
   ((tx.inf_nhds ty).sup_nhds (tx.inf_nhds tz))
   (.of_forall fun n => h.dist (hx n) (hy n) (hz n))
variable [CompleteSpace L]
lemma iInf_mem (h:IsFlatSet s) (hc:IsClosed s)
  {ι:Sort*} {x:ι → L} (hx : ∀ i,x i∈s):
  (⨅ i,x i)∈s:=by
 classical
 have e:(⨅ i,x i) = ⨅ i:PLift ι,x i.down:=
  le_antisymm (le_iInf fun i => iInf_le x i.down)
   (le_iInf fun i => iInf_le (fun i:PLift ι => x i.down) ⟨i⟩)
 rw [e]
 refine hc.mem_of_tendsto (tendsto_finset_inf _) (.of_forall fun t => ?_)
 induction t using Finset.induction_on with
 | empty => simpa using h.top_mem
 | @insert i t _ ih => simpa using h.inf_mem (hx i.down) ih
lemma add (h:IsFlatSet s) (hc:IsClosed s) {f g:Score L}
  (hf:RunsIn s f) (hg:RunsIn s g):RunsIn s (f+g):=by
 intro t
 rw [level_add]
 exact h.iInf_mem hc fun a => h.iInf_mem hc fun b => h.iInf_mem hc fun _ =>
  h.sup_mem (hf a) (hg b)
end IsFlatSet
lemma Flat.scale {ι:Type*} {f:ι → Score L} (hf:Flat f) (a:ι → ℝ):
  Flat (fun i => (f i).scale (a i)):=by
 obtain ⟨s,h,k⟩:=hf
 exact ⟨s,h,fun i => h.scale (k i) (a i)⟩
variable [MetricSpace L] [LengthLattice L] [CompleteSpace L]
omit [CompleteSpace L] in
lemma Flat.closed {ι:Type*} {f:ι → Score L} (h:Flat f):
  ∃ s,IsFlatSet s∧IsClosed s ∧ ∀ i,RunsIn s (f i):=by
 obtain ⟨s,h,k⟩:=h
 exact ⟨closure s,h.closure,isClosed_closure,fun i t => subset_closure (k i t)⟩
lemma exists_level_of_chain {s:Set L} (hs:IsChain (· ≤ ·) s):
  ∃ f:Score L, ∀ x∈s,f.level (-size x)=x:=by
 let u:=insert ⊤ s
 have hu:IsChain (· ≤ ·) u:=hs.insert (fun _ _ _ => .inr le_top)
 let I (t:ℝ):={x:L // x∈u∧t ≤ -size x}
 let g (t:ℝ) := ⨆ x:I t,x.1
 have hg:Antitone g:=
  fun _ _ h => iSup_mono' fun x => ⟨⟨x.1,x.2.1,h.trans x.2.2⟩,le_rfl⟩
 have e : ⨆ t,g t=⊤:=
  top_unique (le_iSup_of_le (-size (⊤:L))
   (le_iSup_of_le (⟨⊤,mem_insert _ _,le_rfl⟩:I _) le_rfl))
 have r : ⨅ t,g t=⊥:=by
  refine bot_unique (iInf_le_of_le 1 (iSup_le fun x => ?_))
  exfalso
  linarith only [x.2.2,size_nonneg x.1]
 refine ⟨ofAnti g hg e r,fun x hx => ?_⟩
 change (⨅ t < -size x,g t)=x
 let w {t:ℝ} (ht:t < -size x):I t:=⟨x,mem_insert_of_mem _ hx,ht.le⟩
 symm
 refine eq_of_le_of_size_le (le_iInf₂ fun t ht => le_iSup_of_le (w ht) le_rfl) ?_
 by_contra! h
 obtain ⟨a,ha,hb⟩:=exists_between h
 have ht:=neg_lt_neg ha
 have:Nonempty (I (-a)):=⟨w ht⟩
 refine hb.not_ge ((size_mono (iInf₂_le (-a) ht)).trans ?_)
 have hd:Directed (· ≤ ·) (fun x:I (-a) => x.1):=by
  intro x y
  rcases hu.total x.2.1 y.2.1 with h|h
  · exact ⟨y,h,le_rfl⟩
  · exact ⟨x,le_rfl,h⟩
 dsimp [g]
 rw [size_iSup hd]
 exact ciSup_le fun x => neg_le_neg_iff.mp x.2.2
lemma exists_flatPair (f g:Score L):
  ∃ s,IsFlatSet s∧RunsIn s f∧RunsIn s g:=by
 refine ⟨{x | ∃ t,Event f g x t}, ?_,fun a => ⟨_,Event.fst a⟩,fun a => ⟨_,Event.snd a⟩⟩
 refine ⟨⟨_,Event.univ⟩,⟨_,Event.empty⟩, ?_, ?_, ?_⟩
 · rintro _ _ ⟨_,h⟩ ⟨_,k⟩
   exact ⟨_,h.inter k⟩
 · rintro _ _ ⟨_,h⟩ ⟨_,k⟩
   exact ⟨_,h.union k⟩
 · rintro _ _ _ ⟨_,h⟩ ⟨_,k⟩ ⟨_,l⟩
   rw [(h.inter (k.union l)).eq_iff ((h.inter k).union (h.inter l)),inter_union_distrib_left]
lemma exists_flatChain {r:Set L} (hr:IsChain (· ≤ ·) r) (g:Score L):
  ∃ s,IsFlatSet s∧r⊆s∧RunsIn s g:=by
 obtain ⟨f,hf⟩:=exists_level_of_chain hr
 obtain ⟨s,h,k,m⟩:=exists_flatPair f g
 refine ⟨s,h,fun x hx => ?_,m⟩
 rw [← hf x hx]
 apply k
lemma flat_pair (f:Bool → Score L):Flat f:=by
 obtain ⟨s,h,k,m⟩:=exists_flatPair (f false) (f true)
 exact ⟨s,h,Bool.forall_bool.mpr ⟨k,m⟩⟩
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma isFlatSet_insert_top {s:Set L} (hb:⊥∈s)
  (hi : ∀ x∈s, ∀ y∈s,x⊓y∈s)
  (hu : ∀ x∈s, ∀ y∈s,x⊔y∈s)
  (hd : ∀ x∈s, ∀ y∈s, ∀ z∈s,x⊓(y⊔z)=(x⊓y)⊔(x⊓z)):
  IsFlatSet (insert ⊤ s) where
 top_mem:=mem_insert ..
 bot_mem:=mem_insert_of_mem _ hb
 inf_mem:=by
  rintro x y (rfl|h) hy
  · simpa
  rcases hy with rfl|k
  · simpa using mem_insert_of_mem (⊤:L) h
  exact mem_insert_of_mem _ (hi _ h _ k)
 sup_mem:=by
  rintro x y (rfl|h) hy
  · simp
  rcases hy with rfl|k
  · simp
  exact mem_insert_of_mem _ (hu _ h _ k)
 dist:=by
  rintro x y z (rfl|h) hy hz
  · simp
  rcases hy with rfl|k
  · simp
  rcases hz with rfl|l
  · simp
  exact hd _ h _ k _ l
end CurveBSD.BSD.P2.Score
end
