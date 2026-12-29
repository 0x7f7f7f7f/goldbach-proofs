import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B006
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B016
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B019
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B024
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
namespace Tint
open Real Set
variable (T:Tint)
def step:=(1+100*T.q)*T.h
def n:= ⌊(1-500*T.q)*log 2/T.h⌋₊
abbrev Bin:=Fin T.n
def c (i:T.Bin):=exp (32*T.q+ i.val*T.step)
lemma c_pos (i):0< T.c i:=exp_pos _
namespace Good
variable {T} (g:T.Good)
include g
lemma tiny:0< T.h∧ T.h≤ T.q∧ 0< T.δ∧ T.δ≤ T.q∧ T.q≤ 1/10^6:=
 ⟨g.h_pos,g.h_le,g.δ_pos,g.δ_le,g.q_le⟩
lemma q_pos:0< T.q:=g.h_pos.trans_le g.h_le
omit g in
lemma log2:1/2≤ log 2:=by
 linarith [one_sub_inv_le_log_of_pos (by norm_num:(0:ℝ)< 2)]
lemma count:(1-600*T.q)*log 2≤ T.n*T.h:=by
 have u:=(div_lt_iff₀ g.h_pos).mp (Nat.lt_floor_add_one ((1-500*T.q)*log 2/T.h))
 unfold n
 linarith only [u,g.h_le,g.q_pos,mul_le_mul_of_nonneg_left log2 g.q_pos.le]
lemma left (i:T.Bin):1+32*T.q≤ T.c i:=
 le_trans (by have hh:=g.h_pos; have hq:=g.q_pos; unfold step; linarith only [show (0:ℝ)≤ i.val* ((1+100*T.q)*T.h) by positivity]) (add_one_le_exp _)
lemma right (i:T.Bin):T.c i≤ 2-32*T.q:=by
 have k:32*T.q+ i.val*T.step+ 32*T.q≤ log 2:=by
  have d:i.val*T.h≤ (1-500*T.q)*log 2:=by
   have j:=i.isLt
   change i.val< ⌊(1-500*T.q)*log 2/T.h⌋₊ at j
   have h:0≤ (1-500*T.q)*log 2/T.h:=div_nonneg
    (mul_nonneg (by linarith only [g.q_le]) (by linarith only [log2])) g.h_pos.le
   exact (le_div_iff₀ g.h_pos).mp ((Nat.cast_le.mpr j.le).trans (Nat.floor_le h))
  have tiny:=g.tiny
  have e:(1+100*T.q)*(1-500*T.q)≤ 1-400*T.q:=by nlinarith only [sq_nonneg T.q]
  have f:=mul_le_mul_of_nonneg_left d (show 0≤ 1+100*T.q by linarith only [g.q_pos])
  have z:=mul_le_mul_of_nonneg_right e (show 0≤ log 2 by positivity)
  unfold step
  nlinarith only [f,z,mul_le_mul_of_nonneg_left log2 g.q_pos.le,g.q_pos]
 have e:=exp_le_exp.mpr k
 rw [exp_add,exp_log (by norm_num)] at e
 change T.c i* _≤ _ at e
 have h:=mul_le_mul_of_nonneg_left (add_one_le_exp (32*T.q)) (T.c_pos i).le
 have h' :1≤ T.c i:=by linarith only [g.left i,g.q_pos]
 nlinarith only [h,e,mul_le_mul_of_nonneg_right h' g.q_pos.le]
lemma gap_aux {i j:T.Bin} (hij:i< j):
  T.c i* (1+T.step)≤ T.c j:=by
 refine (mul_le_mul_of_nonneg_left
  (by simpa only [add_comm] using add_one_le_exp T.step)
  (T.c_pos i).le).trans ?_
 change T.c i* exp T.step≤ _
 rw [c,c,← exp_add,exp_le_exp]
 change i.val< j.val at hij
 have hh:(i.val:ℝ)+1≤ j.val:=by exact_mod_cast hij
 have hp:0≤ T.step:=by
  have:=g.q_pos
  have hk:=g.h_pos
  unfold step
  positivity
 linarith only [mul_le_mul_of_nonneg_right hh hp]
lemma gap {i j:T.Bin} (hij:i≠ j):
   T.c i* (1+20*T.q)*T.h< |T.c i- T.c j| :=by
 have q:=g.tiny
 rcases hij.lt_or_gt with w | w
 · have e:(1+20*T.q)*T.h< T.step:=by unfold step; linarith only [mul_pos g.q_pos g.h_pos]
   linarith only [g.gap_aux w,mul_lt_mul_of_pos_left e (T.c_pos i),neg_le_abs (T.c i- T.c j)]
 · have f:0< 1-(1+20*T.q)*T.h:=by nlinarith [g.h_le,g.q_le,g.q_pos,g.h_pos]
   have e:1< (1+T.step)*(1-(1+20*T.q)*T.h):=by
    have w:(1+100*T.q)*(1+20*T.q)*T.h≤ 4*T.q:=
     mul_le_mul (by nlinarith [g.q_le,g.q_pos]) g.h_le g.h_pos.le (by norm_num)
    unfold step
    nlinarith only [mul_pos g.q_pos g.h_pos,
     mul_le_mul_of_nonneg_right w g.h_pos.le]
   have t:=(mul_lt_mul_of_pos_left e (T.c_pos j))
   rw [mul_one,← mul_assoc] at t
   have k:=t.trans_le (mul_le_mul_of_nonneg_right (g.gap_aux w) f.le)
   nlinarith only [k,le_abs_self (T.c i- T.c j)]
lemma middle (i:T.Bin) {x} (hx: |x-1| ≤ 2*T.q):
   T.c i*x∈ Ioo (1+10*T.q) (2-10*T.q):=by
 rw [mem_Ioo]
 have q:=g.tiny
 have x0:0≤ x:=by linarith only [(abs_le.mp hx).1,g.q_le]
 rw [abs_le] at hx
 constructor
 · have h:=mul_le_mul (g.left i) (show 1-2*T.q≤ x by linarith only [hx.1])
    (by linarith only [g.q_le]) (T.c_pos i).le
   nlinarith only [h,g.q_pos,mul_le_mul_of_nonneg_left g.q_le g.q_pos.le]
 · have h:=mul_le_mul (g.right i) (show x≤ 1+2*T.q by linarith only [hx.2]) x0 (by linarith only [g.q_le])
   nlinarith only [h,g.q_pos,sq_nonneg T.q]
lemma in_x (i:T.Bin) {x} (hx: |x-1| ≤ 2*T.q):
  T.c i*x∈ Ioo 1 2:=
 Ioo_subset_Ioo (by linarith only [g.q_pos]) (by linarith only [g.q_pos]) (g.middle i hx)
lemma in_y (i:T.Bin) {x} (hx: |x-T.δ| ≤ T.q*T.δ):
  T.c i*x∈ Ioo T.δ (2*T.δ):=by
 obtain ⟨l,r⟩:=g.in_x i (x:=x/T.δ) (by
  have e:x/T.δ- 1= (x-T.δ)/T.δ:=by rw [sub_div,div_self g.δ_pos.ne']
  rw [e,abs_div,abs_of_pos g.δ_pos,div_le_iff₀ g.δ_pos]
  linarith only [hx,mul_pos g.q_pos g.δ_pos])
 rw [← mul_div_assoc,lt_div_iff₀ g.δ_pos,one_mul] at l
 rw [← mul_div_assoc,div_lt_iff₀ g.δ_pos] at r
 exact ⟨l,r⟩
lemma rigid {i j k:T.Bin} {x y z:ℝ} (hx: |x-1| ≤ T.h/2)
  (hy: |y-T.δ| ≤ T.q*T.δ) (hz: |z-(1+T.δ)| ≤ T.h/2)
  (e:T.c i*x+ T.c j*y= T.c k*z) (w:T.w= 0):
  i= k:=by
 by_contra ne
 have gi:=g.gap ne
 have gk:=g.gap (Ne.symm ne)
 rw [abs_sub_comm] at gk
 refine (add_lt_add gi gk).not_ge ?_
 have ⟨yl,yr⟩:=g.in_y j hy
 have a:=mul_le_mul_of_nonneg_left hx (T.c_pos i).le
 have b:=mul_le_mul_of_nonneg_left hz (T.c_pos k).le
 have aux (i:T.Bin) (u:ℝ):T.c i* |u| = |T.c i* u| :=by
  rw [abs_mul,abs_of_pos (T.c_pos _)]
 rw [aux,abs_le] at a b
 have ck:T.c k*T.δ≤ 2*T.δ:=
  mul_le_mul_of_nonneg_right ((g.right k).trans (by linarith only [g.q_le,g.q_pos])) g.δ_pos.le
 have qh:=mul_nonneg g.q_pos.le g.h_pos.le
 have slack (i:T.Bin):=mul_le_mul_of_nonneg_right
  (show 1≤ T.c i by linarith only [g.left i,g.q_pos]) qh
 rcases abs_choice (T.c i- T.c k) with h|h<;> rw [h]<;>
  linarith only [a,b,e,ck,yl,yr,g.δ_pos,mul_pos (T.c_pos k) g.δ_pos,
   qh,g.rig w,slack i,slack k]
end Good
end Tint
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Apex
open OAI.NumberTheory.RankCircuits Spectrum Set
open scoped Pointwise RealInnerProductSpace
variable {S:Scene} {C:Frame S} {U V W:Set C.M}
variable {F:Fleet} {G I:Type} [Fintype I]
namespace Fleet
def kept (j:F.Entry) (s t:F.Slot):=
 ∃ i,s= F.x j.1 i j.2.2∧ t= F.y j.1 j.2.1 i
end Fleet
structure Stencil (C:Frame S) (F:Fleet) (G:Type) where
 D:F.Slot→ Set C.M
 Z:F.Entry→ Set C.M
 slot (s):C.Window (D s)
 out (j):C.Window (Z j)
 tag:F.Slot→ G
 edge:F.Entry→ G→ G→ Prop
 h:F.I→ ℝ
 R:F.Slot→ ℝ
 q:ℝ
structure Desk (C:Frame S) (I G:Type) where
 U:I→ Set C.M
 win (i):C.Window (U i)
 tag:I→ G
 d:ℝ
namespace Stencil
variable (J:Stencil C F G)
def has (j:F.Entry) (s t:F.Slot):=J.edge j (J.tag s) (J.tag t)
structure Scores where
 a:F.Slot→ C.M→ ℝ
 b:F.Entry→ C.M→ ℝ
 cont_slot (s):ContinuousOn (a s) (closure (J.D s))
 cont_out (j):ContinuousOn (b j) (closure (J.Z j))
 agree: ∀ j s t,Fleet.kept j s t→ ∀ p∈ J.D s, ∀ r∈ J.D t,
  a s p+ a t r= b j (p+r)
 gap: ∀ j s t,J.has j s t→ ¬ Fleet.kept j s t→
  ∀ p∈ J.D s, ∀ r∈ J.D t,p+r∈ J.Z j→
   b j (p+r)+ 1≤ a s p+ a t r
structure Good:Prop where
 compact_slot (s):IsCompact (closure (J.D s))
 compact_out (j):IsCompact (closure (J.Z j))
 kept_has: ∀ j s t,Fleet.kept j s t→ J.has j s t
 kept_sum: ∀ j s t,Fleet.kept j s t→ J.D s+ J.D t⊆ J.Z j
 scores:Nonempty J.Scores
 high (j):0< J.h j
 wet:F.Wet J.R J.q
 rate (s):J.R s< C.mass (J.D s)
structure Fits (L:Desk C I G):Prop where
 cover (s): ∀ p∈ closure (J.D s), ∃ i,J.tag s= L.tag i∧ p∈ L.U i
 low (j):J.h j≤ L.d
 pos:0< L.d
def credit:=F.payoff J.R J.q J.h
end Stencil
def Desk.cap (L:Desk C I G):= ∑ i,L.d* C.mass (L.U i)
end OAI.NumberTheory.EllipticRank.Apex
end
end
section
noncomputable section
open scoped Classical
namespace OAI.NumberTheory.EllipticRank.Wind
open MeasureTheory Set
def radial (n:ℕ) (a r:ℝ):=
 ENNReal.ofReal ((r/ rootTau)^n* fog n (r/ rootTau* a))
theorem radial_unit (n:ℕ):
  ∫⁻ r in Ioi 0,radial n 1 r= ENNReal.ofReal (normalizer n):=by
 simp only [radial,mul_one,fog,normalizer]
 refine (ENNReal.ofReal_toReal ?_).symm
 have:=rootTau_pos
 have I:Integrable
   (fun r:ℝ=> (r/ rootTau)^n*
    (rootTau⁻¹^n* Real.exp (-((r/rootTau)^2/2)))) volume:=by
  apply ((integrable_rpow_mul_exp_neg_mul_sq
   (b:=(rootTau^2* 2)⁻¹) (by positivity) (s:=n)
   (by linarith [(Nat.cast_nonneg (α:=ℝ) n)])).const_mul
   (rootTau⁻¹^n* rootTau⁻¹^n)).congr
  refine .of_forall fun r=> ?_
  dsimp only
  rw [Real.rpow_natCast,show-((rootTau^2* 2)⁻¹)* r^2= -((r/rootTau)^2/2) by ring]
  ring
 exact I.restrict.lintegral_lt_top.ne
theorem radial_eq (n:ℕ) {a:ℝ} (ha:0< a):
  ∫⁻ r in Ioi 0,radial n a r= ENNReal.ofReal (normalizer n/ a^(n+1)):=by
 have e:(fun r:ℝ=> a• r) ⁻¹' (Ioi 0)= Ioi 0:=by
  ext; simp [mul_pos_iff_of_pos_left ha]
 have f (r:ℝ):radial n a r= ENNReal.ofReal ((a^ n)⁻¹)* radial n 1 (a• r):=by
  rw [radial,radial,mul_one, ← ENNReal.ofReal_mul (by positivity),
   show a• r/rootTau= r/rootTau* a by simp; ring]
  congr 1
  field_simp
  ring
 have meas:Measurable (radial n 1):=by unfold radial fog; fun_prop
 rw [lintegral_congr f,lintegral_const_mul _ (by fun_prop),
  ← e, ← setLIntegral_map measurableSet_Ioi meas (by fun_prop),Measure.map_addHaar_smul _ ha.ne',
  Measure.restrict_smul,lintegral_smul_measure,radial_unit,Module.finrank_self,pow_one,
  abs_of_pos (inv_pos.mpr ha),smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr ha.le),
  ← ENNReal.ofReal_mul (by positivity)]
 congr 1
 ring
theorem normalizer_lower (n:ℕ):(1/10:ℝ)^(n+1)≤ normalizer n:=by
 rw [← ENNReal.ofReal_le_ofReal_iff (normalizer_nonneg n), ← radial_unit]
 have hr:rootTau∈ Icc (2:ℝ) 3:=
  ⟨Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]),
    (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith [Real.pi_le_four]⟩)⟩
 have h:=rootTau_pos
 calc
  _= ∫⁻ _ in Ioc (1:ℝ) 2,ENNReal.ofReal ((1/10:ℝ)^(n+1)):=by
    rw [setLIntegral_const,Real.volume_Ioc]
    norm_num
  _≤ ∫⁻ r in Ioc 1 2,radial n 1 r:=by
    refine setLIntegral_mono' measurableSet_Ioc fun r h'=> ?_
    simp only [radial,fog,mul_one]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    have hp:1/10≤ r/rootTau*rootTau⁻¹:=by
     field_simp; nlinarith [h'.1,hr.2]
    have hsq:(r/rootTau)^2≤ 1:=by
     field_simp; nlinarith [h'.1,h'.2,hr.1]
    gcongr
    apply le_trans _ (Real.add_one_le_exp _)
    linarith
  _≤ _:=lintegral_mono_set fun _ h'=> show (0:ℝ)< _ from zero_lt_one.trans h'.1
end OAI.NumberTheory.EllipticRank.Wind
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
structure Reel (C:Costs S K) (Ω α:Type) where
 shot:Clock→ Shot C Ω
 port:Ω→ α
theorem Reel.ext {x y:Reel C Ω α} (hs:x.shot= y.shot) (hp:x.port= y.port):x= y:=by
 cases x
 cases y
 simp_all
omit [NumberField K] in
lemma Push.good {T U V:Config S K α}
  (p:Push T U V) (hT:T.Good) (hU:U.Good):V.Good:=
 (p (1/2) ⟨by norm_num,by norm_num⟩).good ⟨by norm_num,by norm_num⟩
  (hT.scale (by norm_num)) (hU.scale (by norm_num))
namespace Reel
variable {x y:Reel C Ω α} {T:Config S K α} {s:Clock}
def trial (x:Reel C Ω α) (T:Config S K α) (s:Clock):Shot C Ω:=
 ⟨(x.shot s).cfg+ pull x.port T,(x.shot s).q⟩
@[simp] lemma trial_cfg:(x.trial T s).cfg= (x.shot s).cfg+ pull x.port T:=rfl
@[simp] lemma trial_q:(x.trial T s).q= (x.shot s).q:=rfl
@[simp] lemma trial_zero:x.trial 0 s= x.shot s:=by apply Shot.ext<;> simp
def Ported (x:Reel C Ω α):Prop:=
 ∀ ⦃s⦄,0≤ s→ (x.shot s).cfg.Holds 0 x.port
structure Joined (x y z:Reel C Ω α):Prop where
 left:x.port= z.port
 right:y.port= z.port
 adv {s t:Clock}:0≤ s→ 0≤ t→ (x.shot s).Adv (y.shot t) (z.shot (s+t))
def Hom (x:Reel C Ω α):Prop:=
 ∀ ⦃r:ℝ⦄,0≤ r→ ∀ ⦃s⦄,0≤ s→ x.shot (r• s)= Shot.scale r (x.shot s)
lemma Joined.trial {z:Reel C Ω α} (h:Joined x y z)
  {s t:Clock} (hs:0≤ s) (ht:0≤ t)
  {U V:Config S K α} (p:Push T U V):
  (x.trial T s).Adv (y.trial U t) (z.trial V (s+t)):=by
 refine ⟨?_,(h.adv hs ht).q⟩
 rw [trial_cfg,trial_cfg,trial_cfg,h.left,h.right]
 exact (h.adv hs ht).push.add (p.pull _)
def test (x:Reel C Ω α) (T:Config S K α) (u:Shot C Ω):Shot C Ω:=
 ⟨u.cfg+ pull x.port T,u.q⟩
@[simp] lemma test_zero (x:Reel C Ω α) (u:Shot C Ω):x.test 0 u= u:=by simp [test]
variable [Finite Ω] [Nonempty Ω]
structure Pulse (x:Reel C Ω α):Prop where
 light:Light x.shot
 valid {s:Clock}:0≤ s→ (x.shot s).cfg.Valid
 capture (a:Clock):
  Tendsto (fun s=> (x.shot (s-a)).bill .cold) horizon (𝓝 0)
def Reaches (x z:Reel C Ω α):Prop:=
 ∃ y:Reel C Ω α,y.Pulse∧ y.Ported∧ Joined x y z
structure Roll (x:Reel C Ω α):Prop extends Pulse x where
 reaches:x.Reaches x
structure Stock (x:Reel C Ω α):Prop extends Pulse x where
 onto:Function.Surjective x.port
 ported:x.Ported
 joined:Joined x x x
 hom:Hom x
lemma Stock.roll (hx:x.Stock):x.Roll:=
 ⟨hx.toPulse,x,hx.toPulse,hx.ported,hx.joined⟩
lemma Pulse.capture_zero (hx:x.Pulse):
  Tendsto (fun s=> (x.shot s).bill .cold) horizon (𝓝 0):=by
 simpa using hx.capture 0
lemma Pulse.trial_valid (hx:x.Pulse) (hT:T.Good) (hs:0≤ s):
  (x.trial T s).cfg.Valid:=
 (hx.valid hs).add ((good_pull _).mpr hT)
structure Quote (x:Reel C Ω α) (u:Shot C Ω):Prop where
 valid:u.cfg.Valid
 complete_to (a:Clock):
  ∃ d:Clock→ Shot C Ω,
   Tendsto (fun t=> (d t).bill .cold) horizon (𝓝 0)∧
   ∀ᶠ t in horizon,(d t).cfg.Valid∧ (d t).cfg.Holds 0 x.port∧
    u.Adv (d t) (x.shot (t-a))
lemma Reaches.port (h:x.Reaches y):x.port= y.port:=h.choose_spec.2.2.left
lemma Reaches.quote (h:x.Reaches y) (hx:x.Pulse) (hs:0≤ s):
  y.Quote (x.shot s):=by
 obtain ⟨z,hz,hp,g⟩:=h
 refine ⟨hx.valid hs,fun a=> ⟨fun t=> z.shot (t-(a+s)),hz.capture _, ?_⟩⟩
 filter_upwards [eventually_ge (a+s)] with t ht
 rw [show t-a= s+(t-(a+s)) by abel, ← g.right]
 have k:=sub_nonneg.mpr ht
 exact ⟨hz.valid k,hp k,g.adv hs k⟩
lemma Roll.quote (hx:x.Roll) (hs:0≤ s):x.Quote (x.shot s):=
 hx.reaches.quote hx.toPulse hs
variable {u:Shot C Ω}
lemma Quote.eventually_lt (h:x.Quote u) (hT:T.Good) {v:Flavor K} {b:ℝ}
  (hb:(x.test T u).bill v< b) (a:Clock):
  ∀ᶠ t in horizon,(x.trial T (t-a)).bill v< b:=by
 obtain ⟨d,lim,ev⟩:=h.complete_to a
 filter_upwards [ev,lim.eventually (gt_mem_nhds (sub_pos.mpr hb))]
  with t ⟨hd,hh,g⟩ ht
 have j:(x.test T u).Adv (x.test (scale 0 T) (d t)) (x.trial T (t-a)):=
  ⟨g.push.add ((Push.stationary T).pull _),g.q⟩
 refine (j.bill v
  (h.valid.add ((good_pull _).mpr hT))
  (hd.add ((good_pull _).mpr (good_collapse T)))).trans_lt ?_
 rw [show (x.test (scale 0 T) (d t)).bill .cold= (d t).bill .cold by
  exact congrArg (· - (d t).q) (cost_collapse C hd hh T)]
 exact lt_sub_iff_add_lt'.mp ht
lemma Quote.nonneg (h:x.Quote u) (hx:x.Pulse):0≤ u.bill .cold:=by
 by_contra! hu
 obtain ⟨b,hb,b0⟩:=exists_between hu
 have e:=h.eventually_lt good_zero (v:= .cold) (b:=b) (by simpa using hb) 0
 simp only [trial_zero,sub_zero] at e
 exact b0.not_ge (le_of_tendsto hx.capture_zero (e.mono fun _ g=> g.le))
lemma Quote.fees (h:x.Quote u) {w:Shot C Ω} (k:x.Quote w) (f:Fees K):
  f.total u.cfg= f.total w.cfg:=by
 obtain ⟨_,_,a⟩:=h.complete_to 0
 obtain ⟨_,_,b⟩:=k.complete_to 0
 obtain ⟨_,⟨_,_,i⟩,_,_,j⟩:=(a.and b).exists
 exact (i.push.fees f).2.trans (j.push.fees f).2.symm
def price (x:Reel C Ω α) (v:Flavor K) (T:Config S K α):ℝ:=
 ⨅ w:{w // x.Quote w},(x.test T w.1).bill v
namespace Roll
variable (hx:x.Roll)
include hx
lemma price_quote (h:x.Quote u) (v:Flavor K) (hT:T.Good):
  x.price v T≤ (x.test T u).bill v:=by
 refine ciInf_le (f:=fun w:{w // x.Quote w}=> (x.test T w.1).bill v) ?_ ⟨u,h⟩
 refine ⟨-(Fintype.card (Arch K)* C.fees.total u.cfg), ?_⟩
 rintro _ ⟨⟨w,k⟩,rfl⟩
 rw [h.fees k]
 refine le_trans (b:=w.bill v)
  (neg_le_iff_add_nonneg.mpr ((k.nonneg hx.toPulse).trans (Shot.lower v k.valid))) ?_
 exact sub_le_sub_right (C.mono _ k.valid ((good_pull _).mpr hT)) _
lemma price_le (v:Flavor K) (hT:T.Good) (hs:0≤ s):
  x.price v T≤ (x.trial T s).bill v:=
 hx.price_quote (hx.quote hs) v hT
lemma tendsto_sub (v:Flavor K) (hT:T.Good) (a:Clock):
   Tendsto (fun t=> (x.trial T (t-a)).bill v) horizon (𝓝 (x.price v T)):=by
 refine tendsto_order.2 ⟨fun _ hb=> ?_,fun b hb=> ?_⟩
 · exact (eventually_ge a).mono fun _ ht=> hb.trans_le (hx.price_le v hT (sub_nonneg.mpr ht))
 · have:Nonempty {w // x.Quote w}:=⟨⟨_,hx.quote le_rfl⟩⟩
   obtain ⟨⟨_,h⟩,k⟩:=exists_lt_of_ciInf_lt hb
   exact h.eventually_lt hT k a
lemma tendsto (v:Flavor K) (hT:T.Good):
  Tendsto (fun t=> (x.trial T t).bill v) horizon (𝓝 (x.price v T)):=by
 simpa using hx.tendsto_sub v hT 0
lemma tendsto_base (v:Flavor K):
  Tendsto (fun t=> (x.shot t).bill v) horizon (𝓝 (x.price v 0)):=by
 simpa using hx.tendsto v good_zero
lemma cold_zero:x.price .cold 0= 0:=
 tendsto_nhds_unique (hx.tendsto_base _) hx.capture_zero
lemma reaches_le (hy:y.Roll) (h:x.Reaches y) (v:Flavor K) (hT:T.Good):
  y.price v T≤ x.price v T:=by
 apply ge_of_tendsto (hx.tendsto v hT)
 filter_upwards [eventually_ge 0] with t ht
 rw [trial,h.port]
 exact hy.price_quote (h.quote hx.toPulse ht) v hT
lemma compare_raw {U:Config S K α} (v:Flavor K) (hT:T.Good) (hU:U.Good)
  (h: ∀ᶠ s in horizon,C.cost v (x.trial T s).cfg≤ C.cost v (x.trial U s).cfg):
  x.price v T≤ x.price v U:=
 le_of_tendsto_of_tendsto (hx.tendsto _ hT) (hx.tendsto _ hU)
  (h.mono fun _ g=> sub_le_sub_right g _)
lemma eq_raw {U:Config S K α} (v:Flavor K) (hT:T.Good) (hU:U.Good)
  (h: ∀ᶠ s in horizon,C.cost v (x.trial T s).cfg= C.cost v (x.trial U s).cfg):
  x.price v T= x.price v U:=
 le_antisymm
  (hx.compare_raw v hT hU (h.mono fun _ g=> g.le))
  (hx.compare_raw v hU hT (h.mono fun _ g=> g.ge))
lemma mono {U:Config S K α} (v:Flavor K) (hT:T.Good) (hU:U.Good):
  x.price v T≤ x.price v (T+U):=by
 apply hx.compare_raw v hT (hT.add hU)
 filter_upwards [eventually_ge 0] with s hs
 rw [trial_cfg (T:=T+U),map_add,← add_assoc]
 exact C.mono _ (hx.trial_valid hT hs) ((good_pull _).mpr hU)
lemma base_le (v:Flavor K) (hT:T.Good):x.price v 0≤ x.price v T:=by
 simpa using hx.mono v good_zero hT
lemma nonneg (hT:T.Good):0≤ x.price .cold T:=
 hx.cold_zero ▸ hx.base_le .cold hT
lemma fin_le (v:FinPlace K) (hT:T.Good):
  x.price (.fin v) T≤ x.price .cold T:=by
 apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) (hx.tendsto _ hT)
 exact (eventually_ge 0).mono fun _ hs=>
  sub_le_sub_right (C.fin_le (hx.trial_valid hT hs) _) _
lemma fees_trial (T:Config S K α) (hs:0≤ s) (f:Fees K):
  f.total (x.trial T s).cfg= f.total (x.trial T 0).cfg:=by
 rw [trial_cfg,trial_cfg,fees_add,fees_add,(hx.quote hs).fees (hx.quote le_rfl)]
lemma upper (v:Flavor K) (hT:T.Good):
  x.price v T≤ x.price .cold T+ C.fees.total (x.trial T 0).cfg:=by
 apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) ((hx.tendsto _ hT).add_const _)
 filter_upwards [eventually_ge 0] with s hs
 rw [← hx.fees_trial T hs]
 exact Shot.upper v (hx.trial_valid hT hs)
lemma lower (v:Flavor K) (hT:T.Good):
  x.price .cold T≤ x.price v T+
   Fintype.card (Arch K)* C.fees.total (x.trial T 0).cfg:=by
 apply le_of_tendsto_of_tendsto (hx.tendsto _ hT) ((hx.tendsto _ hT).add_const _)
 filter_upwards [eventually_ge 0] with s hs
 rw [← hx.fees_trial T hs]
 exact Shot.lower v (hx.trial_valid hT hs)
lemma pf (hT:T.Good) (p:Finset (FinPlace K)):
  ∑ v∈ p,(x.price .cold T- x.price (.fin v) T)≤
  ∑ σ,(x.price (.arch σ) T- x.price .cold T):=by
 apply le_of_tendsto_of_tendsto
  (tendsto_finsetSum _ fun _ _=> (hx.tendsto _ hT).sub (hx.tendsto _ hT))
  (tendsto_finsetSum _ fun _ _=> (hx.tendsto _ hT).sub (hx.tendsto _ hT))
 filter_upwards [eventually_ge 0] with s hs
 simp only [Shot.bill,sub_sub_sub_cancel_right]
 exact C.pf (hx.trial_valid hT hs) p
lemma collapse (hp:x.Ported) (hT:T.Good) (U:Config S K α):
  x.price .cold (T+ scale 0 U)= x.price .cold T:=by
 apply hx.eq_raw _ (hT.add (good_collapse U)) hT
 filter_upwards [eventually_ge 0] with s hs
 rw [trial_cfg,map_add,← add_assoc]
 exact cost_collapse C (hx.trial_valid hT hs) (hp hs).add U
end Roll
lemma Joined.price_le {z:Reel C Ω α} (j:Joined x y z)
  (hx:x.Roll) (hy:y.Roll) (hz:z.Roll)
  (v:Flavor K) {U V:Config S K α} (hT:T.Good) (hU:U.Good)
  (p:Push T U V):
  z.price v V≤ x.price v T+ y.price .cold U:=by
 apply ge_of_tendsto ((hx.tendsto _ hT).add (hy.tendsto _ hU))
 filter_upwards [eventually_ge 0] with s hs
 exact (hz.price_le v (p.good hT hU) (add_nonneg hs hs)).trans
  ((j.trial hs hs p).bill v (hx.trial_valid hT hs) (hy.trial_valid hU hs))
lemma Stock.price_push (hx:x.Stock) (v:Flavor K)
  {U V:Config S K α} (hT:T.Good) (hU:U.Good) (p:Push T U V):
  x.price v V≤ x.price v T+ x.price .cold U:=
 hx.joined.price_le hx.roll hx.roll hx.roll v hT hU p
structure Scaled (x y:Reel C Ω α) (r:ℝ):Prop where
 port:y.port= x.port
 eq {s:Clock}:0≤ s→ y.shot (r• s)= Shot.scale r (x.shot s)
variable {r:ℝ}
omit [Finite Ω] [Nonempty Ω] in
lemma Hom.scaled (h:x.Hom) (hr:0≤ r):Scaled x x r:=⟨rfl,fun hs=> h hr hs⟩
omit [Finite Ω] [Nonempty Ω] in
lemma Scaled.trial (h:Scaled x y r) (T:Config S K α) (hs:0≤ s):
  y.trial (scale r T) (r• s)= Shot.scale r (x.trial T s):=by
 apply Shot.ext<;> simp [h.port,h.eq hs,pull_scale]
lemma Scaled.cold (h:Scaled x y r) (hr:0≤ r) (hx:x.Roll) (hy:y.Roll)
   (hT:T.Good):
   y.price .cold (scale r T)= r* x.price .cold T:=by
 apply le_antisymm
 · apply ge_of_tendsto ((hx.tendsto _ hT).const_mul r)
   filter_upwards [eventually_ge 0] with s hs
   rw [← Shot.scale_bill (hx.trial_valid hT hs) hr, ← h.trial T hs]
   exact hy.price_le _ (hT.scale hr) (smul_nonneg hr hs)
 rcases hr.eq_or_lt with rfl|hp
 · rw [zero_mul]; exact hy.nonneg (hT.scale hr)
 apply ge_of_tendsto (hy.tendsto _ (hT.scale hr))
 filter_upwards [eventually_ge 0] with s hs
 have ht:=smul_nonneg (inv_pos.mpr hp).le hs
 refine (mul_le_mul_of_nonneg_left (hx.price_le _ hT ht) hr).trans_eq ?_
 rw [← Shot.scale_bill (hx.trial_valid hT ht) hr, ← h.trial T ht,smul_inv_smul₀ hp.ne']
lemma Scaled.fees (h:Scaled x y r) (T:Config S K α) (f:Fees K):
  f.total (y.trial (scale r T) 0).cfg= f.total (x.trial T 0).cfg:=by
 have t:=h.trial T le_rfl
 rw [smul_zero] at t
 rw [t,Shot.cfg_scale,fees_scale]
lemma Stock.scale (hx:x.Stock) (hT:T.Good) (hr:0≤ r):
  x.price .cold (scale r T)= r* x.price .cold T:=
 (hx.hom.scaled hr).cold hr hx.roll hx.roll hT
lemma Stock.expansion (hx:x.Stock) (v:Flavor K)
  {r t:ℝ} (hr:0≤ r) (ht:r≤ t) (hT:T.Good):
  x.price v (Config.scale t T)≤
    x.price v (Config.scale r T)+ (t-r)* x.price .cold T:=by
 have hh:=sub_nonneg.mpr ht
 simpa only [add_sub_cancel,hx.scale hT hh]
  using hx.price_push v (hT.scale hr) (hT.scale hh) (Push.along T hr hh)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
-- proof adaptations from cadamcat 7f684fc5d47bc2c0db67b59a84d9485c237994bf
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Real Classical
variable {K I J L:Type*} [NormedRing K]
def Lantern (h δ ε:ℝ) (S:I→ I→ Prop) (A:Matrix I I K):Prop:=
 Guard h A∧
 ∃ (B U V:Matrix I I K) (t:Finset I),
  Guard h B∧ Guard h U∧ Guard h V∧
  (∀ i j,¬ S i j→ B i j=0)∧
  (∀ i j,i∉ t→ V i j=0)∧
  (t.card:ℝ)≤δ*Nat.card I∧
  ∀ i j,‖A i j- B i j- ∑' k,U i k*V k j‖ ≤ exp ε
variable {S S' :I→ I→ Prop} {h δ ε:ℝ} {A:Matrix I I K}
lemma Lantern.mono (H:Lantern h δ ε S A) {h' δ' ε' :ℝ}
  (hm:h≤h') (dm:δ≤δ') (em:ε≤ε'):Lantern h' δ' ε' S A:=by
 obtain ⟨a,B,U,V,t,b,u,v,o,z,c,e⟩:=H
 refine ⟨a.mono hm,B,U,V,t,b.mono hm,u.mono hm,v.mono hm,o,z,
  c.trans (mul_le_mul_of_nonneg_right dm (by positivity)),fun i j=> ?_⟩
 exact (e i j).trans (exp_le_exp.mpr em)
lemma Lantern.widen (H:Lantern h δ ε S A)
  (r: ∀ i j,S i j→ S' i j):Lantern h δ ε S' A:=by
 obtain ⟨a,B,U,V,t,b,u,v,o,z,c,e⟩:=H
 exact ⟨a,B,U,V,t,b,u,v,fun i j f=> o i j (mt (r i j) f),z,c,e⟩
section Blocks
variable (s:J× L≃ I)
def tile (a:J→ Matrix L L K):Matrix I I K:=
 Matrix.of fun i j=> if (s.symm i).1=(s.symm j).1
  then a (s.symm i).1 (s.symm i).2 (s.symm j).2 else 0
@[simp]
lemma tile_apply [DecidableEq J] (a:J→ Matrix L L K) (x y:J) (i j:L):
 tile s a (s (x,i)) (s (y,j))=if x=y then a x i j else 0:=by simp [tile]
lemma tile_of (a:J→ Matrix L L K)
   (off: ∀ x y i j,x≠ y→ A (s (x,i)) (s (y,j))=0)
   (on: ∀ x i j,A (s (x,i)) (s (x,j))=a x i j):
   A=tile s a:=by
 ext i j
 obtain ⟨⟨x,i⟩,rfl⟩:=s.surjective i
 obtain ⟨⟨y,j⟩,rfl⟩:=s.surjective j
 rw [tile_apply]
 split
 · subst y; exact on ..
 exact off _ _ _ _ ‹_›
lemma tile_mul [Fintype I] [Finite J] [Fintype L] (a b:J→ Matrix L L K):
   tile s a*tile s b=tile s (fun j=> a j*b j):=by
 cases nonempty_fintype J
 ext i j
 obtain ⟨⟨x,i⟩,rfl⟩:=s.surjective i
 obtain ⟨⟨y,j⟩,rfl⟩:=s.surjective j
 rw [Matrix.mul_apply,← Equiv.sum_comp s,Fintype.sum_prod_type]
 simp only [tile_apply]
 rw [Finset.sum_eq_single x _ (by simp)]
 · by_cases w:x=y<;> simp [w,Matrix.mul_apply]
 · intro z _ w; simp [Ne.symm w]
lemma tile_one [DecidableEq I] [DecidableEq L]:
   (1:Matrix I I K)=tile s (fun _=> 1):=by
 apply tile_of
 · intro x y i j h
   simp [h]
 · simp [Matrix.one_apply]
lemma tile_pow [Fintype I] [DecidableEq I] [Finite J] [Fintype L] [DecidableEq L]
  (a:J→ Matrix L L K) (n:ℕ):
  tile s a^ n=tile s (fun j=> a j^ n):=by
 induction n with
 | zero=> simpa using tile_one (K:=K) s
 | succ n ih=> simp only [pow_succ,ih,tile_mul]
lemma guard_tile [Finite J] [Finite L] {a:J→ Matrix L L K}
   (H: ∀ j,Guard h (a j)):Guard h (tile s a):=by
 cases nonempty_fintype J
 cases nonempty_fintype L
 let:=Fintype.ofEquiv _ s
 apply Guard.iff.mpr; intro i
 obtain ⟨⟨x,i⟩,rfl⟩:=s.surjective i
 rw [← Equiv.sum_comp s,Fintype.sum_prod_type]
 simp only [tile_apply]
 rw [Finset.sum_eq_single x _ (by simp)]
 · simpa using Guard.iff.mp (H x) i
 intro z _ w; simp [Ne.symm w]
lemma lantern_tile [Finite J] [Finite L] {a:J→ Matrix L L K}
   (H: ∀ x,Lantern h δ ε (fun i j=> S (s (x,i)) (s (x,j))) (a x)):
   Lantern h δ ε S (tile s a):=by
 cases nonempty_fintype J
 cases nonempty_fintype L
 let:=Fintype.ofEquiv _ s
 choose B U V t b u v o z c e using fun x=> (H x).2
 let piece (x:J):=(t x).image (fun i=> s (x,i))
 refine ⟨guard_tile s (fun x=> (H x).1),tile s B,tile s U,tile s V,Finset.univ.biUnion piece,
   guard_tile s b,guard_tile s u,guard_tile s v,?_,?_,?_,?_⟩
 · intro i j h
   obtain ⟨⟨x,i⟩,rfl⟩:=s.surjective i
   obtain ⟨⟨y,j⟩,rfl⟩:=s.surjective j
   rw [tile_apply]
   split
   · subst y; exact o x i j h
   rfl
 · intro i j h
   obtain ⟨⟨x,i⟩,rfl⟩:=s.surjective i
   obtain ⟨⟨y,j⟩,rfl⟩:=s.surjective j
   rw [tile_apply]
   split
   · exact z x i j fun hi=> h (Finset.mem_biUnion.mpr
      ⟨x,Finset.mem_univ _,Finset.mem_image.mpr ⟨i,hi,rfl⟩⟩)
   rfl
 · refine (Nat.cast_le (α:=ℝ) |>.mpr Finset.card_biUnion_le).trans ?_
   rw [Nat.cast_sum]
   have q x:(↑(piece x).card:ℝ)≤_:=
     le_trans (Nat.cast_le.mpr Finset.card_image_le) (c x)
   refine (Finset.sum_le_sum fun x _=> q x).trans (le_of_eq ?_)
   rw [← Nat.card_congr s]
   simp [Nat.card_eq_fintype_card]; ring
 · intro i j
   obtain ⟨⟨x,i⟩,rfl⟩:=s.surjective i
   obtain ⟨⟨y,j⟩,rfl⟩:=s.surjective j
   rw [tsum_fintype,←Matrix.mul_apply,tile_mul]
   simp only [tile_apply]
   split
   · subst y; simpa [tsum_fintype,Matrix.mul_apply] using e x i j
   · simpa using (exp_pos ε).le
end Blocks
end OAI.NumberTheory.RankCircuits.Glaze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open Real
variable {X:Type*} [MetricSpace X]
structure Roll (o:X) (M:ℤ→ ℝ→ X→ X) (θ C:ℝ):Prop where
 recu: ∀ j,0≤j→ ∀ x,M j x o=M (j+1) (2*cos θ*x) (M (j+2) (-x) o)
 iso: ∀ j x,Isometry (M j x)
 add: ∀ j x y,M j x (M j y o)=M j (x+y) o
 speed: ∀ j x,dist (M j x o) o≤C* |x|
 comm0: ∀ j x y,Function.Commute (M 0 y) (M j x)
 comm1: ∀ j x y,Function.Commute (M 1 y) (M j x)
namespace Roll
variable {o:X} {M:ℤ→ ℝ→ X→ X} {θ C:ℝ}
variable (h:Roll o M θ C)
include h
lemma zero (j:ℤ):M j 0 o=o:=
 (h.iso j 0).injective (by rw [h.add,add_zero])
lemma C_nn:0≤C:=by
 simpa using dist_nonneg.trans (h.speed 0 1)
omit h in
def beam (o:X) (M:ℤ→ ℝ→ X→ X) (a b:ℝ):=M 0 a (M 1 b o)
lemma beam_zero (a:ℝ):beam o M a 0=M 0 a o:=by
 rw [beam,h.zero]
lemma zero_beam (b:ℝ):beam o M 0 b=M 1 b o:=by
 rw [beam,h.comm0,h.zero]
lemma beam_add (a b c d:ℝ):
  M 0 a (M 1 b (beam o M c d))=beam o M (a+c) (b+d):=by
 rw [beam,h.comm1 0,h.add,h.comm0 1 _ c,h.comm0 1,h.add,beam,h.comm1 0]
lemma act_beam {j:ℤ} {x a b:ℝ} (he:M j x o=beam o M a b) (c d:ℝ):
  M j x (beam o M c d)=beam o M (c+a) (d+b):=by
 rw [beam,← h.comm0,← h.comm1 j,he,h.beam_add]
lemma beam_speed0 (a b:ℝ):dist (beam o M a b) o≤C*(|a| + |b|):=by
 rw [add_comm,mul_add]
 apply (dist_triangle _ (M 0 a o) _).trans
 rw [beam,(h.iso _ _).dist_eq]
 exact add_le_add (h.speed _ _) (h.speed _ _)
lemma beam_dist (a b c d:ℝ):
  dist (beam o M a b) (beam o M c d)=dist (beam o M (a-c) (b-d)) o:=by
 rw [← (h.iso 1 (-d)).dist_eq,← (h.iso 0 (-c)).dist_eq,h.beam_add,h.beam_add]
 rw [neg_add_cancel,neg_add_cancel,h.beam_zero,h.zero]
 rw [add_comm _ a,add_comm _ b]
 rfl
lemma beam_speed (a b c d:ℝ):
  dist (beam o M a b) (beam o M c d)≤C*(|a-c| + |b-d|):=by
 rw [h.beam_dist]
 exact h.beam_speed0 ..
lemma solve (s:Set ℤ) (hs:s=Set.Ici 0∨ s=Set.univ)
  (hM: ∀ j∈ s,∀ x,M j x o=M (j+1) (2*cos θ*x) (M (j+2) (-x) o))
  (a b:ℤ→ ℝ)
  (h0:a 0=1∧ b 0=0) (h1:a 1=0∧ b 1=1)
  (ha: ∀ j,a j+a (j+2)=2*cos θ*a (j+1))
  (hb: ∀ j,b j+b (j+2)=2*cos θ*b (j+1))
  (j:ℤ):j∈ s→ ∀ x,M j x o=beam o M (a j*x) (b j*x):=by
 let P (n:ℤ):= ∀ x,M n x o=beam o M (a n*x) (b n*x)
 have red {n} (hp:P (n+1)) (x:ℝ):
    M (n+1) (2*cos θ*x) (beam o M (a (n+2)*-x) (b (n+2)*-x))=
    beam o M (a n*x) (b n*x):=by
  rw [h.act_beam (hp _)]
  congr 1
  · linear_combination-x*ha n
  · linear_combination-x*hb n
 intro hj
 suffices P j∧ P (j+1) from this.1
 induction j using Int.induction_on with
 | zero=>
  norm_num
  constructor
  · intro x
    rw [h0.1,h0.2,zero_mul,one_mul,h.beam_zero]
  · intro x
    rw [h1.1,h1.2,zero_mul,one_mul,h.zero_beam]
 | succ n ih=>
  have hns:(n:ℤ)∈ s:=by rcases hs with rfl|rfl<;> simp
  obtain ⟨hp,hp'⟩:=ih hns
  refine ⟨hp',?_⟩
  rw [add_assoc,one_add_one_eq_two]
  intro x
  obtain ⟨x,rfl⟩: ∃ y,x= -y:=⟨-x,by simp⟩
  apply (h.iso (n+1) (2*cos θ*x)).injective
  rw [red hp',← hM n hns,hp]
 | pred n ih=>
  have hns: -(n:ℤ)∈ s:=by
    rcases hs with rfl|rfl
    · simp only [Set.mem_Ici] at hj ⊢
      omega
    · trivial
  obtain ⟨hp,hp'⟩:=ih hns
  have hbase: -(n:ℤ)- 1+1= -n:=by ring
  rw [← hbase] at hp hp'
  rw [add_assoc,one_add_one_eq_two] at hp'
  refine ⟨?_,hp⟩
  intro x
  rw [hM _ hj,hp',red hp]
omit h in
private lemma deg_sq (hθ:sin θ=0):cos θ^ 2=1:=by
 simpa [hθ] using sin_sq_add_cos_sq θ
private lemma solve_deg (hθ:sin θ=0)
   (s:Set ℤ) (hs:s=Set.Ici 0∨ s=Set.univ)
   (hM: ∀ j∈ s,∀ x,M j x o=M (j+1) (2*cos θ*x) (M (j+2) (-x) o))
   {j:ℤ} (hj:j∈ s) (x:ℝ):
   M j x o=beam o M ((1-(j:ℝ))*cos (j*θ)*x) (j*cos θ*cos (j*θ)*x):=by
 refine h.solve s hs hM (fun j=> (1-(j:ℝ))*cos (j*θ)) (fun j=> j*cos θ*cos (j*θ))
   (by simp) ?_ ?_ ?_ j hj x
 · simpa [← sq] using deg_sq hθ
 · intro k
   push_cast
   rw [show (↑k+2)*θ=(k*θ+θ)+θ by ring,show (↑k+1)*θ=k*θ+θ by ring]
   simp only [cos_add,hθ]
   linear_combination ((k:ℝ)-1)*cos (k*θ)*deg_sq hθ
 · intro k
   push_cast
   rw [show (↑k+2)*θ=(k*θ+θ)+θ by ring,show (↑k+1)*θ=k*θ+θ by ring]
   simp only [cos_add,hθ]
   linear_combination-(k:ℝ)*cos θ*cos (k*θ)*deg_sq hθ
private lemma beam_skew (hθ:sin θ=0) (t:ℝ):beam o M (-t) (t*cos θ)=o:=by
 by_contra hne
 let d:=dist (beam o M (-t) (t*cos θ)) o
 have hd:0<d:=dist_pos.mpr hne
 obtain ⟨n,hn⟩:=exists_nat_gt (C* |t| / d)
 have hC:=h.C_nn
 have hn0:(0:ℝ)<n:=lt_of_le_of_lt (by positivity) hn
 let k:ℤ:=2*n
 let x:=t/ (2*n)
 have ck:cos (k*θ)=1:=by
  clear hn hn0 x
  induction n with
  | zero=> simp [k]
  | succ n ih=>
   dsimp [k]
   push_cast
   rw [show 2*(↑n+1)*θ=(2*n*θ+θ)+θ by ring]
   simp only [cos_add,hθ,mul_zero,sub_zero]
   rw [mul_assoc,← sq,deg_sq hθ,mul_one]
   simpa [k] using ih
 have hx:(k:ℝ)*x=t:=by
  dsimp [x,k]
  push_cast
  field_simp
 have e:M k x o=beam o M (-t+x) (t*cos θ):=by
  rw [h.solve_deg hθ _ (.inl rfl) h.recu (by change 0≤k; unfold k; positivity),ck,← hx]
  ring_nf
 have hd' :d≤C* |x| + C* |x| :=by
  apply (dist_triangle _ (M k x o) _).trans
  refine add_le_add ?_ (h.speed ..)
  rw [e]
  simpa using h.beam_speed (-t) (t*cos θ) (-t+x) (t*cos θ)
 rw [div_lt_iff₀ hd] at hn
 rw [← hx,abs_mul,abs_of_pos (show (0:ℝ)<k by unfold k; push_cast; positivity)] at hn
 dsimp [k] at hn
 push_cast at hn
 apply lt_irrefl (0:ℝ)
 linear_combination hn+(n:ℝ)*hd'
omit h in
def vb (θ t:ℝ):=sin t/ sin θ
omit h in
def va (θ t:ℝ):=cos t- cos θ*vb θ t
private lemma formula (s:Set ℤ) (hs:s=Set.Ici 0∨ s=Set.univ)
   (hM: ∀ j∈ s,∀ x,M j x o=M (j+1) (2*cos θ*x) (M (j+2) (-x) o))
   (j:ℤ) (hj:j∈ s) (x:ℝ):
   M j x o=beam o M (va θ (j*θ)*x) (vb θ (j*θ)*x):=by
 by_cases hθ:sin θ=0
 · rw [h.solve_deg hθ s hs hM hj]
   apply dist_eq_zero.mp
   rw [h.beam_dist]
   apply dist_eq_zero.mpr
   simp only [va,vb,hθ,div_zero]
   convert h.beam_skew hθ (j*cos (j*θ)*x) using 2<;> ring
 have add {f:ℝ→ ℝ} (h: ∀ t,f (t-θ)+f (t+θ)=2*cos θ*f t) (j:ℤ):
    f (j*θ)+f (↑(j+2)*θ)=2*cos θ*f (↑(j+1)*θ):=by
   rw [← h]
   push_cast
   ring_nf
 refine h.solve s hs hM (fun j=> va θ (j*θ)) (fun j=> vb θ (j*θ))
   (by simp [va,vb]) (by simp [va,vb,hθ]) (add ?_) (add ?_) j hj x
 all_goals
   intro t
   simp [va,vb,sin_sub,sin_add,cos_sub,cos_add]
   ring
theorem formula_nn (j:ℤ) (hj:0≤j) (x:ℝ):
  M j x o=beam o M (va θ (j*θ)*x) (vb θ (j*θ)*x):=
 h.formula _ (.inl rfl) h.recu j hj x
theorem formula_all
  (hM: ∀ j x,M j x o=M (j+1) (2*cos θ*x) (M (j+2) (-x) o))
  (j:ℤ) (x:ℝ):
  M j x o=beam o M (va θ (j*θ)*x) (vb θ (j*θ)*x):=
 h.formula _ (.inr rfl) (fun j _=> hM j) j trivial x
end Roll
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming zero → S25zero, add → S25sum, of_abs_le → S25abs, trans → S25trans, trans_much → S25much
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much renaming add → S25add
private lemma g25zero:Much 2 (0:Hy ℝ) 1:=fun e=> one_ne_zero (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.eq_zero e)
private lemma g25down {a b:Hy ℝ} (n:0≤a) (u:a≤b) (h:Grow 2 b 1):Grow 2 a 1:=
 S25trans (S25abs ((abs_of_nonneg n).le.trans (u.trans (le_abs_self _)))) h
private lemma g25small {a b:Hy ℝ} (n:0≤a) (u:a≤b) (h:Much 2 b 1):Much 2 a 1:=
 S25much (S25abs ((abs_of_nonneg n).le.trans (u.trans (le_abs_self _)))) h
private lemma g25bound {a b c:Hy ℝ} (h:Much 2 c 1) (u:a-b≤c):AlmostLE 2 a b:=by
 refine S25much (S25abs ?_) h
 rw [abs_of_nonneg (le_max_right ..)]
 exact max_le (u.trans (le_abs_self _)) (abs_nonneg _)
structure CloudFog {X:Type*} (d:X→ X→ (fixed ℝ)):Prop where
 self (x):d x x=0
 sym (x y):d x y=d y x
 tri (x y z):d x z≤d x y+d y z
namespace CloudFog
variable {X:Type*} {d:X→ X→ (fixed ℝ)} (h:CloudFog d)
include h
lemma nonneg (x y):0≤d x y:=by
 linarith only [h.tri x y x,h.self x,h.sym y x]
lemma trans {x y z} (hxy:Much (2) (d x y) (1)) (hyz:Much (2) (d y z) (1)):Much (2) (d x z) (1):=by
 exact g25small (h.nonneg _ _) (h.tri x y z) (S25add hxy hyz)
lemma finite {x y o} (hx:Grow (2) (d x o) (1)) (hy:Grow (2) (d y o) (1)):Grow (2) (d x y) (1):=by
 exact g25down (h.nonneg _ _) (h.tri x o y) (S25sum hx (h.sym o y ▸ hy))
omit h in
def chrono (h:CloudFog d) (o:X):Setoid {x // Grow (2) (d x o) (1)} where
 r x y:=Much (2) (d x y) (1)
 iseqv:=⟨fun x=> by rw [h.self]; exact g25zero,
  fun w=> h.sym .. ▸ w,fun a b=> h.trans a b⟩
def Cloud (o:X):=Quotient (chrono h o)
variable {o:X}
def drop (x) (hx:Grow (2) (d x o) (1)):Cloud h o:=
 Quotient.mk _ ⟨x,hx⟩
lemma drop_eq {x y:X} (hx:Grow (2) (d x o) (1)) (hy:Grow (2) (d y o) (1)):
  h.drop x hx=h.drop y hy↔ Much (2) (d x y) (1):=
 Quotient.eq
lemma self_finite (x:X):Grow (2) (d x x) (1):=by rw [h.self]; exact S25zero _
lemma induction {P:Cloud h o→ Prop} (u:Cloud h o)
  (drop: ∀ x hx,P (h.drop x hx)):P u:=
 Quotient.inductionOn u fun z=> drop z.1 z.2
def sep:Cloud h o→ Cloud h o→ ℝ:=
 Quotient.lift₂ (fun x y=> sts (d x y)) (by
  rintro ⟨x,hx⟩ ⟨y,hy⟩ ⟨u,hu⟩ ⟨v,hv⟩ (hx' :Much (2) (d x u) (1)) (hy' :Much (2) (d y v) (1))
  change sts (d x y)=sts (d u v)
  apply ((has_sts (h.finite hx hy)).eq (has_sts (h.finite hu hv))).mpr
  apply AlmostLE.antisymm
  · apply g25bound (S25add hx' hy')
    linarith only [h.sym v y,h.tri x u y,h.tri u v y]
  · apply g25bound (S25add hx' hy')
    linarith only [h.sym u x,h.tri u x v,h.tri x y v])
instance:MetricSpace (Cloud h o) where
 dist:=h.sep
 dist_self:=by
  intro u
  induction u using h.induction with | drop x hx=>
   change sts (d x x)=0
   rw [h.self]; exact HasSt.zero.sts_eq
 dist_comm:=by
  intro u v
  induction u using h.induction with | drop x hx=>
  induction v using h.induction with | drop y hy=>
  exact congrArg sts (h.sym x y)
 dist_triangle:=by
  intro u v w
  induction u using h.induction with | drop x hx=>
  induction v using h.induction with | drop y hy=>
  induction w using h.induction with | drop z hz=>
  change sts (d x z)≤ sts (d x y)+sts (d y z)
  exact ((has_sts (h.finite hx hz)).le ((has_sts (h.finite hx hy)).add
   (has_sts (h.finite hy hz)))).mpr (AlmostLE.of_le (h.tri x y z))
 eq_of_dist_eq_zero:=by
  intro u v
  induction u using h.induction with | drop x hx=>
  induction v using h.induction with | drop y hy=>
  intro (k:sts (d x y)=0)
  have a:=((has_sts (h.finite hx hy)).eq HasSt.zero).mp k
  change Much 2 (d x y-0) 1 at a
  rw [sub_zero] at a
  exact (h.drop_eq _ _).mpr a
lemma has_dist {x y} (hx:Grow (2) (d x o) (1)) (hy:Grow (2) (d y o) (1)):
  HasSt (d x y) (dist (h.drop x hx) (h.drop y hy)):=
 has_sts (h.finite hx hy)
variable (f:X→ X) (hf: ∀ x y,d (f x) (f y)=d x y) (hf0:Grow (2) (d (f o) o) (1))
include hf hf0
lemma via_finite (x) (hx:Grow (2) (d x o) (1)):Grow (2) (d (f x) o) (1):=by
 exact g25down (h.nonneg _ _) (h.tri _ (f o) _) (S25sum (by rw [hf]; exact hx) hf0)
def via:Cloud h o→ Cloud h o:=
 Quotient.lift (fun x=> h.drop (f x) (h.via_finite f hf hf0 _ x.2)) (by
  intro x y hr
  apply (h.drop_eq _ _).mpr
  simpa only [hf] using (show Much (2) (d x y) (1) from hr))
lemma via_drop (x) (hx:Grow (2) (d x o) (1)):
  h.via f hf hf0 (h.drop x hx)=h.drop (f x) (h.via_finite f hf hf0 x hx):=
 rfl
lemma isometry_via:Isometry (h.via f hf hf0):=by
 apply Isometry.of_dist_eq
 intro u v
 induction u using h.induction with | drop x hx=>
 induction v using h.induction with | drop y hy=>
 rw [via_drop,via_drop]
 exact congrArg sts (hf x y)
end CloudFog
end OAI.NumberTheory.RankCircuits.Pas
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth Tally HMeasure
namespace NSA
namespace Scale
variable {G:Scale}
private theorem modWindow25 {b:Hy ℝ} (mb:G.Mod b) (t:Hy ℝ):G.Mod (min b (max (-b) t)):=by
 refine OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ?_) mb
 exact abs_le.mpr ⟨le_min (neg_le.mp (neg_le_abs _)) ((neg_le_neg (le_abs_self b)).trans
  (le_max_left ..)),(min_le_left ..).trans (le_abs_self _)⟩
def windowRes (G:Scale) (b:(fixed ℝ)) (mb:G.Mod b) (t:(fixed ℝ)):G.R:=
 G.res' (min b (max (-b) t)) (modWindow25 mb t)
theorem legal_windowRes:Legal (windowRes G):=by
 refine legal_fun fun _ _ x=> plot_fun fun _ r m _=> plot_fun fun _ u _ t=> ?_
 let z:=(x.reindex r).reindex u
 exact (legal_res'.map (Lift.plot_map₂ (min:ℝ→ ℝ→ ℝ) z
  (Lift.plot_map₂ (max:ℝ→ ℝ→ ℝ) (Lift.plot_map (fun b:ℝ=> -b) z) t))).app
   (plot_proof fun i=> modWindow25 (m (u i)) _)
theorem windowRes_eq {b t:(fixed ℝ)} (mb:G.Mod b) (ht: -b≤t) (ht' :t≤b):
  G.windowRes b mb t=G.res t:=by
 unfold windowRes
 change G.res _=_
 rw [max_eq_right ht,min_eq_right ht']
theorem lineInt_linear {a b:(fixed ℝ)} (e:a≤b) (ma:G.Mod a) (mb:G.Mod b)
  (f:(fixed ℝ)→ G.R) (hf: ∀ t,a<t→ t≤b→ f t=G.res t)
  :
  2*lineInt a b f=G.res b^ 2- G.res a^ 2:=by
 unfold lineInt
 have idt:reval (G.line a b ma mb) f=reval (G.line a b ma mb) G.res:=by
  have z: ∀ t∈ supp (G.line a b ma mb),G.Mod t:=by
   intro t e
   obtain ⟨l,r⟩:=line_supp e
   exact (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le
    (show |t| ≤ |(max |a| |b|)| from
     (abs_le.mpr ⟨by linarith [le_max_left |a| |b|,neg_le_abs a],
      by linarith [le_max_right |a| |b|,le_abs_self b]⟩).trans (le_abs_self _)))
      (ma.abs.max mb.abs))
  have x:=reval_approx_on (G.line a b ma mb) (f:=G.res) (g:=fun t=> t)
   (legal_fun fun _ _ k=> k) (fun t h=> res_approx (z t h))
  have y:=reval_approx_on (G.line a b ma mb) (f:=f) (g:=fun t=> t)
   (legal_fun fun _ _ k=> k) fun t h=> by
    rw [hf _ (line_supp h).1 (line_supp h).2]
    exact res_approx (z t h)
  exact (res_eq y).symm.trans (res_eq x)
 rw [idt,reval_line_id,max_eq_left (sub_nonneg.mpr (Piece.resMonoSand ma mb e))]
 ring
end Scale
end NSA
namespace HX.Obj.Flag
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} {V:C.Obj} {X:V.Flag} {a b:(fixed ℝ)}
private theorem slice25 {v:Hy ℝ} (e:a≤v) (u:v≤b) (ma:G.Mod a) (mv:G.Mod v) (mb:G.Mod b)
   (f:Hy ℝ→ G.R) (l:Legal f) (m:G.R):
   2*lineInt a v f*m=lineInt a b (fun t=> 2*f t*(if t≤v then m else 0)):=by
 have k:Legal (fun t=> m*2*f t):=legal_bin Scale.legal_mul (legalK _) l
 rw [mul_comm _ m,←mul_assoc,lineInt,lineInt,← reval_mul _ _ l,
   Scale.reval_line_restrict ma mv ma mb le_rfl u k]
 refine reval_congr _ ?_ ?_ ?_
 · exact legal_fun fun W _ x=> plot_ite ((legal_and.map (legal_truth.map
    (Lift.plot_map₂ (· < ·:ℝ→ ℝ→ Prop) (legal_auto a W) x))).app
    (legal_truth.map (Lift.plot_map₂ (· ≤ ·:ℝ→ ℝ→ Prop) x (legal_auto v W))))
     (k.map x) (legal_auto 0 W)
 · exact legal_bin Scale.legal_mul (legal_bin Scale.legal_mul (legalK _) l)
    (legal_fun fun W _ x=> plot_ite (legal_truth.map
     (Lift.plot_map₂ (· ≤ ·:ℝ→ ℝ→ Prop) x (legal_auto v W))) (legal_auto m W) (legal_auto 0 W))
 · intro t h
   simp only [(Scale.line_supp h).1,true_and]
   split<;> ring
set_option maxHeartbeats 500000 in
theorem Within.second (hx:X.Within a b) (e:a≤b) (ma:G.Mod a) (mb:G.Mod b)
   (f:(fixed ℝ)→ G.R) (hf: ∀ t,a<t→ t≤b→ f t=G.res t)
   (l:Legal f:=by assumption):
   X.pair X- G.res a^ 2*V.dim=lineInt a b (fun t=> 2*f t*(X.cut t).dim):=by
 obtain ⟨F,x,_,_⟩:=X.frame X
 rw [x.pair x]
 refine Eq.trans (b:=Scale.sum fun i=> lineInt a b
   (fun t=> 2*f t*(if t≤x.val i then F.mass i else 0))) ?_ ?_
 · rw [← F.sum_mass,← Scale.sum_mul _ F.legal_mass,← Scale.sum_sub
     (legal_bin Scale.legal_mul (legal_bin Scale.legal_mul x.legal_res x.legal_res) F.legal_mass)
     (legal_bin Scale.legal_mul (legalK _) F.legal_mass)]
   apply congrArg Scale.sum; funext i
   rcases (F.mass_nonneg i).eq_or_lt with h|h
   · simp only [← h,ite_self,mul_zero,sub_zero,lineInt_const e]
   obtain ⟨lo,hi⟩:=(x.within_iff _ _).mp hx i h
   rw [← sub_mul,x.res_eq,← sq,← Scale.lineInt_linear lo ma (x.mod i) f
     (fun t ht he=> hf t ht (he.trans hi))]
   exact slice25 lo hi ma (x.mod i) mb f l _
 · letI:=G.small_hFinite F.index
   have:=Scale.count_slim G (HFinset.univ F.index)
   let m:=count (HFinset.univ F.index)
   have k:Legal (fun i t=> 2*f t*(if t≤x.val i then F.mass i else 0)):=
     legal_fun fun _ _ y=> plot_fun fun W r _ a=>
      (Scale.legal_mul.map ((Scale.legal_mul.map (legal_auto 2 W)).app (l.map a))).app
       (plot_ite (legal_truth.map (Lift.plot_map₂ (· ≤ ·:ℝ→ ℝ→ Prop) a
        (x.legal_val.map (y.reindex r)))) (F.legal_mass.map (y.reindex r)) (legal_auto 0 W))
   refine (reval_comm m (G.line a b ma mb) k).trans ?_
   apply congrArg (reval (G.line a b ma mb)); funext t
   rw [(x.marks t).dim,← Scale.sum_mul _ (show Legal (fun i=> if t≤x.val i then F.mass i else 0) from
     legal_fun fun W _ p=> plot_ite (legal_truth.map (Lift.plot_map₂ (· ≤ ·:ℝ→ ℝ→ Prop)
      (legal_auto t W) (x.legal_val.map p))) (F.legal_mass.map p) (legal_auto 0 W))]
set_option maxHeartbeats 400000 in
theorem box.second (hx:X.box b) (b0:0≤b) (mb:G.Mod b):
  X.pair X- G.res b^ 2*V.dim=
   lineInt (-b) b (fun t=> 2*G.windowRes b mb t*(X.cut t).dim) mb.neg mb:=by
 rw [← neg_sq (G.res b),← Scale.res_neg]
 exact
  Within.second hx (neg_le_self b0) mb.neg mb (G.windowRes b mb) (fun _ h=> Scale.windowRes_eq mb h.le)
   (legal_fun fun W _ h=> (((Scale.legal_windowRes.map (legal_auto b W)).app (plot_proof fun _=> mb)).app h))
end HX.Obj.Flag
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.VF
open NSA Growth HX HX.Obj Square
variable {G:Scale} {κC:HX.Sig G} {C:HX G κC} [C.Rolls] {X Y:C.Obj} {g:Scale}
abbrev seen (d:G.R) (U:X.Sub):=U⊔ X.rollIm d
abbrev mass (d:G.R) (U:X.Sub):=U.leak (X.rollIm d)
theorem legal_seen:Legal (@seen G _ C _):=legal_fun fun _ _ h=> plot_fun fun _ r _ a=> plot_fun fun _ u _ b=>
 let z:=(h.reindex r).reindex u
 ((Sub.legal_sup.map z).app b).app ((Obj.legal_rollIm.map z).app (a.reindex u))
theorem legal_mass:Legal (@mass G _ C _):=legal_fun fun _ _ h=> plot_fun fun _ r _ a=> plot_fun fun _ u _ b=>
 let z:=(h.reindex r).reindex u
 ((Sub.legal_leak.map z).app b).app ((Obj.legal_rollIm.map z).app (a.reindex u))
namespace Seen
variable {d:G.R} {U V W:X.Sub}
theorem lower (d:G.R) (U:X.Sub):U≤ seen d U:=le_sup_left
theorem mono (d:G.R) (h:U≤V):seen d U≤ seen d V:=sup_le_sup h le_rfl
theorem formula (d:G.R) (U:X.Sub):
 mass d U=(seen d U).dim- (X.rollIm d).dim:=Sub.leak_eq ..
theorem mass_mono (d:G.R) (h:U≤V):
 mass d U≤ mass d V:=Sub.leak_mono_left h _
theorem mass_pos (d:G.R) (U:X.Sub):
 0≤ mass d U:=Sub.leak_nonneg ..
theorem approx (h:LeAt (g.eye G) (seen d U) (seen d V)):
  AlmostLE g.v (mass d U).val (mass d V).val:=by
 rw [formula,formula]
 rw [Scale.R.val_sub,Scale.R.val_sub]; exact B35.move h.approx_dim (by apply le_of_eq; abel)
theorem close (h:LeAt (g.eye G) (seen d U) (seen d V))
  (m:AlmostLE g.v (mass d V).val (mass d U).val):
  EqAt (g.eye G) (seen d U) (seen d V):=by
 rw [formula,formula] at m
 apply h.eq_of_approx_dim
 rw [Scale.R.val_sub,Scale.R.val_sub] at m; exact B35.move m (by apply le_of_eq; abel)
theorem incl (h:LeAt (g.eye G) (U) (seen d V)):LeAt (g.eye G) (seen d U) (seen d V):=by
 intro x hx
 obtain ⟨u,hu,r,hr,rfl⟩:=Sub.mem_sup.mp hx
 exact (seen d V).add_mem (h hu) ((show X.rollIm d≤ seen d V from le_sup_right) hr)
theorem through (f:Hom X Y) (d:G.R):f.image (X.rollIm d)≤Y.rollIm d:=by
 rw [f.image_rollIm]
 exact Sub.roll_le_rollIm ..
theorem through_seen (f:Hom X Y) (d:G.R) (U):
  f.image (seen d U)≤ seen d (f.image U):=by
 rw [seen,f.image_sup]; exact sup_le_sup le_rfl (through f d)
theorem image (f:Hom X Y) (h:LeAt (g.eye G) (seen d U) (seen d V)):
  LeAt (g.eye G) (seen d (f.image U)) (seen d (f.image V)):=
 incl <| Hom.image_leAt.mpr <| (LeAt.of_le (lower d U)).trans
  (h.trans <| Hom.image_leAt.mp <| LeAt.of_le (through_seen f d V))
theorem congr (f:Hom X Y) (h:EqAt (g.eye G) (seen d U) (seen d V)):
   EqAt (g.eye G) (seen d (f.image U)) (seen d (f.image V)):=
 ⟨image f h.1,image f h.2⟩
theorem reduce {κA:HX.Sig G} {A:HX G κA} {Z:A.Obj} {R:Z.Sub→ X.Sub} {B:G.R}
  (b:BarModel B R) (p:0≤d) (m:g.Mod d.val)
  {I J:Z.Sub} (h:LeAt (g.eye G) (I) (J)):
  LeAt (g.eye G) (seen d (R I)) (seen d (R J)):=by
 apply incl
 have a:(R I).leak (seen d (R J))≤d*I.leak J:=b.leak_sup le_rfl p _ _
 rw [Sub.leAt_eye]
 have e:=Scale.R.val_le.mpr a
 have q:=Scale.R.val_le.mpr ((R I).leak_nonneg (seen d (R J)))
 rw [Scale.R.val_zero] at q
 rw [Scale.R.val_mul,mul_comm] at e
 exact OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.trans_much
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow.of_abs_le ((abs_of_nonneg q).le.trans (e.trans (le_abs_self _)))) (h.tiny.mul_mod m)
theorem mass_gap (d:G.R) (h:U≤V):
  mass d V- mass d U=V.leak (seen d U):=by
 rw [mass,mass,← sup_eq_left.mpr h,Sub.sup_leak,add_sub_cancel_right,sup_eq_left.mpr h]
theorem mass_gap_image (d:G.R) (f:Hom X Y) (h:U≤V):
  mass d (f.image V)- mass d (f.image U)≤ mass d V- mass d U:=by
 rw [mass_gap d h,mass_gap d (f.image_mono h)]
 exact (Sub.leak_anti_right _ (through_seen f d U)).trans (f.leak_image_le ..)
theorem mass_sup (d:G.R) (U V:X.Sub):
  mass d (U⊔ V)≤ mass d U+mass d V:=by
 unfold mass
 rw [Sub.sup_leak]
 exact add_le_add (Sub.leak_anti_right _ le_sup_right) le_rfl
theorem pack (h:U≤V⊔ W) (r s:(fixed ℝ))
   (lo:AlmostLE g.v (r+s) (mass d U).val)
   (hi:AlmostLE g.v (mass d V).val r)
   (hi' :AlmostLE g.v (mass d W).val s):
   AlmostEq g.v (mass d V).val r∧ LeAt (g.eye G) (seen d V) (seen d U):=by
 have e:AlmostLE g.v (mass d (V⊔ W)).val ((mass d V).val+(mass d W).val):=by
   rw [← Scale.R.val_add]; exact B35.le (Scale.R.val_le.mpr (mass_sup d V W))
 constructor
 · refine B36.anti hi ?_
   have j:=B35.seq lo (B35.seq (B35.le (Scale.R.val_le.mpr (mass_mono d h))) e)
   exact B35.combine j hi' (by apply le_of_eq; abel)
 · exact (LeAt.of_le (mono d le_sup_left)).trans
    (close (LeAt.of_le (mono d h)) (B35.seq e (B35.seq (B35.plus hi hi') lo))).2
omit [C.Rolls] in
theorem image_add (f r:Hom X Y) (U:X.Sub):
  (f+r).image U≤f.image U⊔ r.image U:=by
 intro s y hy
 obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
 exact Sub.mem_sup.mpr ⟨_,Hom.mem_image.mpr ⟨x,hx,rfl⟩,
  _,Hom.mem_image.mpr ⟨x,hx,rfl⟩,by simp⟩
end Seen
end OAI.NumberTheory.RankCircuits.VF
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Real Classical
variable {I K:Type*} [Fintype I] [RCLike K]
lemma compress {h:ℝ} (hp:0≤h) (dim:(Nat.card I:ℝ)≤exp h) (M:Matrix I I K)
   (hm: ∀ i j,‖M i j‖ ≤ exp h):
   ∃ (U V:Matrix I I K) (t:Finset I),
     Guard (h+h+h) U∧ Guard (h+h+h) V∧
     (∀ i j,i∉ t→ V i j=0)∧ t.card=M.rank∧ M=U*V:=by
 let W:=(Matrix.toLpLin 2 2 M).range
 have hr:M.rank=Module.finrank K W:=by
   unfold W
   rw [Matrix.toLpLin_eq_toLin]
   exact M.rank_eq_finrank_range_toLin _ _
 obtain ⟨t,-,ht⟩:=Finset.le_card_iff_exists_subset_card.mp
   (by simpa using M.rank_le_card_width:M.rank≤(Finset.univ (α:=I)).card)
 let b:=(stdOrthonormalBasis K W).reindex
   (Fintype.equivOfCardEq (by simpa [hr] using ht.symm):Fin _≃ t)
 let x (j:I):W:=⟨WithLp.toLp 2 (M.col j),by
   refine ⟨WithLp.toLp 2 (Pi.single j 1),?_⟩
   simp only [Matrix.toLpLin_apply,Matrix.mulVec_single_one]⟩
 let U:=Matrix.of fun i k=> if p:k∈ t then (b ⟨k,p⟩).val i else 0
 let V:=Matrix.of fun k j=> if p:k∈ t then b.repr (x j) ⟨k,p⟩ else 0
 have hp2:=add_nonneg hp hp
 refine ⟨U,V,t,Guard.dense ?_ hp2 dim,Guard.dense ?_ hp2 dim,?_,ht,?_⟩
 · intro i k
   simp only [U,Matrix.of_apply]
   split
   · rename_i p
     refine (PiLp.norm_apply_le _ _).trans ?_
     exact (b.orthonormal.norm_eq_one ⟨k,p⟩).le.trans (one_le_exp_iff.mpr hp2)
   · simp [(exp_pos _).le]
 · intro k j
   simp only [V,Matrix.of_apply]
   split
   · refine (PiLp.norm_apply_le _ _).trans ?_
     rw [b.repr.norm_map]
     change ‖(x j).val‖ ≤ _
     rw [EuclideanSpace.norm_eq]
     apply sqrt_le_iff.mpr
     refine ⟨(exp_pos _).le,(Finset.sum_le_sum fun i _=>
      pow_le_pow_left₀ (norm_nonneg _) (hm i j) 2).trans ?_⟩
     rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← Nat.card_eq_fintype_card,
      exp_add,mul_pow]
     exact mul_le_mul_of_nonneg_right
      (dim.trans (by simpa using pow_le_pow_right₀ (one_le_exp_iff.mpr hp) (by decide:1≤2)))
      (sq_nonneg _)
   · simp [(exp_pos _).le]
 · intro i j p; simp [V,p]
 · ext i j
   rw [Matrix.mul_apply,← Fintype.sum_subtype_add_sum_subtype (· ∈ t)]
   rw [show (∑ k:{k // k∉ t},U i k*V k j)=0 from
     Finset.sum_eq_zero fun k _=> by simp [V,k.prop],add_zero]
   change (x j).val i=_
   conv_lhs=> rw [← b.sum_repr (x j)]
   simp only [Submodule.coe_sum,WithLp.ofLp_sum,Finset.sum_apply]
   exact Finset.sum_congr (by ext; simp) fun k _=> by simp [U,V,mul_comm]
lemma lantern_of_rank {h δ ε:ℝ} {S:I→ I→ Prop} (hp:0≤h)
  (dim:(Nat.card I:ℝ)≤exp h) {A B R:Matrix I I K}
  (a:Guard h A) (b:Guard h B) (r: ∀ i j,‖R i j‖ ≤ exp h)
  (supp: ∀ i j,¬ S i j→ B i j=0)
  (rank:(R.rank:ℝ)≤δ*Nat.card I)
  (err: ∀ i j,‖(A-B-R) i j‖ ≤ exp ε):Lantern (h+h+h) δ ε S A:=by
 obtain ⟨U,V,t,u,v,z,c,e⟩:=compress hp dim R r
 have h3:h≤h+h+h:=by linarith
 refine ⟨a.mono h3,B,U,V,t,b.mono h3,u,v,supp,z,c.symm ▸ rank,?_⟩
 intro i j; rw [tsum_fintype,← Matrix.mul_apply,← e]
 exact err i j
end OAI.NumberTheory.RankCircuits.Glaze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Real NumberField
variable {I:Type*}
def splitCoeff (s t:Bool):ℂ →+ ℝ:=
 if s=t then Complex.reAddGroupHom
 else if s then-Complex.imAddGroupHom else Complex.imAddGroupHom
def splitMat (A:Matrix I I ℂ):Matrix (I× Bool) (I× Bool) ℝ:=
 Matrix.of fun i j=> splitCoeff i.2 j.2 (A i.1 j.1)
lemma split_mul (s t:Bool) (z w:ℂ):
  splitCoeff s t (z*w)= ∑ u,splitCoeff s u z*splitCoeff u t w:=by
 cases s<;> cases t<;> simp [splitCoeff]<;> ring
lemma split_le (s t:Bool) (z:ℂ): ‖splitCoeff s t z‖ ≤ ‖z‖ :=by
 unfold splitCoeff
 split
 · exact Complex.abs_re_le_norm _
 split
 · simpa [Real.norm_eq_abs] using Complex.abs_im_le_norm z
 · exact Complex.abs_im_le_norm _
lemma Guard.splitMat [Finite I] {h} {A:Matrix I I ℂ} (a:Guard h A):
  Guard (h+1) (splitMat A):=by
 cases nonempty_fintype I
 rw [Guard.iff]; rintro ⟨i,s⟩
 rw [Fintype.sum_prod_type]
 have w (t) (z:ℂ):weight (splitCoeff s t z)≤weight z:=by
  by_cases hz:z=0
  · simp [hz]
  rw [weight]
  split
  · exact weight_nn _
  exact max_le (weight_ne hz) ((split_le ..).trans (norm_weight _))
 rw [Finset.sum_comm]
 refine (Finset.sum_le_sum fun t _=>
  (Finset.sum_le_sum fun j _=> w t (A i j)).trans (Guard.iff.mp a i)).trans ?_
 simp only [Fintype.sum_bool,← mul_two,exp_add]
 exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
lemma Lantern.splitMat [Finite I] {h δ ε} {S} {A:Matrix I I ℂ} (a:Lantern h δ ε S A):
   Lantern (h+1) δ ε (fun i j=> S i.1 j.1) (splitMat A):=by
 cases nonempty_fintype I
 obtain ⟨g,B,U,V,t,b,u,v,o,z,c,e⟩:=a
 refine ⟨g.splitMat,Glaze.splitMat B,Glaze.splitMat U,Glaze.splitMat V,t×ˢ Finset.univ,
   b.splitMat,u.splitMat,v.splitMat,?_,?_,?_,?_⟩
 · intro i j bad; simp [Glaze.splitMat,o _ _ bad]
 · intro i j bad
   simp at bad
   simp [Glaze.splitMat,z _ _ bad]
 · rw [Finset.card_product,Nat.cast_mul,Nat.card_prod,Nat.cast_mul,← mul_assoc,
    Finset.card_univ,← Nat.card_eq_fintype_card]
   exact mul_le_mul_of_nonneg_right c (by positivity)
 intro i j
 have w:=(split_le i.2 j.2 _).trans (e i.1 j.1)
 rw [tsum_fintype,map_sub,map_sub,map_sum] at w
 rw [tsum_fintype,Fintype.sum_prod_type]
 simpa only [split_mul] using! w
variable {K:Type*} [Field K]
def render (A:Matrix I I K):Matrix (I× Arch K) (I× Arch K) ℝ:=
 open Classical in Matrix.of fun i j =>
  (if j.2=i.2 then (i.2 (A i.1 j.1)).re else 0)+
  (if j.2=star i.2 then (i.2 (A i.1 j.1)).im else 0)
lemma render_hart [NumberField K] [Fintype I] (A:Matrix I I K) (x:I→ K)
  (i:I) (g:Arch K):
  (render A).mulVec (fun j=> hart j.2 (x j.1)) (i,g)=hart g (A.mulVec x i):=by
 classical
 simp only [render,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
  Matrix.of_apply,map_sum]
 refine Finset.sum_congr rfl fun j _=> ?_
 rw [show hart g (A i j*x j)=
  (g (A i j)).re*hart g (x j)+(g (A i j)).im*hart (star g) (x j) from by
   rw [hart_star,hart_def,hart_def,map_mul,Complex.mul_re,Complex.mul_im]; ring]
 simp only [add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,
  Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
open NumberField.InfinitePlace
def side (v:InfinitePlace K):Bool→ Arch K
 | false=> v.embedding
 | true=> star v.embedding
lemma mk_side (v:InfinitePlace K) (b):InfinitePlace.mk (side v b)=v:=by
 cases b
 · exact mk_embedding v
 exact (mk_conjugate_eq _).trans (mk_embedding v)
variable [IsTotallyComplex K]
lemma star_ne (g:Arch K):star g≠ g:=
 fun e=> IsTotallyComplex.complexEmbedding_not_isReal g (ComplexEmbedding.isReal_iff.mpr e)
def hueChart:InfinitePlace K× (I× Bool)≃ I× Arch K:=
 Equiv.ofBijective (fun x=> (x.2.1,side x.1 x.2.2)) (by
  constructor
  · rintro ⟨v,i,b⟩ ⟨w,j,c⟩ e
    dsimp at e
    obtain ⟨rfl,eq⟩:=Prod.mk.inj e
    have ev:v=w:=by rw [←mk_side v b,eq,mk_side]
    subst w
    cases b<;> cases c
    · rfl
    · exact (star_ne _ eq.symm).elim
    · exact (star_ne _ eq).elim
    · rfl
  · rintro ⟨i,g⟩
    rcases mk_eq_iff.mp (mk_embedding (InfinitePlace.mk g)) with h|h
    · exact ⟨(_,i,false),Prod.ext rfl h⟩
    · exact ⟨(_,i,true),Prod.ext rfl h⟩)
lemma lantern_render [NumberField K] [Finite I] {A:Matrix I I K} {h δ ε:ℝ}
  {P:InfinitePlace K× I→ InfinitePlace K× I→ Prop}
  (H: ∀ v,Lantern h δ ε (fun i j=> P (v,i) (v,j)) (A.map v.embedding)):
  Lantern (h+1) δ ε
    (fun i j=> P (InfinitePlace.mk i.2,i.1) (InfinitePlace.mk j.2,j.1)) (render A):=by
 have e:render A=tile hueChart (fun v=> splitMat (A.map v.embedding)):=by
  apply tile_of
  · intro v w i j h
    change render A (i.1,side v i.2) (j.1,side w j.2)=0
    have n:side w j.2≠ side v i.2:=fun he=> h (by rw [←mk_side v i.2,←he,mk_side])
    have m:side w j.2≠ star (side v i.2):=fun he=> h (by
     rw [←mk_side w j.2,he]
     exact ((mk_conjugate_eq _).trans (mk_side _ _)).symm)
    simp [render,n,m]
  · rintro v ⟨i,b⟩ ⟨j,c⟩
    change render A (i,side v b) (j,side v c)=_
    cases b<;> cases c<;>
     simp [render,splitMat,splitCoeff,side,star_ne,Ne.symm (star_ne v.embedding)]
 rw [e]
 refine lantern_tile hueChart (fun v=> (H v).splitMat.widen fun i j p=> ?_)
 change P (InfinitePlace.mk (side v i.2),_) (InfinitePlace.mk (side v j.2),_)
 rwa [mk_side,mk_side]
end OAI.NumberTheory.RankCircuits.Glaze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas.Roll
open Real Filter
open scoped Topology
def returns (θ:ℝ) (i:ℤ):Filter ℤ:=
 atTop⊓ comap (fun j:ℤ=> Circle.exp (j*θ)) (𝓝 (Circle.exp (i*θ)))
lemma returns_atTop (θ:ℝ) (i:ℤ):returns θ i≤atTop:=inf_le_left
instance (θ:ℝ) (i:ℤ):NeBot (returns θ i):=by
 simp only [returns,← zsmul_eq_mul,Circle.exp_zsmul]
 rw [neBot_inf_comap_iff_map,inf_comm]
 exact mapClusterPt_atTop_zpow_iff_pow.mpr (mapClusterPt_self_zpow_atTop_pow ..)
def wobble (θ C x:ℝ) (i j:ℤ):ℝ:=
 C*(|va θ (j*θ)*x- va θ (i*θ)*x| + |vb θ (j*θ)*x- vb θ (i*θ)*x|)
lemma tendsto_wobble (θ C x:ℝ) (i:ℤ):
  Tendsto (wobble θ C x i) (returns θ i) (𝓝 0):=by
 have h:Tendsto (fun j:ℤ=> Circle.exp (j*θ):ℤ→ Circle)
   (returns θ i) (𝓝 (Circle.exp (i*θ))):=map_le_iff_le_comap.mpr inf_le_right
 have h' :Tendsto (fun j:ℤ=> (Circle.exp (j*θ):ℂ)) (returns θ i)
   (𝓝 (Circle.exp (i*θ):ℂ)):=continuous_subtype_val.continuousAt.tendsto.comp h
 have hc:Tendsto (fun j:ℤ=> cos (j*θ)) (returns θ i) (𝓝 (cos (i*θ))):=by
  simpa only [Function.comp_def,Circle.coe_exp,Complex.exp_ofReal_mul_I_re] using
   Complex.continuous_re.continuousAt.tendsto.comp h'
 have hs:Tendsto (fun j:ℤ=> sin (j*θ)) (returns θ i) (𝓝 (sin (i*θ))):=by
  simpa only [Function.comp_def,Circle.coe_exp,Complex.exp_ofReal_mul_I_im] using
   Complex.continuous_im.continuousAt.tendsto.comp h'
 have hb:=hs.div_const (sin θ)
 have ha:=hc.sub (hb.const_mul (cos θ))
 suffices Tendsto (wobble θ C x i) (returns θ i) (𝓝 (wobble θ C x i i)) by
  simpa [wobble] using this
 exact ((((ha.mul_const _).sub_const _).abs).add (((hb.mul_const _).sub_const _).abs)).const_mul _
variable {X:Type*} [MetricSpace X] {o:X} {M:ℤ→ ℝ→ X→ X} {θ C:ℝ}
 (h:Roll o M θ C)
include h
lemma le_wobble
  (hM: ∀ j x,M j x o=M (j+1) (2*cos θ*x) (M (j+2) (-x) o))
  (i j:ℤ) (x:ℝ):dist (M j x o) (M i x o)≤wobble θ C x i j:=by
 rw [h.formula_all hM,h.formula_all hM]
 exact h.beam_speed ..
lemma returns_zero (x:ℝ):
  Tendsto (fun j=> M j x o) (returns θ 0) (𝓝 (M 0 x o)):=by
 rw [tendsto_iff_dist_tendsto_zero]
 apply squeeze_zero' (Eventually.of_forall fun _=> dist_nonneg) _ (tendsto_wobble θ C x 0)
 filter_upwards [eventually_ge_atTop (0:ℤ) |>.filter_mono (returns_atTop θ 0)] with j hj
 rw [h.formula_nn j hj,h.formula_nn 0 le_rfl]
 exact h.beam_speed ..
theorem zero_le (x:ℝ) (y:X) (B:ℝ) (hpos: ∀ j:ℤ,0<j→ dist (M j x o) y≤B):
  dist (M 0 x o) y≤B:=by
 apply le_of_tendsto ((h.returns_zero x).dist tendsto_const_nhds)
 exact (eventually_gt_atTop (0:ℤ) |>.filter_mono (returns_atTop θ 0)).mono hpos
end OAI.NumberTheory.RankCircuits.Pas.Roll
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Arrow
open OAI.NumberTheory.RankCircuits NSA HX HX.Obj
variable {G:Scale} {kx:HX.Sig G} {C:HX G kx} {V:C.Obj}
namespace Chime
abbrev mask (V:C.Obj):Chime V:=
 { ua:=fst (V:=V),ub:=snd (V:=V),a:=inl (V:=V),b:=inr (V:=V) }
abbrev add (V:C.Obj):Chime V:=
 { ua:=fst (V:=V),ub:=fst (V:=V),uc:=fst (V:=V)
   a:=inr (V:=V),b:=inr (V:=V),c:= -inr (V:=V) }
abbrev slide (V:C.Obj) (s t:AW V V):Chime V:=
 { ua:=fst (V:=V),ub:=t.comp (fst (V:=V)),a:=(inr (V:=V)).comp s,b:= -inr (V:=V) }
abbrev square (V:C.Obj):Chime V:=
 { ua:=fst (V:=V),ub:=fst (V:=V),ac:=Knobs.id _,c:=inr (V:=V),d:= -inr (V:=V) }
variable [V.Whole] {a b c d:Hom V V} {X Y:(Du V).Sub}
@[local simp] private theorem lift_fst:
 (Du V).byMap V (fst (V:=V))=Hom.fst .. :=rfl
@[local simp] private theorem lift_snd:
 (Du V).byMap V (snd (V:=V))=Hom.snd .. :=rfl
@[local simp] private theorem lift_inl:
 V.byMap (Du V) (inl (V:=V))=Hom.inl .. :=rfl
@[local simp] private theorem lift_inr:
 V.byMap (Du V) (inr (V:=V))=Hom.inr .. :=rfl
@[local simp] private theorem lift_neg {U:C.Obj} [U.Whole] (f:AW V U):
  V.byMap U (-f)= -V.byMap U f:=by
 apply Hom.ext; intro; apply El.raw_inj.mp; simp
theorem keeps (h:(mask V).Echo X Y a b c d):
  (a.prod b).image X≤Y:=by
 intro s y hy
 obtain ⟨x,hx,rfl⟩:=Hom.mem_image.mp hy
 convert h.mem x hx using 1
 apply El.ext<;> simp [answer,response]
theorem adds (h:(add V).Echo a.graph a.graph a b c d):c=a+b:=by
 apply Hom.ext
 intro x
 have he:=h.mem (x.pair (a x)) (by simp)
 symm
 rw [←sub_eq_zero]; symm
 simpa [add,answer,response,← sub_eq_add_neg] using he
theorem slides {s t} (h:(slide V s t).Echo a.graph a.graph a b c d):
  (V.byMap V s).comp a=b.comp (V.byMap V t):=by
 apply Hom.ext
 intro x
 have he:=h.mem (x.pair (a x)) (by simp)
 rw [←sub_eq_zero]; symm
 simpa [slide,answer,response,byMap_comp _ V _ _ _,← sub_eq_add_neg] using he
theorem squares (h:(square V).Echo a.graph a.graph a b c d):c.comp a=d.comp b:=by
 apply Hom.ext
 intro x
 have he:=h.mem (x.pair (a x)) (by simp)
 rw [←sub_eq_zero]; symm
 simpa [square,answer,response,← sub_eq_add_neg] using he
abbrev twice (V:C.Obj) (s:AW V V):AW (Du (Du V)) (Du V):=
 (snd (V:=Du V))+(s.prod s).comp (fst (V:=Du V))
theorem keeps_plain (s:AW V V)
  (h:((X.zone.prod X.zone).image (twice V s)).dim≤X.dim):
  ((V.byMap V s).prod (V.byMap V s)).image X≤X:=by
 let f:=(Du (Du V)).byMap (Du V) (twice V s)
 let g:=(V.byMap V s).prod (V.byMap V s)
 have on {u} (x y:(Du V).El u):f (x.pair y)=y+g x:=by
  apply El.raw_inj.mp
  rw [raw_byMap]
  simp [g,twice,fst,snd]
 have hx:X=f.image (X.prod X):=by
  apply Sub.eq_of_le_of_dim_ge
  · intro t y hy
    exact Hom.mem_image.mpr ⟨(El.pair 0 y),by simp [hy],by rw [on]; simp⟩
  · rw [Sub.dim_zone,zone_byMap_image]; exact h
 intro t y hy
 obtain ⟨x,hx',rfl⟩:=Hom.mem_image.mp hy
 rw [hx]
 exact Hom.mem_image.mpr ⟨x.pair 0,by simp [hx'],by rw [on,zero_add]⟩
theorem isGraph (h:X.zone.dim≤V.dim)
  (d:V.dim≤(X.zone.image (fst (V:=V))).dim):X.IsGraph ⊤ :=by
 rw [Sub.isGraph_iff,leAt_top,leAt_top]
 have dom:X.dom= ⊤ :=by
  apply Sub.eq_of_le_of_dim_ge le_top
  rw [Sub.dim_top,Sub.dim_zone,Sub.zone_dom]
  exact d
 refine ⟨dom.ge,(Sub.eq_of_le_of_dim_ge bot_le ?_).ge⟩
 have k:=X.dim_vert_add_dom
 rw [dom,Sub.dim_top,Sub.dim_zone X] at k
 rw [Sub.dim_bot]
 linarith only [k,h]
theorem active {e:G.R}
  (d:V.dim≤(a.graph.zone.image (snd (V:=V))).dim+e):
  a.ker.dim≤e:=by
 have r:a.range=(Hom.snd V V).image a.graph:=by
  apply Sub.ext; intro x; simp [Hom.mem_image,Hom.mem_range,El.exists_pair]
 have k:=a.dim_ker_add_range
 rw [r,Sub.dim_zone ((Hom.snd V V).image _)] at k
 rw [← lift_snd,zone_byMap_image] at k
 linarith only [k,d]
end Chime
end OAI.NumberTheory.EllipticRank.Arrow
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Obj
structure Jam (z:Plates true) (g:GridAction z.toSheets) where
 op {x}:z.Width x→ Hom (z.V x) (z.V x)
 legal_op:Legal (@op)
 clean {x} (hx:z.Width x):z.height (op hx).graph.zone=0
 strut {x y M} (hx:z.Width x) (hy:z.Width y)
  (h:Descends (z.V x) (z.V y) (g.strut M)):
  h.hom.Links (op hx) (op hy)
 ev {s x} (hs:z.Live s∨ z.Extra s) (hx:z.Width x) (hy:z.Width s.mu):
  (z.ev s x).Links (op hx) (op hy)
 br {s A} (hs:z.Live s) (ha:z.CheapB A):
  (z.br s A).Links (op hs.mu) (op hs.mu)
namespace Jam
variable {z:Plates true} {g:GridAction z.toSheets} (j:Jam z g)
abbrev first:Hom (z.V 1) (z.V 1):=j.op ⟨zero_le_one,Scale.mod_one _⟩
theorem live_ev {s x} (hs:z.Live s) (hx:z.Width x):
  (z.ev s x).Links (j.op hx) (j.op hs.mu):=
 j.ev (.inl hs) hx _
theorem vx [SectionPage z] {x y A} (h:z.Pass x y A):
  (z.vx x y A).Links (j.op h.left) (j.op h.right):=by
 have d:=z.vx_desc h
 rw [← g.strut_table h.ok] at d
 obtain ⟨p,e⟩:=d
 rw [e]
 exact j.strut _ _ p
end Jam
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
namespace Dense
namespace Runner
variable {n:(fixed ℕ)}
def num (n:(fixed ℕ)) (hn:G.Mod n):G.Integer:=
 ⟨n,by change G.Mod (↑(↑n:(fixed ℤ))); simpa⟩
lemma legal_num:Legal (@num G):=legal_fun fun _ _ h=> plot_fun fun _ r _ _=>
 Lift.plot_map (fun n:ℕ=> (n:ℤ)) (h.reindex r)
lemma val_lt (i:HFin n):hval i<n:=by
 obtain ⟨j,N,h⟩:=exists_rep_hy n
 obtain ⟨r,a,k⟩:=(rep_hfin h).exists_rep i
 exact (plt (rep_hval (h.reidx r) k) (h.reidx r)).mpr (Filter.Eventually.of_forall fun u=> (a u).isLt)
lemma mod_val (i:HFin n) (hn:G.Mod n):G.Mod (hval i):=by
 have h:(hval i:(fixed ℝ))<n:=hnatCast_lt.mpr (val_lt i)
 exact (let _s0:=hnatCast (hval i);
let _s1:=Tropic.Kit.mk (NSA.Obj.El (fixed ℝ));
let _s2:=Tropic.Step.one _s1;
let _s3:=Tropic.Step.two _s1;
let _s4:=Tropic.Op.sub _s1 (hnatCast n) _s0;
let _s5:=Tropic.Basis.mk (nat_lit 7) (Tropic.fork _s1 (nat_lit 1) (Tropic.fork _s1 (nat_lit 0) (fun (h:ℕ)=> _s2) fun (h:ℕ)=> _s0) (Tropic.fork _s1 (nat_lit 2) (fun (h:ℕ)=> hnatCast n) fun (h:ℕ)=> _s4));
let _s6:=Tropic.spot_intro _s1 _s5 (nat_lit 2) (hnatCast n) (nat_lit 7) (Eq.refl (hnatCast n)) (Eq.refl (nat_lit 7));
let _s7:=Tropic.spot_intro _s1 _s5 (nat_lit 1) _s0 (nat_lit 7) (Eq.refl _s0) (Eq.refl (nat_lit 7));
let _s8:=Tropic.spot_intro _s1 _s5 (nat_lit 0) _s2 (nat_lit 7) (Eq.refl _s2) (Eq.refl (nat_lit 7));
let _s9:=Tropic.spot_intro _s1 _s5 (nat_lit 3) _s4 (nat_lit 7) (Eq.refl _s4) (Eq.refl (nat_lit 7));
Classical.byContradiction fun (h_1: ¬Scale.Mod G _s0)=> (fun (h: ¬Tropic.Cmp _s1 (Scale.v G) _s0 _s2) (h_2: ¬Tropic.Good _s1 false false _s2) (h_3:Tropic.Cmp _s1 (Scale.v G) (hnatCast n) _s2) (h_4: ¬Tropic.Good _s1 false false (hnatCast n)) (h_5:Tropic.Cmp _s1 _s3 _s0 (hnatCast n)) (h_6: ¬Tropic.Good _s1 false false _s0)=> Tropic.Mag.finish _s1 (Scale.v G) (Tropic.Mag.forceOut _s1 _s5 (Scale.v G) (Scale.v G) _s2 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 0))) _s8 _s0 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))) _s7 h h_2 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))))) (Tropic.Mag.plus _s1 _s5 (Scale.v G) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))))) (Tropic.Mag.weak _s1 _s5 (Scale.v G) (Scale.v G) (hnatCast n) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) _s6 _s2 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 0))) _s8 h_3 h_4 (Tropic.Mag.rootMark _s1 (Scale.v G))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))))) (Tropic.Mag.weak _s1 _s5 (Scale.v G) _s3 _s0 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))) _s7 (hnatCast n) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) _s6 h_5 h_6 (Tropic.Mag.twoMark _s1 (Scale.v G)))) (Tropic.checked _s1 _s5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 0))))) (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 0))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))))) (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))))))) (nat_lit 7) (Eq.refl (nat_lit 7)) (Eq.refl true)))) h_1 ((fun (h: ¬Tropic.Good _s1 true true _s2) (h_2:Tropic.Good _s1 false false _s2)=> h (Tropic.Step.of_zero _s1 _s2 true h_2)) (Tropic.Step.pos_one _s1)) hn (Tropic.Step.cmp_link _s1 _s3 _s0 (hnatCast n) ((fun (h:Tropic.Good _s1 true false _s4) (h_2: ¬Tropic.Good _s1 true true _s0)=> Classical.byContradiction fun (h_3: ¬Tropic.Cmp _s1 _s3 _s0 (hnatCast n))=> (fun (h: ¬Tropic.Cmp _s1 _s3 _s0 (hnatCast n)) (h_4:Tropic.Good _s1 true false _s4) (h_5: ¬Tropic.Good _s1 true true _s0)=> Tropic.Lin.finish _s1 _s5 true _s0 true (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))) _s7 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))))) (Tropic.Lin.plus _s1 _s5 true _s0 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))))) (Tropic.Lin.ofZero _s1 _s5 true _s0 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))))) (Tropic.Lin.rzNeg _s1 _s5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))))) (Tropic.Lin.radd _s1 _s5 _s4 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) _s9 _s0 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))) _s7 (hnatCast n) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) _s6 (Tropic.Op.subRow _s1 (hnatCast n) _s0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3)))) (Tropic.Lin.plus _s1 _s5 true _s0 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))) (Tropic.Lin.ofSmall _s1 _s5 true _s0 true (hnatCast n) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) _s6 h) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Lin.ofGood _s1 _s5 true _s0 false _s4 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) _s9 h_4))) (nat_lit 0) (Tropic.checked _s1 _s5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (nat_lit 1)))) (nat_lit 7) (Eq.refl (nat_lit 7)) (Eq.refl true)) h_5) h_3 h h_2) ((fun (h: ¬Tropic.Good _s1 true true _s4)=> Classical.byContradiction fun (h_2: ¬Tropic.Good _s1 true false _s4)=> h (Tropic.Step.sign_cover _s1 _s4 h_2)) ((fun (h: ¬Tropic.Op.le _s1 (hnatCast n) _s0) (h_2:Tropic.Good _s1 true true _s4)=> h (Iff.mpr (Tropic.Op.leSub _s1 (hnatCast n) _s0) h_2)) (Iff.mp (Tropic.Op.ltNot _s1 _s0 (hnatCast n)) h))) ((fun (h:Tropic.Good _s1 true false _s0) (h_2: ¬Tropic.Good _s1 false false _s0) (h_3:Tropic.Good _s1 true true _s0)=> h_2 (Tropic.Step.sign_zero _s1 _s0 h h_3)) (trop_hnatCast (hval i)) (Tropic.Step.cmp_z _s1 (Scale.v G) _s0 _s2 h_1))) (Tropic.Step.cmp_z _s1 (Scale.v G) _s0 _s2 h_1)) ((fun (h:Tropic.Good _s1 true false _s4) (h_2: ¬Tropic.Good _s1 true true _s0)=> Classical.byContradiction fun (h_3: ¬Tropic.Cmp _s1 _s3 _s0 (hnatCast n))=> (fun (h: ¬Tropic.Cmp _s1 _s3 _s0 (hnatCast n)) (h_4:Tropic.Good _s1 true false _s4) (h_5: ¬Tropic.Good _s1 true true _s0)=> Tropic.Lin.finish _s1 _s5 true _s0 true (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))) _s7 (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))))) (Tropic.Lin.plus _s1 _s5 true _s0 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))))) (Tropic.Lin.ofZero _s1 _s5 true _s0 (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))))) (Tropic.Lin.rzNeg _s1 _s5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))))) (Tropic.Lin.radd _s1 _s5 _s4 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) _s9 _s0 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1))) _s7 (hnatCast n) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) _s6 (Tropic.Op.subRow _s1 (hnatCast n) _s0)))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3)))) (Tropic.Lin.plus _s1 _s5 true _s0 (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))) (Tropic.Lin.ofSmall _s1 _s5 true _s0 true (hnatCast n) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2))) _s6 h) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Lin.ofGood _s1 _s5 true _s0 false _s4 (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) _s9 h_4))) (nat_lit 0) (Tropic.checked _s1 _s5 (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.plus (Tropic.Pack.plus (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))))) (Tropic.Pack.plus (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 2)))) (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 3))))) (Tropic.Pack.swap (Tropic.Pack.times (Tropic.Pack.swap (Tropic.Pack.spot (Nat.pow (nat_lit 7) (nat_lit 1)))) (nat_lit 1)))) (nat_lit 7) (Eq.refl (nat_lit 7)) (Eq.refl true)) h_5) h_3 h h_2) ((fun (h: ¬Tropic.Good _s1 true true _s4)=> Classical.byContradiction fun (h_2: ¬Tropic.Good _s1 true false _s4)=> h (Tropic.Step.sign_cover _s1 _s4 h_2)) ((fun (h: ¬Tropic.Op.le _s1 (hnatCast n) _s0) (h_2:Tropic.Good _s1 true true _s4)=> h (Iff.mpr (Tropic.Op.leSub _s1 (hnatCast n) _s0) h_2)) (Iff.mp (Tropic.Op.ltNot _s1 _s0 (hnatCast n)) h))) ((fun (h:Tropic.Good _s1 true false _s0) (h_2: ¬Tropic.Good _s1 false false _s0) (h_3:Tropic.Good _s1 true true _s0)=> h_2 (Tropic.Step.sign_zero _s1 _s0 h h_3)) (trop_hnatCast (hval i)) (Tropic.Step.cmp_z _s1 (Scale.v G) _s0 _s2 h_1))) (Tropic.Step.cmp_z _s1 (Scale.v G) _s0 _s2 h_1))
end Runner
scoped instance:SMul G.Integer (X.El s):=⟨fun a x=> Hom.scalar X a x⟩
scoped instance:SMul G.Integer (Hom X Y):=⟨fun a f=> (Hom.scalar Y a).comp f⟩
lemma smul_el (a:G.Integer) (x:X.El s):a• x=Hom.scalar X a x:=rfl
@[simp] lemma smul_apply (a:G.Integer) (f:Hom X Y) (x:X.El s):
 (a• f) x=a• f x:=Hom.comp_apply ..
@[simp] lemma map_smul (a:G.Integer) (f:Hom X Y) (x:X.El s):
 f (a• x)=a• f x:=f.scalar_natural_apply ..
scoped instance:Module G.Integer (X.El s):={
 one_smul:=by simp [smul_el]
 mul_smul:=by simp [smul_el]
 smul_zero:=by simp [smul_el]
 smul_add:=by simp [smul_el],add_smul:=by simp [smul_el]
 zero_smul:=by simp [smul_el] }
scoped instance:Module G.Integer (Hom X Y):={
 one_smul f:=by apply Hom.ext; intro; simp
 mul_smul a b f:=by apply Hom.ext; intro; simp [mul_smul]
 smul_zero a:=by apply Hom.ext; intro; simp
 smul_add a f g:=by apply Hom.ext; intro; simp [smul_add],add_smul a b f:=by apply Hom.ext; intro; simp [add_smul]
 zero_smul f:=by apply Hom.ext; intro; simp }
lemma legal_hsmul:Legal (fun X Y:C.Obj=>
  (· • · :G.Integer→ (Hom X Y)→ (Hom X Y))):=by
 change Legal (fun _ _ a f=> Hom.comp (Hom.scalar _ a) f)
 exact legal_fun fun _ _ x=> plot_fun fun _ t _ y=> plot_fun fun _ u _ a=> plot_fun fun _ r _ f=>
  let z:=(y.reindex u).reindex r
  ((((Hom.legal_comp.map (((x.reindex t).reindex u).reindex r)).app z).app z).app
   ((Hom.legal_scalar.map z).app (a.reindex r))).app f
lemma legal_esmul:Legal (fun X:C.Obj=>
  (· • · :G.Integer→ X.El s→ X.El s)):=by
 change Legal (fun (X:C.Obj) a (x:X.El s)=> Hom.scalar X a x)
 exact legal_fun fun _ _ x=> plot_fun fun _ t _ a=> plot_fun fun _ u _ f=>
  let z:=(x.reindex t).reindex u
  (((Hom.legal_apply.map z).app z).app ((Hom.legal_scalar.map z).app (a.reindex u))).app f
@[simp] lemma fst_smul (a:G.Integer) (x:(Obj.prod X Y).El s):
 (a• x).fst=a• x.fst:=by rw [← Hom.fst_apply,Dense.map_smul,Hom.fst_apply]
@[simp] lemma snd_smul (a:G.Integer) (x:(Obj.prod X Y).El s):
 (a• x).snd=a• x.snd:=by rw [← Hom.snd_apply,Dense.map_smul,Hom.snd_apply]
@[simp] lemma eval_smul {W:I→ C.Obj} (a:G.Integer) (x:(Obj.pi W).El s) (i:I):
 (a• x).eval i=a• x.eval i:=map_smul ..
@[simp] lemma entry_smul {W:I→ C.Obj} {Z:J→ C.Obj} (a:G.Integer)
 (f:Hom (Obj.pi Z) (Obj.pi W)) (i j):
 (a• f).entry i j=a• f.entry i j:=by apply Hom.ext; intro; simp [Hom.entry_apply]
lemma smul_mem (a:G.Integer) {x:X.El s} {U:X.Sub} (h:U.contains x):
  U.contains (a• x):=by
 rw [← U.proj_eq_zero,map_smul,U.proj_eq_zero.mpr h,smul_zero]
class Flat (X:C.Obj):Prop where
 inj {a:G.Integer} (h:a≠ 0):(Hom.scalar X a).Injective
namespace Flat
variable [Flat X]
lemma smul_inj {a:G.Integer} (h:a≠ 0) {x y:X.El s} (e:a• x=a• y):
 x=y:=inj h e
lemma unsmul {a:G.Integer} (h:a≠ 0) (x:X.El s): ∃ y,a• y=x:=
 ((inj h).bijective le_rfl).2 x
instance [Flat Y]:Flat (Obj.prod X Y) where
 inj {a} h:=by
  rw [Hom.injective_iff_top]
  intro x y he
  change a• x=a• y at he
  apply El.ext
  · exact smul_inj h (by simpa using congrArg El.fst he)
  · exact smul_inj h (by simpa using congrArg El.snd he)
instance:Flat (X.pow I) where
 inj {a} h:=by
  rw [Hom.injective_iff_top]
  intro x y he
  change a• x=a• y at he
  apply El.pi_ext; intro i
  exact smul_inj h (by simpa using congrArg (·.eval i) he)
instance (U:X.Sub):Flat U.obj where
 inj {a} h _ _ _ he:=U.inc_injective (smul_inj h (by rw [← map_smul,← map_smul]; exact congrArg _ he))
instance (U:X.Sub):Flat U.quo where
 inj {a} h:=by
  suffices hh:(Hom.scalar U.quo a).Surjective from (hh.bijective le_rfl).1
  intro s x
  obtain ⟨x,rfl⟩:=U.proj_surjective x
  obtain ⟨y,rfl⟩:=unsmul h x
  exact ⟨_,(map_smul ..).symm⟩
lemma unsmul_mem {a:G.Integer} (h:a≠ 0) {x:X.El s} {U:X.Sub} (hx:U.contains (a• x)):
  U.contains x:=by
 rw [← U.proj_eq_zero] at hx ⊢
 exact smul_inj h (by rw [← map_smul,hx,smul_zero])
end Flat
end Dense
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA
variable {G:Scale} {kx:Sig G} {C:HX G kx} {s:Obs G} {I J K:NSA.Obj.{0}}
open Scale
namespace Hom
variable {D:Scale} (h:D≤G) (X:C.Obj)
variable [G.Small I] [G.Small J] [G.Small K] [D.Small I] [D.Small J] [D.Small K]
def actZ (A:D.MatZ I J):Hom (X.pow J) (X.pow I):=
 matrix fun i j=> scalar X ((A i j).widen h)
theorem legal_actZ:Legal (fun I J h X=> @actZ G kx C I J D h X):=by unfold actZ; exact fun I=> plot_fun fun J r x a=> plot_fun fun J_1 r x_1 a_1=> plot_fun fun J_2 r_1 x_2 a_2=> plot_fun fun J_3 r_2 x_3 a_3=> plot_fun fun J_4 r_3 x_4 a_4=> plot_fun fun J_5 r_4 x_5 a_5=> plot_fun fun J_6 r_5 x_6 a_6=> plot_fun fun J_7 r_6 x_7 a_7=> plot_fun fun J_8 r_7 x_8 a_8=> Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_matrix J_8) (Plot.app (Plot.asLegal a_1 J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8)))))))))) (Plot.app (Plot.asLegal a J_8) (Plot.app (legal_ieval_const r J_8) (Plot.app (legal_ieval_const r_1 J_8) (Plot.app (legal_ieval_const r_2 J_8) (Plot.app (legal_ieval_const r_3 J_8) (Plot.app (legal_ieval_const r_4 J_8) (Plot.app (legal_ieval_const r_5 J_8) (Plot.app (legal_ieval_const r_6 J_8) (Plot.app (legal_ieval_const r_7 J_8) (plot_id J_8))))))))))) (plot_proof fun i=> x_5 (ieval r_5 (ieval r_6 (ieval r_7 i))))) (plot_proof fun i=> x_4 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 i)))))) (plot_fun fun J r x a=> Plot.app (Plot.asLegal a_3 J) (Plot.app (legal_ieval_const r_3 J) (Plot.app (legal_ieval_const r_4 J) (Plot.app (legal_ieval_const r_5 J) (Plot.app (legal_ieval_const r_6 J) (Plot.app (legal_ieval_const r_7 J) (Plot.app (legal_ieval_const r J) (plot_id J))))))))) (plot_fun fun J_9 r_8 x_9 a=> Plot.app (Plot.asLegal a_3 J_9) (Plot.app (legal_ieval_const r_3 J_9) (Plot.app (legal_ieval_const r_4 J_9) (Plot.app (legal_ieval_const r_5 J_9) (Plot.app (legal_ieval_const r_6 J_9) (Plot.app (legal_ieval_const r_7 J_9) (Plot.app (legal_ieval_const r_8 J_9) (plot_id J_9))))))))) (plot_fun fun J_9 r_8 x_9 a_9=> plot_fun fun J_10 r_9 x_10 a_10=> Plot.app (Plot.app (legal_scalar J_10) (Plot.app (Plot.asLegal a_3 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))))))))) (Plot.app (Plot.app (Integer.legal_widen J_10) (plot_proof fun i=> x_2 (ieval r_2 (ieval r_3 (ieval r_4 (ieval r_5 (ieval r_6 (ieval r_7 (ieval r_8 (ieval r_9 i)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (MatZ.legal_entry J_10) (Plot.app (Plot.asLegal a J_10) (Plot.app (legal_ieval_const r J_10) (Plot.app (legal_ieval_const r_1 J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10))))))))))))) (Plot.app (Plot.asLegal a_1 J_10) (Plot.app (legal_ieval_const r_1 J_10) (Plot.app (legal_ieval_const r_2 J_10) (Plot.app (legal_ieval_const r_3 J_10) (Plot.app (legal_ieval_const r_4 J_10) (Plot.app (legal_ieval_const r_5 J_10) (Plot.app (legal_ieval_const r_6 J_10) (Plot.app (legal_ieval_const r_7 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))))))))))) (plot_proof fun i=> x_6 (ieval r_6 (ieval r_7 (ieval r_8 (ieval r_9 i)))))) (plot_proof fun i=> x_7 (ieval r_7 (ieval r_8 (ieval r_9 i))))) (Plot.app (Plot.asLegal a_8 J_10) (Plot.app (legal_ieval_const r_8 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10))))) (Plot.app (Plot.asLegal a_9 J_10) (Plot.app (legal_ieval_const r_9 J_10) (plot_id J_10)))) a_10)))
private theorem rows25 (A:D.MatZ I J):Legal (fun i j=> scalar X ((A i j).widen h)):=
 legal_fun fun _ _ a=> plot_fun fun W r _ b=>
  (legal_scalar.map (legal_auto X W)).app
   ((Integer.legal_widen.map (plot_proof fun _=> h)).app ((A.legal.map (a.reindex r)).app b))
@[simp] theorem entry_actZ (A:D.MatZ I J) (i j):
 (actZ h X A).entry i j=scalar X ((A i j).widen h):=entry_matrix (legalK X) (legalK X) (rows25 h X A)
@[simp] theorem actZ_zero:actZ h X (0:D.MatZ I J)=0:=by
 refine entry_ext (hA:=legalK X) fun i j=> ?_
 rw [entry_actZ,entry_zero,←scalar_zero X]; rfl
@[simp] theorem actZ_add (A B:D.MatZ I J):
  actZ h X (A+B)=actZ h X A+actZ h X B:=by
 refine entry_ext (hA:=legalK X) fun i j=> ?_
 rw [entry_actZ,entry_add,entry_actZ,entry_actZ,←scalar_add]; rfl
@[simp] theorem actZ_sub (A B:D.MatZ I J):
  actZ h X (A- B)=actZ h X A- actZ h X B:=by
 refine entry_ext (hA:=legalK X) fun i j=> ?_
 rw [entry_actZ,entry_sub,entry_actZ,entry_actZ,←scalar_sub,MatZ.sub_entry]; rfl
@[simp] theorem actZ_neg (A:D.MatZ I J):actZ h X (-A)= -(actZ h X A):=by
 rw [←zero_sub A,actZ_sub,actZ_zero,zero_sub]
set_option maxHeartbeats 600000 in
@[simp] theorem actZ_comp (A:D.MatZ I J) (B:D.MatZ J K):
  actZ h X (A.comp B)=(actZ h X A).comp (actZ h X B):=by
 refine entry_ext (hA:=legalK X) fun i k=> ?_
 have lg:Legal (fun j=> A i j* B j k):=legal_fun fun W _ a=> ((Integer.legal_mul W).app
  ((A.legal.map (legal_auto i W)).app a)).app ((B.legal.map a).app (legal_auto k W))
 refine (entry_actZ h X (A.comp B) i k).trans ?_
 rw [MatZ.comp_entry]
 refine (scalar_widen_sum X h lg).trans ?_
 refine Eq.trans ?_ (entry_comp (g:=actZ h X A) (f:=actZ h X B) (k:=i) (i:=k)
  (legalK X) (legalK X) (legalK X)).symm
 refine sum_congr fun j=> ?_
 rw [entry_actZ,entry_actZ]
 exact scalar_mul X ((A i j).widen h) ((B j k).widen h)
theorem actZ_natural {X Y:C.Obj} (f:Hom X Y) (A:D.MatZ I J):
  (f.pow I).comp (actZ h X A)=(actZ h Y A).comp (f.pow J):=by
 refine entry_ext (hA:=legalK X) fun i j=> ?_
 rw [entry_pow_comp,entry_comp_pow,entry_actZ,entry_actZ,scalar_natural]
@[simp] theorem eval_actZ_pick_comp (p:I→ J) (hp:Legal p) (i:I):
  (eval _ i).comp (actZ h X (MatZ.pick D p hp))=eval _ (p i):=by
 refine pi_left_ext (hA:=legalK X) fun j=> ?_
 rw [comp_assoc]
 change entry _ _ _=_
 rw [entry_actZ,MatZ.pick_entry]
 classical
 apply Hom.ext; intro x
 simp [eval_single]
 split<;> simp [show Integer.widen h 0=0 from rfl,show Integer.widen h 1=1 from rfl]
@[simp] theorem eval_actZ_pick (p:I→ J) (hp:Legal p) (x:(X.pow J).El s) (i:I):
  (actZ h X (MatZ.pick D p hp) x).eval i=x.eval (p i):=by
 have e:=eval_actZ_pick_comp h X p hp i
 simpa [-eval_actZ_pick_comp] using congrArg (fun a:Hom _ X=> a x) e
@[simp] theorem actZ_id:actZ h X (MatZ.id D I)=id _:=by apply Hom.ext; intro x; apply Obj.El.pi_ext; intro i; simp [MatZ.id]
theorem eval_actZ [s.q.Small J] (A:D.MatZ I J) (x:(X.pow J).El s) (i:I):
 (actZ h X A x).eval i= Obj.El.sum (fun j=> scalar X ((A i j).widen h) (x.eval j)):=eval_matrix (legalK X) (legalK X) (rows25 h X A)
end Hom
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX.Hom
open NSA Obj
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
variable {G:Scale} {kx:Sig G} {C:HX G kx} {X:C.Obj}
theorem rank_parts (p q:X.End)
  (p2:p*p=p) (q2:q*q=q) (pq:p*q=0) (qp:q*p=0):
  (p+q).rank=p.rank+q.rank:=by
 have sup:(p+q).range=p.range⊔ q.range:=by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · intro o y hy
    obtain ⟨x,rfl⟩:=mem_range.mp hy
    exact Sub.mem_sup.mpr ⟨_,p.apply_mem_range x,_,q.apply_mem_range x,(add_apply ..).symm⟩
  · intro o y hy
    obtain ⟨x,rfl⟩:=mem_range.mp hy
    exact mem_range.mpr ⟨p x,by rw [← mul_apply,add_mul,p2,qp,add_zero]⟩
  · intro o y hy
    obtain ⟨x,rfl⟩:=mem_range.mp hy
    exact mem_range.mpr ⟨q x,by rw [← mul_apply,add_mul,pq,q2,zero_add]⟩
 have inf:p.range⊓ q.range= ⊥ :=by
  apply le_bot_iff.mp
  intro o x hx
  obtain ⟨hx,hy⟩:=Sub.mem_inf.mp hx
  obtain ⟨a,rfl⟩:=mem_range.mp hx
  obtain ⟨b,h⟩:=mem_range.mp hy
  rw [Sub.mem_bot,← p2,mul_apply,← h,← mul_apply,pq,zero_apply]
 unfold rank
 rw [sup,← Sub.dim_inf_add_sup,inf,Sub.dim_bot,zero_add]
theorem rank_switch_le {p q:X.End} (h: ∃ f g:X.End,p=f*(q*g)):
  p.rank≤q.rank:=by
 obtain ⟨f,g,rfl⟩:=h
 have h:(f*(q*g)).range≤f.image q.range:=by
  intro o x hx
  obtain ⟨y,rfl⟩:=mem_range.mp hx
  exact mem_image.mpr ⟨_,q.apply_mem_range (g y),by simp⟩
 exact (Sub.dim_mono h).trans (f.dim_image_le _)
theorem rank_id (X:C.Obj):(1:X.End).rank=X.dim:=by
 have h:(1:X.End).range= ⊤ :=top_le_iff.mp fun _ x _=> mem_range.mpr ⟨x,one_apply _⟩
 rw [rank,h,Sub.dim_top]
open HFinset
theorem rank_uniform {I:NSA.Obj} [HFinite I] [Nonempty I]
   (p:HFinset I→ X.End) (lp:Legal p)
   (all:p (univ I)=1)
   (same: ∀ s,p s*p s=p s)
   (orth: ∀ s t,Separate s t→ p s*p t=0)
   (add: ∀ s t,Separate s t→ p (s∪ t)=p s+p t)
   (exchange: ∀ s t,card s=card t→ ∃ f g:X.End,p s=f*(p t*g))
   (s:HFinset I):
   (p s).rank=G.res (share s)*X.dim:=by
 rw [← rank_id X,← all]
 refine uniform (f:=fun s=> (p s).rank) (legal_fun fun W _ a=> ((legal_rank.map (legal_auto X W)).app (legal_auto X W)).app (lp.map a)) (B:=X.dim) ?_ ?_ ?_ s
 · intro s; rw [abs_of_nonneg (p s).rank_nonneg]; exact rank_le_left _
 · intro s t h; exact le_antisymm (rank_switch_le (exchange _ _ h))
    (rank_switch_le (exchange _ _ h.symm))
 · intro s t h; rw [add _ _ h]
   exact rank_parts _ _ (same _) (same _) (orth _ _ h)
    (orth _ _ (by revert h; refine (ask (ad (ad (ad start I) s) t) _).use ?_; rintro ⟨⟨⟨_,I⟩,s⟩,t⟩ h; exact Disjoint.symm h))
end OAI.NumberTheory.RankCircuits.HX.Hom
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.HX
open NSA Growth HX
variable {G:Scale} {κ:Sig G} {C:HX G κ} {s:Obs G}
variable {X Y Z:C.Obj} {I J:NSA.Obj.{0}} [G.Small I] [G.Small J]
variable {T:C.Obj}
theorem Obj.Lucid.pow (X:C.Obj) [X.Lucid] (I:NSA.Obj.{0}) [G.Small I]:
  (X.pow I).Lucid:=⟨by
 rw [Obj.pi_den,den X]
 apply Zone.ext; intro x
 rw [Zone.mem_pi (hW:=legalK _) (hU:=legalK _)]
 simp only [Zone.mem_bot]
 exact ⟨fun h=> Pin.pi_ext (hW:=legalK _) fun i=> by simp [h],by rintro rfl; simp⟩⟩
def Spell.double {f:Hom X Y} {g:Hom Z T} (p:Spell f) (q:Spell g):
  Spell (f.prod g):=
 (p.comp (fst ..)).pair (q.comp (snd ..))
theorem Spell.legal_double:Legal (@double G κ C):=by unfold double; exact fun I=> plot_fun fun J r x a=> plot_fun fun J_1 r x_1 a=> plot_fun fun J_2 r_1 x_2 a=> plot_fun fun J_3 r_2 x_3 a=> plot_fun fun J_4 r_3 x_4 a=> plot_fun fun J_5 r_4 x_5 a=> plot_fun fun J_6 r_5 x_6 a=> plot_fun fun J_7 r_6 x_7 a=> Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_pair J_7) (Plot.app (Plot.app (Obj.legal_prod J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_7) (Plot.app (Plot.app (Obj.legal_prod J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.app (Hom.legal_fst J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Hom.legal_comp J_7) (Plot.app (Plot.app (Obj.legal_prod J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) (Plot.app (Plot.app (Hom.legal_snd J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_7) (Plot.app (Plot.app (Obj.legal_prod J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_1› J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.app (Hom.legal_fst J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_4› J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))) (Plot.app (Plot.asLegal ‹Plot x_6› J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))) (Plot.app (Plot.app (legal_fst J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (Plot.app (legal_comp J_7) (Plot.app (Plot.app (Obj.legal_prod J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))) (Plot.app (Plot.asLegal ‹Plot x_3› J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))) (Plot.app (Plot.app (Hom.legal_snd J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))))))) (Plot.app (Plot.asLegal ‹Plot x_5› J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7))))) ‹Plot x_7›) (Plot.app (Plot.app (legal_snd J_7) (Plot.app (Plot.asLegal ‹Plot x› J_7) (Plot.app (legal_ieval_const r J_7) (Plot.app (legal_ieval_const r_1 J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))) (Plot.app (Plot.asLegal ‹Plot x_2› J_7) (Plot.app (legal_ieval_const r_2 J_7) (Plot.app (legal_ieval_const r_3 J_7) (Plot.app (legal_ieval_const r_4 J_7) (Plot.app (legal_ieval_const r_5 J_7) (Plot.app (legal_ieval_const r_6 J_7) (plot_id J_7)))))))))
def Spell.raise {f:Hom X Y} (p:Spell f) (I:NSA.Obj.{0}) [G.Small I]:
  Spell (f.pow I):=
 block (v:=fun _=> f) (fun _=> p) (legalK X) (legalK Y) (legalK p)
structure Fold (X Y:C.Obj) where
 iso:Obj.Iso X Y
 sp:Spell iso.hom
 sp' :Spell iso.symm.hom
namespace Fold
variable (p:Fold X Y)
private theorem mono [Y.Lucid] {f:Hom X Y} (a:Spell f)
  {w: ∀ {A},C.Zone A→ G.R} (hw:IsWeight (@w)) (U:X.Sub):
  w (f.image U).zone≤w U.zone:=by
 rw [←a.hom,Descends.zone_image,Obj.Lucid.den Y]
 simpa using hw.image_le U.zone a.val
theorem weight [X.Lucid] [Y.Lucid] {w: ∀ {A},C.Zone A→ G.R} (hw:IsWeight (@w)) (U:X.Sub):
  w (p.iso.image U).zone=w U.zone:=by
 refine le_antisymm (mono p.sp hw U) ?_
 simpa using mono p.sp' hw (p.iso.image U)
def refl (X:C.Obj):Fold X X:=
 ⟨Obj.Iso.refl _,Spell.id _,(Spell.id _).move (by simp; rfl)⟩
def trans (q:Fold Y Z):Fold X Z:=
 ⟨p.iso.trans q.iso,q.sp.comp p.sp,(p.sp'.comp q.sp').move (by simp; rfl)⟩
def combine {f:Hom X Y} {g:Hom Y X} (a:Spell f) (b:Spell g)
   (l: ∀ x:X.El ⊤,g (f x)=x)
   (r: ∀ y:Y.El ⊤,f (g y)=y):Fold X Y:=
 let e:Obj.Iso X Y:=⟨f,Hom.bijective_of_inverse g l r⟩
 ⟨e,a,b.move <| Hom.ext fun y=> by
   simpa using congrArg (fun t=> e.symm t) (show e (g y)=y from r y)⟩
def prod (q:Fold Z T):Fold (Obj.prod X Z) (Obj.prod Y T):=
 combine (p.sp.double q.sp) (p.sp'.double q.sp') (by intro; simp) (by intro; simp)
def pow (I:NSA.Obj.{0}) [G.Small I]:Fold (X.pow I) (Y.pow I):=
 combine (p.sp.raise I) (p.sp'.raise I)
  (fun _=> Obj.El.pi_ext fun _=> by simp)
  (fun _=> Obj.El.pi_ext fun _=> by simp)
@[simp] theorem prod_apply (q:Fold Z T) (x:(Obj.prod X Z).El s):
  (p.prod q).iso x=(p.iso x.fst).pair (q.iso x.snd):=by
 change (p.iso.hom.prod q.iso.hom) x=_
 simp
@[simp] theorem pow_apply (x:(X.pow I).El s) (i:I):
  ((p.pow I).iso x).eval i=p.iso (x.eval i):=by
 change ((p.iso.hom.pow I) x).eval i=_
 simp
@[simp] theorem trans_iso (q:Fold Y Z):(p.trans q).iso=p.iso.trans q.iso:=rfl
private theorem ev25 (X:C.Obj) (I:NSA.Obj.{0}) [G.Small I]:
  Legal (fun i:I=> Spell.eval (fun _=> X) i):=
 legal_fun fun W _ a=> (((Spell.legal_eval.map (legal_auto I W)).app
  (plot_proof fun _=> (inferInstance:G.Small I))).app ((legalK X) W)).app a
private theorem eh25 (X:C.Obj) (I:NSA.Obj.{0}) [G.Small I]:
  Legal (fun i:I=> Hom.eval (fun _=> X) i):=
 legal_fun fun W _ a=> (((Hom.legal_eval.map (legal_auto I W)).app
  (plot_proof fun _=> (inferInstance:G.Small I))).app ((legalK X) W)).app a
private theorem pair25 (X Y:C.Obj) (I:NSA.Obj.{0}) [G.Small I]:
  Legal (fun i:I=> (Spell.eval (fun _=> X) i).double (Spell.eval (fun _=> Y) i)):=
 legal_fun fun W _ a=>
  (((((((Spell.legal_double.map (legal_auto (X.pow I) W)).app (legal_auto X W)).app
   (legal_auto (Y.pow I) W)).app (legal_auto Y W)).app ((eh25 X I).map a)).app
   ((eh25 Y I).map a)).app ((ev25 X I).map a)).app ((ev25 Y I).map a)
private theorem duo25 (X Y:C.Obj) (I:NSA.Obj.{0}) [G.Small I]:
  Legal (fun i:I=> (Hom.eval (fun _=> X) i).prod (Hom.eval (fun _=> Y) i)):=
 legal_fun fun W _ a=>
  (((((Hom.legal_prod.map (legal_auto (X.pow I) W)).app (legal_auto X W)).app
   (legal_auto (Y.pow I) W)).app (legal_auto Y W)).app ((eh25 X I).map a)).app ((eh25 Y I).map a)
def prodPow (X Y:C.Obj) (I:NSA.Obj.{0}) [G.Small I]:
  Fold ((Obj.prod X Y).pow I) (Obj.prod (X.pow I) (Y.pow I)) where
 iso:=X.prodPow Y I
 sp:=((Spell.fst X Y).raise I).pair ((Spell.snd X Y).raise I)
 sp' :=(Spell.pi (fun i:I=> (Spell.eval (fun _=> X) i).double
  (Spell.eval (fun _=> Y) i)) (legalK _) (pair25 X Y I)).move
   (Hom.ext fun _=> Obj.El.pi_ext fun i=> by rw [Hom.eval_pi (legalK _) (duo25 X Y I)]; simp)
set_option maxHeartbeats 500000 in
def swapSpell (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J]:
  Spell (X.powSwap I J).hom:=
 by
 let XJ:=(X.pow I).pow J
 let f:=fun (i:I) (j:J)=> (Hom.eval (fun _=> X) i).comp (Hom.eval (fun _=> X.pow I) j)
 let p:=fun (i:I) (j:J)=> (Spell.eval (fun _=> X) i).comp (Spell.eval (fun _=> X.pow I) j)
 have hf:Legal f:=legal_fun fun _ _ i=> plot_fun fun W r _ j=>
  ((((Hom.legal_comp.map (legal_auto XJ W)).app (legal_auto (X.pow I) W)).app
   (legal_auto X W)).app ((eh25 X I).map (i.reindex r))).app ((eh25 (X.pow I) J).map j)
 have hp:Legal p:=legal_fun fun _ _ i=> plot_fun fun W r _ j=>
  ((((((Spell.legal_comp.map (legal_auto XJ W)).app (legal_auto (X.pow I) W)).app
   (legal_auto X W)).app ((eh25 (X.pow I) J).map j)).app ((eh25 X I).map (i.reindex r))).app
    ((ev25 X I).map (i.reindex r))).app ((ev25 (X.pow I) J).map j)
 have k (i:I):Legal (p i):=legal_fun fun W _ q=> (hp.map (legal_auto i W)).app q
 have l (i:I):Legal (f i):=legal_fun fun W _ q=> (hf.map (legal_auto i W)).app q
 have hh:Legal (fun i:I=> Hom.pi (f i)):=legal_fun fun W _ y=>
  ((((Hom.legal_pi.map (legal_auto J W)).app (plot_proof fun _=> (inferInstance:G.Small J))).app
   (legal_auto XJ W)).app ((legalK X) W)).app (hf.map y)
 have hk:Legal (fun i:I=> Spell.pi (p i) (legalK X) (k i)):=legal_fun fun W w y=>
  (((((((Spell.legal_pi.map (legal_auto J W)).app (legal_auto XJ W)).app ((legalK X) W)).app
   (plot_proof fun _=> (inferInstance:G.Small J))).app (hf.map y)).app (hp.map y)).app
   (plot_proof fun _=> legalK X)).app (plot_proof fun u=> k (w u))
 refine (Spell.pi (fun i:I=> Spell.pi (p i) (legalK X) (k i)) (legalK _) hk).move ?_
 apply Hom.ext; intro x; apply Obj.El.pi_ext; intro i; apply Obj.El.pi_ext; intro j
 rw [Hom.eval_pi (legalK _) hh,Hom.eval_pi (legalK _) (l i)]
 simp [f]
def powSwap (X:C.Obj) (I J:NSA.Obj.{0}) [G.Small I] [G.Small J]:
   Fold ((X.pow I).pow J) ((X.pow J).pow I):=
 ⟨_,swapSpell X I J,(swapSpell X J I).move (by simp)⟩
end Fold
end OAI.NumberTheory.RankCircuits.HX
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Square NumberField Module Real
variable {K L:Type} [Field K] [NumberField K] (k:Kit K)
def forth:Matrix (L× Arch K) (L× Arch K) ℝ:=
 tile (Equiv.refl _) (fun _=> k.fwd)
def back:Matrix (L× Arch K) (L× Arch K) ℝ:=
 tile (Equiv.refl _) (fun _=> k.inv)
lemma forth_off (i j:L× Arch K) (h:i.1≠ j.1):
 forth k i j=0:=by simp [forth,tile,h]
lemma arch_volume (K:Type) [Field K] [NumberField K]:
  (Nat.card (Arch K):ℝ)≤exp (log (finrank ℚ K)):=by
 rw [exp_log (deg_cast_pos K)]
 simp [Nat.card_eq_fintype_card,Arch,Embeddings.card]
lemma guard_forth [Finite L]:
  Guard (k.cost+log (finrank ℚ K)) (forth (L:=L) k):=
 guard_tile _ fun _=> Guard.dense k.forward k.nonneg (arch_volume K)
lemma guard_back [Finite L]:
  Guard (k.cost+log (finrank ℚ K)) (back (L:=L) k):=
 guard_tile _ fun _=> Guard.dense k.back k.nonneg (arch_volume K)
variable [Fintype L]
lemma forth_back [DecidableEq (L× Arch K)]:
  forth (L:=L) k*back k=1:=by
 classical
 rw [forth,back,tile_mul]
 simp_rw [k.mul_inv]
 exact (tile_one _).symm
lemma back_forth [DecidableEq (L× Arch K)]:
  back (L:=L) k*forth k=1:=
 mul_eq_one_comm.mp (forth_back k)
lemma forth_vec (x:L→ 𝓞 K):
   (forth k).mulVec (fun j=> k.coord L x j)=fun i=> hart i.2 (x i.1:K):=by
 classical
 funext ⟨i,g⟩
 change (∑ j,_)=_
 rw [Fintype.sum_prod_type,Finset.sum_eq_single i _ (by simp)]
 · simp only [forth,tile,Equiv.refl_symm,Equiv.refl_apply,Matrix.of_apply,↓reduceIte]
   exact congrFun (k.fwd_mulVec (x i)) g
 · intro j _ h
   exact Finset.sum_eq_zero fun y _=> mul_eq_zero_of_left (forth_off k (i,g) (j,y) h.symm) _
private lemma thru_columns {I:Type} [Fintype I] (A B:Matrix I I ℝ)
  (h: ∀ x:I→ ℤ,A.mulVec (fun j=> x j)=B.mulVec (fun j=> x j)):A=B:=by
 classical
 ext i j
 simpa [Matrix.mulVec,dotProduct] using congrFun (h (fun t=> if t=j then 1 else 0)) i
include k in
private lemma thru_basis (X Y:Matrix (L× Arch K) (L× Arch K) ℝ)
  (h: ∀ x:L→ 𝓞 K,X.mulVec (fun i=> hart i.2 (x i.1:K))=Y.mulVec (fun i=> hart i.2 (x i.1:K))):
  X=Y:=by
 classical
 have g:X*forth k=Y*forth k:=by
  refine thru_columns _ _ fun x=> ?_
  obtain ⟨x,rfl⟩:=(k.coord L).surjective x
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,forth_vec]
  exact h x
 have a:=congrArg (· * (back (L:=L) k)) g
 rwa [Matrix.mul_assoc,Matrix.mul_assoc,forth_back,Matrix.mul_one,Matrix.mul_one] at a
lemma render_vec (A:Matrix L L K) (x:L→ K):
  (render A).mulVec (fun i=> hart i.2 (x i.1:K))=fun i=> hart i.2 (A.mulVec x i.1):=
 funext fun _=> render_hart _ _ _ _
include k in
lemma render_mul (A B:Matrix L L K):render (A*B)=render A*render B:=by
 apply thru_basis k
 intro x
 let y:L→ K:=fun i=> x i
 rw [←Matrix.mulVec_mulVec,render_vec _ y,render_vec _ y,render_vec,Matrix.mulVec_mulVec]
lemma ruler_back (A:Matrix L L K) (h:Integral A):
  ∃ M,pushZ M=back k*render A*forth k∧
   ∀ x,M.mulVec (k.coord L x)=k.coord L (Track.act A x):=by
 classical
 let B:=back k*render A*forth k
 have e (x):B.mulVec (fun i=> k.coord L x i)=fun i=> (k.coord L (Track.act A x) i:ℝ):=by
  unfold B
  rw [←Matrix.mulVec_mulVec,forth_vec,←Matrix.mulVec_mulVec,
   render_vec A (fun i=> (x i:K)),←Track.coe_act h x,←forth_vec k (Track.act A x),
   Matrix.mulVec_mulVec,back_forth,Matrix.one_mulVec]
 have whole i j: ∃ m:ℤ,(m:ℝ)=B i j:=by
  obtain ⟨x,v⟩:=(k.coord L).surjective (fun t=> if t=j then 1 else 0)
  exact ⟨_,by simpa [v,Matrix.mulVec,dotProduct] using (congrFun (e x) i).symm⟩
 choose m hm using whole
 have g:pushZ (Matrix.of m)=B:=Matrix.ext hm
 refine ⟨_,g,fun x=> ?_⟩
 have w:=pushZ_mulVec (Matrix.of m) (k.coord L x)
 rw [g,e] at w
 funext i
 exact_mod_cast congrFun w.symm i
omit [Fintype L] in
set_option maxHeartbeats 500000 in
lemma render_scalar [Finite L] [DecidableEq L] [IsTotallyComplex K] (a:K):
   Guard (Square.house a+log (finrank ℚ K)) (render (a• (1:Matrix L L K))):=by
 let B:=render (a• (1:Matrix L L K))
 let D (l:L):Matrix (Arch K) (Arch K) ℝ:=Matrix.of fun i j=> B (l,i) (l,j)
 have v:B=tile (Equiv.refl _) D:=by
   apply tile_of
   · intro x y i j h; simp [B,render,h]
   · exact fun _ _ _=> rfl
 change Guard _ B
 rw [v]
 refine guard_tile _ fun l=> Guard.dense (fun i j=> ?_) (Square.house_nonneg _) (arch_volume K)
 simp [D,B,render]
 split
 · subst j
   rw [ite_eq_right (star_ne i).symm,add_zero]
   exact (Complex.abs_re_le_norm _).trans (Square.le_house ..)
 rw [zero_add]; split
 · exact (Complex.abs_im_le_norm _).trans (Square.le_house ..)
 rw [abs_zero]; positivity
end OAI.NumberTheory.RankCircuits.Glaze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Glaze
open Real
variable {I K:Type*} [Fintype I] [RCLike K]
variable {A B R:Matrix I I K} {u v ε δ:ℝ}
def Noise (u:ℝ) (A:Matrix I I K):Prop:= ∀ i j,‖A i j‖ ≤ exp u
omit [Fintype I] in
lemma Noise.mono (a:Noise u A) (e:u≤v):Noise v A:=
 fun i j=> (a i j).trans (exp_le_exp.mpr e)
omit [Fintype I] in
lemma Noise.add (a:Noise u A) (b:Noise v B):Noise (max u v+1) (A+B):=by
 intro i j
 refine (norm_add_le (A i j) (B i j)).trans
  ((add_le_add (a.mono (le_max_left u v) i j) (b.mono (le_max_right u v) i j)).trans ?_)
 rw [exp_add,←mul_two]
 exact mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp 1]) (exp_pos _).le
omit [Fintype I] in
lemma Noise.sub (a:Noise u A) (b:Noise v B):Noise (max u v+1) (A-B):=by
 have n:Noise v (-B):=by simpa [Noise] using b
 simpa [sub_eq_add_neg] using a.add n
lemma Guard.noise (a:Guard u A):Noise u A:=a.entry
lemma Noise.mul (a:Noise u A) (b:Noise v B) {w:ℝ}
  (d:(Nat.card I:ℝ)≤exp w):Noise (w+(u+v)) (A*B):=by
 intro i j
 rw [Matrix.mul_apply]
 refine (norm_sum_le ..).trans ((Finset.sum_le_sum fun k _=> (norm_mul_le ..).trans
  (mul_le_mul (a i k) (b k j) (norm_nonneg _) (exp_pos _).le)).trans ?_)
 rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Nat.card_eq_fintype_card,exp_add w,exp_add u]
 exact mul_le_mul_of_nonneg_right d (by positivity)
lemma rk_add (A B:Matrix I I K):(A+B).rank≤A.rank+B.rank:=by
 unfold Matrix.rank
 rw [Matrix.mulVecLin_add]
 exact (Submodule.finrank_mono (LinearMap.range_add_le ..)).trans
  (Submodule.finrank_add_le_finrank_add_finrank ..)
variable [DecidableEq I]
lemma ripple (up:0≤u) (d:(Nat.card I:ℝ)≤exp u)
  (a:Guard u A) (b:Guard u B) (e:Noise ε (A-B-R))
  (k:ℕ):
  ∃ R',Noise (ε+k*(u*2+1)) ((A^k)-(B^k)-R')∧ R'.rank≤k*R.rank:=by
 induction k with
 | zero=>
  exact ⟨0,by simp [Noise,(exp_pos ε).le]⟩
 | succ k ih=>
  obtain ⟨T,n,r⟩:=ih
  refine ⟨T*B+(A^k)*R,?_,?_⟩
  · rw [pow_succ,pow_succ,show A^k*A-B^k*B-(T*B+A^k*R)=
     (A^k-B^k-T)*B+A^k*(A-B-R) from by simp only [sub_mul,mul_sub]; abel]
    refine ((n.mul b.noise d).add ((a.pow k).noise.mul e d)).mono ?_
    rw [Nat.cast_succ,←le_sub_iff_add_le]
    exact max_le (by linarith) (by nlinarith [(Nat.cast_nonneg (α:=ℝ) k)])
  · rw [Nat.succ_mul]
    exact (rk_add ..).trans (Nat.add_le_add
     ((Matrix.rank_mul_le_left ..).trans r) (Matrix.rank_mul_le_right ..))
lemma lantern_pow {C:Type*} (key:I→ C) (up:1≤u) (d:(Nat.card I:ℝ)≤exp u)
  (a:Guard u A) (b:Guard u B) (e:Noise ε (A-B-R)) (en:ε≤0)
  (supp: ∀ i j,key i≠ key j→ B i j=0)
  (rank:(R.rank:ℝ)≤δ*Nat.card I) (k:ℕ):
  Lantern (20*(k+1)*u) (k*δ) (ε+k*(u*2+1)) (fun i j=> key i=key j) (A^k):=by
 obtain ⟨T,n,r⟩:=ripple (by linarith:0≤u) d a b e k
 have he:(k:ℝ)≤k*u:=le_mul_of_one_le_right (by positivity) up
 have hz:=Nat.cast_nonneg (α:=ℝ) k
 have hn:Noise (6*(k+1)*u) T:=by
  have t:=((a.pow k).noise.sub (b.pow k).noise).sub n
  rw [sub_sub_cancel,max_self] at t
  apply t.mono
  rw [←le_sub_iff_add_le]
  exact max_le (by linarith) (by linarith)
 have bs (m:ℕ) (i j) (h:key i≠ key j):(B^m) i j=0:=by
  induction m generalizing j with
  | zero=> simp [show i≠ j from ne_of_apply_ne key h]
  | succ m ih=>
   rw [pow_succ,Matrix.mul_apply]
   apply Finset.sum_eq_zero; intro x _
   by_cases e' :key i=key x
   · rw [supp x j (fun e''=> h (e'.trans e'')),mul_zero]
   rw [ih x e',zero_mul]
 have r' :(T.rank:ℝ)≤k*δ*Nat.card I:=by
  refine (Nat.cast_le (α:=ℝ) |>.mpr r).trans ?_
  rw [Nat.cast_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left rank hz
 exact (lantern_of_rank (h:=6*(k+1)*u) (by linarith)
  (d.trans (exp_le_exp.mpr (by linarith)))
  ((a.pow k).mono (by linarith)) ((b.pow k).mono (by linarith)) hn (bs k) r' n).mono
  (by linarith) le_rfl le_rfl
end OAI.NumberTheory.RankCircuits.Glaze
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas
open NSA Growth
open NSA.Pin21 hiding ask im ad
open NSA.Pin25
open OAI_S2Pin.NumberTheory.RankCircuits.Growth.Grow renaming add → S25sum, of_abs_le → S25abs, trans → S25trans, trans_much → S25much
open Much renaming grow → S25grow
structure Rotor (X:Type*) where
 C:ℝ
 θ:ℝ
 p:(fixed ℤ)
 a:(fixed ℤ)
 step:ℤ→ (fixed ℝ)
 full:Prop
 d:X→ X→ (fixed ℝ)
 o:X
 M:ℤ→ (fixed ℤ)→ X→ X
namespace Rotor
variable {X:Type*} (r:Rotor X)
def has (j:ℤ):=0≤j∨ r.full
def warm (j:ℤ):=0<j∨ r.full
def arc (j:ℤ) (k:(fixed ℤ)):=(k:(fixed ℝ))*r.step j
structure Good:Prop where
 C_nn:0≤r.C
 p_pos:0<r.p
 phase:HasSt ((r.a:(fixed ℝ))/ hsqrt r.p) (2*Real.cos r.θ)
 step_next (j):r.has j→ r.step (j+1)=hsqrt r.p*r.step j
 step_pos (j):r.has j→ 0<r.step j
 step_tiny (j):r.has j→ Much (2) (r.step j) (1)
 fog:CloudFog r.d
 iso (j):r.has j→ ∀ k x y,r.d (r.M j k x) (r.M j k y)=r.d x y
 add (j):r.has j→ ∀ k l,Grow (2) (r.arc j k) (1)→ Grow (2) (r.arc j l) (1)→
  Much (2) (r.d (r.M j k (r.M j l r.o)) (r.M j (k+l) r.o)) (1)
 comm (i j):(i=0∨ i=1∨ j=i+1)→ r.has i→ r.has j→ ∀ k l,Grow (2) (r.arc i k) (1)→ Grow (2) (r.arc j l) (1)→
  Function.Commute (r.M i k) (r.M j l)
 speed (j):r.warm j→ ∀ k,Grow (2) (r.arc j k) (1)→
  AlmostLE (2) (r.d (r.M j k r.o) r.o) (std r.C* |r.arc j k|)
 relation (j):r.has j→ ∀ k,Grow (2) (r.arc (j+2) k) (1)→
  Much (2) (r.d (r.M j (r.p*k) r.o) (r.M (j+1) (r.a*k) (r.M (j+2) (-k) r.o))) (1)
lemma arc_add (j k l):r.arc j (k+l)=r.arc j k+r.arc j l:=by
 simp only [arc]
 generalize r.step j=s
 rw [hintCast_add]
 ring
lemma arc_neg (j k):r.arc j (-k)= -r.arc j k:=by
 simp only [arc]
 generalize r.step j=s
 rw [hintCast_neg]
 ring
variable {r} {j:ℤ}
lemma warm.has (h:r.warm j):r.has j:=h.imp le_of_lt id
lemma has.next (h:r.has j):r.warm (j+1):=h.imp (by omega) id
lemma has.next₂ (h:r.has j):r.warm (j+2):=h.imp (by omega) id
namespace Good
variable (h:r.Good)
include h
lemma arc_p (hj:r.has j) (k):
  r.arc j (r.p*k)=r.arc (j+2) k:=by
 unfold arc
 rw [show j+2=j+1+1 by omega,h.step_next _ hj.next.has,h.step_next _ hj]
 have hp:=h.p_pos
 generalize r.p=p at hp ⊢
 generalize r.step j=s
 revert hp; refine (ask (ad (ad (ad start p) k) s) _).use ?_; rintro ⟨⟨⟨_,p⟩,k⟩,s⟩ hp
 push_cast
 linear_combination-(k:ℝ)*s*Real.sq_sqrt (show (0:ℝ)≤p by positivity)
lemma arc_a (hj:r.has j) (k):
  r.arc (j+1) (r.a*k)=((r.a:(fixed ℝ))/hsqrt r.p)*r.arc (j+2) k:=by
 unfold arc
 rw [show j+2=j+1+1 by omega,h.step_next _ hj.next.has]
 have hp:=h.p_pos
 generalize r.p=p at hp ⊢
 generalize r.step (j+1)=s
 generalize r.a=a
 revert hp; refine (ask (ad (ad (ad (ad start p) a) k) s) _).use ?_; rintro ⟨⟨⟨⟨_,p⟩,a⟩,k⟩,s⟩ hp
 push_cast
 field_simp
lemma speed_all (hj:r.has j) {k} (hk:Grow (2) (r.arc j k) (1))
   (hd:r.warm j∨ r.p∣ k):
   AlmostLE (2) (r.d (r.M j k r.o) r.o) (std (4*r.C)* |r.arc j k|):=by
 have hn:0≤ std r.C:=std_strictMono.monotone h.C_nn
 have he:std (4*r.C)=4*std r.C:=std_mul ..
 rw [he]
 rcases hd with hw | ⟨k,rfl⟩
 · exact AlmostLE.trans (h.speed _ hw _ hk) (AlmostLE.of_le (by
    linarith only [mul_nonneg hn (abs_nonneg (r.arc j k))]))
 rw [h.arc_p hj] at hk ⊢
 have ht: |(r.a:(fixed ℝ))/hsqrt r.p| ≤ 3:=by
   have b: |2*Real.cos r.θ| < 3:=by
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith [Real.abs_cos_le_one r.θ]
   exact le_of_not_gt fun he=> ((h.phase.abs.lt (HasSt.ofNat 3)).mp b) (AlmostLE.of_le he.le)
 have hm: |r.arc (j+1) (r.a*k)| ≤ 3* |r.arc (j+2) k| :=by
   rw [h.arc_a hj,abs_mul]
   exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)
 have sp:=h.speed _ hj.next (r.a*k) (by
   rw [h.arc_a hj]; exact (h.phase.mul (has_sts hk)).bdd)
 have sq:=h.speed _ hj.next₂ (-k) (by rw [arc_neg]; exact (has_sts hk).neg.bdd)
 rw [arc_neg,abs_neg] at sq
 have t:=h.fog.tri (r.M (j+1) (r.a*k) (r.M (j+2) (-k) r.o)) (r.M (j+1) (r.a*k) r.o) r.o
 rw [h.iso _ hj.next.has] at t
 have e:=h.fog.tri (r.M j (r.p*k) r.o) (r.M (j+1) (r.a*k) (r.M (j+2) (-k) r.o)) r.o
 have m:=g25bound (a:=r.d (r.M j (r.p*k) r.o) r.o)
   (b:=r.d (r.M (j+2) (-k) r.o) r.o+r.d (r.M (j+1) (r.a*k) r.o) r.o)
   (h.relation _ hj k hk) (by linarith only [e,t])
 exact AlmostLE.trans m (AlmostLE.trans (AlmostLE.add sq sp) (AlmostLE.of_le (by
   linarith only [mul_le_mul_of_nonneg_left hm hn])))
end Good
structure Shot (r:Rotor X) (j:ℤ) (k:(fixed ℤ)) (x:ℝ):Prop where
 hj:r.has j
 st:HasSt (r.arc j k) x
 dvd:r.warm j∨ r.p∣ k
variable {k l:(fixed ℤ)} {x y:ℝ}
lemma Shot.fin (p:r.Shot j k x):Grow (2) (r.arc j k) (1):=by
 exact p.st.bdd
lemma Shot.add (p:r.Shot j k x) (q:r.Shot j l y):
  r.Shot j (k+l) (x+y) where
 hj:=p.hj
 st:=by rw [arc_add]; exact p.st.add q.st
 dvd:=by
  by_cases h:r.warm j
  · exact .inl h
  · exact .inr (dvd_add (p.dvd.resolve_left h) (q.dvd.resolve_left h))
lemma Shot.neg (p:r.Shot j k x):r.Shot j (-k) (-x) where
 hj:=p.hj
 st:=by rw [arc_neg]; exact p.st.neg
 dvd:=p.dvd.imp id dvd_neg.mpr
namespace Good
variable (h:r.Good)
include h
lemma finite (p:r.Shot j k x):Grow (2) (r.d (r.M j k r.o) r.o) (1):=by
 have a:=h.speed_all p.hj p.fin p.dvd
 have u:=((HasSt.of_std (4*r.C)).mul p.st.abs).bdd
 exact g25down (h.fog.nonneg _ _) (sub_le_iff_le_add'.mp (le_max_left _ _)) (S25sum u (S25grow a))
lemma zero (p:r.Shot j k 0):Much (2) (r.d (r.M j k r.o) r.o) (1):=by
 have a:=h.speed_all p.hj p.fin p.dvd
 have t:=((HasSt.of_std (4*r.C)).mul p.st.abs).eq HasSt.zero
 have q:=AlmostLE.trans a (AlmostEq.le (t.mp (by simp)))
 exact g25small (h.fog.nonneg _ _) (by simpa only [sub_zero] using (le_max_left (r.d (r.M j k r.o) r.o-0) 0)) q
lemma exists_shot (hj:r.has j) (x:ℝ): ∃ k,r.Shot j k x:=by
 obtain ⟨k,hk⟩: ∃ k,|r.arc (j+2) k- std x| ≤ r.step (j+2):=by
  unfold arc
  have hs:=h.step_pos _ hj.next₂.has
  generalize r.step (j+2)=s at hs ⊢
  obtain ⟨j,S,e⟩:=exists_rep_hy s
  have w:=pd (rep_std j x) e
  have m:Rep j (hfloor (std x/s)) (fun i=> ⌊x/S i⌋):=
   rep_read ((_:PUnit.{1})× ℝ) (fun _=> ℤ) (fun a=> ⌊a.2⌋) _ _ _ _
    (models_push _ (fun _=> ℝ) _ _ _ _ _ models_empty w)
  refine ⟨hfloor (std x/s),abs_le.mpr ?_⟩
  have v:=ps (pm (phint m) e) (rep_std j x)
  apply (tr_and _ _ _ _ (ple (pn e) v) (ple v e)).mpr
  filter_upwards [(plt (pz _) e).mp hs] with i hi
  have h₁:=(le_div_iff₀ hi).mp (Int.floor_le (x/S i))
  have h₂:=(div_lt_iff₀ hi).mp (Int.lt_floor_add_one (x/S i))
  constructor<;> linarith only [h₁,h₂,hi]
 refine ⟨r.p*k,hj,?_,.inr (dvd_mul_right ..)⟩
 rw [h.arc_p hj]
 exact S25much (S25abs (hk.trans (le_abs_self _))) (h.step_tiny _ hj.next₂.has)
abbrev Dome:=CloudFog.Cloud h.fog r.o
def base:Dome h:=h.fog.drop _ (h.fog.self_finite _)
def swing (p:r.Shot j k x):h.Dome→ h.Dome:=
 h.fog.via (r.M j k) (h.iso _ p.hj k) (h.finite p)
lemma swing_iso (p:r.Shot j k x):Isometry (h.swing p):=
 h.fog.isometry_via _ _ _
lemma swing_base (p:r.Shot j k x):
  h.swing p h.base=h.fog.drop _ (h.finite p):=
 rfl
lemma swing_add (p:r.Shot j k x) (q:r.Shot j l y):
  h.swing p (h.swing q h.base)=h.swing (p.add q) h.base:=by
 rw [swing_base,swing_base,swing,CloudFog.via_drop,CloudFog.drop_eq]
 exact h.add _ p.hj _ _ p.fin q.fin
lemma swing_zero (p:r.Shot j k x) (hx:x=0):h.swing p h.base=h.base:=by
 subst x
 rw [swing_base]
 exact (h.fog.drop_eq _ _).mpr (h.zero p)
lemma swing_eq (p:r.Shot j k x) (q:r.Shot j l x):
  h.swing p h.base=h.swing q h.base:=by
 apply (h.swing_iso q.neg).injective
 rw [swing_add,swing_add,h.swing_zero _ (neg_add_cancel _),h.swing_zero _ (neg_add_cancel _)]
lemma swing_comm {i:ℤ} (p:r.Shot i k x) (q:r.Shot j l y)
  (hi:i=0∨ i=1∨ j=i+1):
  Function.Commute (h.swing p) (h.swing q):=by
 intro u
 induction u using h.fog.induction with | drop z hz=>
 unfold swing
 simp only [CloudFog.via_drop,CloudFog.drop_eq]
 rw [h.comm i j hi p.hj q.hj _ _ p.fin q.fin,h.fog.self]
 exact g25zero
open scoped Classical in
def ray (j:ℤ) (x:ℝ):h.Dome→ h.Dome:=
 if hj:r.has j then h.swing (h.exists_shot hj x).choose_spec else id
lemma ray_base (p:r.Shot j k x):h.ray j x h.base=h.fog.drop _ (h.finite p):=by
 rw [ray,dite_eq_left p.hj,h.swing_eq _ p,swing_base]
lemma ray_two {i:ℤ} (p:r.Shot i k x) (q:r.Shot j l y)
  (hi:i=0∨ i=1∨ j=i+1):
  h.ray i x (h.ray j y h.base)=h.swing p (h.swing q h.base):=by
 rw [ray,dite_eq_left p.hj,ray,dite_eq_left q.hj,h.swing_eq _ q,h.swing_comm _ q hi,
   h.swing_eq _ p,h.swing_comm p q hi]
lemma recu (hj:r.has j) (x:ℝ):
  h.ray j x h.base=
    h.ray (j+1) (2*Real.cos r.θ*x) (h.ray (j+2) (-x) h.base):=by
 obtain ⟨k,b⟩:=h.exists_shot hj.next₂.has x
 have a:r.Shot (j+1) (r.a*k) (2*Real.cos r.θ*x):=
  ⟨hj.next.has,by rw [h.arc_a hj]; exact h.phase.mul b.st,.inl hj.next⟩
 have p:r.Shot j (r.p*k) x:=
  ⟨hj,by rw [h.arc_p hj]; exact b.st,.inr (dvd_mul_right ..)⟩
 rw [h.ray_base p,h.ray_two a b.neg (.inr (.inr (by omega))),
  swing_base,swing,CloudFog.via_drop,CloudFog.drop_eq]
 exact h.relation _ hj k b.fin
lemma ray_comm {i:ℤ} (hi:i=0∨ i=1) (x y:ℝ):
   Function.Commute (h.ray i x) (h.ray j y):=by
 unfold ray
 rw [dite_eq_left (show r.has i from .inl (by omega))]
 split
 · exact h.swing_comm _ _ (hi.imp id Or.inl)
 · intro; rfl
lemma has_ray_dist (p:r.Shot j k x) (v:X) (hv:Grow (2) (r.d v r.o) (1)):
  HasSt (r.d (r.M j k r.o) v) (dist (h.ray j x h.base) (h.fog.drop v hv)):=by
 rw [h.ray_base p]
 exact h.fog.has_dist _ _
theorem roll:Roll h.base h.ray r.θ (4*r.C) where
 recu j hj:=h.recu (.inl hj)
 iso j x:=by
  rw [ray]
  split
  · exact h.swing_iso _
  · exact isometry_id
 add j x y:=by
  by_cases hj:r.has j
  · simp only [ray,dite_eq_left hj]
    rw [swing_add]
    exact h.swing_eq _ _
  · simp [ray,hj]
 speed j x:=by
  by_cases hj:r.has j
  · obtain ⟨k,p⟩:=h.exists_shot hj x
    rw [h.ray_base p]
    unfold base
    have hst:HasSt (std (4*r.C)) (4*r.C):=by
     change AlmostEq (2) (std (4*r.C)) (std (4*r.C))
     exact AlmostEq.refl _
    apply ((h.fog.has_dist (h.finite p) (h.fog.self_finite _)).le (hst.mul p.st.abs)).mpr
    exact h.speed_all hj p.fin p.dvd
  · simpa only [ray,dite_eq_right hj,id_eq,dist_self] using
     mul_nonneg (mul_nonneg (by norm_num:(0:ℝ)≤4) h.C_nn) (abs_nonneg x)
 comm0 _ _ _:=h.ray_comm (.inl rfl) _ _
 comm1 _ _ _:=h.ray_comm (.inr rfl) _ _
theorem return_le (v:X) (hv:Grow (2) (r.d v r.o) (1)) (B:ℝ)
  (hp:r.p∣ k) (hk:HasSt (r.arc 0 k) x)
  (hB: ∀ j:ℤ,0<j→ ∀ l,HasSt (r.arc j l) x→ AlmostLE (2) (r.d (r.M j l r.o) v) (std B)):
  AlmostLE (2) (r.d (r.M 0 k r.o) v) (std B):=by
 have e:=h.roll.zero_le x (h.fog.drop v hv) B (by
  intro j hj
  obtain ⟨l,q⟩:=h.exists_shot (.inl hj.le) x
  apply ((h.has_ray_dist q v hv).le (HasSt.of_std B)).mpr
  exact hB j hj l q.st)
 have p:r.Shot 0 k x:=⟨.inl le_rfl,hk,.inr hp⟩
 exact ((h.has_ray_dist p v hv).le (HasSt.of_std B)).mp e
theorem return_wobble (hf:r.full) {i:ℤ}
  (hk:HasSt (r.arc j k) x) (hl:HasSt (r.arc i l) x):
  AlmostLE (2) (r.d (r.M j k r.o) (r.M i l r.o)) (std (Roll.wobble r.θ (4*r.C) x i j)):=by
 have p:r.Shot j k x:=⟨.inr hf,hk,.inl (.inr hf)⟩
 have q:r.Shot i l x:=⟨.inr hf,hl,.inl (.inr hf)⟩
 have e:=h.roll.le_wobble (fun _=> h.recu (.inr hf)) i j x
 rw [h.ray_base p,h.ray_base q] at e
 exact ((h.fog.has_dist (h.finite p) (h.finite q)).le (HasSt.of_std _)).mp e
theorem formula (hf:r.full) {k₀ k₁:(fixed ℤ)}
  (hk:HasSt (r.arc j k) x)
  (h₀:HasSt (r.arc 0 k₀) (Roll.va r.θ (j*r.θ)*x))
  (h₁:HasSt (r.arc 1 k₁) (Roll.vb r.θ (j*r.θ)*x)):
  Much (2) (r.d (r.M j k r.o) (r.M 0 k₀ (r.M 1 k₁ r.o))) (1):=by
 have e:=h.roll.formula_all (fun _=> h.recu (.inr hf)) j x
 have shot (i l y) (hl:HasSt (r.arc i l) y):r.Shot i l y:=⟨.inr hf,hl,.inl (.inr hf)⟩
 rw [h.ray_base (shot _ _ _ hk),Roll.beam,
  h.ray_two (shot _ _ _ h₀) (shot _ _ _ h₁) (.inl rfl),
  swing_base,swing,CloudFog.via_drop,CloudFog.drop_eq] at e
 exact e
end Good
end Rotor
end OAI.NumberTheory.RankCircuits.Pas
end
end
end
