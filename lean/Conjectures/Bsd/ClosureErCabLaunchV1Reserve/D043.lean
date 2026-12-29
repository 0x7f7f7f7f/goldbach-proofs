import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D039
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D040
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → Eq75, AlmostLE → Le75, Much → Much75
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ballet
open NSA ScaleSeq Growth HX Square Assembly Pas Sticky St
open Prism (lane)
variable {G:Scale}{κC:HX.Sig G}{C:HX G κC}{κH:HX.Sig G}{H:HX G κH}{t:Roof G}{w:Curve C H t}
 {V:C.Obj}{V':HPrime→H.Obj}{a:w.Bundle V V'}
variable {d:Recipe}{q:Strip}{ε:(NSA.fixed ℝ)}
variable {p:Play d q ε V}{z:G.R}{m K:ℝ}
namespace Play
lemma live_y:p.Live p.y:=Or.inl rfl
lemma live_x:p.Live p.x:=Or.inr rfl
variable (p:Play d q ε V)
set_option synthInstance.maxSize 2048 in
def pin (r:d.Run) (c:Spin V) (i:Bin):=
 (p.M (reg (nr r) i)).move (p.swivel c (nr r) (nr r) i)
set_option synthInstance.maxSize 2048 in
def spot (r:d.Run) (c:Spin V):=
 p.duet (nr r) (p.swivel c (nr r) (nr r))
lemma spot_prod (r c):p.spot r c=(p.pin r c .main).prod (p.pin r c .store):=rfl
set_option synthInstance.maxSize 2048 in
def compare (k:ℕ):=(p.M 0).move (p.X (std (φ d k)))
end Play
namespace Fit
variable (hp:Fit p z K)
include hp
lemma pos:0< K:=lt_of_lt_of_le zero_lt_one hp.one
omit hp in
private lemma stRes75 {x:Hy ℝ} {u:ℝ} (h:HasSt x u):HasSt (G.res x) u:=by
 have e:=Scale.res_approx (show G.Mod x from Grow.weaken h.bdd)
 have k:AlmostEq 2 x (G.res x).val:=fun v=>e v.weaken
 exact HasSt.val.mp (h.of_approx (AlmostEq.symm k))
lemma line_st: ∃ A:ℝ,0≤A∧A≤K∧
  ∀ {u v u₀ v₀},HasSt u u₀→HasSt v v₀→
   HasSt ((p.Y u).nd (p.Y v)) (A*q.δ d* |u₀-v₀|):=by
 obtain ⟨A,lo,hi,h⟩:=hp.angle.line
 refine ⟨A,lo,hi,fun hu hv=>
  ((HasSt.ofReal G _).mul ?_).of_approx (h _ _ hu.bdd hv.bdd)⟩
 exact stRes75 (hu.sub hv).abs
variable {c:Spin V} (live:p.Live c)
include live
lemma turn_span {u v u₀ v₀} (hu:HasSt u u₀) (hv:HasSt v v₀):
   Span (p.turn c u) (p.turn c v) (K*q.δ d* |u₀-v₀|):=by
 rcases live with rfl|rfl
 · obtain ⟨A,-,hi,h⟩:=hp.line_st
   exact (Capped.st (h hu hv)).mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hi (q.δ_pos d).le) (abs_nonneg _))
 · refine (Capped.st ((HasSt.ofReal G _).mul ?_)).down
    (hp.angle.lipschitz _ _ hu.bdd hv.bdd)
   exact stRes75 (hu.sub hv).abs
lemma spot_setting (r D):
  p.Setting (nr r) (nr r) D (p.spot r c):=by
 refine ⟨c,blank,0,live,blank_sorted D,le_rfl,?_⟩
 rw[Play.setting_duet]
 exact p.duet_change _ fun i=>(hp.blank_pose ..).symm
set_option synthInstance.maxSize 2048 in
lemma spot_zero (r D):Much75 (2) ((p.sorted (nr r) D).npair (p.spot r c)) (1):=by
 let go (i):=hp.swivel_step live (-D.b i) (-D.m i) (2/d.N) (nr r) (nr r) i
 have m:=go .main
 have s:=go .store
 rw[show (-D.b Bin.store)= -(-D.b Bin.main) by rfl,cast_neg] at s
 rw[Play.sorted_duet,Play.spot,p.duet_pair _ _ _ hp.wide]
 rw[show (-D.b Bin.store)= -(-D.b Bin.main) by rfl]
 have e:=AlmostEq.add m s
 rw[mul_neg,add_neg_cancel] at e
 change Much75 2 (_- 0) 1 at e
 rw[sub_zero] at e
 rw[div_eq_mul_inv]
 exact Much.mul_bounded e (Grow.of_abs_le (by norm_num))
lemma pin_span (r i) {u u₀} (hu:HasSt u u₀)
  (h: ∀ l,|u₀- σ d q l*(nr r- (riff (nr r) i+d.η*air d q l))| ≤ 4):
  Span ((p.M (reg (nr r) i)).move (p.turn c u)) (p.pin r c i)
   (4*room d q K):=by
 apply Span.move
 refine (hp.turn live hu.bdd).span (hp.swivel live _ _ _) fun l=>
  ((hp.turn_span live hu (timing_st d q (nr r) (nr r) i l)).mono ?_).cap
 have m:=mul_le_mul_of_nonneg_left (h l) (mul_nonneg hp.pos.le (q.δ_pos d).le)
 rw[mul_comm _ (4:ℝ)] at m
 exact m.trans (mul_le_mul_of_nonneg_left (room_bounds d q hp.one).2.1 (by norm_num))
lemma pin_main (r:d.Run):
  Span ((p.M (nr r)).move c.base) (p.pin r c .main)
   (4*room d q K):=by
 rw[← hp.turn_zero live]
 apply hp.pin_span live r .main HasSt.zero
 intro l; rw[riff]
 rw[zero_sub,abs_neg,abs_mul,(σ_sign d q l).abs,one_mul]
 have e:=mul_le_mul_of_nonneg_left (abs_le.mp (air_abs d q l)).1 d.jitter.le
 have f:=mul_le_mul_of_nonneg_left (abs_le.mp (air_abs d q l)).2 d.jitter.le
 rw[abs_le]; constructor<;> linarith [d.small]
lemma pin_store (r:d.Run) {k} (hk:k=r.val∨k=nr r):
   Span ((p.M 0).move (p.turn c (std (φ d k)))) (p.pin r c .store)
    (4*room d q K):=by
 apply hp.pin_span live r .store (HasSt.of_std _)
 intro l; rw[riff,φ]
 have gap:(k:ℝ)+1=nr r∨(k:ℝ)=nr r:=by rcases hk with rfl|rfl<;> simp[nr]
 have m:=mul_le_mul_of_nonneg_left (abs_le.mp (air_abs d q l)).1 d.jitter.le
 have n:=mul_le_mul_of_nonneg_left (abs_le.mp (air_abs d q l)).2 d.jitter.le
 split
 · next h=>rw[σ_rank d q h,one_mul,abs_le];rcases gap with e|e<;> constructor<;> linarith [d.small]
 · next h=>
    have e:nr r=1:=by
     unfold nr
     have t:=d.test (Bool.eq_false_iff.mpr h)
     have:=r.isLt
     omega
    rw[e,zero_sub,abs_neg,abs_mul,(σ_sign d q l).abs,one_mul,Nat.cast_one,abs_le]
    constructor<;> linarith [d.small]
omit live
lemma centered {r W} (gw:p.Gate (nr r) W):
  Eq75 (2) (W.npair (p.spot r p.y)) (W.npair (p.spot r p.x)):=by
 let D:Dir:=⟨1,fun _=>1,Or.inl rfl,fun _=>Or.inl rfl⟩
 have a:=hp.spot_zero p.live_y r D
 have b:=hp.spot_zero p.live_x r D
 have h:=gw.match_pair _ D _ _ (hp.spot_setting p.live_y r D) (hp.spot_setting p.live_x r D)
 change Much75 2 (_- _) 1 at h
 have ab:=Much.add a (Grow.trans_much (Grow.of_abs_le (abs_neg _).le) b)
 rw[← sub_eq_add_neg] at ab
 have m:=Much.add h ab
 rw[sub_add_cancel] at m
 exact m
lemma compare_zero:p.compare 0=p.ante none:=by
 change (p.M 0).move (p.turn p.x _)=(p.M 0).move p.x.base
 simp[φ,hp.turn_zero p.live_x]
lemma compare_final:p.compare d.N=p.post none:=by
 rw[Play.compare,Play.post,φ]
 split
 · have e:tempo d ε*std (d.N:ℝ)=ε:=
    div_mul_cancel₀ _ (show (std (d.N:ℝ))≠0 from (zero_lt_one.trans_le (std_le.mpr d.casts)).ne')
   rw[Play.X,e]
 · simp only [std_zero]
   exact congrArg _ (hp.turn_zero p.live_x)
lemma compare_span (r:d.Run):Span (p.compare r.val) (p.compare (nr r)) (K*q.δ d):=by
 refine ((hp.turn_span p.live_x (HasSt.of_std _) (HasSt.of_std _)).move _).mono ?_
 unfold φ nr
 have a:=mul_nonneg hp.pos.le (q.δ_pos d).le
 split
 · rw[Nat.cast_add,Nat.cast_one,show (r.val:ℝ)-((r.val:ℝ)+1)= -1 by ring,abs_neg,abs_one,mul_one]
 · rw[sub_self,abs_zero,mul_zero]; exact a
lemma compare_switch (r:d.Run) {F}
  (close:Span F ((p.M 0).move (p.Y (std (φ d r.val)))) (20*room d q K)):
  Capped (F.nd (p.compare (nr r))^2- F.nd (p.compare r.val)^2)
    (41*room d q K*(K*q.δ d)):=by
 have c:Capped
    (((p.M 0).move (p.Y (std (φ d r.val)))).nd (p.compare (nr r))^2-
     ((p.M 0).move (p.Y (std (φ d r.val)))).nd (p.compare r.val)^2)
    (K*q.δ d^2):=by
  rw[Play.compare,Play.compare,move_nd,move_nd,φ,φ]
  split
  · rw[show std (r.val:ℝ)=r.val from std_natCast _,
     show std (nr r:ℝ)=(r.val:(NSA.fixed ℝ))+1 by simp only [nr,Nat.cast_add,Nat.cast_one,std_add,std_natCast,std_one]]
    exact hp.angle.switch _ r.isLt
  · rw[sub_self]; exact Capped.zero.mono (by nlinarith [hp.pos])
 have h:=(close.square (hp.compare_span r)).add c
 rw[sub_add_cancel] at h
 refine h.mono ?_
 have kp:0≤K*q.δ d:=by nlinarith [hp.pos,q.δ_pos d]
 have room:q.δ d≤room d q K:=by nlinarith [room_bounds d q hp.one,hp.one,q.δ_pos d]
 linear_combination mul_le_mul_of_nonneg_left room kp
end Fit
end OAI.NumberTheory.RankCircuits.Ballet
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b:Stage} {p:Prop} {G:Type u} {A:G→Type v} {I:Obj.{v}} {e:Prog.Env G}
variable {s:Sample→G} {y: ∀ i,A (s i)} {x:I} {f: ∀ t,A t}
private abbrev ze:=Prog.empty
private abbrev zu (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
end
open OAI.NumberTheory.RankCircuits.NSA.Transfer
-- The public declarations are imported from B051.
noncomputable section
namespace OAI.NumberTheory.EllipticRank.FQ
open Gems OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open NSA.Transfer.Prog NSA.ShelfModel Filter Classical
private abbrev gridAt (z:Frame):=Inv.Palette.g (Frame.toPalette z)
namespace Input
variable (z:Input) {I:NSA.Obj.{0}}
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
private theorem packsType67 [sm:z.G.Small I] (w:I→z.Reg) (hw:Legal w:=by solve_by_elim [legal_auto]):
 (Prog.readProp _ (fun q=> ∃ x:Finite q.1.1.1.2,q.1.2=(Shape.pi q.2)) (zu (fun q=>q.1.1.2→Shape (gridAt q.1.2)) (zu (fun q=>Shape (gridAt q.2)) (zu (fun q=>Frame) (zu (fun q=>Type) ze I) z.2) ((Input.many z w).1)) (opack (fun i=>(w i).1)))):=z.packs w hw
set_option synthInstance.maxSize 2048 in
instance instArKnobsOfSmallG_b051 [z.G.Small I]:z.knobs.Ar I:=⟨inferInstance⟩
set_option synthInstance.maxSize 2048 in
instance instCoherentKnobs_b051:z.knobs.Coherent:=inferInstance
example:HX.Sig z.G:=z.sig
end Input
end OAI.NumberTheory.EllipticRank.FQ
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open NumberField Filter Spectrum
open scoped Topology
variable {K:Type} [Field K] [NumberField K] {S:Scene} {α β:Type}
variable {p:Nat.Primes}
variable {P:Setup K S} {I J:Type}
namespace Fieldwork
open Real PNT
variable (d:Pitch)
lemma soil_pay (pnt:Basic) (a:Entry K):
  Tendsto (fun t=> exp (-t)* d.bill*
    ∑ p∈ d.soil a.band t,coin (d.tube (-t)) d.k 1 a p)
   atTop (𝓝 ((a.order:ℝ)* max 0 (a.band.ell- 4*d.η))):=by
 rw [show a.band.ell- 4*d.η= d.ly a.band- d.lx a.band by
  rw [Band.ell_eq,Pitch.lx,Pitch.ly]; ring]
 convert (Reciprocal.tendsto_window pnt _ _).const_mul (a.order:ℝ) using 1
 ext t
 rw [Finset.mul_sum,Reciprocal.window,Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro p _
 rw [coin,d.cost,mul_div_cancel₀ _ (mul_pos (exp_pos _) d.bill_pos).ne']
 simp [Shadow.toll,logp,div_eq_mul_inv]
 left; ring
variable [Fintype I] {e:I→ Entry K}
lemma ell_nonneg (e:I→ Entry K):0≤ ell e:=
 mul_nonneg (wt_pos K).le (Finset.sum_nonneg fun i _=>
  mul_nonneg (Nat.cast_nonneg _) (e i).band.ell_pos.le)
lemma breadth_nonneg (e:I→ Entry K):0≤ breadth e:=by
 have:=wt_pos K
 unfold breadth
 positivity
lemma floor_le (e:I→ Entry K)
  (be:breadth e* d.η≤ 1) (ee:ell e* d.η≤ 1):
  d.bill* (ell e- 6)< wt K*
   ∑ i,((e i).order:ℝ)* max 0 ((e i).band.ell- 4*d.η):=by
 have b:1≤ d.bill:=by unfold Pitch.bill; nlinarith [d.pos]
 calc
  _< ell e- breadth e* (4*d.η):=by
   linarith [mul_le_mul_of_nonneg_right d.bill_le (ell_nonneg e)]
  _≤ _:=by
   rw [ell,breadth,mul_assoc (wt K),← mul_sub,Finset.sum_mul,
    ← Finset.sum_sub_distrib]
   refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _=> ?_) (wt_pos K).le
   rw [← mul_sub]
   exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)
lemma soil_palette [PrismAPI] [IsGalois ℚ K] (pnt:Basic) (P:Setup K S)
  (sep:Separate e) (be:breadth e* d.η≤ 1) (ee:ell e* d.η≤ 1):
  ∀ᶠ t in atTop,∃ σ,Offer P e (d.tube (-t)) σ ((ell e- 6)/exp (-t)):=by
 have lim:=(tendsto_finsetSum Finset.univ
  (fun i=> fun _=> soil_pay d pnt (e i))).const_mul (wt K)
 filter_upwards [eventually_all.mpr (fun i=> d.soil_fits (e i)),
  lim.eventually (le_mem_nhds (floor_le d e be ee))] with t fits paid
 refine palette d.wide sep fits _ ((div_le_iff₀ (exp_pos _)).mpr ?_)
 rw [← Finset.mul_sum] at paid
 apply le_of_mul_le_mul_left _ d.bill_pos
 exact paid.trans (by ring_nf; exact le_rfl)
lemma wt_le_one:wt K≤ 1:=by
 unfold wt
 exact inv_le_one_of_one_le₀ (by exact_mod_cast Module.finrank_pos (R:=ℚ) (M:=K))
lemma area (t:ℝ):
  exp t* (d.tube t).mu= d.η^2/ (1+d.η^2):=by
 rw [Band.mu,d.a,d.b]
 field_simp
 ring
lemma compare {a u w h k x y n:ℝ}
  (ap:0< a) (up:0≤ u) (wp:0≤ w) (wl:w≤ 1)
  (loss:x- y≤ n* d.η^2)
  (bill:k- h+ (-u/a)* (x-y)≤ n* (d.η^2/a))
  (high:(d.η^2/ (1+d.η^2))* (w*y)≤ a*k)
  (nn:0≤ n):
  w*x≤ n* ((1+d.η^2)*(u+1)+ d.η^2)+ a* (h* ((1+d.η^2)/d.η^2)):=by
 rw [div_mul_eq_mul_div,add_div' _ _ _ ap.ne',← mul_div_assoc] at bill
 have z:(d.η^2/ (1+d.η^2))* (w*y)≤ a*h+ n*d.η^2*(u+1):=by
  rw [div_le_div_iff_of_pos_right ap] at bill
  linarith only [bill,high,mul_le_mul_of_nonneg_left loss up]
 have change:w* (x-y)≤ 1* (n*d.η^2):=
  (mul_le_mul_of_nonneg_left loss wp).trans
   (mul_le_mul_of_nonneg_right wl (by positivity))
 rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)] at z
 have ep:=sq_pos_of_pos d.pos
 rw [← mul_div_assoc,← mul_div_assoc,add_div' _ _ _ ep.ne',le_div_iff₀ ep]
 linarith only [z,mul_le_mul_of_nonneg_left change ep.le]
variable [Fintype J] [PrismAPI] [IsGalois ℚ K] [WAPI] [DeskTheory.Laws P]
variable {x:Desk P α} {f:J→ α→ 𝓞 K}
lemma fresh_tag (pnt:Basic) (inj:Separates f) {b}
  (tag: ∀ j,x.Tag b (f j)):
  wt K* b.mu* x.e≤ x.ht:=by
 let e:Unit→ Entry K:=fun _=> ⟨1,b,1⟩
 have s:Separate e:=fun _ _ ne=> (ne (Subsingleton.elim _ _)).elim
 simpa [mu,e] using high_sep pnt s (x:=x) (fun _ j=> tag j) inj
lemma harvest (pnt:Basic) (sep:Separate e)
   (vine:Vineyard e x f) (inj:Separates f)
   {B:ℝ} (hB:0≤ B) (width: ∀ j,Width (f j) B)
   (be:breadth e* d.η≤ 1) (ee:ell e* d.η≤ 1)
   {w u:ℝ} (hw:1≤ w) (fee:100* exp (-w)≤ d.η^2)
   (up:0≤ u) (room:B- ell e+ 6+ w≤ u):
   wt K* x.e≤ Fintype.card J* ((1+d.η^2)*(u+1)+ d.η^2):=by
 set target:=Fintype.card J* ((1+d.η^2)*(u+1)+ d.η^2)
 have lim:=(tendsto_exp_neg_atTop_nhds_zero.mul_const
   (x.ht* ((1+d.η^2)/d.η^2))).const_add target
 rw [zero_mul,add_zero] at lim
 apply ge_of_tendsto lim
 filter_upwards [soil_palette d pnt P sep be ee] with t ht
 obtain ⟨σ,q⟩:=ht
 have rate: -u/exp (-t)≤ (ell e- 6)/exp (-t)- (B+w)/(d.tube (-t)).a:=by
   rw [d.a,← sub_div]
   exact div_le_div_of_nonneg_right (by linarith) (exp_pos _).le
 obtain ⟨y,m,tag⟩:=q.collection vine hB width hw rate
 refine compare d (y:=y.e) (k:=y.ht) (exp_pos _) up (wt_pos K).le wt_le_one
   ?_ ?_ ?_ (by positivity)
 · refine m.loss.trans ?_
   rw [Pitch.ell]
   gcongr
   exact d.depth_le
 · refine m.ht.trans ?_
   rw [d.a]
   gcongr
 · have inj':Separates (fun j=> hue σ∘ f j):=
     fun _ _ eqn=> inj (funext fun j=> hue_inj σ (congrFun eqn j))
   rw [← area d (-t),mul_assoc,mul_left_comm _ (wt K),← mul_assoc (wt K)]
   exact mul_le_mul_of_nonneg_left (fresh_tag pnt inj' tag) (exp_pos _).le
omit [PrismAPI] [WAPI] in
lemma log_big {D:ℝ} (hD:4≤ D):1/2≤ log D:=by
 have p:0< D:=by linarith
 have h:=log_le_sub_one_of_pos (inv_pos.mpr p)
 rw [log_inv] at h
 linarith [inv_anti₀ (by norm_num) hD]
omit [PrismAPI] [WAPI] in
lemma fee_bound {D:ℝ} (hD:4≤ D):100* exp (-(6*log D))≤ (1/D)^2:=by
 have pos:0< D:=by linarith
 rw [exp_neg,show (6:ℝ)= ((6:ℕ):ℝ) by norm_num,exp_nat_mul,exp_log pos]
 field_simp
 exact le_trans (by norm_num:(100:ℝ)≤ 4^4) (by gcongr)
omit [PrismAPI] [WAPI] in
lemma slack_bound {D L:ℝ} (hD:4≤ D) (le:L≤ D):
  (1+(1/D)^2)*((L+6+6*log D)+1)+(1/D)^2≤ L+ 100*log D:=by
 have pos:0< D:=by linarith
 have one:=log_big hD
 have l:(1/D)^2* L≤ 1:=by
  field_simp
  nlinarith
 have e:(1/D)^2≤ 1:=by field_simp; nlinarith
 linarith [mul_le_mul_of_nonneg_right e (show 0≤ log D by linarith)]
lemma low_sep (pnt:Basic) (sep:Separate e)
  (vine:Vineyard e x f) (inj:Separates f)
  {B:ℝ} (hB:0≤ B) (width: ∀ j,Width (f j) B):
  wt K* x.e≤ Fintype.card J*
    (max 0 (B- ell e)+ 100* log (4+ B+ breadth e+ ell e)):=by
 set D:=4+B+breadth e+ell e
 set L:=max 0 (B- ell e)
 have bn:=breadth_nonneg e
 have en:=ell_nonneg e
 have hD:4≤ D:=by unfold D; linarith
 have pos:0< D:=by linarith
 have L0:0≤ L:=le_max_left ..
 have LB:L≤ B:=max_le hB (by linarith)
 let p:Pitch:=⟨1/D,by positivity,by gcongr⟩
 have tune (z:ℝ) (h:z≤ D):z* p.η≤ 1:=by
  change z* (1/D)≤ _
  field_simp
  exact h
 have w:1≤ 6* log D:=by linarith [log_big hD]
 exact (harvest p pnt sep vine inj hB width
  (tune _ (by unfold D; linarith)) (tune _ (by unfold D; linarith))
  w (fee_bound hD) (show 0≤ L+6+6*log D by linarith)
  (by gcongr; exact le_max_right ..)).trans
    (mul_le_mul_of_nonneg_left (slack_bound hD (by unfold D; linarith)) (by positivity))
lemma low (pnt:Basic) (sep:Separate e) {f:α→ J→ 𝓞 K}
  (vine:Vineyard e x (Function.swap f))
  {B:ℝ} (hB:0≤ B) (width: ∀ j,Width (fun a=> f a j) B):
  wt K* x.H f≤ Fintype.card J*
    (max 0 (B- ell e)+ 100* log (4+ B+ breadth e+ ell e)):=by
 obtain ⟨y,im⟩:=Grading.image x f
 rw [← im.e]
 refine low_sep pnt sep (image_vine vine im) Subtype.val_injective hB ?_
 rintro j σ ⟨_,a,rfl⟩
 exact width j σ a
end Fieldwork
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Casting
open OAI.NumberTheory.RankCircuits DeskTheory Proof.Fieldwork
open NumberField Spectrum Real Filter
open scoped Topology
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {α I J:Type} [Fintype I] [Fintype J]
 {P:Setup K S}
 {e:I→ Entry K} (d:Pitch)
 [PrismAPI] [WAPI] [Laws P]
lemma low_strict_sep {x:Desk P α} {f:J→ α→ 𝓞 K}
  (pnt:PNT.Basic) (sep:Separate e)
  (vine:Vineyard e x f) (inj:Separates f)
  {B:ℝ} (hB:0≤ B) (width: ∀ j,Width (f j) B)
  (be:breadth e* d.η≤ 1) (ee:ell e* d.η≤ 1)
  {w} (hw:1≤ w) (room:B+ 7+ w≤ ell e):
  d.η^2/ (1+d.η^2)* wt K* x.e≤
    Fintype.card J* (100* exp (-w)):=by
 have lim:=(tendsto_exp_neg_atTop_nhds_zero.mul_const x.ht).const_add
  (Fintype.card J* (100* exp (-w)))
 rw [zero_mul,add_zero] at lim
 apply ge_of_tendsto lim
 filter_upwards [soil_palette d pnt P sep be ee] with t ht
 obtain ⟨σ,q⟩:=ht
 have rate:wt K* (d.tube (-t)).mu≤
    (ell e- 6)/ exp (-t)- (B+w)/(d.tube (-t)).a:=by
  rw [d.a,← sub_div,le_div_iff₀' (exp_pos _),mul_left_comm,area]
  apply le_trans _ (show 1≤ ell e- 6- (B+w) by linarith)
  exact OAI.OrderedMultiplication.mul_le_one_of_nonneg_right wt_le_one (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith))
 obtain ⟨y,m,tag⟩:=q.collection vine hB width hw rate
 have pay:=fresh_tag pnt (fun _ _ eqn=>
  inj (funext fun j=> hue_inj σ (congrFun eqn j))) tag
 have z:=m.ht
 rw [d.a,← mul_div_assoc,le_div_iff₀' (exp_pos _)] at z
 rw [← area d (-t)]
 change _≤ _* (100* exp (-w))+ exp (-t)* x.ht
 linarith only [z,mul_le_mul_of_nonneg_left pay (exp_pos (-t)).le]
theorem low_strict {x:Desk P α} {f:α→ J→ 𝓞 K}
  (pnt:PNT.Basic) (sep:Separate e)
  (vine:Vineyard e x (Function.swap f))
  {B:ℝ} (hB:0≤ B) (width: ∀ j,Width (fun a=> f a j) B)
  (be:breadth e* d.η≤ 1) (ee:ell e* d.η≤ 1)
  {w} (hw:1≤ w) (room:B+ 7+ w≤ ell e):
  d.η^2/ (1+d.η^2)* wt K* x.H f≤
    Fintype.card J* (100* exp (-w)):=by
 obtain ⟨y,im⟩:=Grading.image x f
 rw [← im.e]
 refine low_strict_sep d pnt sep (image_vine vine im)
  Subtype.val_injective hB ?_ be ee hw room
 rintro j σ ⟨_,a,rfl⟩
 exact width j σ a
end OAI.NumberTheory.EllipticRank.Casting
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x:Reel C Ω α} {y:Reel C Ω' β}
variable {T U:Config S K α}
structure Extension (x:Reel C Ω α) (y:Reel C Ω' β) (f:α→ β):Prop where
 onto:Function.Surjective f
 dom {Ω₁ γ:Type} [Finite Ω₁] [Nonempty Ω₁] {z:Reel C Ω₁ γ} (hz:z.Ready)
  {A:Type} (g:β× γ→ A):
    (y.prod z).H g≤ (x.prod z).H (g∘ Prod.map f id)
 mono {Ω₁ γ:Type} [Finite Ω₁] [Nonempty Ω₁] {z:Reel C Ω₁ γ} (hz:z.Ready):
  (x.prod z).budget≤ (y.prod z).budget
variable {f:α→ β}
lemma Extension.trans {Ω'' γ:Type} [Finite Ω''] [Nonempty Ω'']
  {z:Reel C Ω'' γ} {g:β→ γ} (h:x.Extension y f) (k:y.Extension z g):
  x.Extension z (g∘ f) where
 onto:=k.onto.comp h.onto
 dom hz _ r:=(k.dom hz r).trans (h.dom hz _)
 mono hz:=(h.mono hz).trans (k.mono hz)
lemma Extension.cap (h:x.Extension y f) (hx:x.Ready) (hy:y.Ready):
 hx.cap≤ hy.cap:=hx.cap_mono hy (fun _ hz=> h.mono hz)
lemma Extension.H (h:x.Extension y f) (hx:x.Roll) (hy:y.Roll)
  {A:Type} (g:β→ A):y.H g≤ x.H (g∘ f):=by
 rw [← (prod_unit_iso x).H hx (g∘ f), ← (prod_unit_iso y).H hy g]
 exact h.dom ready_unit _
def duet (x:Reel C Ω α) (y:Reel C Ω' β) (T:Config S K (α× β)) (s t:Clock):=
 (x.prod y).test T ((x.shot s).prod (y.shot t))
omit [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω'] in
lemma duet_diag (T:Config S K (α× β)) (s):x.duet y T s s= (x.prod y).trial T s:=rfl
lemma Pulse.duet_valid (hx:x.Pulse) (hy:y.Pulse)
  {T:Config S K (α× β)} (hT:T.Good) {s t:Clock} (hs:0≤ s) (ht:0≤ t):
  (x.duet y T s t).cfg.Valid:=
 ((hx.valid hs).prod (hy.valid ht)).add ((good_pull _).mpr hT)
lemma Roll.price_duet (hx:x.Roll) (hy:y.Roll) (v:Flavor K)
  {T:Config S K (α× β)} (hT:T.Good) {s t:Clock} (hs:0≤ s) (ht:0≤ t):
  (x.prod y).price v T≤ (x.duet y T s t).bill v:=
 (hx.prod hy).price_quote ((hx.quote hs).prod (hy.quote ht)) v hT
lemma Roll.budget_le_of (hx:x.Roll) (hy:y.Roll)
  (h: ∀ U:Config S K β,U.Good→ ∀ t:Clock,0≤ t→
   ∃ (T:Config S K α) (b:ℝ),T.Good∧
    ∀ v,y.price v U≤ x.price v T- b∧
     x.price v T- b≤ (y.trial U t).bill v):
  x.budget≤ y.budget:=by
 refine le_budget fun U hU=> le_pot fun s=> ?_
 have:Nonempty (Config S K α):=⟨0⟩
 choose! T b good sand using h U hU
 have tend (v:Flavor K):
   Tendsto (fun t=> x.price v (T t)- b t) horizon (𝓝 (y.price v U)):=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hy.tendsto v hU)
   ((Clock.eventually_ge 0).mono fun t ht=> (sand t ht v).1)
   ((Clock.eventually_ge 0).mono fun t ht=> (sand t ht v).2)
 apply ge_of_tendsto (tendsto_flux (P:=fun t v=> x.profile (T t) v- b t) tend s)
 filter_upwards [Clock.eventually_ge 0] with t ht
 rw [flux_sub_const]
 exact (hx.budget_le (good t ht)).trans (hx.pot_le (good t ht) s)
section Scripts
variable {y:Reel C Ω β}
structure Script (S:Scene) (K:Type) [Field K] (α:Type) where
 A:Config S K α
 fee:ℝ
 depth:ℝ
structure Play (x:Reel C Ω α) (y:Reel C Ω β) (m:Script S K α) (s t:Clock):Prop where
 cfg:shift m.depth (y.shot t).cfg= (x.shot s).cfg+ pull x.port m.A
 q:(y.shot t).q= (x.shot s).q+ m.fee
structure OpenScript (x:Reel C Ω α) (y:Reel C Ω β) (m:Script S K α):Prop where
 good:m.A.Good
 pos:0≤ m.depth
 play {s:Clock}:0≤ s→ ∃ t,0≤ t∧ Play x y m s t
structure Scripted (x:Reel C Ω α) (y:Reel C Ω β) (f:α→ β):Prop where
 port:y.port= f∘ x.port
 cover {t:Clock}:0≤ t→ ∃ m,OpenScript x y m∧ ∃ s,0≤ s∧ Play x y m s t
 zero: ∃ A,OpenScript x y ⟨scale 0 A,0,0⟩
variable {m:Script S K α} {γ:Type} {z:Reel C Ω' γ} {s t:Clock}
def Script.augment (m:Script S K α) (f:α→ β) (T:Config S K (β× γ)):=
 pull Prod.fst m.A+ pull (Prod.map f (id (α:=γ))) (shift m.depth T)
omit [Finite Ω] [Nonempty Ω] in
lemma OpenScript.good_aug (hm:OpenScript x y m)
  (f:α→ β) {T:Config S K (β× γ)} (hT:T.Good):(m.augment f T).Good:=by
 simp [Script.augment,hm.good,hT]
lemma Play.bill (p:Play x y m s t) (port:y.port= f∘ x.port)
  (hy:y.Pulse) (ht:0≤ t) (v:Flavor K) {T:Config S K β} (hT:T.Good):
  (y.trial T t).bill v=
   (x.trial (m.A+ pull f (shift m.depth T)) s).bill v- m.fee:=by
 unfold Shot.bill
 rw [← C.shift v (hy.trial_valid hT ht) m.depth]
 simp only [trial_cfg,trial_q,map_add, ← pull_shift,p.cfg,port,pull_pull,
  (add_assoc),p.q,sub_add_eq_sub_sub]
lemma OpenScript.price (hm:OpenScript x y m) (port:y.port= f∘ x.port)
  (hx:x.Roll) (hy:y.Roll) (v:Flavor K) {T:Config S K β} (hT:T.Good):
  y.price v T≤ x.price v (m.A+ pull f (shift m.depth T))- m.fee:=by
 have g:(m.A+ pull f (shift m.depth T)).Good:=by simp [hm.good,hT]
 apply ge_of_tendsto ((hx.tendsto v g).sub_const _)
 filter_upwards [Clock.eventually_ge 0] with s hs
 obtain ⟨t,ht,p⟩:=hm.play hs
 exact (hy.price_le v hT ht).trans (p.bill port hy.toPulse ht v hT).le
variable {T:Config S K (β× γ)}
lemma Play.bill_duet (p:Play x y m s t) (port:y.port= f∘ x.port)
  (hy:y.Pulse) (hz:z.Pulse) (ht:0≤ t) {r:Clock} (hr:0≤ r)
  (v:Flavor K) (hT:T.Good):
  (y.duet z T t r).bill v=
   (x.duet (z.placeAt m.depth) (m.augment f T) s r).bill v- m.fee:=by
 have cfg:shift m.depth (y.duet z T t r).cfg=
   (x.duet (z.placeAt m.depth) (m.augment f T) s r).cfg:=by
  simp only [duet,test,Shot.cfg_prod,Config.prod,prod_port,placeAt_port,placeAt_shot,
   Shot.cfg_shift,Script.augment,map_add, ← pull_shift,port,p.cfg,pull_pull]
  rw [add_assoc,add_assoc,add_assoc,add_left_comm (pull _ m.A)]
  rfl
 unfold Shot.bill
 rw [← C.shift v (hy.duet_valid hz hT ht hr) m.depth,cfg]
 simp only [duet,test,Shot.q_prod,placeAt_shot,Shot.q_shift,p.q]
 ring
lemma OpenScript.le_duet (hm:OpenScript x y m) (port:y.port= f∘ x.port)
  (hx:x.Roll) (hy:y.Roll) (hz:z.Roll) (v:Flavor K) (hT:T.Good):
  (y.prod z).price v T≤
   (x.prod (z.placeAt m.depth)).price v (m.augment f T)- m.fee:=by
 apply ge_of_tendsto
  (((hx.prod (hz.placeAt _)).tendsto v (hm.good_aug f hT)).sub_const _)
 filter_upwards [Clock.eventually_ge 0] with s hs
 obtain ⟨t,ht,p⟩:=hm.play hs
 rw [← duet_diag, ← p.bill_duet port hy.toPulse hz.toPulse ht hs v hT]
 exact hy.price_duet hz v hT ht hs
lemma Scripted.budget (h:Scripted x y f)
  (hx:x.Roll) (hy:y.Roll) (hz:z.Ready):
  (x.prod z).budget≤ (y.prod z).budget:=by
 apply (hx.prod hz.roll).budget_le_of (hy.prod hz.roll)
 intro T hT t ht
 obtain ⟨m,hm,s,hs,p⟩:=h.cover ht
 refine ⟨send m.depth Prod.snd+ m.augment f T,m.depth*z.e+ m.fee,
  good_send.add (hm.good_aug f hT),fun v=> ?_⟩
 rw [hx.move_snd hz hm.pos v (hm.good_aug f hT),sub_add_eq_sub_sub,add_sub_cancel_right]
 refine ⟨hm.le_duet h.port hx hy hz.roll v hT, ?_⟩
 rw [← duet_diag,p.bill_duet h.port hy.toPulse hz.toPulse ht ht v hT]
 exact sub_le_sub
  (hx.price_duet (hz.roll.placeAt _) v (hm.good_aug f hT) hs ht) le_rfl
lemma Scripted.cold (h:Scripted x y f)
  (hx:x.Stock) (hy:y.Stock) (hz:z.Stock) (hT:T.Good):
  (y.prod z).price .cold T≤ (x.prod z).price .cold (pull (Prod.map f id) T):=by
 obtain ⟨A,hm⟩:=h.zero
 apply (hm.le_duet h.port hx.roll hy.roll hz.roll .cold hT).trans
 simp only [Script.augment,placeAt_zero,pull_scale,shift_zero,sub_zero]
 rw [add_comm,(hx.prod hz).roll.collapse (hx.prod hz).ported ((good_pull _).mpr hT)]
lemma Scripted.extension (h:Scripted x y f)
  (hx:x.Stock) (hy:y.Stock):x.Extension y f where
 onto b:=by
  obtain ⟨i,hi⟩:=hy.onto b
  rw [h.port] at hi
  exact ⟨_,hi⟩
 dom hz _ g:=by
  unfold H
  rw [← pull_send]
  exact h.cold hx hy hz.toStock good_send
 mono hz:=h.budget hx.roll hy.roll hz
end Scripts
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
namespace Reel
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
structure Multi (C:Costs S K) (α β:Type) where
 n:ℕ
 cue:Clock→ Shot C α
 depth:Clock→ ℝ
 out:α→ β
namespace Multi
variable (m:Multi C α β)
def pre (x:Reel C Ω α):Reel C Ω α where
 port:=x.port
 shot s:=x.shot (drop m.n s)+ Shot.pull x.port (m.cue s)
def emit (x:Reel C Ω α):Reel C Ω β:=
 (m.pre x).rebase m.out (-m.depth)
def script (s:Clock):Script S K α:=
 ⟨(m.cue s).cfg,(m.cue s).q,m.depth s⟩
variable {m} {x:Reel C Ω α}
@[simp] lemma emit_port:(m.emit x).port= m.out∘ x.port:=rfl
lemma play (s:Clock):
  Play x (m.emit x) (m.script s) (drop m.n s) s where
 cfg:=by simp [script,emit,pre,shift_shift]
 q:=rfl
variable [Finite Ω] [Nonempty Ω]
structure Booked (m:Multi C α β) (x:Reel C Ω α):Prop where
 stock:x.Stock
 cue:Short m.n m.cue
 depth:Short m.n m.depth
 good (s):(m.cue s).cfg.Good
 depth_pos {s}:0≤ s→ 0≤ m.depth s
 depth_add (s t):m.depth (s+t)= m.depth s+ m.depth t
 depth_smul (r:ℝ) (s):m.depth (r• s)= r* m.depth s
 adv (s t):(m.cue s).Adv (m.cue t) (m.cue (s+t))
 hom {r:ℝ}:0≤ r→ ∀ s,m.cue (r• s)= Shot.scale r (m.cue s)
 onto:Function.Surjective m.out
 held (s):(m.cue s).cfg.Holds (S.core (m.depth s)) m.out
 capture (a:Clock):
  Tendsto (fun s=> x.price .cold (m.cue (s-a)).cfg- (m.cue (s-a)).q)
   horizon (𝓝 0)
lemma pre_bill (v:Flavor K) (s:Clock):
  ((m.pre x).shot s).bill v=
   (x.trial (m.cue s).cfg (drop m.n s)).bill v- (m.cue s).q:=by
 simp [pre,Shot.bill,sub_add_eq_sub_sub]
namespace Booked
variable (h:m.Booked x)
include h
lemma pre:(m.pre x).Stock where
 light:=(h.stock.light.drop m.n).combine h.cue.light (fun u v=> u+ Shot.pull x.port v)
 valid hs:=(h.stock.valid (drop_nonneg _ hs)).add ((good_pull _).mpr (h.good _))
 capture a:=by
  refine tendsto_graft (n:=m.n) ?_ (h.capture a)
  refine .of_forall fun s=> ?_
  refine ((h.stock.roll.tendsto_sub _ (h.good (s-a)) (drop m.n a)).sub_const _).congr fun t=> ?_
  have e:m.cue (graft m.n s t- a)= m.cue (s-a):=h.cue _ _ fun i hi=>
   congrArg (· - a i) (graft_lt _ _ _ hi)
  rw [pre_bill,e,drop_sub,drop_graft]
 onto:=h.stock.onto
 ported _ hs:=(h.stock.ported (drop_nonneg _ hs)).add
 joined:=by
  refine ⟨rfl,rfl,fun {s t} hs ht=> ?_⟩
  simp only [Multi.pre,drop_add]
  exact (h.stock.joined.adv (drop_nonneg _ hs) (drop_nonneg _ ht)).add
   ((h.adv s t).pull _)
 hom:=by
  intro r hr s hs
  simp only [Multi.pre,drop_smul,h.hom hr,h.stock.hom hr (drop_nonneg _ hs),
   Shot.pull_scale,map_add]
lemma emit:(m.emit x).Stock:=by
 refine h.pre.rebase h.onto (h.depth.light.map (-·)) ?_
  (fun _ _=> by simp [h.depth_add]; exact add_comm .. ) (fun _ _=> by simp [h.depth_smul])
 intro s _
 have t:((m.pre x).shot s).cfg.Holds (S.core (m.depth s)) (m.out∘ x.port):=
  ((h.held s).pull _).add_left
 simpa [Scene.shift_core] using! t.shift (-m.depth s)
lemma play_graft (s t):
  Play x (m.emit x) (m.script s) t (graft m.n s t):=by
 simpa only [drop_graft,script,h.cue.graft_eq,h.depth.graft_eq] using
  play (m:=m) (x:=x) (graft m.n s t)
lemma playable {s} (hs:0≤ s):OpenScript x (m.emit x) (m.script s) where
 good:=h.good s
 pos:=h.depth_pos hs
 play ht:=⟨_,graft_nonneg _ hs ht,h.play_graft ..⟩
lemma scripted:Scripted x (m.emit x) m.out where
 port:=rfl
 cover ht:=⟨_,h.playable ht,_,drop_nonneg _ ht,play _⟩
 zero:=by
  refine ⟨(m.cue 0).cfg,?_⟩
  have p:=h.playable (s:=(0:ℝ)• (0:Clock)) (by simp)
  simpa only [script,h.hom le_rfl,h.depth_smul,Shot.cfg_scale,Shot.q_scale,zero_mul] using p
lemma price (v:Flavor K) {T:Config S K β} (hT:T.Good) {r:ℝ}
  (tr:Tendsto (fun s=>
   x.price v ((m.cue s).cfg+ pull m.out (shift (m.depth s) T))- (m.cue s).q)
   horizon (𝓝 r)):
  (m.emit x).price v T= r:=by
 refine tendsto_nhds_unique (h.emit.roll.tendsto v hT) (tendsto_graft (n:=m.n) ?_ tr)
 filter_upwards [eventually_ge 0] with s hs
 refine ((h.stock.roll.tendsto v
  ((h.good s).add ((good_pull _).mpr ((good_shift _).mpr hT)))).sub_const _).congr' ?_
 filter_upwards [eventually_ge 0] with t ht
 exact ((h.play_graft s t).bill emit_port h.emit.toPulse (graft_nonneg _ hs ht) v hT).symm
lemma duet {γ:Type} [Finite Ω'] [Nonempty Ω'] {z:Reel C Ω' γ} (hz:z.Ready)
  {s} (hs:0≤ s) (v:Flavor K)
  {T:Config S K (β× γ)} (hT:T.Good):
  ((m.emit x).prod z).price v T≤
    (x.prod z).price v (send (m.depth s) Prod.snd+ (m.script s).augment m.out T)
    - (m.depth s* z.e+ (m.cue s).q):=by
 let p:=h.playable hs
 rw [h.stock.roll.move_snd hz (h.depth_pos hs) v (p.good_aug _ hT),sub_add_eq_sub_sub,add_sub_cancel_right]
 exact p.le_duet emit_port h.stock.roll h.emit.roll hz.roll v hT
end Booked
end Multi
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Ramp
open NSA Growth ScaleSeq Igneous Leaf
open scoped Rack
open Hearth Arena.Pt
variable {A:Arena topS} {E:EC.Env} {V:A.Obj}
 {B C:Obj.{0}}
set_option synthInstance.maxSize 2048 in
structure Pot (h:Horn E V) where
 light:(NSA.Arr (Strokesheet E) (SongChip E))
 dark:(NSA.Arr (Strokesheet E) (SongChip E))
 beacon:(NSA.Arr (Tile) (Sheet E))
 mask:(NSA.Arr (IPred Bit) ((NSA.Arr (Tile) (Sheet E))))
 enamel:(NSA.Arr (FuelObj) ((NSA.Arr (Schema E) ((NSA.Arr (Tile) (Sheet E))))))
namespace Pot
variable {h:Horn E V} (p:Pot h)
set_option synthInstance.maxSize 2048 in
def ray (X:(NSA.Arr (Packet E) (B))):V.Pt:=
 h.chip (p.light (strokesheet X))
set_option synthInstance.maxSize 2048 in
def back (X:(NSA.Arr (Packet E) (B))):V.Pt:=
 h.chip (p.dark (strokesheet X))
set_option synthInstance.maxSize 2048 in
def mt (b:Tile):V.Pt:=
 h.coat (p.beacon b)
set_option synthInstance.maxSize 2048 in
def shade (m:IPred Bit) (b:Tile):V.Pt:=
 h.coat (p.mask m b)
set_option synthInstance.maxSize 2048 in
def seed (b:Tile):V.Pt:=
 p.mt b+ p.ray (letterbook E)
set_option synthInstance.maxSize 2048 in
def shifted (g:Move) (b:Tile):V.Pt:=
 h.twist (movePacket E g b) (p.seed (moveTile g b))
set_option synthInstance.maxSize 2048 in
def trial (f:Fuel) (a:Schema E) (b:Tile):V.Pt:=
 h.coat (p.enamel f a b)
set_option synthInstance.maxSize 2048 in
theorem legal_mt:Legal p.mt:=legal_fun fun _ _ hb=> h.legal_coat.plot.app ((legal_ieval_const p.beacon).plot.app hb)
set_option synthInstance.maxSize 2048 in
theorem legal_shade:Legal p.shade:=by
 refine legal_fun fun I m hm=> plot_fun fun J u b hb=> ?_
 exact h.legal_coat.plot.app ((((legal_ieval.app (legal_auto _)).app (legal_auto _)).plot.app
  (((legal_ieval_const p.mask).plot.app hm).reindex u)).app hb)
set_option synthInstance.maxSize 2048 in
theorem legal_seed:Legal p.seed:=legal_fun fun _ _ hb=>
 (((A.legal_add.app (legal_auto V)).plot.app (p.legal_mt.plot.app hb)).app
  (legal_auto (p.ray (letterbook E))).plot)
set_option synthInstance.maxSize 2048 in
theorem legal_shifted:Legal p.shifted:=by
 refine legal_fun fun I g hg=> plot_fun fun J u b hb=> ?_
 have hu:=hg.reindex u
 have hg' :Plot (fun i=> movePacket E (g (u i)) (b i)):=by
  unfold movePacket
  dsimp only [Pin21.Image.pick,Pin25.ad,Pin21.extend]
  exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ (legal_auto _ J) hu) hb)
 have hq:Plot (fun i=> moveTile (g (u i)) (b i)):=by
  unfold moveTile HEquiv.eval
  dsimp only [Pin21.Image.pick,Pin25.ad,Pin21.extend]
  exact Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _
   (Transfer.Prog.plot_push _ _ (legal_auto _ J)
    (Transfer.Prog.plot_read _ _ _ (Transfer.Prog.plot_push _ _ (legal_auto _ J) hu))) hb)
 exact ((((Arena.Obj.Iso.legal_toFun.app (legal_auto V)).app (legal_auto V)).plot.app
  (h.legal_twist.plot.app hg')).app (p.legal_seed.plot.app hq))
set_option synthInstance.maxSize 2048 in
theorem legal_trial:Legal p.trial:=by
 refine legal_fun fun I f hf=> plot_fun fun J u a ha=> plot_fun fun K v b hb=> ?_
 have hc:=((legal_ieval_const p.enamel).plot.app hf).reindex u
 have he:=(((legal_ieval.app (legal_auto _)).app (legal_auto _)).plot.app hc).app ha
 exact h.legal_coat.plot.app ((((legal_ieval.app (legal_auto _)).app (legal_auto _)).plot.app
  (he.reindex v)).app hb)
set_option synthInstance.maxSize 2048 in
structure Rays:Prop where
 nested {B C:Obj.{0}} {X:(NSA.Arr (Packet E) (B))} {Y:(NSA.Arr (Packet E) (C))}
  (e:hFactors X Y) (x:ThinArrow X) (y:ThinArrow Y):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (pressS.v) (((p.ray X).pair (p.ray Y)).val) (Igneous.W* hH X))
 joint {B C:Obj.{0}} {X:(NSA.Arr (Packet E) (B))} {Y:(NSA.Arr (Packet E) (C))}
  (e:hIndep X Y) (x:ThinArrow X) (y:ThinArrow Y):
  p.ray (Leaf.joint X Y)= p.ray X+ p.ray Y
 opposite {B C:Obj.{0}} {X:(NSA.Arr (Packet E) (B))} {Y:(NSA.Arr (Packet E) (C))}
  (e:hIndep X Y) (j:hSeparate X Y) (x:ThinArrow X) (y:ThinArrow Y):
  p.ray X+ p.back Y= 0
 ray_nil:p.ray (nilRead (Packet E))= 0
 ray_ray {B C:Obj.{0}} (X:(NSA.Arr (Packet E) (B))) (Y:(NSA.Arr (Packet E) (C)))
  (x:ThinArrow X) (y:ThinArrow Y):
  0≤ (p.ray X).pair (p.ray Y)
 mt_ray {B:Obj.{0}} (X:(NSA.Arr (Packet E) (B))) (x:ThinArrow X) (b):
  0≤ (p.mt b).pair (p.ray X)
 seed_back {B:Obj.{0}} {X:(NSA.Arr (Packet E) (B))}
  (e:hFactors (codon E) X) (f:hFactors (letterbook E) X) (x:ThinArrow X) (b):
  0≤ (p.seed b).pair (p.back X)
 shade_ray {B:Obj.{0}} {X:(NSA.Arr (Packet E) (B))} {m:IPred Bit}
  (e:hIndep (partialCodon E m) X) (x:ThinArrow X) (b):
  (p.shade m b).pair (p.ray X)= 0
 seed_distance (b):(OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much (2) (((p.seed b).d (p.mt b)).val) (Q 451))
 shade_distance (m:IPred Bit) (s:BitSlot)
  (e: ∀ j,j∈ m→ bitSlot j= s) (b):
  (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (pressS.v) (((p.mt b).d (p.shade m b)).val^ 2) (temp (tau s)^2* (hcard (ISub m)* primeLog E)))
set_option synthInstance.maxSize 2048 in
structure Sings:Prop where
 rays {B C:Obj.{0}} {X:(NSA.Arr (Packet E) (B))} {Y:(NSA.Arr (Packet E) (C))} {g}
  (s:Sends g X Y) (bg:Brief song g) (x:ThinArrow X) (y:ThinArrow Y):
  h.twist g (p.ray Y)= p.ray X∧ h.twist g (p.back Y)= p.back X
 mt (b) {g:HPerm (Packet E)}
  (s: ∀ w,codon E (g w)= codon E w) (bg:Brief song g):
  h.twist g (p.mt b)= p.mt b
 shade (m b) {g:HPerm (Packet E)}
  (s: ∀ w,partialCodon E m (g w)= partialCodon E m w) (bg:Brief song g):
  h.twist g (p.shade m b)= p.shade m b
set_option synthInstance.maxSize 2048 in
structure Chimes:Prop where
 turn {g:Move} {F:Shape} {d:HMatrix Marker Bit ℝ}
  (r:Realizes g (blockGL F d 1)) (t:Turn F)
  {b:Tile} (near:HardNear gS (physical g b) (blockGL F d 1)):
  (p.seed b).Near gS (p.shifted g b)
 resonates:
  ∃ f:Profile, ∀ {x:MVec} {g:Move} {d} {b:Tile},
    (∀ j, |x j| ≤ U)→
    Realizes g (blockGL (dil x) d 1)→
    HardNear gS (physical g b) (blockGL (dil x) d 1)→
    let X:=p.seed b
    let Y:=p.shifted g b
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (Q 790) ((X.d Y).val^2) (f.sum x))∧ ((OAI.NumberTheory.RankCircuits.Growth.Grow (2) ((hsum fun j=> |x j|)) (1))→ X.UI Y)
set_option synthInstance.maxSize 2048 in
structure Costed:Prop where
 cost {f:Fuel} (ok:f.OK) (a b):
  (p.trial f a b).d (p.seed b)^ 2≤ topS.res (f.debit E+ U^1600)
 swing {f g:Fuel} (sg:f.Swing g) (a b):
  (p.trial f a b).d (p.trial g a b)≤
    topS.res (f.sigma g)+ topS.res (f.sigma g/U^60+ U^530)
  ∧ ∀ z,(p.trial f a b).tail (p.trial g a b) z≤
    Normal.rtail (topS.res (f.sigma g)) z+ topS.res (f.sigma g/U^60+ U^530)
 whisper (a:Schema E) (b:Tile)
  {f:Fuel} (ok:f.OK) {r t} (hf:f.Has r t)
  (c:Col) (z:GridM E)
  (small:(QS 1000000000).Mod (drift a r z^ 2* price E r t c)):
  (p.trial f a b).Near gS
    (h.twist (advance (inset r c z)) (p.trial f a b))
set_option synthInstance.maxSize 2048 in
structure Glossy:Prop where
 rays:p.Rays
 sings:p.Sings
 chimes:p.Chimes
 costed:p.Costed
end Pot
set_option synthInstance.maxSize 2048 in
def Glost (h:Horn E V):Prop:=
 ∃ p:Pot h,p.Glossy
end OAI.NumberTheory.RankCircuits.Ramp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
private def auxLog (x:ℂ):=(x-1)*(3-x)
variable {x:ℂ}
private lemma aux_size (h:(r.w.v) (x-1)< 1):(r.w.v) (auxLog x)= (r.w.v) (x-1):=by
 rw [auxLog,show 3-x=2-(x-1) by ring]
 have e:r.w.v (2-(x-1))= 1:=by
  refine le_antisymm ?_ ?_
  · rw [sub_eq_add_neg]
    refine (r.p.nonarch _ _).trans (max_le r.unit_two.le ?_)
    rw [r.p.v.map_neg]; exact h.le
  · have d:=r.p.nonarch (2-(x-1)) (x-1)
    rw [sub_add_cancel,show r.p.v 2= 1 from r.unit_two] at d
    exact (le_max_iff.mp d).resolve_right h.not_ge
 rw [map_mul,e,mul_one]
private lemma aux_pow (h:(r.w.v) (x-1)< 1) (n:ℕ):
  (r.w.v) (x^n-1)≤ (r.w.v) (x-1)∧ (r.w.v) (auxLog (x^n)- n*auxLog x)≤ (r.w.v) (x-1)^3:=by
 induction n with
 | zero=> simp [auxLog]
 | succ n ih=>
  rw [pow_succ,Nat.cast_succ]
  constructor
  · rw [show x^n*x-1=(x^n-1)*x+(x-1) by ring]
    have xbd:r.w.v x≤ 1:=by
     rw [←sub_add_cancel x 1]
     exact (r.p.nonarch _ _).trans (max_le h.le (map_one r.p.v).le)
    refine (r.p.nonarch _ _).trans (max_le ?_ le_rfl)
    rw [map_mul]
    exact (mul_le_of_le_one_right (r.p.v.nonneg _) xbd).trans ih.1
  ·
    rw [show auxLog (x^n*x)- (n+1)*auxLog x=
     auxLog (x^n)-n*auxLog x-
       (2*(x^n-1)+2*(x-1)+(x^n-1)*(x-1))*(x^n-1)*(x-1)
       by unfold auxLog; ring]
    have small:r.w.v (2*(x^n-1)+2*(x-1)+(x^n-1)*(x-1))≤ r.w.v (x-1):=by
     refine (r.p.nonarch _ _).trans (max_le ((r.p.nonarch _ _).trans (max_le ?_ ?_)) ?_)
     · rw [map_mul,show r.p.v 2= 1 from r.unit_two,one_mul]; exact ih.1
     · rw [map_mul,show r.p.v 2= 1 from r.unit_two,one_mul]
     · rw [map_mul]
       exact (mul_le_of_le_one_right (r.p.v.nonneg _) h.le).trans ih.1
    rw [sub_eq_add_neg]
    refine (r.p.nonarch _ _).trans (max_le ih.2 ?_)
    rw [r.p.v.map_neg,map_mul,map_mul,pow_succ,sq]
    exact mul_le_mul_of_nonneg_right
     (mul_le_mul small ih.1 (r.p.v.nonneg _) (r.p.v.nonneg _)) (r.p.v.nonneg _)
lemma mul_exact (h:(r.w.v) (x-1)< (r.w.v r.s)^8) (n:ℕ):
  (r.w.v) (x^n-1)= (r.w.v) n* (r.w.v) (x-1):=by
 have small:(r.w.v) (x-1)< 1:=h.trans (pow_lt_one₀ r.small.1.le r.small.2 (by decide))
 have tiny:(r.w.v) (x-1)^2< (r.w.v r.s)^16:=by
  simpa only [←pow_mul] using pow_lt_pow_left₀ h (r.w.v.nonneg _) (by decide:(2:ℕ)≠ 0)
 have base {y:ℂ} {m:ℕ} (hy:(r.w.v) (y-1)< 1) (hm:(r.w.v) (y-1)^2< (r.w.v) m):
    (r.w.v) (y^m-1)= (r.w.v) m* (r.w.v) (y-1):=by
  have a:=r.aux_pow hy m
  by_cases e:y= 1
  · simp [e]
  have p:0< r.w.v (y-1):=r.w.v.pos (sub_ne_zero.mpr e)
  have d:r.p.v (auxLog (y^m)- m*auxLog y)< r.p.v (m*auxLog y):=by
    rw [map_mul,show r.p.v (auxLog y)= r.w.v (y-1) from r.aux_size hy]
    exact a.2.trans_lt (by rw [pow_succ]; exact mul_lt_mul_of_pos_right hm p)
  rw [←r.aux_size (a.1.trans_lt hy),←r.aux_size hy,←map_mul]
  refine le_antisymm ?_ ?_
  · have z:=r.p.nonarch (auxLog (y^m)- m*auxLog y) (m*auxLog y)
    rw [sub_add_cancel] at z
    exact z.trans (max_le d.le le_rfl)
  · have z:=r.p.nonarch (auxLog (y^m)) (-(auxLog (y^m)- m*auxLog y))
    rw [←sub_eq_add_neg,sub_sub_cancel,r.p.v.map_neg] at z
    exact (le_max_iff.mp z).resolve_right d.not_ge
 induction n using Nat.strong_induction_on with
 | ind n ih=>
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  by_cases div:r.q.val∣ n
  · obtain ⟨k,rfl⟩:=div
    have lt:k< r.q.val*k:=
     lt_mul_of_one_lt_left (Nat.pos_of_mul_pos_left hn) r.q.prop.one_lt
    have hm:(r.w.v) (x^k-1)^2< (r.w.v) r.q.val:=by
     rw [r.vq,←r.size]
     exact (pow_le_pow_left₀ (r.w.v.nonneg _) (r.aux_pow small k).1 2).trans_lt tiny
    rw [Nat.cast_mul,map_mul,mul_comm r.q.val k,pow_mul,
     base ((r.aux_pow small k).1.trans_lt small) hm,ih k lt,mul_assoc]
  · apply base small
    rw [show (r.w.v) n= 1 from (World.v_nat_unit ..).mpr div]
    exact pow_lt_one₀ (r.w.v.nonneg _) small (by decide)
def fuse (n:ℕ) (x:ℂ):=(x^n-1)/ (n*r.s^8)
lemma fuse_size {n:ℕ} (hn:n≠ 0) (h:(r.w.v) (x-1)< (r.w.v r.s)^8):
  (r.w.v) (r.fuse n x)= (r.w.v) (x-1)/ (r.w.v r.s)^8:=by
 have hn' :(r.w.v) n≠ 0:=(map_ne_zero (r.w.v)).mpr (by exact_mod_cast hn)
 rw [fuse,map_div₀,map_mul,map_pow,r.mul_exact h,mul_div_mul_left _ _ hn']
def floatP (t):=r.l r.beacon t+ 1
lemma float_drop:r.Drop r.floatP:=
 ⟨r.beacon_star.drop_l.ell.add (E.T.ell_const _),fun t ht=> by
   unfold floatP
   exact (r.p.nonarch _ _).trans (max_le (r.beacon_star.drop_l.bd t ht) (map_one r.p.v).le)⟩
lemma float_tap {n:ℕ} (hn:n≠ 0):
   r.Tap (fun t=> r.fuse n (r.floatP t)):=
 ⟨ell_scale ((r.float_drop.ell.pow n).sub (E.T.ell_const _)) _,
  fun t ht=> by
    have d:(r.w.v) (r.floatP t-1)= (E.rho r.w) t:=by
     simpa [floatP] using r.beacon_star.l_eq (r.in_disk ht)
    rw [r.fuse_size hn (d.trans_lt ht),d]⟩
def Bubbly (x:ℂ):=r.p.Same 16 x 1
def foam (i:ℕ):=r.fuse (r.q.val^ i)
variable {r} {y:ℂ}
namespace Bubbly
lemma deep (h:r.Bubbly x):(r.w.v) (x-1)≤ (r.w.v r.s)^16:=by
 rw [Bubbly,Fog.Same,Fog.B,Fog.r,show (16:ℤ)= ((16:ℕ):ℤ) by decide,zpow_natCast] at h
 exact h
lemma wet (h:r.Bubbly x):(r.w.v) (x-1)< (r.w.v r.s)^8:=by
 refine h.deep.trans_lt ?_
 rw [show (16:ℕ)= 8+8 by decide,pow_add]
 exact mul_lt_of_lt_one_right (pow_pos r.small.1 _) (pow_lt_one₀ r.small.1.le r.small.2 (by decide))
lemma tight (h:r.Bubbly x):r.p.Tight 0 x:=
 Fog.Same.tight h r.p.t1 (by decide)
lemma float (h:r.Bubbly x): ∃ t,r.Deep t∧ r.floatP t= x:=by
 obtain ⟨t,d,e⟩:=r.beacon_star.deep_surj h.deep
 exact ⟨t,d,by simp [floatP,e]⟩
lemma mul (h:r.Bubbly x) (k:r.Bubbly y):r.Bubbly (x*y):=by
 simpa [Bubbly] using Fog.Same.prod h k r.p.b1 k.tight.down
lemma foam (h:r.Bubbly x) (i:ℕ):r.p.B 8 (r.foam i x):=by
 rw [Rain.foam,Fog.B,Fog.r,show (8:ℤ)= ((8:ℕ):ℤ) by decide,zpow_natCast]
 change r.w.v (r.fuse (r.q.val^i) x)≤ (r.w.v r.s)^8
 rw [r.fuse_size (pow_ne_zero i r.q.prop.ne_zero) h.wet,
  div_le_iff₀ (pow_pos r.small.1 _),←pow_add]
 exact h.deep
lemma foam_mul (h:r.Bubbly x) (k:r.Bubbly y) (i:ℕ):
  r.p.Same i (r.foam i (x*y)) (r.foam i x+ r.foam i y):=by
 have e:r.foam i (x*y)- (r.foam i x+ r.foam i y)=
   (x^(r.q.val^i)-1)* r.foam i y:=by
  unfold Rain.foam fuse; rw [mul_pow]; ring
 rw [Fog.Same,e]
 refine Fog.B.rmul ?_ ((k.foam i).mono (by decide))
 apply Fog.B.mono (i:=16*i) _ (by omega)
 rw [Fog.B,r.p.r_mul]
 change (r.w.v) _≤ _
 have q:(r.w.v) r.q.val= r.p.r 16:=by
  rw [Fog.r,show (16:ℤ)= ((16:ℕ):ℤ) by decide,zpow_natCast]
  exact r.vq.trans r.size.symm
 rw [r.mul_exact h.wet,Nat.cast_pow,map_pow,q]
 exact mul_le_of_le_one_right (pow_nonneg (r.p.rpos 16).le _)
  (h.deep.trans (pow_le_one₀ r.small.1.le r.small.2.le))
end Bubbly
open Series
variable {X:Type*} {S:Series r.p X ℕ} {f:X→ ℂ} {d n i:ℕ}
lemma defoam (h: ∀ x,r.Bubbly (f x))
  (repr:(S.soft n).Fr d (fun x=> r.foam i (f x))):
  (S.soft n).Fr (n*d) f:=by
 choose t dt e using fun x=> (h x).float
 exact ((r.float_tap (pow_ne_zero i r.q.prop.ne_zero)).fr r.float_drop dt
  (repr.congr (fun x=> by rw [e]; rfl))).congr (fun x=> (e x).symm)
lemma recover_root {N:ℕ}
  (h: ∀ x,r.Bubbly (f x))
  (hn:(r.w.v r.s)^16≤ (r.w.v) N)
  (repr:(S.soft (24*n+n)).Fr d (fun x=> (f x)^N)):
  (S.soft (24*n+n)).Fr (n*d) (fun x=> r.s^(24*n)* f x):=by
 choose t dt e using fun x=> (h x).float
 have ne:N≠ 0:=by
  rintro rfl
  rw [Nat.cast_zero,map_zero] at hn
  exact (pow_pos r.small.1 16).not_ge hn
 have b:r.p.B 0 (r.s^16/ (N:ℂ)):=by
  have pos:=(pow_pos r.small.1 16).trans_le hn
  exact r.p.ble.mpr ((map_div₀ r.w.v (r.s^16) (N:ℂ)).le.trans
   ((div_le_one pos).mpr ((map_pow r.w.v r.s 16).le.trans hn)))
 have scale (z:ℂ):
   r.s^24* r.fuse N z= r.s^16/ (N:ℂ)* (z^N- 1):=by
  rw [fuse,show (24:ℕ)= 16+8 by decide,pow_add,←mul_div_assoc,
   mul_right_comm,mul_div_mul_right _ _ (pow_ne_zero 8 r.p.ts.ne),div_mul_eq_mul_div]
 have a:(S.soft (24*n+n)).Fr d (fun x=> r.s^24* r.fuse N (r.floatP (t x))):=by
  refine (((repr.sub (fr_c r.p.b1)).inflate (Nat.add_zero d).le).smul b).congr fun x=> ?_
  rw [e x]
  exact scale (f x)
 have h₀:=(r.float_tap ne).fr_scaled (S:=S) (n:=n) (d:=d) (k:=24) r.float_drop dt a
 exact h₀.congr fun x=> congrArg (fun z=> r.s^(24*n)* z) (e x).symm
variable {g:Grid J.d} {a:r.page.Pole}
lemma spray_foam {f:Grid J.d→ ℂ} (h: ∀ x,r.Bubbly (f x))
  (rep:(r.spray a g (n+8)).At d f):
  (r.spray a g n).At (n*d) (fun x=> r.foam i (f x)):=by
 choose t dt e using fun x=> (h x).float
 have l:=spray_div (n:=n) (i:=8) (rep.sub at_one)
  (fun x=> Fog.B.mono (h x) (by decide))
 have k:(r.spray a g n).At d (fun x=> r.key r.beacon (t x)):=
  l.congr fun x=> by
   change _= (f x- 1)/ _
   rw [← e]; simp [floatP,key]
 exact (r.beacon_star.key.at_drop
  (r.float_tap (pow_ne_zero i r.q.prop.ne_zero)).drop dt k).congr
   fun x=> by rw [e]; rfl
theorem foam_collect {f u:Grid J.d→ ℂ} (h: ∀ x,r.Bubbly (f x))
  (k: ∀ x,r.Bubbly (u x))
  (pos:0< d) (lim:4*((n+1)*d)< J.d^2)
  (products: ∀ g,(r.spray a g (n+1+8)).At d (fun x=> f (x+g)*u x))
  (same:(r.sparse a (n+1+8)).At d (fun x=> f x*u x)):
  (r.soft n).Fr (n*((n+1)*d+6)) f:=by
 refine defoam (i:=n+1) h (collect_small a (by positivity) lim
  (fun x=> ((h x).foam _).mono (by decide)) (fun g _=> ?_))
 have p:=spray_foam (i:=n+1) (fun x=> (h _).mul (k x)) (products g)
 have s:=spray_foam (i:=n+1) (fun x=> (h x).mul (k x)) (spray_left (g:=g) same)
 refine (p.sub s).near fun x=> ?_
 simpa using (((h (x+g)).foam_mul (k x) (n+1)).sub ((h x).foam_mul (k x) _)).symm
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
variable {r} {P Q:Pt}
lemma Deep.small (h:r.Deep P):(E.rho r.w) P< 1:=r.in_disk h.wet
lemma Deep.transfer (h:r.Deep (P-Q)) (hp:(E.rho r.w) P= 1):(E.rho r.w) Q= 1:=by
 have dry:=r.dry_plus (P:=-(P-Q)) (Q:=P)
  (by rw [OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_neg]; exact h.small) hp
 rwa [show-(P-Q)+P= Q by abel] at dry
lemma Deep.xy (h:r.Deep (P-Q)) (hp:(E.rho r.w) P= 1):
  r.p.Same 1 (E.T.x P) (E.T.x Q)∧ r.p.Same 1 (E.T.y P) (E.T.y Q):=by
 have d:=(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_dist E.toModel) r.w hp (h.transfer hp)
 unfold Deep at h
 have s:(r.w.v r.s)^16≤ r.w.v r.s:=by
  rw [show (16:ℕ)= 15+1 by decide,pow_succ]
  exact mul_le_of_le_one_left r.small.1.le (pow_le_one₀ r.small.1.le r.small.2.le)
 simp only [Fog.Same,Fog.B,Fog.r,zpow_one]
 exact ⟨d.1.trans (h.trans s),d.2.trans (h.trans s)⟩
lemma Deep.neg (h:r.Deep P):r.Deep (-P):=by simpa [Deep]
lemma Deep.add (h:r.Deep P) (k:r.Deep Q):r.Deep (P+Q):=by
 exact (OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_ultra E.toModel r.w P Q).trans (max_le h k)
lemma Deep.sub (h:r.Deep P) (k:r.Deep Q):r.Deep (P-Q):=by
 rw [sub_eq_add_neg]; exact h.add k.neg
lemma chord' (hp:(E.rho r.w) P= 1) (hq:(E.rho r.w) Q= 1) (hs:(E.rho r.w) (P+Q)= 1):
  Chord E.a (E.T.x P) (E.T.y P) (E.T.x Q) (E.T.y Q)
   (E.T.x (P+Q)) (E.T.y (P+Q)) (E.T.slope P Q):=
 E.chord (r.dry_ne hp) (r.dry_ne hq) (r.dry_ne hs)
variable {I:Type*} {S:Series r.p I ℕ} {d e n:ℕ}
open Series
lemma cables {x y u w m:I→ ℂ}
  (on: ∀ t,On E.a E.b (x t) (y t))
  (slope: ∀ t,Slope E.a (x t) (y t) (u t) (w t) (m t))
  (hx:S.At d x) (hy:S.At d y) (hu:S.At d u) (hm:S.At d m):
  ∃ a b,S.At (3*d) a∧ S.At (3*d) b∧
   ∀ t,a t* (x t-u t)+ b t* (y t+w t)= 1:=by
 obtain ⟨f,g,_⟩:=r.corrections hx hy
 rw [show 3*d=2*d+d by omega]
 refine ⟨_,_,(f.mul ((hx.add hx).add hu)).sub (g.mul hm),
  (f.mul hm).sub (g.inflate (by omega)),fun t=> ?_⟩
 simp only [Pi.mul_apply,Pi.sub_apply,Pi.add_apply]
 have h:=r.bezout (x t) (y t)
 rw [err,← on t,sub_self,mul_zero,add_zero] at h
 linear_combination h+ r.cx (x t)* (slope t).dual- r.cy (x t) (y t)* (slope t).slope
lemma tow {x y u w m a b:I→ ℂ}
  (slope: ∀ t,Slope E.a (x t) (y t) (u t) (w t) (m t))
  (hx:(S.soft n).At d x) (hy:(S.soft n).At d y)
  (hu:(S.soft n).At d u) (hw:(S.soft n).At d w)
  (ha:(S.soft n).At e a) (hb:(S.soft n).At e b)
  (unit: ∀ t,r.p.Same 1 (a t* (x t-u t)+ b t* (y t+w t)) 1):
  (S.soft n).At (n*(e+d)+(e+(d+d))) m:=by
 have D:=(ha.mul (hx.sub hu)).add (hb.mul (hy.add hw))
 have N:=(ha.mul ((hy.sub hw).inflate (le_add_self (a:=d) (b:=d)))).add
  (hb.mul ((((hx.mul hx).add (hx.mul hu)).add (hu.mul hu)).add
   (Series.at_c (a:=(E.a:ℂ)) (r.p.ble.mpr (r.p.nonarch.apply_intCast_le_one (by simp) (map_one _) r.p.v.map_neg)))))
 refine ((inv_one D unit).mul N).congr fun t=> ?_
 simp only [Pi.mul_apply,Pi.inv_apply,Pi.sub_apply,Pi.add_apply]
 rw [eq_inv_mul_iff_mul_eq₀ ((unit t).tight r.p.t1 (by decide)).ne]
 linear_combination a t* (slope t).slope+ b t* (slope t).dual
structure Seen (r:Rain J) (S:Series r.p I ℕ) (d:ℕ) (p:I→ Pt):Prop where
 x:S.At d (fun t=> E.T.x (p t))
 y:S.At d (fun t=> E.T.y (p t))
variable {p q a b:I→ Pt}
lemma Seen.neg (h:r.Seen S d p):r.Seen S d (fun t=> -p t):=
 ⟨h.x.congr (fun _=> E.T.x_neg _),h.y.neg.congr (fun _=> E.T.y_neg _)⟩
lemma merge
  (ha: ∀ t,(E.rho r.w) (a t)= 1) (hb: ∀ t,(E.rho r.w) (b t)= 1)
  (hs: ∀ t,(E.rho r.w) (a t+ b t)= 1)
  (dp: ∀ t,r.Deep (a t- p t)) (dq: ∀ t,r.Deep (b t- q t))
  (hp:r.Seen (S.soft n) d p) (hq:r.Seen (S.soft n) d q)
  (hn:1≤ n)
  (seed:(S.soft 1).At d (fun t=> E.T.slope (a t) (b t))):
  (S.soft n).At ((4*n+5)*d) (fun t=> E.T.slope (p t) (q t)):=by
 have dry (t):(E.rho r.w) (p t+ q t)= 1:=by
  refine Deep.transfer ?_ (hs t)
  rw [add_sub_add_comm]
  exact (dp t).add (dq t)
 have xp t:=(dp t).xy (ha t)
 have xq t:=(dq t).xy (hb t)
 obtain ⟨f,g,hf,hg,eq⟩:=cables
  (fun t=> E.on (r.dry_ne (ha t)))
  (fun t=> (chord' (ha t) (hb t) (hs t)).toSlope)
  ((hp.x.haze hn).near (fun t=> (xp t).1))
  ((hp.y.haze hn).near (fun t=> (xp t).2))
  ((hq.x.haze hn).near (fun t=> (xq t).1)) seed
 have bf:=hf.valid
 have bg:=hg.valid
 obtain ⟨_,f₀,ef⟩:=hf
 obtain ⟨_,g₀,eg⟩:=hg
 rw [show (4*n+5)*d= n*(3*d+d)+(3*d+(d+d)) by ring]
 refine tow (fun t=> (chord' ((dp t).transfer (ha t))
  ((dq t).transfer (hb t)) (dry t)).toSlope)
  hp.x hp.y hq.x hq.y f₀.soft g₀.soft ?_
 intro t
 conv=> rhs; rw [← eq t]
 exact ((ef t).symm.prod ((xp t).1.sub (xq t).1).symm (bf t)
   ((hp.x.valid t).sub (hq.x.valid t))).add
  ((eg t).symm.prod ((xp t).2.add (xq t).2).symm (bg t)
   ((hp.y.valid t).add (hq.y.valid t)))
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
lemma cons_nonneg {r:ℝ} {s:Clock} (hr:0≤ r) (hs:0≤ s):0≤ cons r s:=
 (parts_nonneg _).mpr ⟨hr,hs⟩
namespace Reel
variable [Finite Ω] [Nonempty Ω] {x:Reel C Ω α}
variable {T U:Config S K α} {f:α→ β}
lemma attach_scripted (x:Reel C Ω α) (hT:T.Good):
  Scripted x (x.attach T) id:=by
 let m (r:ℝ):Script S K α:=⟨scale r T,r* x.price .cold T,0⟩
 have p (r s):Play x (x.attach T) (m r) s (cons r s):=⟨by simp [m],rfl⟩
 have o (r) (hr:0≤ r):OpenScript x (x.attach T) (m r):=
  ⟨hT.scale hr,le_rfl,fun hs=> ⟨_,cons_nonneg hr hs,p r _⟩⟩
 refine ⟨rfl, ?_,T,by simpa [m] using o 0 le_rfl⟩
 intro t ht
 obtain ⟨h,g⟩:=(parts_nonneg t).mp ht
 exact ⟨_,o _ h,_,g,by simpa using p t.now t.rest⟩
lemma Stock.attach_ext (hx:x.Stock) (hT:T.Good):
  Extension x (x.attach T) id:=
 (attach_scripted x hT).extension hx (hx.attach hT)
lemma Stock.residual_ext (hx:x.Stock) (f:α→ β):
  Extension x (x.residual f) id:=
 hx.attach_ext good_send
def itinerary (x:Reel C Ω α) (f:α→ β) (T:Config S K α) (a b:ℝ):
  Script S K α where
 A:=scale a (send 1 f)+ scale b T
 fee:=a* x.H f+ b* (x.residual f).price .cold T
 depth:=a
lemma flight_play (x:Reel C Ω α) (f:α→ β) (T:Config S K α) (a b:ℝ) (s:Clock):
  Play x (x.flight f T) (x.itinerary f T a b) s (cons b (cons a s)) where
 cfg:=by
  rw [flight_shot,Shot.cfg_shift,shift_shift]
  simp [itinerary,residual,add_assoc]
 q:=by simp [flight_shot,itinerary,residual,add_assoc,H]
lemma itinerary_open (x:Reel C Ω α) (f:α→ β) (hT:T.Good)
  {a b:ℝ} (ha:0≤ a) (hb:0≤ b):
  OpenScript x (x.flight f T) (x.itinerary f T a b) where
 pos:=ha
 good:=(good_send.scale ha).add (hT.scale hb)
 play hs:=⟨_,cons_nonneg hb (cons_nonneg ha hs),flight_play ..⟩
lemma flight_scripted (x:Reel C Ω α) (f:α→ β) (hT:T.Good):
  Scripted x (x.flight f T) f where
 port:=rfl
 zero:=⟨send 1 f+ T,by simpa [itinerary] using x.itinerary_open f hT le_rfl le_rfl⟩
 cover {t} ht:=by
  obtain ⟨hb,h⟩:=(parts_nonneg _).mp ht
  obtain ⟨ha,hs⟩:=(parts_nonneg _).mp h
  exact ⟨_,x.itinerary_open f hT ha hb,_,hs,
   by simpa using x.flight_play f T t.rest.now t.now t.rest.rest⟩
lemma Stock.flight (hx:x.Stock) (hf:Function.Surjective f) (hT:T.Good):
 (x.flight f T).Ready:=(hx.flight_result hf hT).1
lemma Stock.flight_ext (hx:x.Stock) (hf:Function.Surjective f) (hT:T.Good):
  Extension x (x.flight f T) f:=
 (flight_scripted x f hT).extension hx (hx.flight hf hT).toStock
lemma Stock.flight_pot (hx:x.Stock) (hf:Function.Surjective f) (hT:T.Good):
  (x.flight f T).pot 0≤ (x.residual f).pot T:=by
 apply (hx.flight hf hT).roll.pot_mono good_zero
 intro v
 rw [(hx.flight hf hT).roll.cold_zero,sub_zero,hx.flight_base hf hT v]
 exact (hx.residual f).attach_base v hT
lemma Roll.record_free (hx:x.Roll) (v:Flavor K) (hT:T.Good)
  {p:S.Site} (h: ∀ᶠ s in horizon,RD (x.trial T s).cfg p (f∘ x.port)):
  x.price v (T+ record p f)= x.price v T:=by
 apply hx.eq_raw v (hT.add good_record) hT
 filter_upwards [Clock.eventually_ge 0,h] with s hs hd
 have m:Match (x.trial T s).cfg (x.trial (T+ record p f) s).cfg:=by
  rw [trial_cfg,trial_cfg,map_add,pull_record, ← add_assoc]
  exact hd.cert
 exact m.symm.cost C v (hx.trial_valid (hT.add good_record) hs) (hx.trial_valid hT hs)
lemma Stock.send_zero (hx:x.Stock) (v:Flavor K) (hT:T.Good) (f:α→ β):
  x.price v (send 0 f+ T)= x.price v T:=by
 rw [add_comm]
 apply hx.roll.record_free v hT
 filter_upwards [Clock.eventually_ge 0] with s hs
 rw [Scene.core_zero]
 exact RD.holds ((hx.ported hs).comp f).add
lemma Stock.residual_bound (hx:x.Stock) (v:Flavor K) (f:α→ β) (hT:T.Good)
  {d:ℝ} (hd:0≤ d):
  (x.residual f).price v T≤ x.price v (send d f+ T)- d* x.H f:=by
 have h:=hx.attach_upper v (good_send (d:=1) (f:=f)) hT hd
 rw [scale_send hd,mul_one] at h
 exact h
lemma Stock.residual_price (hx:x.Stock) (v:Flavor K) (f:α→ β) (hT:T.Good):
  (x.residual f).price v T≤ x.price v T:=by
 have h:=hx.residual_bound v f hT le_rfl
 rw [hx.send_zero v hT,zero_mul,sub_zero] at h
 exact h
lemma Stock.residual_pot (hx:x.Stock) (f:α→ β):
  (x.residual f).pot 0≤ x.pot 0:=by
 apply (hx.residual f).roll.pot_mono good_zero
 intro v
 rw [(hx.residual f).roll.cold_zero,hx.roll.cold_zero,sub_zero,sub_zero]
 exact hx.residual_price v f good_zero
lemma Stock.residual_trivial (hx:x.Stock) (f:α→ β):
  (x.residual f).H f= 0:=by
 refine le_antisymm ?_ ((hx.residual f).roll.H_nonneg _)
 apply (hx.residual_bound .cold f good_send (d:=1) zero_le_one).trans
 rw [one_mul,H,hx.roll.price_match .cold (good_send.add good_send) good_send
  RD.record_self.cert.symm,sub_self]
lemma Ready.residual (hx:x.Ready) (f:α→ β):(x.residual f).Ready:=
 (hx.residual_result f).1
lemma Stock.short_pot (hx:x.Stock) (hf:Function.Surjective f):
  (x.flight f 0).pot 0≤ x.pot 0:=
 (hx.flight_pot hf good_zero).trans (hx.residual_pot f)
lemma Ready.short_ht (hx:x.Ready) (hf:Function.Surjective f):
  (hx.flight hf good_zero).ht≤ hx.ht:=
 sub_le_sub (hx.short_pot hf) ((hx.flight_ext hf good_zero).cap hx _)
def promote (x:Reel C Ω α):=x.flight id 0
@[simp] lemma promote_port:x.promote.port= x.port:=rfl
lemma Stock.promote (hx:x.Stock):x.promote.Ready:=
 hx.flight Function.surjective_id good_zero
lemma Stock.promote_e (hx:x.Stock):x.promote.e= x.e:=
 (hx.flight_result Function.surjective_id good_zero).2
lemma Stock.promote_ext (hx:x.Stock):x.Extension x.promote id:=
 hx.flight_ext Function.surjective_id good_zero
lemma Stock.promote_bound (hx:x.Stock) (v:Flavor K) (hT:T.Good)
  {d:ℝ} (hd:0≤ d):
  x.promote.price v T≤ x.price v (send d id+ shift d T)- d* x.e:=by
 have h:=(itinerary_open x id good_zero hd le_rfl).price (f:=id) rfl hx.roll
  (hx.flight Function.surjective_id good_zero).roll v hT
 simp only [itinerary,scale_send hd,mul_one,map_zero,add_zero,pull_id,zero_mul] at h
 exact h
lemma Stock.promote_price (hx:x.Stock) (v:Flavor K) (hT:T.Good):
  x.promote.price v T≤ x.price v T:=by
 have h:=hx.promote_bound v hT le_rfl
 rw [shift_zero,hx.send_zero v hT,zero_mul,sub_zero] at h
 exact h
lemma Stock.promote_pot (hx:x.Stock):x.promote.pot 0≤ x.pot 0:=
 hx.short_pot Function.surjective_id
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Flow (Ports Test Read)
variable {P:Flow.Ports} {v:Flavor K}
section
variable {x y:Config S K Ω} {h:ℝ} {p:Ω→ α}
structure Plug (h:ℝ) (x:Config S K Ω) (p:Ω→ α):Prop where
 valid:x.Valid
 port:x.Holds (S.core h) p
def stage (x:Config S K Ω) (p:Ω→ α) (t:Test P α):=
 x+ pull p (manifest S K t)
omit [NumberField K]
lemma Plug.add (hx:Plug h x p) (hy:y.Good):Plug h (x+y) p:=
 ⟨hx.valid.add hy,hx.port.add⟩
lemma Plug.stage (hx:Plug h x p) (t:Test P α):Plug h (stage x p t) p:=
 hx.add ((good_pull _).mpr (good_manifest _ _ _))
lemma Plug.legit (hx:Plug h x p) (w:Tape P α):Legit h x (Tape.pull p w):=by
 refine ⟨hx.valid, ?_⟩
 intro q hq
 obtain ⟨r,_,rfl⟩:=(Tape.pull_mem ..).mp hq
 exact hx.port.comp r.f
@[simp] lemma stage_zero:stage x p (0:Test P α)= x:=by simp [stage]
lemma stage_add (t u:Test P α):stage x p (t+u)= stage (stage x p t) p u:=by
 simp [stage,add_assoc]
lemma stage_exact (d) (f:α→ β):
  stage x p (Test.exact d f:Test P α)= x+ send d (f∘ p):=by
 rw [stage,manifest_exact,pull_send]
lemma stage_probe (d) (l:P.Label) (f:α→ P.Val l):
 stage x p (.probe d l f)= x:=by simp [stage]
lemma stage_holds {t:Test P α} {d} {f:α→ β} (g:Read.exact d f∈ t):
  (stage x p t).Holds (S.core d) (f∘ p):=
 ((manifest_holds S K g).pull p).add_left
lemma Plug.recover [Finite Ω] (hx:Plug h x p) {t:Test P α}
  {d} {f:α→ β} (hd:h≤ d) (g:t.Determines d f):
  RD (Proof.stage x p t) (S.core d) (f∘ p):=by
 apply RD.separated
 intro i j ne
 have: ¬ t.Agree d (p i) (p j):=fun a=> ne (g a)
 unfold Test.Agree at this
 push Not at this
 obtain ⟨e,he,A,u,m,n⟩:=this
 exact ⟨A,u∘ p,RD.between (RD.holds ((hx.stage t).port.comp u))
  (RD.holds (stage_holds m)) hd he,n⟩
end
namespace Lab
variable [Finite Ω] [Nonempty Ω] (L:Lab C v P)
def meter (h:ℝ) (x:Config S K Ω) (p:Ω→ α) (t:Test P α):=
 L.cost h (stage x p t) (Tape.pull p (tape t))
variable {x y:Config S K Ω} {h:ℝ} {p:Ω→ α} {t u:Test P α}
lemma meter_plain (hx:Plug h x p) (ht:tape t= 0):
  L.meter h x p t= C.cost v (stage x p t):=by
 rw [meter,ht,map_zero,L.base h (hx.stage t).valid]
lemma meter_add (hx:Plug h x p) (t u:Test P α):
  L.meter h x p t≤ L.meter h x p (t+u):=by
 have g:=(hx.stage (t+u)).legit (tape (t+u))
 unfold meter
 rw [stage_add,map_add,map_add] at g ⊢
 exact L.mono ((hx.stage t).legit _) g
lemma meter_add_plain (ht:tape t= 0) (u:Test P α):
  L.meter h x p (t+u)= L.meter h (stage x p t) p u:=by
 simp [meter,stage_add,ht]
lemma meter_same (hx:Plug h x p) (hy:Plug h y p) (m:Match x y) (t:Test P α):
  L.meter h x p t= L.meter h y p t:=
 L.same ((hx.stage t).legit _) ((hy.stage t).legit _) (m.add_right _)
lemma meter_anchor {k:ℝ} (hx:Plug h x p) (hy:Plug k x p) (t:Test P α):
  L.meter h x p t= L.meter k x p t:=
 L.anchor ((hx.stage t).legit _) ((hy.stage t).legit _)
lemma meter_recover (hx:Plug h x p) {d} {f:α→ β}
  (hr:RD (stage x p t) (S.core d) (f∘ p)):
  L.meter h x p (t+ Test.exact d f)= L.meter h x p t:=by
 unfold meter
 rw [map_add,tape_exact,add_zero]
 apply L.same ((hx.stage _).legit _) ((hx.stage _).legit _)
 rw [stage_add,stage_exact]
 exact hr.cert.symm
lemma meter_query (d l f):
  L.meter h x p (t+ Test.probe d l f)=
   L.cost h (stage x p t) (Tape.pull p (tape t)+ Tape.read d l (f∘ p)):=by
 rw [meter,stage_add,stage_probe,map_add,tape_probe,map_add,Tape.pull_read]
lemma meter_probe_free (hx:Plug h x p) {d l} {f:α→ P.Val l}
  (hp:(stage x p t).Holds (S.core d) (f∘ p)):
  L.meter h x p (t+ Test.probe d l f)≤ L.meter h x p t:=by
 rw [meter_query]
 exact L.exact ((hx.stage t).legit _) ((hx.stage t).port.comp f) hp
lemma meter_probe_exact (hx:Plug h x p) (t:Test P α) (d l f):
  L.meter h x p (t+ Test.probe d l f)≤ L.meter h x p (t+ Test.exact d f):=by
 apply (L.meter_add hx _ (Test.exact d f)).trans
 rw [add_right_comm]
 exact L.meter_probe_free hx (stage_holds (by simp))
lemma meter_majorant (t:Test P α):
  ∃ u:Test P α,tape u= 0∧
   ∀ {h} {x:Config S K Ω} {p},Plug h x p→ ∀ a,
    L.meter h x p (a+t)≤ L.meter h x p (a+u):=by
 induction t using test_cases with
 | zero=> exact ⟨_,map_zero _,fun _ _=> le_rfl⟩
 | add t t' ih ik=>
  obtain ⟨u,hu,g⟩:=ih
  obtain ⟨u',hu',g'⟩:=ik
  refine ⟨u+u',by simp [hu,hu'],fun hx a=> ?_⟩
  rw [← add_assoc]
  apply (g' hx _).trans
  rw [add_right_comm,add_comm u u', ← add_assoc]
  exact g hx _
 | exact=> exact ⟨_,tape_exact _ _,fun _ _=> le_rfl⟩
 | probe d l f=> exact ⟨_,tape_exact _ _,fun hx a=> L.meter_probe_exact hx a d l f⟩
omit [Finite Ω] [Nonempty Ω] in
lemma tape_has (p:Ω→ α) {d l f} (hf:Read.probe d l f∈ t):
  (⟨d,l,f∘ p⟩:Query P Ω)∈ Tape.pull p (tape t):=
 (Tape.pull_mem ..).mpr ⟨_,tape_contains hf,rfl⟩
lemma meter_can (hx:Plug h x p) {r} (g:t.Can r) (hd:h≤ r.depth) (a:Test P α):
  L.meter h x p (t+a+{r})≤ L.meter h x p (t+a):=by
 induction g generalizing a with
 | @determined r hg=>
  have rd:RD (stage x p (t+a)) (S.core r.depth) (r.fn∘ p):=by
    rw [stage_add]; exact (hx.recover hd hg).add
  rcases r with ⟨d,_|l,f⟩
  · exact (L.meter_recover hx rd).le
  · exact (L.meter_probe_exact hx _ d l f).trans (L.meter_recover hx rd).le
 | @givenProbe d e l f hde hg=>
  change L.meter _ _ _ (_+ Test.probe d l f)≤ _
  rw [meter_query]
  exact L.shallow ((hx.stage _).legit _) (tape_has _ (Test.mem_add.mpr (.inl hg))) hde
 | @subProbe d l f g _ _ i j=>
  change L.meter _ _ _ (_+ Test.probe d l (f-g))≤ _
  apply (L.meter_add hx _ (Test.probe d l f+ Test.probe d l g)).trans
  rw [add_right_comm,meter_query]
  have r:(f-g)∘ p= f∘ p- g∘ p:=rfl
  rw [r]
  apply (L.diff ((hx.stage _).legit _) (tape_has _ (by simp)) (tape_has _ (by simp))).trans
  apply le_trans _ (i hd a)
  simpa [meter,Test.probe,add_assoc] using j hd (a+ Test.probe d l f)
lemma meter_mono (hx:Plug h x p) (g:u≤ t) (hd: ∀ r∈ u,h≤ r.depth):
  L.meter h x p u≤ L.meter h x p t:=by
 apply (L.meter_add hx _ t).trans
 rw [add_comm]
 induction u using Test.induction with
 | zero=> simp
 | step r u ih=>
  have m:r∈ ({r}+ u):=by simp
  rw [add_comm _ u, ← add_assoc]
  exact (L.meter_can hx (g m) (hd r m) u).trans
   (ih (Test.add_le.mp g).2 (fun _ k=> hd _ (by simp [k])))
variable [Finite Ω'] [Nonempty Ω']
lemma meter_iso (hx:Plug h x p) (E:Ω'≃ Ω)
  (e:β→ α) {p' :Ω'→ β} (hp:e∘ p'= p∘ E) (t:Test P α):
  L.meter h (Config.pull E x) p' (t.pull e)= L.meter h x p t:=by
 unfold meter
 rw [← L.pull ((hx.stage t).legit _) E]
 rw [stage,stage,manifest_pull,map_add,Config.pull_pull,Config.pull_pull,
  tape_pull,Tape.pull_pull,Tape.pull_pull,hp]
lemma meter_prod (hx:Plug h x p) {y:Config S K Ω'} {q:Ω'→ β} (hy:Plug h y q)
  (t:Test P α) (u:Test P β):
  L.meter h (x.prod y) (Prod.map p q) (t.pull Prod.fst+ u.pull Prod.snd)=
   L.meter h x p t+ L.meter h y q u:=by
 unfold meter
 rw [← L.prod ((hx.stage t).legit _) ((hy.stage u).legit _)]
 simp only [stage,Config.prod,Tape.prod,map_add,manifest_pull,tape_pull,
  Config.pull_pull,Tape.pull_pull]
 rw [add_add_add_comm]
 rfl
lemma meter_convex {z:Config S K Ω}
   (hx:Plug h x p) (hy:Plug h y p) (hz:Plug h z p)
   {s:ℝ} (hs:s∈ Set.Icc 0 1) (m:Mix s x y z)
   (t u:Test P α) (a b:ℝ):
   L.meter h z p (t+ u.shift ((1-s)*a+s*b))≤
     (1-s)*L.meter h x p (t+ u.shift a)+ s*L.meter h y p (t+ u.shift b):=by
 apply L.convex ((hx.stage _).legit _) ((hy.stage _).legit _) ((hz.stage _).legit _) hs
 · apply m.add
   apply Mix.pull
   simp only [map_add,manifest_shift]
   exact Mix.add (.refl _) (mix_shift_same ..)
 · apply Tape.Mix.pull
   simp only [map_add]
   exact Tape.Mix.add (.refl _) (tape_mix ..)
end Lab
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet Multiset
open scoped SumMist
private lemma spanPower {u:ℕ} (h:100≤ u) (i j:ℕ) (lt:i< j):
  100* u^i≤ u^j:=by
 refine (Nat.mul_le_mul_right (u^i) h).trans ?_
 rw [←pow_succ']
 exact Nat.pow_le_pow_right (by omega) lt
def Span (U:ℕ):=
 100≤ U∧ r.q.val≤ U∧ U^10000< J.d^2
structure Path (U:ℕ) where
 a:r.page.Pole
 A:(Grid J.d)→ Pt
 full: ∀ t,A t∈ grid J.fullN
 outer: ∀ t,A t∉ grid J.d
 orbit: ∀ g:(Grid J.d),g≠ 0→ ∃ C,r.Star C∧ ∀ t,A t- A (t+g)= C
 seen:r.Seen (r.sparse a 16) (U^3) A
 slope: ∀ g:(Grid J.d),g≠ 0→ (r.spray a g 1).At (U^3)
  (fun t=> E.T.slope (A t) (-A (t+g)))
structure River (U:ℕ) extends Path r U where
 span:Span r U
 P:(Grid J.d)→ Pt
 near: ∀ t,r.Deep (A t- P t)
 lift:r.Seen (r.sparse a (U^4)) (U^16) P
variable {r} {U:ℕ}
lemma Path.dry (R:Path r U) (t):(E.rho r.w) (R.A t)= 1:=
 r.dry (R.full t) (fun e=> R.outer t (by rw [e]; exact (grid _).zero_mem))
lemma Path.dry_shift (R:Path r U) (t) {Q} (hq:Q∈ grid J.d):
  (E.rho r.w) (R.A t+ Q)= 1:=
 r.dry ((grid _).add_mem (R.full t) (gridL ⟨_,hq⟩))
  (fun e=> R.outer t (by rw [eq_neg_of_add_eq_zero_left e]; exact (grid _).neg_mem hq))
theorem spring (p:Path r U) (h:Span r U):
  ∃ R:River r U,R.toPath= p:=by
 obtain ⟨P,n,x,y⟩:=r.basin (n:=U^4) (by have:=spanPower h.1 0 4 (by decide); simp only [pow_zero,mul_one] at this; omega) p.dry p.seen.x p.seen.y
 have l:(U^4)^3*U^3≤ U^16:=by
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right (le_trans (by decide:1≤ 100) h.1) (by decide)
 exact ⟨⟨p,h,P,n,x.inflate l,y.inflate l⟩,rfl⟩
namespace River
variable (R:River r U)
def e (t):=R.A t- R.P t
def D (g t):=R.e (t+g)- R.e t
def m (g t):=E.T.slope (R.P t) (-R.P (t+g))
lemma deep (t):r.Deep (R.e t):=R.near t
lemma deep_D (g t):r.Deep (R.D g t):=(R.deep _).sub (R.deep _)
lemma dryP (t):(E.rho r.w) (R.P t)= 1:=(R.near t).transfer (R.dry t)
variable {g:Grid J.d}
lemma m_spray (hg:g≠ 0):(r.spray R.a g (U^4)).At (U^22) (R.m g):=by
 obtain ⟨C,hc,k⟩:=R.orbit g hg
 have l:U^16< J.d^2:=(Nat.pow_le_pow_right (le_trans (by decide:1≤ 100) R.span.1) (by decide:16≤ 10000)).trans_lt R.span.2.2
 refine (merge (S:=linear {R.a,R.a.shift g}) (n:=U^4) (d:=U^16) R.dry
   (b:=fun t=> -R.A (t+g)) (q:=fun t=> -R.P (t+g))
   (fun t=> by rw [(OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.rho_neg E.toModel r.w)]; exact R.dry _)
   (fun t=> by rw [←sub_eq_add_neg,k]; exact hc.dry)
   R.near
   (fun t=> by rw [neg_sub_neg,← neg_sub]; exact (R.near _).neg)
   ?_ ?_ ?_ ?_).inflate ?_
 · exact ⟨spray_left R.lift.x,spray_left R.lift.y⟩
 · have x:=spray_right (g:=g) R.lift.x l
   have y:=spray_right (g:=g) R.lift.y l
   exact Seen.neg ⟨x,y⟩
 · exact pow_pos (show 0< U by have:=R.span.1; omega) _
 · exact (R.slope g hg).inflate (by exact Nat.pow_le_pow_right (show 0< U by have:=R.span.1; omega) (by decide:(3:ℕ)≤ 16))
 · linarith only [Nat.zero_le (U^22),spanPower R.span.1 20 22 (by decide),spanPower R.span.1 16 22 (by decide)]
lemma D_add (g t):R.D g t+ (R.A t- R.A (t+g))= R.P t+ -R.P (t+g):=by
 unfold D e
 abel
lemma spray_D (hg:g≠ 0) {f} (hf:r.Drop f):
  (r.spray R.a g (U^3)).At (U^30) (fun t=> f (R.D g t)):=by
 obtain ⟨C,hc,k⟩:=R.orbit g hg
 have eq t:R.D g t+ C= R.P t+ -R.P (t+g):=by
  rw [← k t,D_add]
 have m:=R.m_spray hg
 have x:=spray_left (g:=g) R.lift.x
 have y:=spray_right (g:=g) R.lift.x (by apply lt_of_le_of_lt _ R.span.2.2; exact Nat.pow_le_pow_right (show 0< U by have:=R.span.1; omega) (by decide:(16:ℕ)≤ 10000))
 have l:(r.spray R.a g (U^4)).At (U^24) (fun t=> r.l C (R.D g t)):=by
  refine At.sub ?_ (at_c (r.p.ble.mpr ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) r.w hc.dry).1))
  refine ((((m.pow 2).minus x).minus y).inflate
   (by simp only [smul_eq_mul]; linarith only [Nat.zero_le (U^24),spanPower R.span.1 22 24 (by decide),spanPower R.span.1 16 24 (by decide)])).congr fun t=> ?_
  rw [eq,(chord' (R.dryP t) (Q:= -R.P (t+g)) (by simp [R.dryP])
   (by rw [← eq]; exact r.dry_plus (R.deep_D _ _).small hc.dry)).sum,
   E.T.x_neg]
  rfl
 have bd t:r.p.B 8 (r.l C (R.D g t)):=by
  have h:=R.deep_D g t
  have v' :=hc.l_eq h.small
  unfold Deep at h
  rw [Fog.B,Fog.r,show (8:ℤ)= ((8:ℕ):ℤ) by decide,zpow_natCast]
  exact v'.le.trans (h.trans (pow_le_pow_of_le_one r.small.1.le r.small.2.le (by decide:(8:ℕ)≤ 16)))
 have key:=spray_div (n:=U^3) (i:=8) (l.haze (by linarith only [spanPower R.span.1 3 4 (by decide),spanPower R.span.1 0 4 (by decide)])) bd
 exact (hc.key.at_drop hf (R.deep_D g) key).inflate (by rw [←pow_add]; exact Nat.pow_le_pow_right (show 0< U by have:=R.span.1; omega) (by decide:(27:ℕ)≤ 30))
lemma e_fr {f} (hf:r.Drop f):
   (r.soft (U^2)).Fr (U^36) (fun t=> f (R.e t)):=by
 have tap:=r.ice_tap (U^3)
 refine (tap.fr hf R.deep
   (collect_small R.a (d:=U^30) (by exact pow_pos (show 0< U by have:=R.span.1; omega) _)
    (by exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ (by decide:4≤ 100)).trans (spanPower R.span.1 30 10000 (by decide))) R.span.2.2) (fun t=> ?_) (fun g hg=> ?_))).inflate
    (by linarith only [Nat.zero_le (U^36),spanPower R.span.1 32 36 (by decide),spanPower R.span.1 2 36 (by decide)])
 · rw [Fog.B,Fog.r,zpow_one]
   refine (tap.small (R.deep t)).trans ?_
   rw [show (8:ℕ)= 7+1 by decide,pow_succ]
   exact mul_le_of_le_one_left r.small.1.le (pow_le_one₀ r.small.1.le r.small.2.le)
 · refine At.haze ((R.spray_D hg tap.drop).near (fun t=> ?_))
    (by linarith only [spanPower R.span.1 2 3 (by decide),spanPower R.span.1 0 3 (by decide)])
   have e:=r.ice_add (R.deep_D g t).wet (R.deep t).wet (U^3)
   rw [show R.D g t+ R.e t= R.e (t+g) from sub_add_cancel ..] at e
   rw [Fog.Same,sub_right_comm,←sub_add_eq_sub_sub]
   exact Fog.B.mono e (by omega)
def char (t):=E.T.zeta (R.P t)+ r.fire (U^3) (R.e t)
def tailP (t):=R.e t+ (r.beacon)
def tail (t):=E.T.slope (R.P t) (R.tailP t)
lemma add_tail (t):R.P t+ R.tailP t= R.A t+ (r.beacon):=by
 unfold tailP e; abel
lemma recover (t):
  E.T.zeta (R.A t+ (r.beacon))=
  R.char t+ E.T.zeta (r.beacon)- r.smoke (U^3) (r.beacon) (R.e t)+ R.tail t:=by
 unfold char smoke heat tail Theta.slope
 rw [add_tail]; unfold tailP; ring
lemma dry_tailP (t):(E.rho r.w) (R.tailP t)= 1:=
 r.dry_plus (R.deep t).small r.beacon_star.dry
lemma dry_out (t):(E.rho r.w) (R.P t+ R.tailP t)= 1:=by
 rw [add_tail]
 exact R.dry_shift t r.beacon_star.1
lemma char_bd (t):r.p.B 0 (R.char t):=by
 have tail' :(r.w.v) (R.tail t)≤ 1:=
  r.slope (R.dryP t) (R.dry_tailP t) (R.dry_out t)
 have mem:=gridL ⟨_,r.beacon_star.1⟩
 change (r.beacon)∈ grid J.fullN at mem
 have fin:=r.zeta ((grid _).add_mem (R.full t) mem)
 rw [R.recover] at fin
 have bounded:=(((r.p.ble.mpr fin).sub (r.p.ble.mpr tail')).add
  (r.p.ble.mpr ((r.beacon_star.smoke (U^3)).bd _ (R.deep t).wet))).sub (r.p.ble.mpr (r.zeta mem))
 simpa only [add_sub_cancel_right,sub_add_cancel] using bounded
lemma char_fr:(r.soft (U^2)).Fr (U^36) (fun t=> r.s* R.char t):=by
 refine (collect R.a (d:=U^32) (by exact pow_pos (show 0< U by have:=R.span.1; omega) _)
  (by exact lt_of_le_of_lt ((Nat.mul_le_mul_right _ (by decide:4≤ 100)).trans (spanPower R.span.1 32 10000 (by decide))) R.span.2.2) R.char_bd (fun g hg=> ?_)).inflate (by linarith only [spanPower R.span.1 32 36 (by decide),spanPower R.span.1 0 36 (by decide)])
 obtain ⟨C,hc,k⟩:=R.orbit g hg
 have zc:=r.zeta (show C∈ grid J.fullN from gridL ⟨_,hc.1⟩)
 have m:=(R.m_spray hg).haze (m:=U^3) (by exact Nat.pow_le_pow_right (show 0< U by have:=R.span.1; omega) (by decide:(3:ℕ)≤ 4))
 have D:=R.spray_D hg (hc.smoke (U^3))
 refine (At.haze ((m.sub (at_c (r.p.ble.mpr zc))).plus D)
  (by exact Nat.pow_le_pow_right (show 0< U by have:=R.span.1; omega) (by decide:(2:ℕ)≤ 3))).inflate (by linarith only [Nat.zero_le (U^32),spanPower R.span.1 22 32 (by decide),spanPower R.span.1 30 32 (by decide)]) |>.near fun t=> ?_
 have eq:=fire_add (R.deep_D g t).wet (R.deep t).wet (U^3)
 rw [show R.D g t+ R.e t= R.e (t+g) from sub_add_cancel ..,Fog.Same] at eq
 rw [Fog.Same,Pi.sub_apply]
 refine Fog.B.mono ?_ (show _≤ (16:ℤ)*↑(U^3) by have z:U^2≤ U^3:=Nat.pow_le_pow_right (show 0< U by have:=R.span.1; omega) (by decide); omega)
 convert eq using 1
 unfold char smoke heat River.m Theta.slope
 rw [← k t,D_add,E.T.zeta_neg]
 ring
lemma x_gap (t):r.p.Tight 0 (E.T.x (R.P t)- E.T.x (R.tailP t)):=by
 rw [Fog.teq]
 change (r.w.v) _= 1
 rw [r.chord (R.dryP t) (R.dry_tailP t),R.dry_out,one_mul]
 refine Deep.transfer ?_ (R.dry_shift t ((grid _).neg_mem r.beacon_star.1))
 rw [show R.A t+ -(r.beacon)- (R.P t- R.tailP t)= R.e t+ R.e t by
  unfold tailP e; abel]
 exact (R.deep t).add (R.deep t)
lemma reduced:
   (r.soft (U^2)).Fr (U^50) (fun t=> E.T.x (R.A t+ (r.beacon)))∧
   (r.soft (U^2)).Fr (U^50) (fun t=> E.T.y (R.A t+ (r.beacon)))∧
   (r.soft (U^2)).Fr (U^50) (fun t=> r.s* E.T.zeta (R.A t+ (r.beacon))):=by
 have haz:U^2≤ U^4:=Nat.pow_le_pow_right (le_trans (by decide:1≤ 100) R.span.1) (by decide)
 have x:=(sparse_fr R.lift.x).haze haz
 have y:=(sparse_fr R.lift.y).haze haz
 have dx:=R.e_fr (dry_xy r.beacon_star.dry).1
 have dy:=R.e_fr (dry_xy r.beacon_star.dry).2
 have c (t):=chord' (R.dryP t) (R.dry_tailP t) (R.dry_out t)
 have tail' :(r.soft (U^2)).Fr (U^40) R.tail:=
   (((y.sub dy).div (x.sub dx) R.x_gap).inflate (by linarith only [spanPower R.span.1 16 40 (by decide),spanPower R.span.1 0 40 (by decide),spanPower R.span.1 36 40 (by decide)])).congr
    fun t=> (eq_div_iff (R.x_gap t).ne).mpr (c t).slope
 have xx:(r.soft (U^2)).Fr (U^45) (fun t=> E.T.x (R.A t+ (r.beacon))):=
   ((((tail'.pow 2).sub x).sub dx).inflate
    (by simp only [smul_eq_mul]; linarith only [spanPower R.span.1 40 45 (by decide),spanPower R.span.1 16 45 (by decide),spanPower R.span.1 0 45 (by decide),spanPower R.span.1 36 45 (by decide)])).congr fun t=>
     by rw [← R.add_tail]; exact (c t).sum
 refine ⟨xx.inflate (by exact Nat.pow_le_pow_right (show 0< U by have:=R.span.1; omega) (by decide:(45:ℕ)≤ 50)),
   (((tail'.mul (x.sub xx)).sub y).inflate (by linarith only [spanPower R.span.1 40 50 (by decide),spanPower R.span.1 16 50 (by decide),spanPower R.span.1 0 50 (by decide),spanPower R.span.1 45 50 (by decide)])).congr ?_, ?_⟩
 · intro t
   simp only [Pi.mul_apply,Pi.sub_apply]
   rw [← R.add_tail]
   exact (c t).last
 · have z:r.p.B 0 (E.T.zeta (r.beacon)):=
    r.p.ble.mpr (r.zeta (gridL ⟨_,r.beacon_star.1⟩))
   have f:=R.e_fr (r.beacon_star.smoke (U^3))
   refine ((R.char_fr.add ((((fr_c z).sub f).add tail').smul
    (r.p.ts.down.mono (by decide)))).inflate (by linarith only [spanPower R.span.1 36 50 (by decide),spanPower R.span.1 40 50 (by decide),spanPower R.span.1 0 50 (by decide)])).congr fun t=> ?_
   change _= r.s* R.char t+ r.s* (_- _+ R.tail t)
   rw [R.recover]
   ring
end River
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
namespace Reel
variable {I:Type} [Fintype I] {Ω α:I→ Type}
variable {x y z: ∀ i,Reel C (Ω i) (α i)}
lemma placeAt_pi (d:ℝ):(pi x).placeAt d= pi (fun i=> (x i).placeAt d):=by
 apply Reel.ext
 · funext s; simp only [placeAt_shot,pi_shot,map_sum,Shot.pull_shift]
 · rfl
lemma Chase.pi {T: ∀ i,Config S K (α i)} {d:I→ ℝ}
  (h: ∀ i,Chase (x i) (y i) (T i) (d i)):
  Chase (pi x) (pi y) (∑ i,pull (proj i) (T i)) (∑ i,d i) where
 port:=pi_port_congr (fun i=> (h i).port)
 recover:=by
  filter_upwards [eventually_all.mpr (fun i=> (h i).recover)] with s hs
  rw [pi_cfg,pi_trial,Shot.cfg_sum]
  exact Match.sum (fun i _=> (hs i).pull _)
 fee:=by
  filter_upwards [eventually_all.mpr (fun i=> (h i).fee)] with s hs
  simp only [pi_q,hs,Finset.sum_add_distrib]
variable [∀ i,Finite (Ω i)] [∀ i,Nonempty (Ω i)]
lemma Behind.pi (h: ∀ i,(x i).Behind):(pi x).Behind:=
 pi_of (fun x=> x.Behind) behind_unit (fun h k=> h.prod k)
  (fun i h=> i.behind h) h
lemma Ready.pi (h: ∀ i,(x i).Ready):(pi x).Ready:=
 pi_of Ready ready_unit Ready.prod Iso.ready h
lemma price_tuple (h: ∀ i,(x i).Roll) (v:Flavor K) {B:I→ Type}
  (f: ∀ i,α i→ B i) (p:S.Site):
  (pi x).price v (record p (fun a i=> f i (a i)))=
   ∑ i,(x i).price v (record p (f i)):=by
 rw [← price_pi h v (fun _=> good_record)]
 simp only [pull_record]
 exact (Roll.pi h).price_match v good_record (by simp) (Match.tuple p _).symm
lemma H_tuple (h: ∀ i,(x i).Roll) {B:I→ Type} (f: ∀ i,α i→ B i):
  (pi x).H (fun a i=> f i (a i))= ∑ i,(x i).H (f i):=
 price_tuple h .cold f _
lemma cls_pi (h: ∀ i,(x i).Ready):
  (Ready.pi h).cls= ∑ i,(h i).cls:=by
 obtain ⟨_,q⟩:=pi_fold (fun x a=> ∃ hx:x.Ready,hx.cls= a)
  ⟨ready_unit,Ready.unit_cls⟩
  (by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨_,u.prod_cls v⟩)
  (by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ i ⟨u,rfl⟩
    exact ⟨i.ready u,Ready.iso_cls _ _ i⟩)
  (fun i=> (h i).cls) (fun i=> ⟨h i,rfl⟩)
 exact q
lemma pot_unit:(unit C).pot 0= 0:=by
 unfold pot
 simp [flux,profile,unit_price]
lemma ht_unit:(ready_unit (C:=C)).ht= 0:=by
 refine le_antisymm ?_ ready_unit.ht_nonneg
 unfold Ready.ht; rw [pot_unit]
 exact sub_nonpos.mpr ready_unit.cap_nonneg
lemma ht_pi (h: ∀ i,(x i).Ready):
  (Ready.pi h).ht≤ ∑ i,(h i).ht:=by
 obtain ⟨_,q⟩:=pi_fold (fun x a=> ∃ hx:x.Ready,hx.ht≤ a)
  ⟨ready_unit,ht_unit.le⟩
  (by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ ⟨u,a⟩ ⟨v,b⟩
    exact ⟨_,(u.ht_prod v).trans (add_le_add a b)⟩)
  (by
    rintro _ _ _ _ _ _ _ _ _ _ _ _ _ i ⟨u,a⟩
    exact ⟨i.ready u,(Ready.ht_iso _ _ i).le.trans a⟩)
  (fun i=> (h i).ht) (fun i=> ⟨h i,le_rfl⟩)
 exact q
lemma residual_q {X A B:Type} [Finite X] [Nonempty X]
 (x:Reel C X A) (f:A→ B) (s:Clock):
 ((x.residual f).shot s).q= (x.shot s.rest).q+ s.now* x.H f:=rfl
lemma chase_residual_pi (h: ∀ i,(x i).Roll) {B:I→ Type} (f: ∀ i,α i→ B i):
  Chase (pi (fun i=> (x i).residual (f i)))
   ((pi x).residual (fun a i=> f i (a i))) 0 0 where
 port:=rfl
 recover:=by
  filter_upwards [Clock.eventually_ge 0] with s hs
  have ht:=((parts_nonneg _).mp hs).1
  simp only [trial_zero,residual_cfg _ ht,pi_cfg,map_add,Finset.sum_add_distrib,pull_send]
  exact ((Match.tuple _ _).add_left _).symm
 fee:=by
  filter_upwards with s
  simp only [residual_q,H_tuple h f,pi_q,add_zero,Finset.mul_sum,Finset.sum_add_distrib]
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Flow (Ports Test Read)
variable {P:Flow.Ports} {v:Flavor K}
namespace Reel
def Anchor (x:Reel C Ω α) (h:ℝ):Prop:=
 ∀ᶠ s in horizon,RD (x.shot s).cfg (S.core h) x.port
end Reel
namespace Lab
variable [Finite Ω] [Nonempty Ω]
variable (L:Lab C v P)
def raw (x:Reel C Ω α) (h:ℝ) (t:Test P α) (s:Clock):=
 L.meter h ((x.shot s).cfg+ send h x.port) x.port t- (x.shot s).q
def mount (x:Reel C Ω α) (h:ℝ) (t:Test P α):=limUnder horizon (L.raw x h t)
variable {x:Reel C Ω α} {h:ℝ} {t:Test P α}
omit [NumberField K] [Finite Ω] [Nonempty Ω] in
lemma mount_plug {X:Config S K Ω} (hx:X.Valid) (h:ℝ) (p:Ω→ α):
   Plug h (X+ send h p) p:=
 ⟨hx.add good_send,holds_record.add_left⟩
lemma raw_add (hx:x.Pulse) (h:ℝ) (t u:Test P α):
  L.raw x h t≤ᶠ[horizon] L.raw x h (t+u):=by
 filter_upwards [Clock.eventually_ge 0] with s hs
 exact sub_le_sub (L.meter_add (mount_plug (hx.valid hs) h x.port) t u) le_rfl
lemma raw_plain (hx:x.Roll) (h:ℝ) (ht:tape t= 0):
  Tendsto (L.raw x h t) horizon (𝓝 (x.price v (send h id+ manifest S K t))):=by
 apply (hx.tendsto v (good_send.add (good_manifest _ _ _))).congr'
 filter_upwards [Clock.eventually_ge 0] with s hs
 rw [raw,L.meter_plain (mount_plug (hx.valid hs) _ _) ht,stage,
  Shot.bill,Reel.trial_cfg,Reel.trial_q,map_add,pull_full,add_assoc]
lemma majorant (t:Test P α):
  ∃ u:Test P α,tape u= 0∧ ∀ x:Reel C Ω α,x.Roll→ ∀ h,
   L.raw x h t≤ᶠ[horizon] L.raw x h u:=by
 obtain ⟨u,hu,g⟩:=L.meter_majorant (Ω:=Ω) t
 refine ⟨u,hu,fun x hx h=> ?_⟩
 filter_upwards [Clock.eventually_ge 0] with s hs
 exact sub_le_sub (by simpa using g (mount_plug (hx.valid hs) h x.port) 0) le_rfl
private lemma lim_between {f g k:Clock→ ℝ} (hl:Light f) {a b:ℝ}
  (ha:Tendsto g horizon (𝓝 a)) (hb:Tendsto k horizon (𝓝 b))
  (lo:g≤ᶠ[horizon] f) (hi:f≤ᶠ[horizon] k):
  Tendsto f horizon (𝓝 (limUnder horizon f)):=by
 have h: ∀ᶠ s in horizon,f s∈ Set.Icc (a-1) (b+1):=by
  filter_upwards [lo,hi,ha.eventually (le_mem_nhds (sub_lt_self a zero_lt_one)),
   hb.eventually (ge_mem_nhds (lt_add_of_pos_right b zero_lt_one))]
   with _ l r u v
  exact ⟨le_trans u l,le_trans r v⟩
 obtain ⟨_,_,t⟩:=hl.compact isCompact_Icc h
 rwa [t.limUnder_eq]
lemma tendsto_mount (hx:x.Roll) (h:ℝ) (t:Test P α):
  Tendsto (L.raw x h t) horizon (𝓝 (L.mount x h t)):=by
 obtain ⟨u,g,k⟩:=L.majorant (Ω:=Ω) t
 exact lim_between (hx.light.map (fun s=>
  L.meter h (s.cfg+ send h x.port) x.port t- s.q))
  (L.raw_plain hx h (map_zero _)) (L.raw_plain hx h g)
  (by simpa using L.raw_add hx.toPulse h 0 t) (k x hx h)
lemma mount_plain (hx:x.Roll) (h:ℝ) (ht:tape t= 0):
  L.mount x h t= x.price v (send h id+ manifest S K t):=
 tendsto_nhds_unique (L.tendsto_mount hx h t) (L.raw_plain hx h ht)
lemma mount_anchor (hx:x.Roll) (ha:x.Anchor h) {k} (hb:x.Anchor k) (t:Test P α):
  L.mount x h t= L.mount x k t:=by
 apply tendsto_nhds_unique (L.tendsto_mount hx h t)
 refine (L.tendsto_mount hx k t).congr' ?_
 filter_upwards [Clock.eventually_ge 0,ha,hb] with s hs a b
 have u:=mount_plug (hx.valid hs) h x.port
 have r:=mount_plug (hx.valid hs) k x.port
 let g:= @good_send S K _ Ω α h x.port
 let j:= @good_send S K _ Ω α k x.port
 have z:=r.add g
 rw [add_right_comm] at z
 unfold raw
 rw [L.meter_same u (u.add j) b.add.cert,
  L.meter_anchor (u.add j) z,L.meter_same r (r.add g) a.add.cert,add_right_comm]
lemma mount_mono (hx:x.Roll) {u:Test P α}
  (g:t≤ u) (d: ∀ r∈ t,h≤ r.depth):
  L.mount x h t≤ L.mount x h u:=by
 apply le_of_tendsto_of_tendsto (L.tendsto_mount hx h t) (L.tendsto_mount hx h u)
 filter_upwards [Clock.eventually_ge 0] with s hs
 exact sub_le_sub (L.meter_mono (mount_plug (hx.valid hs) _ _) g d) le_rfl
lemma mount_chase (hx:x.Roll) {y:Reel C Ω α} (hy:y.Roll)
   {d:ℝ} (c:Reel.Chase x y (manifest S K t) d) (ht:tape t= 0)
   (h:ℝ) (u:Test P α):
   L.mount x h (t+u)= L.mount y h u+ d:=by
 apply tendsto_nhds_unique (L.tendsto_mount hx h (t+u))
 refine ((L.tendsto_mount hy h u).add_const d).congr' ?_
 filter_upwards [Clock.eventually_ge 0,c.recover,c.fee] with s hs m q
 have g:=(mount_plug (hx.valid hs) h x.port).stage t
 unfold raw
 rw [q,c.port,L.meter_add_plain ht u (x:=(x.shot s).cfg+ send h x.port)]
 rw [L.meter_same (mount_plug (hy.valid hs) h x.port) g]
 · ring
 · rw [stage,add_right_comm (x.shot s).cfg]
   exact m.add_right _
lemma raw_eq_meter {s:Clock} {X:Config S K Ω} (g:Plug h X x.port)
  (m:Match X ((x.shot s).cfg+ send h x.port)) (hs:(x.shot s).cfg.Valid)
  (t:Test P α):
  L.raw x h t s= L.meter h X x.port t- (x.shot s).q:=by
 rw [L.meter_same g (mount_plug hs _ _) m]; rfl
variable [Finite Ω'] [Nonempty Ω'] {y:Reel C Ω' β}
lemma mount_prod (hx:x.Roll) (hy:y.Roll) (h:ℝ) (t:Test P α) (u:Test P β):
   L.mount (x.prod y) h (t.pull Prod.fst+ u.pull Prod.snd)=
    L.mount x h t+ L.mount y h u:=by
 apply tendsto_nhds_unique (L.tendsto_mount (hx.prod hy) h _)
 refine ((L.tendsto_mount hx h t).add (L.tendsto_mount hy h u)).congr' ?_
 filter_upwards [Clock.eventually_ge 0] with s hs
 have g:=mount_plug (hx.valid hs) h x.port
 have j:=mount_plug (hy.valid hs) h y.port
 rw [L.raw_eq_meter ⟨g.valid.prod j.valid,Reel.prod_holds g.port j.port⟩ _
   ((hx.prod hy).valid hs)]
 · rw [Reel.prod_port,Reel.prod_shot,Shot.q_prod,L.meter_prod g j,add_sub_add_comm]
   rfl
 · rw [Reel.prod_port,Reel.prod_shot,Shot.cfg_prod,Config.prod,map_add,map_add,add_add_add_comm]
   exact (match_prod h x.port y.port).add_left _
lemma mount_iso {e E} (i:x.Iso y e E) (hy:y.Roll) (h:ℝ) (t:Test P β):
  L.mount x h (t.pull e)= L.mount y h t:=by
 apply tendsto_nhds_unique (L.tendsto_mount (i.roll hy) h _)
 refine (L.tendsto_mount hy h t).congr' ?_
 filter_upwards [Clock.eventually_ge 0] with s hs
 unfold raw
 rw [← L.meter_iso (mount_plug (hy.valid hs) h y.port) E _ i.port t,
  map_add,pull_send, ← i.port,i.shot,Shot.cfg_pull,Shot.q_pull]
 have eq:send h (e∘ x.port)= (send h x.port:Config S K Ω):=
  record_congr _ (fun a b=> e.injective.eq_iff)
 rw [eq]
lemma mount_bound (x:Reel C Ω α) (hx:x.Roll) (h:ℝ) (t:Test P α):
  ∃ b, ∀ y:Reel C Ω α,y.Roll→ x.Reaches y→ L.mount y h t≤ b:=by
 obtain ⟨u,p,q⟩:=L.majorant (Ω:=Ω) t
 refine ⟨L.mount x h u,fun y hy r=> ?_⟩
 apply (le_of_tendsto_of_tendsto (L.tendsto_mount hy h t) (L.tendsto_mount hy h u)
  (q y hy h)).trans
 rw [L.mount_plain hx h p,L.mount_plain hy h p]
 exact hx.reaches_le hy r v (good_send.add (good_manifest _ _ _))
end Lab
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC
namespace Rain
variable {E:Env} {J:Job E} (r:Rain J)
open Series Sheet
open scoped SumMist
def Frost (σ:ℂ ≃+* ℂ):=
 ∀ x∈ J.S,(r.w.v) x≤ 1→ r.p.Same 16 (σ x) (x^r.q.val)
def spin (_:Rain J) (σ:ℂ ≃+* ℂ) (t:(Grid J.d)):(Grid J.d):=
 ⟨E.auto σ t,(E.auto_grid _).mpr t.property⟩
def frostPin (σ:ℂ ≃+* ℂ) (a:r.page.Pole):r.page.Pole where
 val:=E.auto σ a.val
 mem:=(E.auto_grid _).mpr a.mem
 outer:=mt (E.auto_grid _).mp a.outer
variable {r} {σ:ℂ ≃+* ℂ}
lemma Frost.x (h:r.Frost σ) (a:r.page.Pole):
  (r.sparse a 16).At (r.q.val*2) (fun t=> E.T.x (E.auto σ (t.val+a.val))):=by
 have pre:(center a).At 2 (r.page.X a):=(r.peak_X a).mild
 refine ⟨_,pre.pow r.q.val,fun t=> ?_⟩
 beta_reduce; rw [E.auto_x]
 exact h _ (J.x_mem (E.grid_level _ (r.full_add a t))) ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) r.w (r.dry_add a t)).1
lemma Frost.y (h:r.Frost σ) (a:r.page.Pole):
  (r.sparse a 16).At (r.q.val*3) (fun t=> E.T.y (E.auto σ (t.val+a.val))):=by
 have pre:(center a).At 3 (r.page.Y a):=(r.peak_Y a).mild
 refine ⟨_,pre.pow r.q.val,fun t=> ?_⟩
 beta_reduce; rw [E.auto_y]
 exact h _ (J.y_mem (E.grid_level _ (r.full_add a t))) ((OAI_S2Pin.NumberTheory.RankCircuits.EC.Model.xy_int E.toModel) r.w (r.dry_add a t)).2
lemma Frost.slide (h:r.Frost σ) (a:r.page.Pole) (g:(Grid J.d)):
  (r.spray a g 16).At r.q.val (fun t=>
   E.T.slope (E.auto σ (t.val+a.val)) (-(E.auto σ ((t+g).val+a.val)))):=by
 have z:r.p.B 0 (E.T.zeta (-g.val)):=
  r.p.ble.mpr (r.zeta ((grid _).neg_mem (gridL g)))
 have pre:(linear {a,a.shift g}).At 1
   (fun t=> E.T.slope (t.val+a.val) (-((t+g).val+a.val))):=by
  have eta:(linear {a,a.shift g}).At 1 (r.page.η a- r.page.η (a.shift g)):=by
   change Mild (1• _) _
   rw [one_smul]
   exact mild_zeta ..
  refine ((at_c z).sub eta).congr fun t=> ?_
  rw [Theta.slope,show (t+g).val= t.val+g.val from rfl,
   show t.val+a.val+ -(t.val+g.val+a.val)= -g.val by abel,
   E.T.zeta_neg (t.val+g.val+a.val),add_assoc]
  simp only [Pi.sub_apply,Sheet.η,Pole.shift_val]
  ring
 rw [←mul_one r.q.val]
 refine ⟨_,pre.pow r.q.val,fun t=> ?_⟩
 beta_reduce
 rw [← map_neg,E.auto_slope]
 exact h _ (J.slope_mem (E.grid_level _ (r.full_add a t))
  (J.full.neg_mem (E.grid_level _ (r.full_add a (t+g)))))
  (r.p.ble.mp (pre.valid t))
variable {U:ℕ}
def Frost.path (h:r.Frost σ) (s:r.Span U) (a:r.page.Pole):r.Path U where
 a:=a
 A t:=E.auto σ (t.val+a.val)
 full t:=(E.auto_grid σ).mpr (r.full_add a t)
 outer t:=mt (E.auto_grid σ).mp (a.shift t).outer
 orbit g hg:=
  ⟨E.auto σ (-g.val),⟨(E.auto_grid _).mpr ((grid _).neg_mem g.property),
    by rw [Ne,map_eq_zero_iff _ (E.auto σ).injective,neg_eq_zero];
       exact fun e=> hg (Subtype.ext e)⟩,
    fun t=> by rw [← map_sub,show (t+g).val= t.val+g.val from rfl]; congr 1; abel⟩
 seen:=⟨(h.x a).inflate (by have z:=s.2.1; have d:=spanPower s.1 1 3 (by decide); rw [pow_one] at d; omega),(h.y a).inflate (by have z:=s.2.1; have d:=spanPower s.1 1 3 (by decide); rw [pow_one] at d; omega)⟩
 slope g _:=((h.slide a g).inflate (by have z:=s.2.1; have d:=spanPower s.1 1 3 (by decide); rw [pow_one] at d; omega)).haze (by decide)
lemma Frost.sharp (h:r.Frost σ):
  (r.soft 1).Fr (r.q.val+r.q.val) (r.page.X (r.frostPin σ r.pin)∘ r.spin σ):=by
 rw [← mul_two]
 exact (((h.x r.pin).haze (by decide:1≤ 16)).fr.pull center_pull_crystal.soft).congr
  fun t=> by
   change _= E.T.x (E.auto σ _)
   rw [map_add]
   rfl
theorem Frost.effect (h:r.Frost σ) (s:r.Span U) {n:ℕ} (hn:n≤ U^2):
  Effect r.pin (r.spin σ) n r.q.val (U^60):=by
 obtain ⟨z,hz⟩:=(E.auto σ).surjective (-r.beacon)
 have gz:z∈ grid J.d:=(E.auto_grid σ).mp (by
  rw [hz]; exact (grid _).neg_mem r.beacon_star.1)
 obtain ⟨R,k⟩:=spring (h.path s (r.pin.shift ⟨z,gz⟩)) s
 have e (t):R.A t+ r.beacon=
   (r.spin σ t).val+ (r.frostPin σ r.pin).val:=by
  rw [k]
  change E.auto σ (t.val+(z+r.pin.val))+ r.beacon= E.auto σ t.val+ E.auto σ r.pin.val
  rw [map_add,map_add,hz]
  abel
 obtain ⟨x,y,b⟩:=R.reduced
 simp_rw [e] at x y b
 exact effect_of_coord (r.frostPin σ r.pin) (x.haze hn)
  (y.haze hn) (b.haze hn) h.sharp (by
   have q:=s.2.1
   have k:=Nat.mul_le_mul hn (Nat.add_le_add_left (Nat.add_le_add q q) (U^50))
   have m:=Nat.mul_le_mul_right (U^50) hn
   linarith only [Nat.zero_le (U^60),k,m,spanPower s.1 52 60 (by decide),spanPower s.1 3 60 (by decide),
    spanPower s.1 50 60 (by decide)])
end Rain
end OAI.NumberTheory.RankCircuits.Crystal
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
open Flow (Ports Test Read)
variable {P:Flow.Ports} {v:Flavor K}
namespace Reel
structure Blend (s:ℝ) (x y z:Reel C Ω α):Prop where
 left:x.port= z.port
 right:y.port= z.port
 mix {t:Clock} (ht:0≤ t):
  Mix s (x.shot t).cfg (y.shot t).cfg (z.shot t).cfg
 q {t:Clock} (ht:0≤ t):
  (z.shot t).q= (1-s)*(x.shot t).q+ s*(y.shot t).q
variable {s:ℝ}
lemma Blend.refl (x:Reel C Ω α) (s:ℝ):Blend s x x x:=
 ⟨rfl,rfl,fun _=> .refl _,fun _=> by ring⟩
lemma Blend.placeAt {x y z:Reel C Ω α} (h:Blend s x y z) (a b:ℝ):
   Blend s (x.placeAt a) (y.placeAt b) (z.placeAt ((1-s)*a+s*b)):=
 ⟨h.left,h.right,fun ht=> mix_shift (h.mix ht) a b,fun ht=> h.q ht⟩
lemma Blend.place {x y z:Reel C Ω α} (h:Blend s x y z) (a:ℝ):
  Blend s (x.placeAt a) (y.placeAt a) (z.placeAt a):=by
 simpa only [show (1-s)*a+s*a= a by ring] using h.placeAt a a
lemma Blend.rename {x y z:Reel C Ω α} (h:Blend s x y z)
   (e:β≃ α) (E:Ω'≃ Ω):
   Blend s (x.rename e E) (y.rename e E) (z.rename e E):=
 ⟨by simp [Reel.rename,h.left],by simp [Reel.rename,h.right],
   fun t=> (h.mix t).pull E,fun t=> h.q t⟩
lemma Blend.pi {I:Type} [Fintype I] {Ω α:I→ Type}
  {x y z: ∀ i,Reel C (Ω i) (α i)} (h: ∀ i,Blend s (x i) (y i) (z i)):
  Blend s (pi x) (pi y) (pi z) where
 left:=pi_port_congr (fun i=> (h i).left)
 right:=pi_port_congr (fun i=> (h i).right)
 mix ht:=by
  simp only [pi_cfg]
  exact Mix.sum (fun i _=> ((h i).mix ht).pull _)
 q ht:=by
  simp only [pi_q,Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i _=> (h i).q ht)
lemma Rail.blend [Finite Ω] [Nonempty Ω] {x:Reel C Ω α} {M:ℝ→ Reel C Ω α} {r}
   (h:Rail x M r) (hs:s∈ Set.Ioo 0 1) (a b:ℝ):
   Blend s (M a) (M b) (M ((1-s)*a+s*b)):=by
 have p:=hs.1.le
 have q:=sub_nonneg.mpr hs.2.le
 refine ⟨by rw [h.port,h.port],by rw [h.port,h.port], ?_,fun ht=> ?_⟩
 · intro t ht
   have u:=(h.joined ((1-s)*a) (s*b)).adv (smul_nonneg q ht) (smul_nonneg p ht)
   rw [(h.scaled q a).eq ht,(h.scaled p b).eq ht, ← add_smul,sub_add_cancel,one_smul] at u
   exact Push.mix hs u.push
 · rw [h.q,h.q,h.q]
   ring
end Reel
namespace Lab
variable [Finite Ω] [Nonempty Ω] (L:Lab C v P)
lemma mount_convex {x y z:Reel C Ω α} (hx:x.Roll) (hy:y.Roll) (hz:z.Roll)
  {s:ℝ} (hs:s∈ Set.Icc 0 1) (w:Reel.Blend s x y z)
  (h:ℝ) (t u:Test P α) (a b:ℝ):
  L.mount z h (t+ u.shift ((1-s)*a+s*b))≤
    (1-s)*L.mount x h (t+ u.shift a)+ s*L.mount y h (t+ u.shift b):=by
 apply le_of_tendsto_of_tendsto (L.tendsto_mount hz h _)
  (((L.tendsto_mount hx h _).const_mul _).add ((L.tendsto_mount hy h _).const_mul _))
 filter_upwards [Clock.eventually_ge 0] with d hd
 unfold raw
 rw [w.left,w.right,w.q hd,mul_sub,mul_sub, ← add_sub_add_comm]
 exact sub_le_sub (L.meter_convex
  (mount_plug (hx.valid hd) h _) (mount_plug (hy.valid hd) h _) (mount_plug (hz.valid hd) h _)
  hs ((w.mix hd).add (.refl _)) t u a b) le_rfl
private lemma bounded_flat (f:ℝ→ ℝ) (B:ℝ) (bd: ∀ b,f b≤ B)
  (cv: ∀ (a b s:ℝ),s∈ Set.Ioo 0 1→ f ((1-s)*a+s*b)≤ (1-s)*f a+s*f b)
  (x y:ℝ):f x= f y:=by
 suffices w: ∀ x y,f x≤ f y from le_antisymm (w _ _) (w _ _)
 intro x y
 have t:Tendsto (fun s=> (1-s)*f y+ s*B) (𝓝[>] 0) (𝓝 (f y)):=by
  have h:Continuous (fun s=> (1-s)*f y+s*B):=by fun_prop
  simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi _))
 apply ge_of_tendsto t
 filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ)<1 from zero_lt_one)] with s hs
 have h:=cv y ((x-(1-s)*y)/s) s hs
 rw [mul_div_cancel₀ _ hs.1.ne',add_sub_cancel] at h
 exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bd _) hs.1.le))
lemma mount_flat (M:ℝ→ Reel C Ω α) (hr: ∀ a,(M a).Roll)
  (reach: ∀ a,(M 0).Reaches (M a))
  (step: ∀ a b (s:ℝ),s∈ Set.Ioo 0 1→
    Reel.Blend s (M a) (M b) (M ((1-s)*a+s*b)))
  (h:ℝ) (t:Test P α) (a:ℝ):
  L.mount (M a) h t= L.mount (M 0) h t:=by
 obtain ⟨B,u⟩:=L.mount_bound (M 0) (hr 0) h t
 refine bounded_flat (fun r=> L.mount (M r) h t) B
  (fun r=> u _ (hr r) (reach r)) ?_ a 0
 intro x y s hs
 simpa only [Test.zero_shift,add_zero] using L.mount_convex (hr x) (hr y) (hr _)
  ⟨hs.1.le,hs.2.le⟩ (step x y s hs) h t 0 0 0
end Lab
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof
open Config Clock Filter
open scoped Topology NumberField
variable {S:Scene} {K:Type} [Field K] [NumberField K] {C:Costs S K}
variable {Ω Ω' α β:Type}
namespace Reel
variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable {x:Reel C Ω α} {y:Reel C Ω' β}
variable {T U:Config S K α}
lemma Roll.left_price (hx:x.Roll) (hy:y.Roll) (v:Flavor K) (hT:T.Good):
  (x.prod y).price v (pull Prod.fst T)= x.price v T+ y.price v 0:=by
 simpa [Config.prod] using hx.price_prod hy v hT good_zero
lemma Roll.H_left (hx:x.Roll) (hy:y.Roll) {A:Type} (f:α→ A):
  (x.prod y).H (f∘ Prod.fst)= x.H f:=by
 unfold H
 rw [← pull_send,hx.left_price hy _ good_send,hy.cold_zero,add_zero]
lemma Roll.residual_left (hx:x.Roll) (hy:y.Roll) {A:Type} (f:α→ A):
   (x.prod y).residual (f∘ Prod.fst)= (x.residual f).prod (y.attach 0):=by
 apply Reel.ext
 · funext s; apply Shot.ext
   · simp only [residual,attach_cfg,prod_shot,Shot.cfg_prod,prod_port,Config.prod,
      map_zero,add_zero,map_add]
     rw [← pull_send, ← pull_scale,pull_pull,pull_pull,add_right_comm]
     rfl
   · rw [residual_q,prod_shot,Shot.q_prod,hx.H_left hy,prod_shot,Shot.q_prod,
      residual_q,attach_q,hy.cold_zero,mul_zero,add_zero,add_right_comm]
 · rfl
lemma Roll.attaching_zero (hx:x.Roll) (s):((x.attach 0).shot s)= x.shot s.rest:=by
 apply Shot.ext<;> simp [hx.cold_zero]
lemma price_lag (hx:x.Roll) (hy:y.Stock)
   (v:Flavor K) {T:Config S K (α× β)} (hT:T.Good):
   (x.prod (y.attach 0)).price v T= (x.prod y).price v T:=by
 have hz:=(hy.attach good_zero).roll
 have d (s t):x.duet (y.attach 0) T s t= x.duet y T s t.rest:=by
   unfold duet
   rw [hy.roll.attaching_zero]
   rfl
 apply le_antisymm
 · apply ge_of_tendsto ((hx.prod hy.roll).tendsto v hT)
   filter_upwards [Clock.eventually_ge 0] with s hs
   have h:=hx.price_duet hz v hT hs (cons_nonneg le_rfl hs)
   rw [d] at h
   exact h
 · apply ge_of_tendsto ((hx.prod hz).tendsto v hT)
   filter_upwards [Clock.eventually_ge 0] with s hs
   rw [← duet_diag,d]
   exact hx.price_duet hy.roll v hT hs ((parts_nonneg _).mp hs).2
lemma Stock.price_residual_left (hx:x.Stock) (hy:y.Stock) {A:Type} (f:α→ A)
  (v:Flavor K) {T:Config S K (α× β)} (hT:T.Good):
  ((x.prod y).residual (f∘ Prod.fst)).price v T=
   ((x.residual f).prod y).price v T:=by
 rw [hx.roll.residual_left hy.roll,price_lag (hx.residual f).roll hy v hT]
lemma Roll.H_ignore (hx:x.Roll) (hy:y.Roll)
  {Ω'' γ:Type} [Finite Ω''] [Nonempty Ω''] {z:Reel C Ω'' γ} (hz:z.Roll)
  {A:Type} (f:α× γ→ A):
  ((x.prod y).prod z).H (fun a=> f (a.1.1,a.2))= (x.prod z).H f:=by
 have i:=((prod_assoc_iso x y z).trans
  ((Iso.refl x).prod (prod_comm_iso y z))).trans (prod_assoc_iso x z y).symm
 exact (i.H ((hx.prod hz).prod hy) (f∘ Prod.fst)).trans ((hx.prod hz).H_left hy f)
variable {A:Type} {n:ℕ}
abbrev copies (x:Reel C Ω α) (n:ℕ):=pi (fun _:Fin n=> x)
abbrev batch (n:ℕ) (f:α→ A) (a:Fin n→ α) (i:Fin n):=f (a i)
abbrev senders (n:ℕ) (f:α→ A):(Fin n→ α)× β→ Fin n→ A:=
 batch n f∘ Prod.fst
lemma Ready.copies (hx:x.Ready) (n:ℕ):(x.copies n).Ready:=Ready.pi (fun _=> hx)
lemma Ready.cls_copies (hx:x.Ready) (n:ℕ):(hx.copies n).cls= n• hx.cls:=by
 simpa using cls_pi (fun _:Fin n=> hx)
lemma Ready.cap_copies (hx:x.Ready) (n:ℕ):n* hx.cap≤ (hx.copies n).cap:=by
 unfold Ready.cap
 rw [hx.cls_copies]
 exact Classes.credit.nsmul _ _
variable {f:α→ A}
lemma batch_onto (hf:Function.Surjective f):Function.Surjective (batch n f):=by
 intro a
 choose u hu using fun i=> hf (a i)
 exact ⟨u,funext hu⟩
lemma Ready.senders_onto (_hy:y.Ready) (hf:Function.Surjective f):
  Function.Surjective (senders (β:=β) n f):=by
 intro a
 obtain ⟨w,h⟩:=batch_onto hf a
 obtain ⟨i⟩:=(inferInstance:Nonempty Ω')
 exact ⟨(w,y.port i),h⟩
lemma price_machine (hx:x.Ready) (hy:y.Ready) (v:Flavor K)
  {T:Config S K ((Fin n→ α)× β)} (hT:T.Good):
  (((x.copies n).prod y).residual (senders n f)).price v T=
    (((x.residual f).copies n).prod y).price v T:=by
 rw [senders,(hx.copies n).price_residual_left hy.toStock _ v hT]
 have p:Chase (((x.residual f).copies n).prod y)
    (((x.copies n).residual (batch n f)).prod y) 0 0:=by
  simpa [Config.prod] using
    (chase_residual_pi (fun _:Fin n=> hx.roll) (fun _=> f)).prod (Chase.refl y)
 have q:=p.price (((hx.residual f).copies n).roll.prod hy.roll)
  (((hx.copies n).residual _).roll.prod hy.roll) v good_zero hT
 rw [zero_add,add_zero] at q
 exact q.symm
def output (x:Reel C Ω α) (f:α→ A) (n:ℕ) (y:Reel C Ω' β)
  (T:Config S K ((Fin n→ α)× β)):=
 ((x.copies n).prod y).flight (senders n f) T
namespace Ready
def rate (hx:x.Ready) (f:α→ A):=(hx.residual f).cap- hx.cap
lemma rate_nonneg (hx:x.Ready) (f:α→ A):0≤ hx.rate f:=
 sub_nonneg.mpr ((hx.residual_ext f).cap hx _)
section
variable (hx:x.Ready) (hf:Function.Surjective f) (hy:y.Ready)
variable {T:Config S K ((Fin n→ α)× β)} (hT:T.Good)
include hx hf hy hT
lemma output_ext:
  Extension ((x.copies n).prod y) (x.output f n y T) (senders n f):=
 ((hx.copies n).prod hy).flight_ext (hy.senders_onto hf) hT
lemma output_ready:(x.output f n y T).Ready:=
 ((hx.copies n).prod hy).flight (hy.senders_onto hf) hT
lemma output_e:(x.output f n y T).e= n* x.H f:=by
 rw [output,(((hx.copies n).prod hy).flight_result (hy.senders_onto hf) hT).2,
  senders,(hx.copies n).roll.H_left hy.roll]
 simpa using H_tuple (fun _:Fin n=> hx.roll) (fun _=> f)
lemma output_dom {Ω'' γ:Type} [Finite Ω''] [Nonempty Ω''] {z:Reel C Ω'' γ}
  (hz:z.Ready) {B:Type} (g:(Fin n→ A)× γ→ B):
  ((x.output f n y T).prod z).H g≤
   ((x.copies n).prod z).H (g∘ Prod.map (batch n f) id):=
 ((hx.output_ext hf hy hT).dom hz g).trans
  ((hx.copies n).roll.H_ignore hy.roll hz.roll (g∘ Prod.map (batch n f) id)).le
lemma output_cap:
  n* hx.cap+ hy.cap≤ (hx.output_ready hf hy hT).cap:=
 (add_le_add (hx.cap_copies n) le_rfl).trans
  (((hx.copies n).cap_prod hy).trans ((hx.output_ext hf hy hT).cap _ _))
lemma output_pot:
  (x.output f n y T).pot 0≤ (((x.residual f).copies n).prod y).pot T:=
 (((hx.copies n).prod hy).flight_pot (hy.senders_onto hf) hT).trans
  (pot_congr (fun v=> price_machine hx hy v hT)).le
lemma output_ht (ε:ℝ)
  (h:(((x.residual f).copies n).prod y).pot T≤
   n* ((hx.residual f).cap+ ε)+ hy.cap):
  (hx.output_ready hf hy hT).ht≤ n* (hx.rate f+ ε):=by
 unfold ht
 apply (sub_le_sub ((hx.output_pot hf hy hT).trans h) (hx.output_cap hf hy hT)).trans
 unfold rate
 exact le_of_eq (by ring)
end
lemma factory (hx:x.Ready) (hf:Function.Surjective f) (ε:ℝ) (hε:0< ε):
  ∃ (n:ℕ) (y:Bundle C) (T:Config S K ((Fin n→ α)× y.α)) (hT:T.Good),
   0< n∧ (hx.output_ready hf y.st.ready hT).ht≤ n* (hx.rate f+ ε):=by
 obtain ⟨n,y,hn,h⟩:=(hx.residual f).tight ε hε
 rw [← cls_copies, ← prod_cls,cls_budget] at h
 obtain ⟨T,hT,h'⟩: ∃ T:Config S K ((Fin n→ α)× y.α),T.Good∧
   (((x.residual f).copies n).prod y.st.reel).pot T<
    n* ((hx.residual f).cap+ ε)+ y.st.ready.cap:=by
  by_contra! h'
  exact h.not_ge (le_budget h')
 exact ⟨n,y,T,hT,hn,hx.output_ht hf _ hT ε h'.le⟩
end Ready
omit [NumberField K] in
lemma send_range (f:α→ A) (d:ℝ):
  send d (Set.rangeFactorization f)= (send d f:Config S K α):=by
 exact record_congr _ (fun _ _=> Subtype.ext_iff)
lemma H_range (f:α→ A):x.H (Set.rangeFactorization f)= x.H f:=by
 unfold H
 rw [send_range]
lemma residual_range (f:α→ A):
  x.residual (Set.rangeFactorization f)= x.residual f:=by
 unfold residual
 rw [send_range]
lemma Ready.cap_congr {y:Reel C Ω α} (h:x= y) (hx:x.Ready) (hy:y.Ready):
 hx.cap= hy.cap:=by cases h; rfl
lemma Ready.rate_range (hx:x.Ready) (f:α→ A):
  hx.rate (Set.rangeFactorization f)= hx.rate f:=
 congrArg (· - hx.cap) (cap_congr (residual_range f) _ _)
end Reel
end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square Square.Shield HX Pas Assembly
open NSA.Pin21
namespace Prism.Rotor
local instance (z:Archive):HIdx z.main.L:=laneIdx z
variable (z:Archive)
private lemma matEq60 {Γ:Type 1} {C:Pin21.Context Γ} {S:NSA.Obj.{0}}
 {a:Γ→ Type} (_h:Pin21.Val C S a) {X Y:zMat S}
 {f g: ∀ t,Matrix (a t) (a t) ℤ}
 (hx:Pin21.Val C X (a:=fun t=> Matrix (a t) (a t) ℤ) f)
 (hy:Pin21.Val C Y (a:=fun t=> Matrix (a t) (a t) ℤ) g):
 Pin21.Rel C (X=Y) (fun t=> f t= g t):=eqV hx hy
private lemma triangle60 {S L:Type} [Fintype S] [DecidableEq S] {m k:ℕ}
   (R:Rail S m) (fit:R.Fits k):
   ∃ U N B:Matrix S S ℤ,R.encode* U= N∧ N* B= Pas.denom k• 1∧
    (∀ i j:S× L,Pas.strand L U i j≠ 0→ (R.index i.1).val≤ (R.index j.1).val)∧
    (∀ i j:S× L,Pas.strand L N i j≠ 0→ (R.index j.1).val≤ (R.index i.1).val):=by
 classical
 obtain ⟨U,N,B,f,g,a,b⟩:=R.factor fit (r:=fun _=> Route.natural) (fun _ _=> rfl)
 simp only [Rail.pos_natural] at g a
 refine ⟨U,N,B,f,b,?_,?_⟩
 · intro i j e
   rw [Pas.strand_apply] at e
   exact g i.1 j.1 (by split at e; exact e; contradiction)
 · intro i j e
   rw [Pas.strand_apply] at e
   exact (a i.1 j.1 (by split at e; exact e; contradiction)).2
variable {z} {m:(fixed ℕ)}
set_option maxHeartbeats 655000 in
lemma Valid.triangle {D:Rotor z.Spect m} {t}
  (h:D.Valid t) (w:D.Sized):
  ∃ U N B:zMat z.Spect,D.encode* U= N∧ N* B= weight• 1∧
   (let f:=fan z (rankLine D); let V:=riseMatrix z U;
    pred (ad (ad (ad start z.main.L) f) V) (by rintro ⟨⟨⟨_,L⟩,u⟩,x⟩;exact ∀ i j,x i j≠ 0→ u i≤ u j))∧
   (let f:=fan z (rankLine D); let V:=riseMatrix z N;
    pred (ad (ad (ad start z.main.L) f) V) (by rintro ⟨⟨⟨_,L⟩,u⟩,x⟩;exact ∀ i j,x i j≠ 0→ u j≤ u i)):=by
 have fit:=h.fits w
 revert fit
 refine (Pin21.ask (ad (ad (ad (ad (ad (ad (ad start z.Spect)
  (HIdx.idxFin (I:=z.Spect)) (HMatrix.finImage here)) (HIdx.idxDec (I:=z.Spect)) (HMatrix.decImage here1)) (Rest z)) m) D) pencilWidthN) _ (by
   constructor
   apply impV
   apply propV
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev here2))))
   exact here2
   exact here1
   exact here
   apply someV
   case h=> exact (HMatrix.matImage ℤ (prev (prev (prev (prev here2)))) (prev (prev (prev (prev here2))))).val
   intro U
   apply someV
   case h=> exact (HMatrix.matImage ℤ (prev (prev (prev (prev (prev here2))))) (prev (prev (prev (prev (prev here2)))))).val
   intro N
   apply someV
   case h=> exact (HMatrix.matImage ℤ (prev (prev (prev (prev (prev (prev here2)))))) (prev (prev (prev (prev (prev (prev here2))))))).val
   intro B
   apply andV
   apply eqV
   case k=> exact here1
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev (prev (prev here2))))))
   exact (prev (prev (prev (prev (prev here2)))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev here2)))
   exact (prev (prev here2))
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   exact here2
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   apply andV
   apply matEq60
   case _h=> exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev (prev (prev here2))))))
   exact (prev (prev (prev (prev (prev here2)))))
   exact here1
   exact here
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   apply mapV
   exact (prev here2)
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev (prev (prev here2))))))
   exact (prev (prev (prev (prev (prev here2)))))
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   apply andV
   apply propV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   apply typeV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev here2))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev here2))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev here2)))
   exact (prev (prev here2))
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev here2))))
   exact here2
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   apply propV
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   apply typeV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev here2))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev here2))))
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev here2)))
   exact (prev (prev here2))
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   apply dataD
   apply pushV
   apply pushV
   apply pushV
   exact emptyV
   exact (prev (prev (prev (prev (prev (prev (prev here2)))))))
   exact (prev (prev (prev (prev here2))))
   exact here1
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl)
   first | rfl | (dsimp+instances only [im,Sigma.casesOn]; rfl))).use ?_
 rintro ⟨⟨⟨⟨⟨⟨⟨_,S⟩,fi⟩,de⟩,L⟩,m⟩,D⟩,w⟩ fit
 letI:Fintype S:=fi
 letI:DecidableEq S:=de
 change D.rail.Fits (w*w) at fit
 change ∃ U N B:Matrix S S ℤ,D.rail.encode* U= N∧ N* B= Pas.denom (w*w)• 1∧
   (∀ i j:S× L,Pas.strand L U i j≠ 0→ (D.rail.index i.1).val≤ (D.rail.index j.1).val)∧
   (∀ i j:S× L,Pas.strand L N i j≠ 0→ (D.rail.index j.1).val≤ (D.rail.index i.1).val)
 exact triangle60 (L:=L) D.rail fit
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Igneous Igneous.Freeze
open Square Square.Shield HX Pas Assembly
open Prism.Rotor NSA.Pin21
class Keeps (z:Archive):Prop where
 law:Wear z.main.toPlates
namespace Prism.Rotor
set_option synthInstance.maxSize 2048 in
local instance (z:Archive):HIdx z.main.L:=laneIdx z
variable {z:Archive} [Keeps z] {s:Slot} {p:HPrime}
variable {m:(fixed ℕ)} {D:Rotor z.Spect m}
set_option synthInstance.maxSize 2048 in
structure Runout (D:Rotor z.Spect m) (lo hi:Line z.Spect) (V W:((z.main.Y s p Mode.sep)).Sub):Prop where
 slope (i j):lo i≤ hi j+ (hval (D.index i)- hval (D.index j))
 bound (i):lo i≤ s.m z.main.n
 high (b:Pas.Swatch z.Spect) (a:(fixed ℕ)) (h: ∀ i,b i= std true→ a≤ hi i):
  (((z.hawser.hot s p Mode.sep)).mask b).image W≤ z.main.tailY s p Mode.sep a
 low (b:Pas.Swatch z.Spect) (a:(fixed ℕ)) (h: ∀ i,b i= std true→ lo i≤ a):
  ∃ T:((z.main.Y s p Mode.sep)).Sub,T≤ z.main.tailY s p Mode.sep a∧
   T.Free z.main.B
    (z.main.unit* z.main.G.res s.mu- z.main.unit* z.main.G.res (z.main.notch s a).mu)∧
   (((z.hawser.hot s p Mode.sep)).mask b).image T≤ V
omit [Keeps z] in
set_option synthInstance.maxSize 2048 in
lemma by_fan {P:z.Spect→ Prop} (h: ∀ i:z.main.L,P (ifst i)): ∀ i,P i:=by
 have r:Nonempty (Rest z):=inferInstance
 intro i; simpa using (h (ipair i r.some))
omit [Keeps z] in
lemma sel_fan (l:Line z.Spect) (b) (i):
  select (fan z l) b i= select l b (ifst i):=by
 refine (Pin21.ask (ad (ad (ad (ad (ad start z.Spect) (Rest z)) l) b) i) _).use ?_
 rintro ⟨⟨⟨⟨⟨_,S⟩,L⟩,l⟩,d⟩,i⟩
 rfl
end Prism.Rotor
end OAI.NumberTheory.RankCircuits
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Provided by B072Lower
-- Provided by B072Lower
-- Provided by B071Letting
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA Growth HX HX.Obj Pas Collision
variable {G g:Scale} {κC:HX.Sig G} {C:HX G κC} {V W U:C.Obj}
namespace Hears
variable {X:V.Flag} {Y:W.Flag} {Z:U.Flag}
lemma blockPair {a:HX.Hom V W} {b:HX.Hom V U}
   (h:Hears g X a Y) (k:Hears g X b Z):
   Hears g X (a.pair b) (Y.prod Z):=by
 rw [show a.pair b= (Hom.inl W U).comp a+ (Hom.inr W U).comp b by apply HX.Hom.ext;intro x;apply HX.Obj.El.ext<;> simp]
 apply plus
 · apply h.trans
   exact via (fun _=> Hom.image_le_iff.mpr fun x hx=> by simp [hx])
 · apply k.trans
   exact via (fun _=> Hom.image_le_iff.mpr fun x hx=> by simp [hx])
lemma blockCopair {a:HX.Hom V U} {b:HX.Hom W U}
   (h:Hears g X a Z) (k:Hears g Y b Z):
   Hears g (X.prod Y) (a.copair b) Z:=by
 rw [show a.copair b= a.comp (Hom.fst V W)+ b.comp (Hom.snd V W) by apply HX.Hom.ext;intro x;simp]
 apply plus
 · exact trans (via (fun _=> Hom.image_le_iff.mpr fun _ hp=> by simpa using (Sub.mem_prod.mp hp).1)) h
 · exact trans (via (fun _=> Hom.image_le_iff.mpr fun _ hp=> by simpa using (Sub.mem_prod.mp hp).2)) k
lemma dark_through (u:V.Aut) {T:V.Flag}
   (h:Hears g X u.hom T) (k:Hears g T (u⁻¹).hom X):
   Dark g (u• X) T:=by
 constructor
 · unfold Hears
   rwa [Flag.leak_id,Flag.smul_eq, ← Iso.leak_eq_over]
 · unfold Hears
   rwa [Flag.smul_eq,Iso.leak_move_right,Hom.comp_id]
end Hears
namespace Book
variable {S:NSA.Obj.{0}} [HIdx S] {b:Board S V} {ok}
variable {X:((Arr S S))→ V.Flag} (h:Book g b X) (s:b.Covers ok)
include h s
lemma dark_rotate (σ:HPerm S) (d):
   Dark g (b.rot σ• X d) (X (hrotate σ d)):=by
 apply Hears.dark_through
 · rw [s.rot_hom]
   exact h.hears (zHt_rot _) (fits_hrotate _ _)
 · rw [← s.rot_inv,s.rot_hom]
   simpa only [hrotate_symm] using
    h.hears (zHt_rot _) (fits_hrotate σ⁻¹ (hrotate σ d))
lemma dark_switch (c:Swatch S) (d e):
  Dark g (s.switchIso c• (X d).prod (X e))
   ((X (hsplice c d e)).prod (X (hsplice c e d))):=by
 have t (d e):Hears g ((X d).prod (X e)) (b.switch c)
   ((X (hsplice c d e)).prod (X (hsplice c e d))):=
  .blockPair
   (.blockCopair (h.hears (zHt_mask _) (fits_toggle _ _ _))
    (h.hears (zHt_mask _) (fits_splice _ _ _)))
   (.blockCopair (h.hears (zHt_mask _) (fits_splice _ _ _))
    (h.hears (zHt_mask _) (fits_toggle _ _ _)))
 refine Hears.dark_through _ (t d e) ?_
 have inv:(s.switchIso c)⁻¹= s.switchIso c:=by
  rw [inv_eq_iff_mul_eq_one]
  apply Iso.hom_injective
  exact s.switch_comp c
 rw [inv]
 simpa only [hsplice_twice] using! t (hsplice c d e) (hsplice c e d)
end Book
end OAI.NumberTheory.RankCircuits.Collision
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq
variable {A:Arena topS} {E:EC.Env} {V:A.Obj}
section
variable [A.BoxCompact]
variable (D:Instrument E V) (S:V.Pt)
variable (P:Sync.Play V) (f:Ramp.Profile)
structure Unison:Prop where
 legal:Legal (fun s=>P s)
 steady {p:Permit} {X}:RetireOK p.retire→D.Trail p S X→
  Steady P p.retire X
 cross {p:Permit} {X Y s t x}:RetireOK p.retire→
  D.Trail p S X→D.Trail p S Y→
  Passage p.retire s t x→
  (AlmostEq scoreBudget (((P s X).d (P t Y)).val^ 2) ((X.d Y).val^ 2+f.sum x))
 ui {p:Permit} {X s t x}:RetireOK p.retire→D.Trail p S X→
  Passage p.retire s t x→(Grow 2 (variation x) 1)→
  (P s X).UI (P t X)
end
end Harp.Instrument
namespace Igneous.Sync
open NSA Arena Growth ScaleSeq NSA.ShelfModel NSA.Transfer
variable {A:Arena topS} {V:A.Obj}
variable (P:Play V) (S:V.Pt) (f:Ramp.Profile)
structure Profiled:Prop where
 legal:Legal (fun s=>P s)
 mod:gS.Mod (len S 0)
 turn (s u):Realizes s (wide u)→Turn u→ gS.Tiny (len S (P s S))
 shear (s d):Realizes s (bitShear d)→ gS.Tiny (len S (P s S))
 law {x}:ScoreOK 0 outer x→(AlmostEq (Q 720) (lap P S S x) (f.sum x))
 tail {x}:ScoreOK 0 outer x→(Grow 2 (variation x) 1)→S.UI (P (strike x) S)
variable {P S f}
set_option synthInstance.maxSize 2048 in
private theorem base {k a x} (h:ScoreOK k a x):ScoreOK 0 a x:=
 ⟨h.1,h.2.1,fun _ hi=>absurd (mem_pool_zero _) hi,h.2.2.2⟩
namespace Profiled
private lemma lower62 {x:Hy ℝ} (hx:0≤x) (h:Much 2 1 x):2≤x:=by
 by_contra! e
 exact h (Grow.trans (bn hx e.le) (selfB (2:Hy ℝ)))
private lemma root62 (x:Hy ℝ) (p:1≤x):1≤hsqrt x∧ hsqrt x^ 2=x:=by
 have t:=(trop_hsqrt x).2.trans (max_eq_left (zero_le_one.trans p))
 exact ⟨by nlinarith [(trop_hsqrt x).1],t⟩
private theorem down62 {r s x y:Hy ℝ} (m:Bnd r s) (a:AlmostEq r x y):AlmostEq s x y:=
 fun e=>a (Grow.change e m)
private lemma small62 {r x y:Hy ℝ} (a:AlmostEq r x y):Much 2 (x-y) 1:=
 fun e=>a (Grow.weaken e)
private theorem budget62:scoreBudget≤outer:=Q_strictMono.monotone (by decide:475≤490)
theorem steady (h:Profiled P S f) (k):Steady P k S:=
 ⟨h.mod,fun r t _=>h.turn _ _ r t⟩
set_option maxHeartbeats 900000 in
theorem ref (h:Profiled P S f) {k} (hk:RetireOK k):Reference P k S where
 retirement:=hk
 legal:=h.legal
 steady:=h.steady _
 bound x hx:=by
  have g:=small62 (h.law (base hx))
  have ln (x:Hy ℝ) (p:0<x):hlog x≤x:=by
   obtain ⟨j,f,hx⟩:=exists_rep_hy x
   apply (ple (Lift.rep_map Real.log hx) hx).mpr
   exact ((plt (pz j) hx).mp p).mono fun _ h=>Real.log_le_self h.le
  have c:Bnd (Q 466) noteCap:=Bnd.down (qB (by decide:100≤466)) noteCap_size.2.2 (ln _ (Q_pos 100))
  have a:Grow (Q 466) (f.sum x) (voice x):=by
   have b:Grow (Q 466) (voice x*noteCap^2) (voice x):=by
    simpa only [mul_one] using (Grow.refl (voice x)).mul (c.power 2)
   exact (bn (f.sum_nonneg x) ((f.sum_le_sq x).trans hx.norm)).trans b
  have w:=voice_nonneg x
  have b1:Grow (Q 466) 1 (1+voice x):=bn zero_le_one (le_add_of_nonneg_right w)
  have b2:Grow (Q 466) (voice x) (1+voice x):=bn w (le_add_of_nonneg_left zero_le_one)
  rw [← sub_add_cancel (lap P S S x) (f.sum x)]
  exact ((Grow.weaken (Much.grow g)).trans b1).add (a.trans b2)
 apart x y hx hy d le:=by
  have z:=h.law (base (hx.add hy d le))
  rw [f.sum_add d] at z
  exact down62 (qB (by decide:490≤720))
   (AlmostEq.trans z (AlmostEq.symm (AlmostEq.add (h.law (base hx)) (h.law (base hy)))))
set_option maxHeartbeats 900000 in
theorem onset (h:Profiled P S f):Onset P S:=by
 refine ⟨h.steady _,h.shear,?_⟩
 intro i j n r p b
 have one:1≤ m:=one_le_pow₀ (one_le_two.trans (lower62 (Q_pos 500).le (Q_large 500).2))
 have sq:=root62 m one
 have cap:|r|≤noteCap:=by
  rw [abs_of_nonneg p]
  exact b.trans ((mul_le_of_le_one_right zero_le_two (inv_le_one_of_one_le₀ sq.1)).trans
   (lower62 noteCap_size.2.2 noteCap_size.1))
 let x:=duolog i j r
 have hx:ScoreOK 0 outer x:=
  (score_duolog n (mem_pool_zero _) (mem_pool_zero _) cap).mono budget62
 have v:variation x≤ |r| + |r| :=by
  simp only [x,duolog]
  exact (variation_sub ..).trans_eq (by rw [variation_single,variation_single])
 change (Grow 2 (lap P S S x) (m⁻¹))
 have e:=h.law hx
 have a:Bnd (Q 720) m:=(qB (by decide:500≤720)).power 1000
 have err:Grow 2 (lap P S S x-f.sum x) m⁻¹:=by
  have t:=Much.abs_lt (Much.mul_bounded e a)
  rw [abs_one,abs_mul,abs_of_pos (zero_lt_one.trans_le one)] at t
  exact Grow.of_abs_le (by
   rw [abs_of_pos (inv_pos.mpr (zero_lt_one.trans_le one)),← one_div]
   exact (le_div_iff₀ (zero_lt_one.trans_le one)).mpr t.le)
 have d:hvnorm x≤4*(hsqrt m)⁻¹:=by
  rw [abs_of_nonneg p] at v
  exact (hvnorm_le_variation x).trans (by linarith only [v,b])
 have r2:Grow 2 (f.sum x) m⁻¹:=by
  have l:=(f.sum_le_sq x).trans (pow_le_pow_left₀ (hvnorm_nonneg x) d 2)
  rw [mul_pow,inv_pow,sq.2] at l
  have u:Bnd 2 (4:Hy ℝ):=by simpa using smallNat 2 4
  exact (bn (f.sum_nonneg _) l).trans (by simpa only [one_mul] using (u.power 2).mul (Grow.refl m⁻¹))
 rw [← sub_add_cancel (lap P S S x) (f.sum x)]
 exact err.add r2
theorem shift {k x} (h:Profiled P S f) (hx:ScoreOK k scoreBudget x):
  (AlmostEq (Q 720) (lap P S S x) (f.sum x)):=
 h.law ((base hx).mono budget62)
theorem ui_pos (h:Profiled P S f) {k s t x X} (ok:RetireOK k)
  (a:Echo P k S X) (c:Passage k s t x) (v:(Grow 2 (variation x) 1)):
  (P s X).UITail (P t X):=by
 intro b hb lb
 have q:=(h.tail ((base c.1).mono budget62) v).pos hb lb
 have l:=small62 (passage_tail (h.ref ok) a c (-b))
 let y:=((S.tail (P (strike x) S) (-b))).val
 have vy:Much 2 y 1:=q
 change Much 2 ((P s X).tail (P t X) (-b)).val 1
 rw [← sub_add_cancel ((P s X).tail (P t X) (-b)).val y]
 exact Much.add l vy
end Profiled
end Igneous.Sync
namespace Harp.Instrument
open NSA Igneous Sync Hearth Growth ScaleSeq
variable {A:Arena topS} {E:EC.Env} {V:A.Obj} [A.BoxCompact]
variable {D:Instrument E V} {S:V.Pt} {P:Sync.Play V} {f:Ramp.Profile}
theorem unison_of_echo (h:Profiled P S f)
  (echo: ∀ p:Permit,RetireOK p.retire→ ∀ X,D.Trail p S X→Echo P p.retire S X):
  D.Unison S P f where
 legal:=h.legal
 steady ok a:=(echo _ ok _ a).steady
 cross {p X Y s t x} ok a b c:=by
  change (AlmostEq scoreBudget (dsq _ _) (dsq X Y+_))
  exact AlmostEq.trans (passage_cross (h.ref ok) (echo _ ok _ a) (echo _ ok _ b) c)
    (AlmostEq.add (AlmostEq.refl _) (Profiled.down62 (qB (by decide:475≤720)) (h.shift c.1)))
 ui ok a c v:=
  ⟨h.ui_pos ok (echo _ ok _ a) c v,h.ui_pos ok (echo _ ok _ a) c.reverse (by simpa)⟩
end Harp.Instrument
end OAI.NumberTheory.RankCircuits
end
end
-- Provided by B069Imports
-- Provided by B069Imports
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField
open scoped TensorProduct
structure Radio (K:Type) [Field K] [NumberField K] [IsGalois ℚ K]
  (S:Scene) (p:Nat.Primes) (α:Type) [Finite α] where
 T:Tripods S
 w:World S p α
 pos:w.Forward
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {p:Nat.Primes} {α:Type} [Finite α]
 (u:Radio K S p α)
abbrev A:=W p u.w.M.A
abbrev B:=Over K u.A
abbrev Q:=K⊗[ℤ] u.A
def spectrum:Action S K u.Q:=
 Widen.action K u.w.M.wact
def inc:u.B →+* u.Q:=
 Over.lift Algebra.TensorProduct.includeRight.toRingHom
  ((algebraMap K u.Q).comp (algebraMap (𝓞 K) K))
lemma inc_tmul (a:u.A) (b:𝓞 K):
  u.inc (a⊗ₜ b)= (b:K)⊗ₜ a:=by
 rw [inc,Over.lift_tmul]
 change (1⊗ₜ a)* ((b:K)⊗ₜ 1)= _
 simp
lemma inc_ofR (b:𝓞 K):
  u.inc (Over.ofR _ b)= algebraMap K u.Q (b:K):=by
 rw [Over.ofR_apply,u.inc_tmul]; rfl
lemma spectrum_inc (F:Frame S) (U:Set F.M) (x:u.B):
  u.spectrum.e F U (u.inc x)= u.inc (u.w.M.oe F U x):=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | tmul=> rw [inc_tmul,spectrum,Widen.tmul,Model.oe_tmul,inc_tmul]
 | _=> simp_all
lemma atColor_zero (v:K →+* u.w.M.A) (j:ℤ) {x:u.B} (h:u.inc x= 0) (σ:Gal(K/ℚ)):
  Over.atColor (W.ghost j) v σ x= 0:=by
 let f:u.Q→ₐ[ℤ] u.w.M.A:=
  Algebra.TensorProduct.lift (v.comp σ.toAlgHom.toRingHom).toIntAlgHom
   (W.ghost j).toIntAlgHom (fun _ _=> Commute.all ..)
 have e (y:u.B):Over.atColor (W.ghost j) v σ y= f (u.inc y):=by
  induction y using OAI_S2Pin.TensorProduct.inductionWithZero with
  | zero=> simp
  | add _ _ ha hb=> rw [map_add,map_add,map_add,ha,hb]
  | tmul=> rw [Over.atColor_tmul,inc_tmul,mul_comm]; simp [f]
 rw [e,h,map_zero]
lemma inc_inj:Function.Injective u.inc:=by
 rw [injective_iff_map_eq_zero]
 intro x hx
 let v:=(algebraMap (Cp p) u.w.M.A).comp (Classical.ofNonempty:FinEmb K p)
 exact Over.ext (RingOfIntegers.basis K) fun i=>
  W.ext fun j=> by
   rw [map_zero,map_zero]
   exact Over.coord_zero_of_colors _ v x (u.atColor_zero v j hx) i
def rational (I:Ideal u.B):AddSubgroup u.Q:={
 carrier:={x | ∃ n:ℕ,0< n∧ ∃ y∈ I,n• x= u.inc y}
 zero_mem' :=⟨1,one_pos,0,I.zero_mem,by simp⟩
 neg_mem' :=by
  rintro _ ⟨n,h,y,hy,e⟩
  exact ⟨n,h,-y,I.neg_mem hy,by rw [smul_neg,e,map_neg]⟩
,add_mem' :=by
  rintro _ _ ⟨n,h,y,hy,e⟩ ⟨m,g,z,hz,f⟩
  exact ⟨m*n,mul_pos g h,m• y+ n• z,I.add_mem (I.toAddSubgroup.nsmul_mem hy _)
   (I.toAddSubgroup.nsmul_mem hz _),by
    rw [map_add,map_nsmul,map_nsmul,← e, ← f,smul_add,← mul_smul,← mul_smul,mul_comm n m]⟩ }
lemma rational_full (x:u.Q):x∈ u.rational ⊤ :=by
 induction x using OAI_S2Pin.TensorProduct.inductionWithZero with
 | zero=> exact zero_mem _
 | add _ _ ha hb=> exact add_mem ha hb
 | tmul b a=>
  have:=IsLocalization.isAlgebraic ℚ (nonZeroDivisors ℤ)
  have hb:IsAlgebraic ℤ b:=
   IsAlgebraic.restrictScalars ℤ (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) b)
  obtain ⟨n,t,h,e⟩:=hb.exists_nsmul_eq (𝓞 K)
  exact ⟨n,Nat.pos_of_ne_zero h,a⊗ₜ t,Submodule.mem_top,
   by rw [inc_tmul,TensorProduct.smul_tmul',e]⟩
lemma rational_product {I J H:Ideal u.B} (h:I* J≤ H)
  {x y:u.Q} (hx:x∈ u.rational I) (hy:y∈ u.rational J):
  x* y∈ u.rational H:=by
 obtain ⟨n,hn,a,ha,e⟩:=hx
 obtain ⟨m,hm,b,hb,f⟩:=hy
 exact ⟨n*m,mul_pos hn hm,a*b,h (Ideal.mul_mem_mul ha hb),
  by rw [map_mul, ← e, ← f,smul_mul_assoc,mul_smul_comm, ← mul_smul]⟩
lemma rational_inc {I:Ideal u.B}
  (h: ∀ n:ℕ,0< n→ ∀ y:u.B,n• y∈ I→ y∈ I) (x:u.B):
  u.inc x∈ u.rational I↔ x∈ I:=by
 refine ⟨?_,fun hx=> ⟨1,one_pos,x,hx,one_smul ..⟩⟩
 rintro ⟨n,hn,y,hy,e⟩
 rw [← map_nsmul] at e
 exact h n hn x ((u.inc_inj e).symm ▸ hy)
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
