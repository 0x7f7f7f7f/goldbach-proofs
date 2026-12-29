import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D053
import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.D052
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
noncomputable section
open OAI.NumberTheory.RankCircuits NSA Growth Real
private theorem p66bound (x : ℝ) (pos:0<x) (h:2*x≤1): exp x≤1+2*x:=by
 have t:=add_one_le_exp (-x)
 rw [exp_neg] at t
 have p:=exp_pos x
 have v:(1-x)*exp x≤1:=(le_div_iff₀ p).mp (by rw [one_div];linarith)
 nlinarith only [mul_le_mul_of_nonneg_left v (by positivity:0≤1+2*x),mul_le_mul_of_nonneg_right h (mul_pos pos p).le]
private theorem p66tiny {x:fixed ℝ} {δ:ℝ} (h:Much 2 x 1) (p:0<δ): |x|<std δ:=by
 have d:0<std δ:=std_lt.mpr p
 simpa only [abs_of_pos d] using Much.abs_lt (Much.trans_grow h ((trop_std δ).2.resolve_left d.ne'))
private theorem p66dbl {l:fixed ℝ} (h:Much 2 l 1):Much 2 (2*l) 1:=by
 rw [mul_comm]
 exact Much.mul_bounded h (by simpa only [std_ofNat] using grow_std 2)
private theorem p66close {a b:fixed ℝ} (h:1≤a) (k:a≤1+b) (hb:Much 2 b 1):AlmostEq 2 a 1:=by
 exact Grow.trans_much (Grow.of_abs_le (by rw [abs_of_nonneg (sub_nonneg.mpr h)];exact (sub_le_iff_le_add'.mpr k).trans (le_abs_self _))) hb
end
noncomputable section
section
namespace OAI.NumberTheory.RankCircuits.Assembly
open Filter Real
open NSA Growth
open scoped Topology
open Square Window
def density (I:HB):=(I.a⁻¹-I.b⁻¹)/I.ell
lemma density_mul (I:HB) :
  density I*I.ell=I.a⁻¹-I.b⁻¹ :=
 div_mul_cancel₀ _ I.ell_pos.ne'
open NSA.ShelfModel NSA.Lift in
private theorem densityRep66 {I:HB} {j:Stage} {a:Sample → Band} (h:Rep j I a) :
  Rep j (density I) (fun i => (a i).mu / (a i).ell) :=
 pd (ps (pii (rep_map Band.a h)) (pii (rep_map Band.b h))) (rep_map Band.ell h)
private theorem bandBounds66 (I:Band) :
   0<I.mu/I.ell ∧ I.a*(I.mu/I.ell)≤1 ∧ 1≤I.b*(I.mu/I.ell) := by
 have h:=log_le_sub_one_of_pos (div_pos I.pos' I.pos)
 have t:=one_sub_inv_le_log_of_pos (div_pos I.pos' I.pos)
 refine ⟨div_pos I.mu_pos I.ell_pos,?_,?_⟩
 · rw [Band.mu,← mul_div_assoc,div_le_one I.ell_pos,mul_sub,mul_inv_cancel₀ I.pos.ne']
   rw [inv_div,div_eq_mul_inv I.a] at t
   exact t
 · rw [Band.mu,← mul_div_assoc,one_le_div I.ell_pos,mul_sub,mul_inv_cancel₀ I.pos'.ne']
   rw [← div_eq_mul_inv]
   exact h
open NSA.ShelfModel NSA.Lift in
lemma density_bounds (I:HB) :
  0<density I∧I.a*density I≤1∧1≤I.b*density I:=by
 obtain ⟨j,a,h⟩:=exists_rep_hy I
 have r:=densityRep66 h
 exact ⟨(plt (pz j) r).mpr (Eventually.of_forall fun i => (bandBounds66 (a i)).1),
  (ple (pm (rep_map Band.a h) r) (po j)).mpr
   (Eventually.of_forall fun i => (bandBounds66 (a i)).2.1),
  (ple (po j) (pm (rep_map Band.b h) r)).mpr
   (Eventually.of_forall fun i => (bandBounds66 (a i)).2.2)⟩
open NSA.ShelfModel NSA.Lift in
lemma density_scale (I:HB) (c:(NSA.fixed ℝ)) (hc:0<c) :
  density (I.scale c)=density I/c:=by
 obtain ⟨j,a,b,h,k⟩:=pair_rep_hy I c
 apply ((densityRep66 (rep_map₂ Band.scale h k)).eq_iff (pd (densityRep66 h) k)).mpr
 filter_upwards [(plt (pz j) k).mp hc] with i hi
 change ((a i).scale (b i)).mu/((a i).scale (b i)).ell=((a i).mu/(a i).ell)/b i
 rw [Band.ell_scale _ hi,Band.mu_scale _ hi]
 ring
open NSA.ShelfModel NSA.Lift in
lemma density_right (I:HB) (h:2*I.ell≤1) :
  I.b*density I≤1+2*I.ell:=by
 have k:I.b≤(1+2*I.ell)*I.a:=by
  obtain ⟨j,a,b⟩:=exists_rep_hy I
  have two:Rep j (2:Hy ℝ) (fun _ => (2:ℝ)):=by
   simpa only [one_add_one_eq_two] using (pa (po (α:=ℝ) j) (po j))
  have l:=pm two (rep_map Band.ell b)
  apply (ple (rep_map Band.b b) (pm (pa (po j) l) (rep_map Band.a b))).mpr
  filter_upwards [(ple l (po j)).mp h] with i hi
  change (a i).b ≤ (1+2*(a i).ell)*(a i).a
  rw [← div_le_iff₀ (a i).pos,show (a i).b/(a i).a=exp (a i).ell from
   (exp_log (div_pos (a i).pos' (a i).pos)).symm]
  exact p66bound (a i).ell (a i).ell_pos hi
 calc
  _≤((1+2*I.ell)*I.a)*density I :=
   mul_le_mul_of_nonneg_right k (density_bounds I).1.le
  _≤_:=by
   rw [mul_assoc]
   exact mul_le_of_le_one_right (by exact add_nonneg zero_le_one (mul_nonneg zero_le_two I.ell_pos.le)) (density_bounds I).2.1
set_option maxHeartbeats 500000 in
lemma exp_st {x:(NSA.fixed ℝ)} {a:ℝ} (h:HasSt x a):HasSt (hexp x) (exp a):=by
 apply tiny_of_le_real
 intro c hc
 obtain ⟨δ,hδ,t⟩:=Metric.continuousAt_iff.mp
  (continuous_exp.continuousAt (x:=a)) c hc
 have w: |x-std a| < std δ:=by
  have d:0<δ:=hδ
  exact p66tiny h d
 change |hexp x-std (exp a)| ≤ std c
 revert w
 open NSA.Pin21 in
  refine (ask (ad start x) _).use ?_
  rintro ⟨_,v⟩ w
  change |Real.exp v - Real.exp a| ≤ c
  rw [←Real.dist_eq]
  exact (t (x:=v) (by rw [Real.dist_eq];exact w)).le
lemma fence_st {x l:(NSA.fixed ℝ)} {a:ℝ} (hx:HasSt x a) (hl:0<l∧(pinMuch (2) (l) (1))) :
  HasSt (fence x l).a (exp a)∧HasSt (fence x l).b (exp a) ∧
   HasSt (density (fence x l)) (exp (-a)):=by
 have sa:HasSt (fence x l).a (exp a):=fence.a hl.1 ▸ exp_st hx
 have sb:HasSt (fence x l).b (exp a):=fence.b hl.1 ▸ exp_st (by (simpa only [add_zero] using hx.add (show HasSt l 0 from HasSt.zero.of_approx (by change Much 2 (l-0) 1;rw [sub_zero];exact hl.2))))
 refine ⟨sa,sb,?_⟩
 have hm:HasSt ((fence x l).b*density (fence x l)) 1:=by
  have s:=fence.ell (x:=x) hl.1
  have t:=density_right (fence x l) (by (rw [s]; exact (le_abs_self _).trans (by simpa only [abs_one] using (Much.abs_lt (p66dbl hl.2)).le)))
  refine HasSt.one.of_approx ?_
  rw [s] at t; exact p66close (density_bounds (fence x l)).2.2 t (p66dbl hl.2)
 simpa only [mul_div_cancel_left₀ _ (fence x l).b_pos.ne',one_div,exp_neg] using
  hm.div sb (exp_pos a).ne'
namespace Strip
variable (q:Strip) (D:Dial)
def posArc (a:D.Arc):=(q.mesh D).place a+q.x
lemma arc_st (a) :
  HasSt (q.arc D a).a (exp (q.posArc D a)) ∧
  HasSt (q.arc D a).b (exp (q.posArc D a)) ∧
  HasSt (density (q.arc D a)) (exp (-q.posArc D a)) :=
 fence_st (((q.mesh D).shadow a).add (.of_std _)) (q.mesh D).short
open NSA.ShelfModel NSA.Lift NSA.Transfer NSA.HMeasure in
set_option maxHeartbeats 900000 in
lemma arc_sum_density :
   hsum (fun a=>density (q.arc D a)*(q.arc D a).ell)=std q.invWidth:=by
 simp_rw [density_mul,arc,Mesh.arc,fence.a (q.mesh D).short.1,fence.b (q.mesh D).short.1]
 obtain ⟨j,N,h⟩:=exists_rep_hy D.n
 have u:=rep_hfin h
 let y (n:ℕ) (i:ℕ):=i*(q.ℓ/(n:ℝ))+q.x
 let f (n:ℕ) (i:Fin n):=(exp (y n i))⁻¹-(exp (y n i+q.ℓ/n))⁻¹
 have fin:HFinite D.Arc:=inferInstance
 have a:=rep_heval u (rep_count u (HFinset.rep_allS u fin.out (fun i=>inferInstance)))
   (fun a:D.Arc=>(hexp ((q.mesh D).left a+std q.x))⁻¹-(hexp ((q.mesh D).left a+std q.x+(q.mesh D).ℓ))⁻¹)
   (fun l=>f (N l)) (by
    intro i r b k
    have m:=h.reidx r
    have v:=pd (rep_std _ q.ℓ) (phnat m)
    have z:=pa (pm (phnat (rep_hval m k)) v) (rep_std _ q.x)
    exact ps (pii (rep_map Real.exp z)) (pii (rep_map Real.exp (pa z v))))
 apply (a.eq_iff (rep_std _ q.invWidth)).mpr
 filter_upwards [(plt (pz j) (phnat h)).mp (q.mesh D).npos] with l hl
 rw [FMeasure.eval_count]
 let g (i:ℕ):=(exp (y (N l) i))⁻¹
 have ne:(N l:ℝ)≠0:=ne_of_gt hl
 convert! (Fin.sum_univ_eq_sum_range _ (N l)).trans (Finset.sum_range_sub' g (N l)) using 1
 · refine Finset.sum_congr (by ext;simp) (fun i _=> ?_)
   simp [f,g,y,add_mul,add_right_comm]
 · simp [invWidth,s,g,y,mul_div_cancel₀ _ ne,add_comm]
end Strip
end OAI.NumberTheory.RankCircuits.Assembly
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj
open Tally
variable {z:Station} {L H:Slot} {p:HPrime}
set_option synthInstance.maxSize 2048 in
def highRatio (z:Station) (L H:Slot) :=
 4*z.G.res (HitSide.lo.depthFactor L H)*z.G.res H.mu
namespace PoolCross
variable (c:z.PoolCross L H)
include c
set_option synthInstance.maxSize 2048 in
theorem highRatio_pos:0<z.highRatio L H:=by
 have d:=c.depthRatio_pos
 unfold depthRatio at d
 unfold highRatio
 have hn:0<z.G.res H.mu:=by rw [← c.high_unit];exact volumeUnit_pos _
 have ln:0<z.G.res L.mu:=by rw [← c.low_unit];exact volumeUnit_pos _
 exact mul_pos (mul_pos (by norm_num) (pos_of_mul_pos_left d ln.le)) hn
set_option synthInstance.maxSize 2048 in
theorem low_leak (hp:p∈z.hits L H) (U T) :
  (z.poolLowCut hp U).leak (z.poolLowCut hp T) ≤
   (z.lensObj .lo L H p).dim*(z.depthRatio L H*(U.leak T/(z.X L).volumeUnit)):=by
 have a:=c.low_lip hp U T
 rw [c.depth_eq hp] at a
 rw [c.depthRatio_dim,mul_assoc _ (z.X L).volumeUnit,mul_div_cancel₀ _ (volumeUnit_pos _).ne']
 rw [mul_comm (z.G.res _) _] at a
 rw [← mul_assoc]
 exact a
set_option synthInstance.maxSize 2048 in
theorem high_leak (hp:p∈z.hits L H) (U T) :
  (z.poolHighCut hp U).leak (z.poolHighCut hp T) ≤
   (z.lensObj .lo L H p).dim*(z.highRatio L H*(U.leak T/(z.X H).volumeUnit)):=by
 have a:=c.high_lip hp U T
 rw [c.depth_eq hp] at a
 rw [highRatio,← c.high_unit,mul_assoc _ (z.X H).volumeUnit,mul_div_cancel₀ _ (volumeUnit_pos _).ne']
 rw [← mul_assoc 4,mul_comm (4*_)] at a
 rw [← mul_assoc]
 exact a
set_option synthInstance.maxSize 2048 in
theorem lowCut_dilation (hp:p∈z.hits L H) :
  (z.poolLowCut hp).Dilation (z.depthRatio L H) where
 nonneg:=c.depthRatio_pos.le
 leak U T:=by
  rw [div_le_iff₀' (volumeUnit_pos _),c.lens_unit hp]
  exact c.low_leak hp U T
set_option synthInstance.maxSize 2048 in
theorem low_dilation :
  (z.poolLow L H).Dilation (z.depthRatio L H) where
 nonneg:=c.depthRatio_pos.le
 leak U T:=by
  rw [div_le_iff₀' (volumeUnit_pos _),c.pool_unit,z.poolLow_eq,z.poolLow_eq]
  have v:Legal (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)):=legal_fun fun I i h=>
   ((((z.legal_lensObj .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h))
  have w (A:(z.X L).Sub):Legal (fun i:z.hitIdx L H=>z.lensLowAt .lo L H (ival i) A):=legal_fun fun I i h=>
   (((((z.legal_lensLowAt .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h)).app (legal_auto A I))
  have ld:Legal (fun i:z.hitIdx L H=>(z.lensObj .lo L H (ival i)).dim):=legal_fun fun I i h=>HX.Obj.legal_dim.map (v.map h)
  have ll:Legal (fun i:z.hitIdx L H=>(z.lensLowAt .lo L H (ival i) U).leak (z.lensLowAt .lo L H (ival i) T)):=legal_fun fun I i h=>
   ((Sub.legal_leak.map (v.map h)).app ((w U).map h)).app ((w T).map h)
  rw [dim_pi (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)) v,
   Sub.leak_pi (fun i=>z.lensLowAt .lo L H (ival i) U)
    (fun i=>z.lensLowAt .lo L H (ival i) T) v (w U) (w T)]
  rw [mul_comm (Scale.sum _),←Scale.sum_mul _ ld]
  refine Scale.sum_mono ll (legal_bin Scale.legal_mul (legalK _) ld) ?_
  intro i
  rw [mul_comm _ (z.lensObj .lo L H (ival i)).dim]
  exact c.low_leak (z.mem_hits_ival i) U T
set_option synthInstance.maxSize 2048 in
theorem highCut_dilation (hp:p∈z.hits L H) :
  (z.poolHighCut hp).Dilation (z.highRatio L H) where
 nonneg:=c.highRatio_pos.le
 leak U T:=by
  rw [div_le_iff₀' (volumeUnit_pos _),c.lens_unit hp]
  exact c.high_leak hp U T
set_option synthInstance.maxSize 2048 in
theorem high_dilation :
  (z.poolHigh L H).Dilation (z.highRatio L H) where
 nonneg:=c.highRatio_pos.le
 leak U T:=by
  rw [div_le_iff₀' (volumeUnit_pos _),c.pool_unit,z.poolHigh_eq,z.poolHigh_eq]
  have v:Legal (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)):=legal_fun fun I i h=>
   ((((z.legal_lensObj .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h))
  have w (A:(z.X H).Sub):Legal (fun i:z.hitIdx L H=>z.lensHighAt .lo L H (ival i) A):=legal_fun fun I i h=>
   (((((z.legal_lensHighAt .lo).map (legal_auto L I)).app (legal_auto H I)).app (HMeasure.legal_ival.map h)).app (legal_auto A I))
  have ld:Legal (fun i:z.hitIdx L H=>(z.lensObj .lo L H (ival i)).dim):=legal_fun fun I i h=>HX.Obj.legal_dim.map (v.map h)
  have ll:Legal (fun i:z.hitIdx L H=>(z.lensHighAt .lo L H (ival i) U).leak (z.lensHighAt .lo L H (ival i) T)):=legal_fun fun I i h=>
   ((Sub.legal_leak.map (v.map h)).app ((w U).map h)).app ((w T).map h)
  rw [dim_pi (fun i:z.hitIdx L H=>z.lensObj .lo L H (ival i)) v,
   Sub.leak_pi (fun i=>z.lensHighAt .lo L H (ival i) U)
    (fun i=>z.lensHighAt .lo L H (ival i) T) v (w U) (w T)]
  rw [mul_comm (Scale.sum _),←Scale.sum_mul _ ld]
  refine Scale.sum_mono ll (legal_bin Scale.legal_mul (legalK _) ld) ?_
  intro i
  rw [mul_comm _ (z.lensObj .lo L H (ival i)).dim]
  exact c.high_leak (z.mem_hits_ival i) U T
end PoolCross
end OAI.NumberTheory.RankCircuits.Square.Station
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits.Square.Station.Room
open NSA Growth Pas HX HX.Obj
variable {z:Station} {g:Scale} {H:Slot} {p:HPrime} {e:(NSA.fixed ℕ)}
variable (h:z.Room g H p e)
variable (A B:(z.Y H p .canon).Flag)
def ribbon (x:(NSA.fixed ℝ)):z.G.R:=
 (h.circle x).energy ((Hom.Surjective.push (f:=(z.vl H p e)) (z.vl_surjective H p e)) A) ((Hom.Surjective.push (f:=(z.vl H p e)) (z.vl_surjective H p e)) B)
theorem legal_ribbon:Legal (h.ribbon A B):=by
 refine legal_fun fun I _ x=>?_
 have u:=(legal_all (z.vault H p e)).plot (I:=I)
 unfold ribbon
 exact ((((Hom.legal_energy.map u).app u).app (h.legal_circle.map x)).app
  (legal_auto ((z.vl_surjective H p e).push A) I)).app (legal_auto ((z.vl_surjective H p e).push B) I)
lemma jump :
  h.ribbon A B H.b-h.ribbon A B H.a=((Hom.Surjective.push (f:=(z.vl H p e)) (z.vl_surjective H p e)) A).chordSq ((Hom.Surjective.push (f:=(z.vl H p e)) (z.vl_surjective H p e)) B):=by
 unfold ribbon
 rw [h.circle_on.right,h.circle_on.left,Hom.energy_id,Hom.energy_zero,sub_zero]
def ignited:Prop:=h.circle.Fired g ((Hom.Surjective.push (f:=(z.vl H p e)) (z.vl_surjective H p e)) A)
variable {A B} (u:h.ignited A) (v:h.ignited B)
include u v
variable {t s:Slot} (r:t.RadSub H)
include r
lemma step :
  pinEq (z.G.res g.v) (h.ribbon A B t.b-h.ribbon A B t.a) (
   (((z.vl H p e)).comp ((z.radY H p .canon).slice t.a t.b)).energy A B):=by
 rw [← h.slice_through,← Hom.energy_comp _ (z.vl_surjective ..)]
 unfold ignited at u v
 exact RadialView.energy_increment h.circle_on (h.gd.trans z.dg35) u v r.cell.1 t.lt.le
variable {k:(NSA.fixed ℕ)} (q:z.Pairing s t p k)
include q
lemma inner (fare:pinLe (z.sharp.v) (z.fare p e) (hitCost' s t p k)) :
  pinLe (z.G.res g.v) (h.ribbon A B t.b-h.ribbon A B t.a) (
   (z.hiOn s t H p).energy A B):=by
 refine (AlmostEq.le (h.step u v r)).trans (.of_le (Hom.energy_le ?_ _ _))
 intro i x hx
 rw [Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker,vl_ker]
 exact (z.highProjection q h.live r).lower fare (Hom.mem_image.mpr ⟨x,hx,rfl⟩)
lemma outer (fare:pinLe (z.sharp.v) (hitCost s t p k) (z.fare p e)) :
  pinLe (z.G.res g.v) ((z.hiOn s t H p).energy A B) (
   h.ribbon A B t.b-h.ribbon A B t.a):=by
 refine (AlmostLE.of_le (Hom.energy_le ?_ _ _)).trans (AlmostEq.le (AlmostEq.symm (h.step u v r)))
 intro i x hx
 rw [Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker,vl_ker] at hx
 have P:=z.highProjection q h.live r
 rw [← P.slice,Hom.mem_ker,Hom.comp_apply,← Hom.mem_ker]
 exact P.upper fare hx
end RankCircuits.Square.Station.Room
end
end
section
noncomputable section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Pas.Deck
variable {z:Archive} {p:HPrime} {X Y Z:z.main.H.Obj}
lemma cocone {K:Deck z p X} {L:Deck z p Y} {f:(HX.Hom (X) (Z))} {g:(HX.Hom (Y) (Z))}
  (s:f.Surjective)
  (beam: ∀ A,z.main.OkLocal A →
   ∃ u:Z.End,f.comp (K.spin A)=u.comp f∧g.comp (L.spin A)=u.comp g) :
  ∃ M,K.Link M f∧L.Link M g:=by
 have c:K.Closed f.ker:=by
  intro A a
  obtain ⟨_,h,_⟩:=beam A a
  rw [Hom.image_le_iff]
  intro x hx
  rw [Hom.mem_ker,← Hom.comp_apply,h,
   Hom.comp_apply,Hom.mem_ker.mp hx,Hom.apply_zero]
 refine ⟨_,K.link_down s c,fun A a=> ?_⟩
 obtain ⟨_,h,k⟩:=beam A a
 rw [k,right_epi s (h.symm.trans (K.link_down s c a))]
end Pas.Deck
namespace VF.Arrival
variable {z:Archive} {L T H:Slot} {p:HPrime} {k:(NSA.fixed ℕ)}
variable (a:Arrival z L T H p k)
include a
lemma lowLand (hp:InPacket p):Landing z L p .canon:=hp.landing a.pair.low
lemma highLand (hp:InPacket p):Landing z H p .canon:=hp.landing a.live
lemma lowEpi:(z.main.lo L T p).Surjective:=z.main.lo_surj a.pair
lemma highEpi:(z.main.hiOn L T H p).Surjective:=
 z.main.hiOn_surj a.pair a.live a.sub.le
lemma lowPush (A) :
  a.lowEpi.push (z.main.dyHome L p .canon A)=a.lo.map A:=by
 refine HX.Obj.Flag.ext ?_; intro t
 rw [Hom.Surjective.cut_push,z.main.cut_dyHome _ a.pair.has,
  CutMap.cut_map,a.lo_apply]
lemma highPush (A) :
  a.highEpi.push (z.main.dyHome H p .canon A)=a.hi.map A:=by
 refine HX.Obj.Flag.ext ?_; intro t
 rw [Hom.Surjective.cut_push,z.main.cut_dyHome _ a.pair.has,
  CutMap.cut_map,a.hi_apply]
set_option maxHeartbeats 630000 in
lemma cone [PlaceAPI] (hp:InPacket p) :
  ∃ M,(a.lowLand hp).deck.Link M (z.main.lo L T p) ∧
   ((a.highLand hp).deck.retag k).Link M (z.main.hiOn L T H p):=by
 apply Deck.cocone a.lowEpi
 intro A u
 have t:=test_still (hp.test z)
 have ca:=t.coherent (s:=z.main) A
 have cb:=t.coherent (s:=z.main) (z.main.retag k A)
 have r:=z.main.beam_commOn a.pair a.pair.low le_rfl a.live a.sub.le u
  (Params.OkLocal.retag (j:=(k:fixed ℤ)) u) ca cb (by
   intro v σ; rw [← z.main.retag_asHigh,← z.main.retag_add_tag,neg_add_cancel,z.main.retag_zero_tag])
 rw [a.pair.loOn_self] at r
 exact ⟨z.main.beam L T p A (z.main.retag k A),r.1.symm,r.2.symm⟩
end VF.Arrival
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
noncomputable section
open OAI.NumberTheory.RankCircuits.NSA
open ShelfModel Transfer Transfer.Prog
universe u v
variable {j b : Stage} {p : Prop} {G : Type u} {A : G → Type v} {I : Obj.{v}} {e : Prog.Env G}
variable {s : Sample → G} {y : ∀ i, A (s i)} {x : I} {f : ∀ t, A t}
private abbrev zm := @models_empty j
private abbrev zp := @models_push j G A I e x s y
private abbrev zt := @rep_readType j G A e s
private abbrev zr {h : Fits G A f e I} := @rep_read j G A f e I h s
private abbrev zf := @Prog.fits j G A f e I s
private abbrev zd (w : I) (a : Sample → Type v) := @discharge j b p I w a
private abbrev zx (w : I) (a : Type v) := @dischargeFixed j b p I w a
private abbrev zb := doneBase j p
private abbrev zc := doneClose b p
private abbrev zs {C : Type u} := @rep_std j C
private abbrev zi {C : Sample → Type v} {w : ∀ i, C i} := @Rep.reidx j I C x w
private abbrev push68 (F:G→Type v) {J:Obj.{v}}:=Prog.push G F J
private abbrev zu (u : Prog.Env G) (F : G → Type v) {J : Obj.{v}} (w : J) := Prog.push G F J u w
private abbrev za (u : Prog.Env G) (P : G → Prop) {p : Prop} (h : p) := Prog.assumeProof G P p u h
private abbrev zv (u : Prog.Env G) (A : G → Type v) (f : ∀ t, A t) (I : Obj.{v})
 (h : Prog.Fits G A f u I) := Prog.read G A f u I h
private abbrev zn (u : Prog.Env G) (F : G → Type v) := Prog.readType G F u
private abbrev zw (u : Prog.Env G) (P : G → Prop) := Prog.readProp G P u
end
namespace OAI.NumberTheory
-- Selected results from OAI.NumberTheory.RankCircuits.Torque.Shade.Film
section
open OAI.NumberTheory.RankCircuits.NSA.Transfer
noncomputable section
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
namespace Prism.Rail
open Matrix
variable {S I K:Type} [Field K]
variable {m:ℕ}
def Periodic (R:Rail S m) (k r:S→ℤ) (p:Nat.Primes):=
 ∀ s,∃ g:ℤ→ℤ,(∀ i,g (i+p.val)=g i) ∧
  ∀ i,r (R.strip.put s i)=g (k (R.strip.put s i))
private abbrev mask [DecidableEq S] (c:S→Bool):Matrix S S ℤ:=
 diagonal fun s=>if c s then 1 else 0
private abbrev lay (I K:Type) [Field K] (P:Matrix S S ℤ):=
 strand I (icast K P)
variable [DecidableEq S] [DecidableEq I]
private lemma lay_mask (c:S→Bool) :
  lay I K (mask c) =
   diagonal (fun i=>if c i.1 then 1 else 0):=by
 rw [← strand_diag (fun i=>if c i then (1:K) else 0)]
 refine congrArg (strand I) ?_
 ext i j
 simp [icast_apply,mask,diagonal_apply]
variable [Fintype S] [Fintype I]
variable {p:Nat.Primes} {w:FinEmb K p}
set_option maxHeartbeats 670000 in
private lemma sandwich (R:Rail S m) (h e:ℕ) (A:S→Matrix I I K)
   (ok:TinMat w (bundle A)) (s t:S×I) :
   Pas.clip w e ((lay I K (R.decode h)*bundle A*lay I K R.encode) s t) =
    R.conjugate h (fun u=>Pas.clip w e (A u s.2 t.2)) s.1 t.1:=by
 have cool (u):A u s.2 t.2∈tin w:=by
   simpa [bundle_apply] using ok (u,s.2) (u,t.2)
 rw [Matrix.mul_apply,Fintype.sum_prod_type]
 simp only [lay,strand_mul_bundle,strand_apply,mul_ite,mul_zero,Finset.sum_ite_eq',
   Finset.mem_univ,ite_true,icast_apply]
 rw [clip_sum,conjugate,Matrix.mul_apply]
 · apply Finset.sum_congr rfl
   intro u _
   rw [Matrix.mul_diagonal,icast_apply,icast_apply,
    Pas.clip_mul e (mul_mem (intCast_mem ..) (cool u)) (intCast_mem ..),
    Pas.clip_mul e (intCast_mem ..) (cool u),clip_intCast,clip_intCast]
 · exact fun u=>mul_mem (mul_mem (intCast_mem ..) (cool u)) (intCast_mem ..)
set_option maxHeartbeats 850000 in
lemma blackout68 [f:Fintype (S×I)] (R:Rail S m) {h} (hf:R.Fits h)
   {k r} (aff:R.Affine k) (per:R.Periodic k r p)
   (A:S→Matrix I I K) (ok:TinMat w (bundle A))
   (link: ∀ s t,r s=r t→A s=A t)
   (e:ℕ) {c d:S→Bool}
   (low: ∀ i j,c i=true→d j=true →
     (R.index j).val+p.val*e≤(R.index i).val) :
   clipMat w e
     (lay I K (mask c) *
      (lay I K (R.decode h)*bundle A*lay I K R.encode*lay I K (mask d))) =
     clipMat w e 0:=by
 obtain rfl:f=instFintypeProd _ _:=Subsingleton.elim ..
 ext s t
 rw [lay_mask,lay_mask,clipMat_apply,diagonal_mul,mul_diagonal,clipMat_zero,Matrix.zero_apply]
 split
 · split
   · rename_i a b
     rw [mul_one,one_mul,sandwich _ _ _ _ ok]
     have fac:Function.FactorsThrough A r:=fun {_ _}=>link _ _
     obtain ⟨g,recur,eq⟩:=per s.1
     let B:=Function.extend r A 0
     refine R.conjugate_periodic hf aff p.prop (tint_pow w e)
      (g:=fun z=>Pas.clip w e ((B (g z)) s.2 t.2))
      (fun z=>by rw [recur]) ?_ (low _ _ a b)
     intro i
     rw [← eq]
     simp [B,fac.extend_apply]
   · simp [clip_zero]
 · simp [clip_zero]
end Prism.Rail
namespace Prism.Rotor
set_option synthInstance.maxSize 2048 in
def Periodic {S:NSA.Obj.{0}} {m} (D:Rotor S m) (p:HPrime)
  (r:Shift S):Prop:=
 (zw (zu (zu (zu (zu (zu Prog.empty (fun q=>Type) S) (fun q=>ℕ) m) (fun q=>Prism.Badge q.1.2 q.2) D) (fun q=>q.1.1.2→ℤ) r) (fun q=>Nat.Primes) p) (fun q=>Prism.Rail.Periodic (Prism.Badge.rail q.1.1.2) (Prism.Badge.k q.1.1.2) q.1.2 q.2))
end Prism.Rotor
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
namespace OAI.NumberTheory
-- Matrix part of OAI.NumberTheory.RankCircuits.Torque.Shade.Pair
section
noncomputable section
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Pin27 Filter
namespace Prism.Rotor
private lemma reindex {S:Type} {m:ℕ} (R:Rail S m) {r} (hr:R.strip.Free r) :
   ∃ σ:Equiv.Perm S,∀ s,R.index (σ s)=R.pos r s:=by
 refine ⟨⟨fun s=>R.strip.put s ((twinEquiv _).symm (R.pos r s)),
    fun s=>R.strip.put s ((r s).pos.symm (R.index s)),?_,?_⟩,?_⟩
 · intro s
   simp [hr _ _,Rail.pos]
 · intro s
   simp [R.pos_put hr,Rail.index]
 · simp
variable {S:NSA.Obj.{0}} {m:NSA.fixed ℕ} {D:Rotor S m} {r:Orders S}
variable {j:Stage} {s:Sample→Type} {M:Sample→ℕ}
variable {Y:∀i,Badge (s i) (M i)} {R:∀i,s i→Route}
set_option maxHeartbeats 880000 in
lemma posRep68 (a:Rep j S s) (b:Rep j m M) (c:Rep j D Y) (d:Rep j r R):
  Rep j (D.pos r) (fun i=>(Y i).rail.pos (R i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (gearRep68 a b c) d)
set_option maxHeartbeats 940000 in
lemma freeRep68 (a:Rep j S s) (b:Rep j m M) (c:Rep j D Y) (d:Rep j r R):
  Tr j (hpFree D.strip r) (fun i=>(Y i).rail.strip.Free (R i)):=by
 have u:Rep j (Pages m) (fun i=>Twin (M i)):=
  rep_prod (rep_std _ Bool) (rep_hfin b)
 have v:Rep j D.strip (fun i=>(Y i).rail.strip):=
  rep_read _ _ _ _ _ _ _ (gearRep68 a b c)
 exact tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ (fun _=>Type) _ _ _ _ _ (model₂ a u) (rep_std _ Route)) v) d)
-- Transfer of rotation as in Pas.hrotate in B010
private lemma rotRep68 {I:NSA.Obj.{0}} {L:Sample→Type} {σ:HPerm S} {Z:∀i,Equiv.Perm (s i)}
  {f:Arr S I} {F:∀i,s i→L i}
  (a:Rep j S s) (b:Rep j I L) (c:Rep j σ Z) (d:Rep j f F):
  Rep j (hrotate σ f) (fun i x=>F i (Z i x)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (model₂ a b) c) d)
set_option maxHeartbeats 960000 in
private lemma rotateIndex68 (hr:hpFree D.strip r):
   ∃σ:HPerm S,hrotate σ D.index=D.pos r:=by
 obtain ⟨j,s,M,a,b⟩:=pair_rep_hy S m
 obtain ⟨u,Y,c⟩:=(deckRep68 a b).exists_rep D
 obtain ⟨v,R,d⟩:=(rep_arr (a.reidx u) (rep_std _ Route)).exists_rep r
 have a:=(a.reidx u).reidx v
 have b:=(b.reidx u).reidx v
 have c:=c.reidx v
 have t:=rep_hfin (pm (rep_std _ (2:ℕ)) b)
 have h:=indRep68 a b c
 have g:=posRep68 a b c d
 refine (tr_ex _ _ (fun σ:HPerm S=>hrotate σ D.index=D.pos r)
   (fun i (σ:Equiv.Perm (s (u (v i))))=>(fun x=>(Y (v i)).rail.index (σ x))=(Y (v i)).rail.pos (R i))
   (rep_equiv a a) ?_).mpr ?_
 · intro σ q Z e
   exact (rotRep68 (a.reidx q) (t.reidx q) e (h.reidx q)).eq_iff (g.reidx q)
 · filter_upwards [(freeRep68 a b c d).mp hr] with i g
   obtain ⟨σ,e⟩:=reindex _ g
   exact ⟨σ,funext e⟩
variable [HIdx S]
set_option maxHeartbeats 750000 in
lemma rotate (hr:hpFree D.strip r) :
  ∃ σ:HPerm S,Pas.Fits (zRot σ) (D.paint (natural _)) (D.paint r):=by
 obtain ⟨σ,e⟩:=rotateIndex68 hr
 have h:=fits_hrotate σ D.index
 rw [e] at h
 refine ⟨σ,?_⟩
 rw [paint,paint,D.pos_natural]
 exact h.map D.brush
end Prism.Rotor
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
section
noncomputable section
namespace RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF Assembly Pas
namespace Assembly.Cab
variable [PlaceAPI]
variable {z:Archive}
structure Voice (F:Cab z) where
 q:HParam
 ns:NS q
 w:DeckDriver z
 convoy:Convoy w
namespace Voice
variable {F:Cab z} (V:Voice F) {s:Slot} {p:HPrime}
def tag (j:(NSA.fixed ℤ)):Voice F:=⟨V.q,V.ns,_,V.convoy.retag j⟩
set_option maxHeartbeats 600000 in
lemma untag (j):(V.tag (-j)).tag j=V:=by
 have e:∀ (q:HParam) (n:NS q) (w w':DeckDriver z) (u:Convoy w) (v:Convoy w'),
   w=w'→(Voice.mk q n w u:Voice F)=Voice.mk q n w' v:=by
  intro q n w w' u v h
  subst w';rfl
 rcases V with ⟨q,n,w,c⟩
 refine e _ _ _ _ _ _ ?_
 funext p X K
 change w _ _ ((K.retag j).retag (-j))=w _ _ K
 rw [← Deck.retag_add,add_neg_cancel,Deck.retag_zero]
def launch (d:Landing z s p .canon):(z.main.Y s p .canon).Flag:=
 V.w _ _ d.deck•z.main.dyHome s p .canon (F.lamp s V.q)
def reach {e} (h:Hold z s p e):(z.main.vault s p e).Flag:=
 V.w _ _ h.deck•z.main.engrave s p e (F.lamp s V.q)
lemma reach_eq {e} (h:Hold z s p e) :
  (z.main.vl_surjective s p e).push (V.launch h.landing)=V.reach h:=
 (V.convoy.across (h.landing.link_vl e)).push _ _
lemma box (d:Landing z s p .canon):(V.launch d).box amplitude:=by
 rw [launch]
 unfold Station.dyHome Curve.Bundle.dy
 rw [dite_eq_left (show p∈z.main.roof.primes from d.prime)]
 exact ((F.lamp_box s V.ns).map _).move _
variable {e:(NSA.fixed ℕ)} (h:Hold z s p e)
lemma box_reach:(V.reach h).box amplitude:=by
 rw [← V.reach_eq]
 exact (V.box _).map (z.main.vl_surjective s p e).cutMap
omit [PlaceAPI] in
lemma circle_link (x):h.deck.Link h.deck (h.vaulted.room.circle x):=by
 have r:h.landing.deck.Link h.deck (z.main.vl s p e):=h.landing.link_vl e
 refine r.cancel (z.main.vl_surjective s p e) ?_
 rw [h.vaulted.room.through]
 exact r.comp (h.landing.link_rad x)
lemma ignited:h.vaulted.room.ignited (V.launch h.landing):=by
 rw [Station.Room.ignited,V.reach_eq,reach]
 refine (h.vaulted.room.fired
  (F.lamp_stable h.vaulted.good V.ns)).smul _ ?_
 exact fun x=>(V.convoy.across (circle_link h x)).eq
variable {L T H:Slot} {k:(NSA.fixed ℕ)} (a:Arrival z L T H p k) (hp:InPacket p)
def low (a:Arrival z L T H p k) (hp:InPacket p):=
 a.lowEpi.push (V.launch (a.lowLand hp))
def high (a:Arrival z L T H p k) (hp:InPacket p):=
 a.highEpi.push (V.launch (a.highLand hp))
lemma box_low:(V.low a hp).box amplitude:=(V.box _).map a.lowEpi.cutMap
lemma box_high:(V.high a hp).box amplitude:=(V.box _).map a.highEpi.cutMap
private lemma bx68 (s:Slot):(F.lamp s V.q).box (Q 1200):=by
 have f:amplitude ≤ Q 1200:=Q_strictMono.monotone (by decide:1100≤1200)
 exact (F.lamp_box s V.ns).mono f
set_option maxHeartbeats 950000 in
lemma cross (s:Signal (F.ret V.q) H p) :
   Mist (z.main.G.res gS.v) (V.low a hp) ((V.tag k).high a hp):=by
 obtain ⟨M,l,h⟩:=a.cone hp
 unfold low high launch
 dsimp only [tag]
 rw [(V.convoy.across l).push,(V.convoy.across h).push,a.lowPush,a.highPush]
 have q:Q 1300 ≤ gS.v:=(B35.far (QS_cmp 1300).2
   (Scale.lt_def.mp (QS_strictMono (by decide:1300<1000000))) gS.v_pos).le
 refine Mist.smul (V.w _ _ M) ?_
 refine Mist.of_d₁ q ((B35.selfMod gS).mono (gS_G z)) ?_ ?_ ?_
 · exact ⟨gS_G z,a.unit_lens,(V.bx68 L).map a.lo⟩
 · exact ⟨gS_G z,a.unit_lens,(V.bx68 H).map a.hi⟩
 · have e:=s.nd₁ (F.dawn_ret V.ns) a
   unfold OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq at e
   rw [sub_zero] at e
   exact e
end Voice
end Assembly.Cab
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Aero
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis ScoreSector Bose Device
open scoped Classical
abbrev baseDev {S X A:Type} (L:Layout S X) (f:X→A) :
  Device S A where
 X:= X
 loc:= L
 w:= fun _=>0
 isScore:= .const _ _
 val:= f
structure Market (S K:Type) [Field K] where
 v:AbsoluteValue K ℝ
 na:Bool
 k:ℝ
 q:QPrice S v na k
 worth:Device S K→EReal
 base {X} [Finite X] (L:Layout S X) (f) :
  worth (baseDev L f)=embedBot (q.val L f)
 prod (D E):worth (D.prod E)=worth D+worth E
 bonus (D c):worth (D.bonus c)=worth D+c
 iso {D E} (e:D.X ≃ E.X) (h:D.loc.Local E.loc e)
  (hv: ∀ x,D.val x=E.val (e x))
  (hw: ∀ x,D.w x=E.w (e x)) :
  worth D=worth E
 kernel {A X Y} [AddCommMonoid A] [Module K A] [Fintype X] [Fintype Y]
  {L:Layout S X} {M:Layout S Y} {f:X→A} {g:Y→A}
  (G:X×Y→K) (hp:(L.prod M).Pure G)
  (hc: ∀ x,ColumnBound v na 1 (fun y=>G (x,y)))
  (hg: ∀ y,g y = ∑ x,G (x,y)•f x)
  (R:Reader S K A) :
  worth (read R (baseDev M g))≤worth (read R (baseDev L f))
variable {S K A:Type} [Field K] (P:Market S K)
structure Floor (P:Market S K) (A:Type) [AddCommMonoid A] [Module K A] where
 carrier:Type 1
 [order:PartialOrder carrier]
 mint:Device S A→carrier
 run:Reader S K A→carrier→EReal
 onto:Function.Surjective mint
 formula (R D):run R (mint D)=P.worth (read R D)
 le {x y}:x≤y ↔ ∀ R,run R x≤ run R y
def venue (P:Market S K) (A:Type) [AddCommMonoid A] [Module K A]:Floor P A:= {
 carrier:= Set.range fun D:Device S A=>fun R=>P.worth (read R D)
 mint D:= ⟨_,D,rfl⟩
 run R x:= x.1 R
 onto:= by rintro ⟨_,D,rfl⟩; exact ⟨_,rfl⟩
 formula _ _:= rfl
 le:= Iff.rfl
}
def Asset (P:Market S K) (A:Type) [AddCommMonoid A] [Module K A]:Type 1 :=
 (venue P A).carrier
section
variable [AddCommMonoid A] [Module K A]
instance:PartialOrder (Asset P A):= (venue P A).order
def run {P:Market S K} (R:Reader S K A) (x:Asset P A):EReal :=
 (venue P A).run R x
def mint (D:Device S A):Asset P A :=
 (venue P A).mint D
@[simp] lemma run_mint (R:Reader S K A) (D) :
 run R (mint P D)=P.worth (read R D):= (venue P A).formula R D
lemma mint_surj:Function.Surjective (mint P (A:= A)):= (venue P A).onto
variable {P}
lemma mint_ind {motive:Asset P A→Prop} (x:Asset P A)
  (mint: ∀ D,motive (mint P D)):motive x:= by
 obtain ⟨D,rfl⟩:= mint_surj P x
 exact mint D
def Asset.dev (x:Asset P A):= (mint_surj P x).choose
@[simp] lemma mint_dev (x:Asset P A):mint P x.dev=x:= (mint_surj P x).choose_spec
lemma asset_ext {x y:Asset P A} (h: ∀ R,run R x=run R y):x=y :=
 le_antisymm ((venue P A).le.mpr fun r=>(h r).le) ((venue P A).le.mpr fun r=>(h r).ge)
lemma asset_le {x y:Asset P A} (h: ∀ R,run R x≤ run R y):x≤y:= (venue P A).le.mpr h
lemma run_le_run (R:Reader S K A) {x y:Asset P A} (h:x≤y) :
 run R x≤ run R y:= (venue P A).le.mp h R
lemma mint_eq {D E:Device S A} (e:D.X ≃ E.X)
   (hl:D.loc.Local E.loc e)
   (hv: ∀ x,D.val x=E.val (e x))
   (hw: ∀ x,D.w x=E.w (e x)):mint P D=mint P E:= by
 apply asset_ext
 intro R
 rw [run_mint,run_mint]
 refine P.iso (.prodCongr (.refl _) e) (fun s _ _ h=>⟨h.1,hl s h.2⟩) ?_ ?_
 · simp [hv]
 · simp [hw]
def charge (L:A →ₗ[K] K):Asset P A →o EReal :=
 ⟨run (Device.pure L),fun _ _=>run_le_run _⟩
lemma charge_mint (L:A →ₗ[K] K) (D) :
  charge L (mint P D)=P.worth (D.map L):= by
 change run (Device.pure L) (mint P D)=_
 rw [run_mint]
 exact P.iso (.punitProd D.X) (fun _ _ _ h=>h.2) (fun _=>rfl)
  (fun _=>zero_add _)
end
variable [CommSemiring A] [Algebra K A]
private lemma mint_comm (D E:Device S A) :
  mint P (D.prod E)=mint P (E.prod D) :=
 mint_eq (.prodComm ..) (fun _ _ _ h=>⟨h.2,h.1⟩)
  (fun _=>mul_comm ..) (fun _=>add_comm ..)
lemma run_extend (R:Reader S K A) (D E) :
  run R (mint P (D.prod E))=run (extend R D) (mint P E):= by
 rw [run_mint,run_mint]
 exact P.iso (Equiv.prodAssoc ..).symm
  (fun _ _ _ h=>⟨⟨h.1,h.2.1⟩,h.2.2⟩)
  (fun _=>rfl) (fun _=>(add_assoc ..).symm)
private lemma mint_congr {D E D' E':Device S A}
  (h:mint P D=mint P D') (g:mint P E=mint P E') :
  mint P (D.prod E)=mint P (D'.prod E'):= by
 apply asset_ext
 intro R
 rw [run_extend,g,← run_extend,mint_comm _ D,mint_comm _ D',
  run_extend,run_extend,h]
instance:Zero (Asset P A):= ⟨mint P (Device.pure 1)⟩
instance:Add (Asset P A):= ⟨fun x y=>mint P (x.dev.prod y.dev)⟩
@[simp] lemma mint_zero:mint P (Device.pure (1:A))=0:= rfl
@[simp] lemma mint_prod (D E:Device S A) :
  mint P (D.prod E)=mint P D+mint P E :=
 (mint_congr P (mint_dev _) (mint_dev _)).symm
instance:AddCommMonoid (Asset P A):= {
  nsmul:= nsmulRec
  zero_add x:= by
    induction x using mint_ind with | mint D =>
    rw [← mint_zero,← mint_prod]
    exact mint_eq (.punitProd _) (fun _ _ _ h=>h.2)
      (fun _=>one_mul _) (fun _=>zero_add _)
, add_zero x:= by
    induction x using mint_ind with | mint D =>
    rw [← mint_zero,← mint_prod]
    exact mint_eq (.prodPUnit _) (fun _ _ _ h=>h.1)
      (fun _=>mul_one _) (fun _=>add_zero _)
, add_comm x y:= by
    obtain ⟨D,rfl⟩:= mint_surj P x
    obtain ⟨E,rfl⟩:= mint_surj P y
    simpa using mint_comm P D E
, add_assoc x y z:= by
    obtain ⟨D,rfl⟩:= mint_surj P x
    obtain ⟨E,rfl⟩:= mint_surj P y
    obtain ⟨F,rfl⟩:= mint_surj P z
    simp only [← mint_prod]
    exact mint_eq (.prodAssoc ..) (fun _ _ _ h=>⟨h.1.1,h.1.2,h.2⟩)
      (fun _=>mul_assoc ..) (fun _=>add_assoc ..) }
lemma run_mint_add (R:Reader S K A) (D) (x:Asset P A) :
  run R (mint P D+x)=run (extend R D) x:= by
 obtain ⟨E,rfl⟩:= mint_surj P x
 rw [← mint_prod,run_extend]
instance:IsOrderedAddMonoid (Asset P A):= by
 constructor
 intro x y h z
 obtain ⟨D,rfl⟩:= mint_surj P z
 apply asset_le
 intro R
 rw [add_comm x,add_comm y,run_mint_add,run_mint_add]
 exact run_le_run _ h
 intro x y h z
 obtain ⟨D,rfl⟩:= mint_surj P z
 apply asset_le
 intro R
 rw [run_mint_add,run_mint_add]
 exact run_le_run _ h
@[simp] lemma mint_pi {I:Type} [Fintype I] (D:I→Device S A) :
   mint P (Device.pi D) = ∑ i,mint P (D i):= by
 rcases isEmpty_or_nonempty I with h|⟨⟨i⟩⟩
 · rw [Finset.univ_eq_empty,Finset.sum_empty,← mint_zero]
   exact mint_eq (Equiv.ofUnique ..) (fun _ _ _ _=>trivial) (by simp) (by simp)
 rw [Fintype.sum_eq_add_sum_subtype_ne _ i,← mint_pi (fun j:{j // j≠i} => D j),
   ← mint_prod]
 exact mint_eq (.piSplitAt i (fun j=>(D j).X)) (fun _ _ _ h=>⟨h i,fun j=>h j⟩)
   (fun _=>Fintype.prod_eq_mul_prod_subtype_ne _ i)
   (fun _=>Fintype.sum_eq_add_sum_subtype_ne _ i)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x:= i) (fun h=>h rfl)
variable {P}
def coin:ℝ →+ Asset P A where
 toFun c:= mint P ((Device.pure 1).bonus c)
 map_zero':= by
  rw [← mint_zero]
  exact mint_eq (.refl _) (fun _ _ _ h=>h) (fun _=>rfl) (fun _=>add_zero _)
 map_add' c d:= by
  rw [← mint_prod]
  exact mint_eq (Equiv.prodPUnit _).symm (fun _ _ _ _=>⟨trivial,trivial⟩)
   (fun _=>(one_mul _).symm) (by simp)
lemma mint_bonus (D:Device S A) (c) :
  mint P (D.bonus c)=mint P D+coin c:= by
 change _=_+mint P _
 rw [← mint_prod]
 exact mint_eq (Equiv.prodPUnit _).symm (fun _ _ _ h=>⟨h,trivial⟩)
  (fun _=>(mul_one _).symm) (fun _=>congrArg (_ + ·) (zero_add _).symm)
@[simp] lemma run_coin (R:Reader S K A) (x:Asset P A) (c) :
  run R (x+coin c)=run R x+c:= by
 obtain ⟨D,rfl⟩:= mint_surj P x
 rw [← mint_bonus,run_mint,run_mint,← P.bonus]
 exact P.iso (.refl _) (fun _ _ _ h=>h) (fun _=>rfl) (fun _=>(add_assoc ..).symm)
@[simp] lemma charge_coin (L:A →ₗ[K] K) (x:Asset P A) (c) :
  charge L (x+coin c)=charge L x+c :=
 run_coin ..
lemma coin_mono:Monotone (coin (P:= P) (A:= A)):= by
 intro c d h
 apply asset_le
 intro R
 rw [← zero_add (coin c),← zero_add (coin d),run_coin,run_coin]
 exact add_le_add le_rfl (EReal.coe_le_coe h)
lemma coin_move {x y:Asset P A} (c:ℝ) :
   x+coin c≤y↔x≤y+coin (-c):= by
 constructor
 · intro h
   simpa [add_assoc,← map_add] using add_le_add_left h (coin (-c))
 intro h
 simpa [add_assoc,← map_add] using add_le_add_left h (coin c)
lemma coin_cancel {x y:Asset P A} (c:ℝ) :
 x+coin c≤y+coin c↔x≤y:= by rw [coin_move]; simp [add_assoc,← map_add]
end OAI.NumberTheory.RankCircuits.Aero
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
-- Selected terms adapted from Yao Xu, cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
namespace OAI.NumberTheory
-- Matrix part of OAI.NumberTheory.RankCircuits.Torque.Shade.Pair
section
noncomputable section
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Pin27 Filter
namespace Prism.Rotor
variable {S:NSA.Obj.{0}} {m:NSA.fixed ℕ} {D:Rotor S m} {r:Orders S}
variable {j:Stage} {s:Sample→Type} {M:Sample→ℕ}
variable {Y:∀i,Badge (s i) (M i)} {R:∀i,s i→Route}
variable {n:Sample→ℕ} {p:Sample→ℕ}
private lemma trOrdered68 {f:Paint S} {F:∀i,s i→ℝ}
  (a:Rep j S s) (b:Rep j m M) (c:Rep j D Y) (d:Rep j r R) (e:Rep j f F):
  Tr j (D.ordered r f) (fun i=>(Y i).rail.Ordered (R i) (F i)):=
 tr_readProp _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (gearRep68 a b c) d) e)
private lemma entry68 {A:zMat S} {U:∀i,Matrix (s i) (s i) ℤ}
  {x y:S} {X Y:∀i,s i} (a:Rep j S s) (b:Rep j A U) (c:Rep j x X) (d:Rep j y Y):
  Rep j (A x y) (fun i=>U i (X i) (Y i)):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ _ _ _ _ _ _ (model₂ a a) b) c) d)
set_option maxHeartbeats 960000 in
private lemma support68 {A:zMat S} {U:∀i,Matrix (s i) (s i) ℤ}
  {f g:Paint S} {F G:∀i,s i→ℝ} (a:Rep j S s) (b:Rep j A U) (c:Rep j f F) (d:Rep j g G):
  Tr j (∀i k,A i k≠0→f k≤g i) (fun u=>∀i k,U u i k≠0→F u k≤G u i):=by
 refine tr_all _ _ _ (fun u i=>∀k,U u i k≠0→F u k≤G u i) a ?_
 intro i v I e
 refine tr_all _ _ _ (fun u k=>U (v u) (I u) k≠0→F (v u) k≤G (v u) (I u)) (a.reidx v) ?_
 intro k w K l
 have a:=(a.reidx v).reidx w
 have e:=e.reidx w
 have q:=entry68 a ((b.reidx v).reidx w) e l
 exact tr_arrow _ _ _ _ (tr_not _ _ (q.eq_iff (rep_std _ (0:ℤ))))
  (ple (rep_ieval a (rep_std _ ℝ) ((c.reidx v).reidx w) l)
    (rep_ieval a (rep_std _ ℝ) ((d.reidx v).reidx w) e))
set_option maxHeartbeats 960000 in
private lemma lower68 {A:zMat S} {U:∀i,Matrix (s i) (s i) ℤ}
  (a:Rep j S s) (b:Rep j m M) (c:Rep j D Y) (d:Rep j r R) (e:Rep j A U):
  Tr j (∀ f,D.ordered r f → ∀i k,A i k≠0→f k≤f i)
   (fun u=>∀ f:s u→ℝ,(Y u).rail.Ordered (R u) f → ∀i k,U u i k≠0→f k≤f i):=by
 refine tr_all _ _ _ (fun u (f:s u→ℝ)=>(Y u).rail.Ordered (R u) f →
  ∀i k,U u i k≠0→f k≤f i) (rep_arr a (rep_std _ ℝ)) ?_
 intro f v F h
 exact tr_arrow _ _ _ _ (trOrdered68 (a.reidx v) (b.reidx v) (c.reidx v) (d.reidx v) h)
  (support68 (a.reidx v) (e.reidx v) h h)
set_option maxHeartbeats 980000 in
private lemma brush68 (a:Rep j S s) (b:Rep j m M) (c:Rep j D Y)
  (w:Rep j (ScaleSeq.QN 400000) n):
  Rep j D.brush (fun i=>spoke (m:=M i) (n i) (Y i).θ):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _
  (models_push _ (fun _=>Type) _ _ _ _ _ (model₂ b w) a) c)
private lemma tilt68 (a:Rep j S s) (b:Rep j m M) (c:Rep j D Y):
  Rep j D.θ (fun i=>(Y i).θ):=
 rep_read _ _ _ _ _ _ _ (gearRep68 a b c)
-- Matrix multiplication and index witnesses from Pas in B010
variable [HIdx S] {f:∀i,Fintype (s i)} {d:∀i,DecidableEq (s i)}
private lemma indices68 (a:Rep j S s):
  ∃ (r:Reidx j) (u:∀i,Fintype (s (r i))) (v:∀i,DecidableEq (s (r i))),
  Rep r.stage (idxFin (I:=S)) u∧Rep r.stage (idxDec (I:=S)) v:=by
 obtain ⟨r,_,u⟩:=(rep_FintObj a).exists_rep (idxFin (I:=S))
 obtain ⟨q,_,v⟩:=(rep_DecEqObj (a.reidx r)).exists_rep (idxDec (I:=S))
 exact ⟨r.comp q,_,_,u.reidx q,v⟩
private lemma multiply68 {P Q:zMat S} {M N:∀i,Matrix (s i) (s i) ℤ} (a:Rep j S s) (u:Rep j (idxFin (I:=S)) f)
  (v:Rep j (idxDec (I:=S)) d) (p:Rep j P M) (q:Rep j Q N):
  Rep j (P*Q) (fun i=> letI:=f i;M i*N i):=
 rep_read _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ (models_push _ _ _ _ _ _ _ models_empty a) a) a) u) v) p) q)
variable {t:NSA.fixed ℝ}
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 1650000 in
private lemma factorRep68 (v:D.Valid t) (w:D.Sized) (hr:hpFree D.strip r)
   (a:Rep j S s) (b:Rep j m M) (c:Rep j D Y) (d':Rep j r R)
   (u:Rep j (idxFin (I:=S)) f) (e:Rep j (idxDec (I:=S)) d)
   (pw:Rep j pencilWidthN p) (l:Rep j (ScaleSeq.QN 400000) n):
   ∃ U N B:zMat S,
     D.encode*U=N∧N*B=D.decode*D.encode ∧
     (∀ i k,U i k≠0→D.paint r k ≤ icomp D.brush D.index i) ∧
     (∀ f,D.ordered r f → ∀ i k,N i k≠0→f k≤f i):=by
 let q (i:Sample) (U N B:Matrix (s i) (s i) ℤ):Prop:=
   letI:=f i
   (Y i).rail.encode*U=N ∧ N*B=(Y i).rail.decode (p i*p i)*(Y i).rail.encode ∧
   (∀ x y,U x y≠0→spoke (n i) (Y i).θ ((Y i).rail.pos (R i) y)≤
     spoke (n i) (Y i).θ ((Y i).rail.index x)) ∧
   (∀ g:s i→ℝ,(Y i).rail.Ordered (R i) g → ∀ x y,N x y ≠ 0 → g y ≤ g x)
 have mat:Rep j (zMat S) (fun i=>Matrix (s i) (s i) ℤ):=
   rep_readType (Σ _:(Σ _:Unit,Type),Type) (fun q=>Matrix q.1.2 q.2 ℤ) (env₂ S S) _ (model₂ a a)
 refine (tr_ex _ _ _ (fun i U=>∃N B,q i U N B) mat ?_).mpr ?_
 · intro U x M' h
   refine tr_ex _ _ _ (fun i N=>∃ B,q (x i) (M' i) N B) (mat.reidx x) ?_
   intro N y N' k
   refine tr_ex _ _ _ (fun i B=>q (x (y i)) (M' (y i)) (N' i) B) ((mat.reidx x).reidx y) ?_
   intro B z B' o
   have a:=((a.reidx x).reidx y).reidx z
   have b:=((b.reidx x).reidx y).reidx z
   have c:=((c.reidx x).reidx y).reidx z
   have d':=((d'.reidx x).reidx y).reidx z
   have u:=((u.reidx x).reidx y).reidx z
   have e:=((e.reidx x).reidx y).reidx z
   have h:=(h.reidx y).reidx z
   have k:=k.reidx z
   have enc:=enRep68 a b c
   have dec:=deRep68 a b c (((pw.reidx x).reidx y).reidx z)
   have br:=brush68 a b c (((l.reidx x).reidx y).reidx z)
   have t:=rep_hfin (pm (rep_std _ (2:ℕ)) b)
   have top:=rep_icomp a t (rep_std _ ℝ) br (posRep68 a b c d')
   have bot:=rep_icomp a t (rep_std _ ℝ) br (indRep68 a b c)
   have left:= (multiply68 a u e enc h).eq_iff k
   have right:= (multiply68 a u e k o).eq_iff (multiply68 a u e dec enc)
   have upper:=support68 a h top bot
   have lower:=lower68 a b c d' k
   exact tr_and _ _ _ _ left (tr_and _ _ _ _ right (tr_and _ _ _ _ upper lower))
 · filter_upwards [fitsRep68 v w a b c pw,(freeRep68 a b c d').mp hr,
     (ple (rep_std _ (0:ℝ)) (tilt68 a b c)).mp v.pos.le] with i hi hfree hp
   letI:=f i
   letI:=d i
   obtain ⟨U,N,B,h,h₁,h₂,h₃⟩:=Rail.factor _ hi hfree
   refine ⟨U,N,B,h,h₃.trans (Rail.decode_encode _ hi).symm,?_,?_⟩
   · intro x y ne
     exact spoke_mono (n i) hp (h₁ x y ne)
   · intro g hg x y ne
     exact hg _ _ (h₂ x y ne).1.symm (h₂ x y ne).2
set_option maxHeartbeats 1150000 in
lemma Valid.factor (v:D.Valid t) (w:D.Sized) (hr:hpFree D.strip r) :
  ∃ U N B:zMat S,
   D.encode*U=N∧N*B=weight•1 ∧
   (∀ i j,U i j≠0→D.paint r j≤D.paint (natural _) i) ∧
   (∀ f,D.ordered r f → ∀ i j,N i j≠0→f j≤f i):=by
 obtain ⟨j,s,M,a,b⟩:=pair_rep_hy S m
 obtain ⟨u,Y,c⟩:=(deckRep68 a b).exists_rep D
 obtain ⟨v',R,h⟩:=(rep_arr (a.reidx u) (rep_std _ Route)).exists_rep r
 have a:=(a.reidx u).reidx v'
 have b:=(b.reidx u).reidx v'
 have c:=c.reidx v'
 obtain ⟨q,P,pw⟩:=(rep_std v'.stage ℕ).exists_rep pencilWidthN
 obtain ⟨g,C,l⟩:=(rep_std q.stage ℕ).exists_rep (ScaleSeq.QN 400000)
 obtain ⟨z,F,L,i,e⟩:=indices68 ((a.reidx q).reidx g)
 obtain ⟨U,N,B,h₁,h₂,h₃,h₄⟩:=factorRep68 v w hr
  (((a.reidx q).reidx g).reidx z) (((b.reidx q).reidx g).reidx z)
  (((c.reidx q).reidx g).reidx z) (((h.reidx q).reidx g).reidx z)
  i e ((pw.reidx g).reidx z) (l.reidx z)
 refine ⟨U,N,B,h₁,h₂.trans (v.decode_encode w),?_,h₄⟩
 rw [paint,paint,D.pos_natural]
 exact h₃
end Prism.Rotor
end RankCircuits
end
end
end OAI.NumberTheory
open OAI_S2Pin.NumberTheory.RankCircuits.Growth renaming AlmostEq → pinEq, AlmostLE → pinLe, Much → pinMuch
open OAI.NumberTheory.RankCircuits.Growth renaming Grow → pinGrow
open OAI.NumberTheory.RankCircuits.NSA renaming legal_auto → lA, legal_fun → lF, plot_fun → pF
open OAI.NumberTheory.RankCircuits.NSA.Plot renaming app → pA
namespace OAI.NumberTheory
-- Flag part of OAI.NumberTheory.RankCircuits.Torque.Shade.Pair
section
noncomputable section
namespace RankCircuits
open NSA ScaleSeq Growth Square HX HX.Obj Igneous Freeze Assembly Pas VF Prism
variable {z:Archive} {s:Slot} {p:HPrime} {m:(NSA.fixed ℕ)} {D:Rotor z.Spect m} {t:(NSA.fixed ℝ)}
namespace Ink.Shot
variable (h:Shot z s p)
include h
variable {r:Orders z.Spect}
lemma seat_ramp {u:((Film z s p)).Aut} {A} (e:u.hom=h.deck.helm.seat A):u•(lens z s p (z.main.rampX s))=(lens z s p (z.main.rampX s)):=by
 apply HX.Obj.Flag.Via.fixed
 rw [e]
 exact h.ramp (z.hitch_ok _ _)
set_option maxHeartbeats 1500000 in
lemma seats (v:D.Valid t) (w:D.Sized) (hr:hpFree D.strip r) :
  ∃ (u:((Film z s p)).Aut) (A:zMat z.Spect),u.hom=h.deck.helm.seat A ∧
   u•(lens z s p) (D.sorted z s r)=(lens z s p) (D.plain z s) ∧
   ∀ f,Printable z.main.G f→D.ordered r f →
    u•h.deck.helm.stripe f=h.deck.helm.stripe f:=by
 obtain ⟨U,N,B,e,q,upper,lower⟩:=v.factor w hr
 let u:((Film z s p)).Aut:=⟨_,(h.seated q).1⟩
 refine ⟨u,N,rfl,?_,fun f pf hf =>
  HX.Obj.Flag.Via.fixed (h.deck.covers.stripe_order pf pf (lower f hf))⟩
 let b:=h.deck.helm
 have eq:(h.code v w).hom*b.seat U=u.hom:=by
  exact (h.deck.covers.mul trivial trivial).symm.trans (congrArg b.seat e)
 let a:((Film z s p)).Aut:=⟨b.seat U,Hom.Bijective.of_comp_inner (eq.symm ▸ u.bijective)⟩
 rw [h.plain v w,show u=h.code v w*a from Iso.hom_injective eq.symm,mul_smul,
  h.sorted v,h.sorted v]
 congr 1
 rw [HX.Obj.Flag.smul_eq,Iso.move_add,Iso.move_scale]
 simp only [← HX.Obj.Flag.smul_eq,h.seat_ramp (u:=a) (A:=U) rfl]
 congr 1
 obtain ⟨σ,hσ⟩:=Rotor.rotate hr
 apply HX.Obj.Flag.Via.smul_eq (u:=a)
  (h.deck.covers.stripe_order (v.ink _) (v.ink _) upper) (b.rot σ).injective
 unfold b
 rw [h.deck.covers.rot_hom]
 exact h.deck.covers.stripe_order (v.ink _) (v.ink _) fun _ _ k=>(hσ _ _ k).le
open NSA.Transfer NSA.Transfer.Prog NSA.ShelfModel NSA.Pin27
omit h in
private lemma imat68 {j:Stage} {I:NSA.Obj.{0}} {L:Sample→Type} (s:Rep j I L):
  Rep j (zMat I) (fun i=>Matrix (L i) (L i) ℤ):=
 rep_readType (Σ _:(Σ _:Unit,Type),Type) (fun q=>Matrix q.1.2 q.2 ℤ) (env₂ I I) _ (model₂ s s)
omit h in
set_option maxHeartbeats 1200000 in
lemma mantle_hitch (A:zMat z.Spect):Mantle (z.hitch p A):=by
 obtain ⟨j,_,_,g,c⟩:=pair_rep_hy z.k z.Spect
 obtain ⟨r,_,l⟩:=(rep_std j (Type 0)).exists_rep (Rest z)
 obtain ⟨u,_,b⟩:=(rep_std r.stage Nat.Primes).exists_rep p
 obtain ⟨d,M,m'⟩:=(((imat68 c).reidx r).reidx u).exists_rep A
 have K:=((g.reidx r).reidx u).reidx d
 have C:=((c.reidx r).reidx u).reidx d
 have L:=(l.reidx u).reidx d
 apply (mantleTr68 K C L (b.reidx d) (Rotor.hitchRep68 K C L (b.reidx d) m')).mpr
 refine .of_forall fun i=>?_
 exact ⟨fun _=>icast _ (M i),fun w x y=>finEmb_norm_le_one w ⟨_,integral_icast _ (M i) x y⟩,
  fun _ _ _=>rfl,fun _ _=>rfl⟩
set_option maxHeartbeats 1100000 in
lemma seat_lamp [PlaceAPI] (F:Cab z) {q:HParam} (hq:NS q)
  {u:((Film z s p)).Aut} {A} (e:u.hom=h.deck.helm.seat A) :
  pinMuch (2) ((u•(lens z s p) (F.lamp s q)).nd ((lens z s p) (F.lamp s q))) (1):=by
 let B:=h.hold.boiler F hq
 have m:=Bye.mist (f:=u) B.loft (by rw [e]; exact B.mantle (mantle_hitch A))
 rw [show B.steam=(lens z s p) (F.lamp s q) from h.hold.steam F hq] at m
 exact m.mono (by rw [RTrop.grow,Scale.R.val_one,Scale.R.val_ofNat]; exact Grow.weaken B35.twice)
end Ink.Shot
end RankCircuits
end
end
end OAI.NumberTheory
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
namespace Ray
variable (R:Ray P S) {h:ℝ}
variable [Finite α]
lemma salvage (w:World S p α) [DecidableEq ι] {X:Plane P ι} {x y:α→ι→𝓞 K}
  (mem: ∀ a,Over.ofR P.R ∘ y a∈X)
  {d:ι→P.T} (warp: ∀ i,Pi.single i (d i)∈X)
  (pad: ∀ i,P.overMap w.M.A (d i)∣wave w R.E R.c (fun a=>x a i-y a i)) :
  waves w R.E R.c x∈extend X w.M.A:=by
 let:=Fintype.ofFinite α
 have my:waves w R.E R.c y∈extend X w.M.A:=by
  have e:waves w R.E R.c y = ∑ a,Over.ofL K (R.flare w a) •
     (P.overMap w.M.A ∘ (Over.ofR P.R ∘ y a)):=by
    funext i
    rw [waves,←R.of_wave,overcast,Finset.sum_apply]
    exact Finset.sum_congr rfl (fun a _=>Algebra.smul_def (R.flare w a) (P.overMap w.M.A _))
  rw [e]
  exact sum_mem (fun a _=>Submodule.smul_mem _ _ (extend_of (mem a)))
 choose z e using pad
 have t:waves w R.E R.c x=waves w R.E R.c y +
    ∑ i,z i•(P.overMap w.M.A ∘ Pi.single i (d i)):=by
  funext i
  rw [Pi.add_apply,waves,waves,Finset.sum_apply,Finset.sum_eq_single i]
  · rw [←sub_eq_iff_eq_add',←map_sub,Pi.smul_apply,Function.comp_apply,Pi.single_eq_same,
     smul_eq_mul,mul_comm]
    exact e i
  · intro j _ h; simp [h.symm]
  · simp
 rw [t]
 exact add_mem my (sum_mem (fun i _=>Submodule.smul_mem _ _ (extend_of (warp i))))
end Ray
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real Stage
variable {K:Type} [Field K] {R:Stage K}
namespace Crown
variable {L:ℕ}
structure Prefix (m:ℕ) (g:ℝ) (ϖ:K) (tint:Fin L→K)
  (x p:Fin L→R.A) (y:R.A):Prop where
 track (T:R.Track) (o:R.Point) :
  (∀ i,T.Window 1 (log o.r-log L) (exp (-4*g)) (x i)) →
  (∀ i,T.On 0 (p i)) →
  T.port m o.r (o.e y)
 specialize (h:R.Hue) (cmp: ∀ i,h.Like (x i) (tint i•p i)) :
  ∃ u:Fin L→R.A,(∀ i,Pure L (p i) (u i))∧h.Like y (∑ i,ϖ^i.val•u i)
namespace Prefix
variable {m:ℕ} {g:ℝ} {ϖ:K} {tint:Fin L→K}
lemma of_rows (hm:m≤L) {η:ℝ} (e:4*η*L≤exp (-4*g)) {coeff:Fin L→K}
  (factor: ∀ i,coeff i*tint i^m=ϖ^i.val)
  {x p:Fin L→R.A} {u:Fin L→ℕ→R.A}
  (hu: ∀ i,Row L η (x i) (p i) (u i)) :
  Prefix m g ϖ tint x p (∑ i,coeff i•u i m) where
 track T o hx hp:=by
  simp only [map_sum,map_smul]
  refine Port.sum _ (fun i _=>T.scalar _ _ ?_ _)
  exact (hu i).track T _ _ (hx i) (hp i) m hm o (by rw [sub_add_cancel,sub_self,abs_zero]; exact sub_nonneg.mpr e)
 specialize h cmp:=by
  refine ⟨fun i=>u i 0,fun i=>(hu i).pure,Hue.Like.sum ?_⟩
  intro i _
  simpa only [smul_smul,factor] using
    ((hu i).specialize h _ (cmp i) m hm).smul (coeff i)
variable {x p:Fin L→R.A} {y:R.A}
lemma quiet (c:Prefix m g ϖ tint x p y) (h:R.Hue) (cmp: ∀ i,h.Like (x i) (tint i•p i))
  (hp: ∀ i,h.ink.On (p i)):h.ink.On y:=by
 obtain ⟨u,pu,e⟩:=c.specialize h cmp
 exact e.ink (Port.On.sum (fun i _ =>
  ((pu i).quiet h (hp i)).smul h.ideal.scalar _))
end Prefix
end Crown
namespace Stage.Layers
variable {B:R.Layers} {ϖ:K} {h:R.Hue}
structure Decode (B:R.Layers) (h:R.Hue) (ϖ:K):Prop where
 quiet {x:R.A}:B.port 0 x→h.ink x → ∀ n,B.port n x
 step n x:B.port 0 x →(B.port (n+1) (ϖ•x)↔B.port n x)
namespace Decode
variable {x y:R.A} {n:ℕ}
lemma transfer (d:B.Decode h ϖ) (hx:B.Level n x) (hy:B.Level 0 y)
  (e:h.Like y x):B.Level n y:=by
 have:=hy.sub (hx.lower (Nat.zero_le _))
 have hh:B.Level n (y-x):=fun p=>d.quiet (this p) (e p) n
 simpa only [sub_add_cancel] using hh.add hx
lemma raise (d:B.Decode h ϖ) (hx:B.Level n x) :
  B.Level (n+1) (ϖ•x):=by
 intro o; rw [map_smul]
 exact (d.step n _ (hx.lower (Nat.zero_le _) o)).mpr (hx o)
lemma power (d:B.Decode h ϖ) (k:ℕ) (hx:B.Level n x) :
  B.Level (n+k) (ϖ^k•x):=by
 induction k with
 | zero=>simpa
 | succ k ih=>rw [pow_succ',mul_smul]; exact d.raise ih
lemma unpower (d:B.Decode h ϖ) (hx:B.Level 0 x) (k:ℕ)
  (g:B.Level (n+k) (ϖ^k•x)):B.Level n x:=by
 induction k with
 | zero=>simpa using g
 | succ k ih =>
  rw [pow_succ',mul_smul] at g
  have f:=(d.power k hx).lower (Nat.zero_le _)
  apply ih; intro o
  exact (d.step _ _ (f o)).mp (by rw [← map_smul]; exact g o)
open Crown
variable {L:ℕ} {u p:Fin L→R.A}
lemma recover (d:B.Decode h ϖ) (pure: ∀ i,Pure L (p i) (u i))
  (bits: ∀ i,B.Level 0 (p i))
  (paid:B.Level (L*n) (∑ i,ϖ^i.val•u i)): ∀ i,B.Level n (p i):=by
 induction n with
 | zero=>exact bits
 | succ n ih =>
  have prev:=ih (paid.lower (Nat.mul_le_mul_left L (Nat.le_succ n)))
  intro i
  induction i using WellFoundedLT.induction with
  | ind i rec =>
   have hp j:=(pure j).level B n (prev j)
   have paid':=paid.lower (show L*n+1+i.val≤L*(n+1) by rw [Nat.mul_succ]; omega)
   have other:B.Level (L*n+1+i.val)
      (∑ j∈Finset.univ.erase i,ϖ^j.val•u j):=by
    apply Level.sum
    intro j hj
    rcases lt_or_gt_of_ne (Finset.mem_erase.mp hj).1 with e|e
    · exact (d.power j.val ((pure j).level B _ (rec j e))).lower (by rw [Nat.mul_succ]; omega)
    · exact (d.power j.val (hp j)).lower (by omega)
   apply (pure i).next B n (prev i)
   refine d.unpower ((hp i).lower (Nat.zero_le _)) i.val ?_
   have c:=paid'.sub other
   rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i),add_sub_cancel_right] at c
end Decode
end Stage.Layers
namespace Crown
variable {m L:ℕ} {g:ℝ} {ϖ:K} {tint:Fin L→K}
lemma Prefix.decode {x p:Fin L→R.A} {y b:R.A} (c:Prefix m g ϖ tint x p y)
  {B:R.Layers} {h:R.Hue} (d:B.Decode h ϖ)
  (cmp: ∀ i,h.Like (x i) (tint i•p i))
  (bits: ∀ i,B.Level 0 (p i))
  (e:h.Like y b) {n:ℕ} (hb:B.Level (L*n) b) :
  ∀ i,B.Level n (p i):=by
 obtain ⟨u,pu,t⟩:=c.specialize h cmp
 apply d.recover pu bits
 exact d.transfer hb (Layers.Level.sum (fun i _ =>
  (d.power i.val ((pu i).level B _ (bits i))).lower (Nat.zero_le _))) (t.symm.trans e)
open Encoder Game
def budget (C W:ℝ):=16*C+W+1
theorem code (G:Game K) [G.Live] {C w W:ℝ} (fuel:Fuel (.wide (K:=K)) C)
   (hg:32≤g) (hm:m≤L) (dyadic: ∃ k:ℕ,L=2^k)
   (hW:0≤W)
   (factor: ∀ i:Fin L,∃ c,c*tint i^m=ϖ^i.val ∧
     Zoom.Bound .wide (L*W) c)
   {x p:Fin L→G.Signal} (hx: ∀ i,Width .wide w (x i)) (hp: ∀ i,Width .wide w (p i)) :
   G.Get (g+1) (fun U => ∃ y,
     Width .wide (L*w+budget C W*L*(g+log L)) y ∧
     ∀ v∈U,Prefix m g ϖ tint (fun i=>v.e (x i)) (fun i=>v.e (p i)) (v.e y)):=by
 choose c f hc using factor
 have hl:1≤L:=by obtain ⟨k,rfl⟩:=dyadic; exact Nat.one_le_pow _ _ (by decide)
 have log:=log_nonneg (show 1≤(L:ℝ) by exact_mod_cast hl)
 let t:=8*(g+Real.log L)
 have hL:(1:ℝ)≤L:=by exact_mod_cast hl
 have ht:32≤t:=by unfold t; linarith
 have h4:=log_le_sub_one_of_pos (by norm_num:(0:ℝ) < 4)
 refine Win.weaken ((Win.batch (fun i =>
   make G fuel (hx i) (hp i) ht L dyadic)).map ?_) ?_
 · intro U h
   choose u hu row using h
   refine ⟨∑ i,c i•u i m,Width.sum (fun i _=>(hu i m hm).smul (hc i)) ?_,
     fun v hv => ?_⟩
   · rw [Finset.card_univ,Fintype.card_fin,← log_le_iff_le_exp (by positivity)]
     unfold t budget
     have cg:=mul_nonneg (zero_le_one.trans fuel.big) (show 0≤g+Real.log L by linarith)
     have wh:=mul_nonneg (mul_nonneg (Nat.cast_nonneg L) hW)
      (show 0≤g+Real.log L-1 by linarith)
     linarith only [cg,wh,mul_nonneg (Nat.cast_nonneg L) (show 0≤g by linarith),
      mul_le_mul_of_nonneg_right hL log]
   · simp only [map_sum,map_smul]
     refine Prefix.of_rows hm ?_ f (fun i=>row i v hv)
     rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
      log_mul (by norm_num) (by positivity),log_exp]
     unfold t
     linarith
 · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
   rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
     log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),log_exp]
   unfold t
   linarith
end Crown
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.DES
open Real NumberField Module DeskTheory Sharp Analytic Filter
open Zeta Tally
structure Shelf (D:ℝ) (A:Band):Prop where
 large:10≤D
 lo:D⁻¹≤A.a
 hi:A.b≤D
 gap:D⁻¹≤A.b-A.a
 ratio:A.b≤2*A.a
def refBand:Band:=⟨1,1.5,by nlinarith,by nlinarith⟩
def shift (A:Band) (i:ℝ):=A.scale (exp i)
lemma shift_a (A:Band) (i:ℝ):(shift A i).a=exp i*A.a:=A.a_scale (exp_pos i)
lemma shift_b (A:Band) (i:ℝ):(shift A i).b=exp i*A.b:=A.b_scale (exp_pos i)
lemma shift_comp (A:Band) (i j:ℝ) :
  shift (shift A i) j=shift A (j+i):=by
 unfold shift
 rw [exp_add,A.scale_mul (exp_pos _) (exp_pos _)]
lemma shift_zero (A:Band):shift A 0=A:=by simp [shift]
lemma shift_ell (A:Band) (i:ℝ):(shift A i).ell=A.ell:=A.ell_scale (exp_pos i)
lemma shift_mu (A:Band) (i:ℝ):(shift A i).mu=A.mu/exp i:=A.mu_scale (exp_pos i)
variable {A B:Band} {D M:ℝ}
lemma shelf_ref (h:10≤D):Shelf D refBand:=by
 have i:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10) h
 rw [one_div D] at i
 refine ⟨h,?_,?_,?_,?_⟩ <;> simp only [refBand] <;> linarith
lemma Shelf.mu_lo (h:Shelf D A):D⁻¹^3≤A.mu:=by
 have p:0<D:=by linarith [h.large]
 have u:=A.pos
 have v:=A.pos'
 have q:A.a*A.b≤D^2:=by rw [sq]; exact mul_le_mul (A.lt.le.trans h.hi) h.hi v.le p.le
 calc
  _=D⁻¹/(D^2):=by field_simp
  _≤(A.b-A.a)/(A.a*A.b):=(div_le_div_of_nonneg_left (inv_pos.mpr p).le (mul_pos u v) q).trans (div_le_div_of_nonneg_right h.gap (mul_pos u v).le)
  _=A.mu:=by unfold Band.mu; field_simp
lemma Shelf.mu_hi (h:Shelf D A):A.mu≤D:=by
 have p:0<D:=by linarith [h.large]
 exact (sub_le_self _ (inv_pos.mpr A.pos').le).trans
  ((inv_anti₀ (inv_pos.mpr p) h.lo).trans_eq (inv_inv _))
lemma Shelf.shift_ratio (h:Shelf D A) (i:ℝ) :
  (shift A i).b≤2*(shift A i).a:=by
 rw [shift_a,shift_b]
 nlinarith [h.ratio,exp_pos i]
lemma Shelf.far (h:Shelf D A) (g:Shelf D B) {i j:ℝ} (gap:2*D^2≤j-i) :
   (shift A i).b < (shift B j).a ∧
   exp (-2*(j-i))≤(shift A i).a/(shift B j).b:=by
 have large:=h.large
 have dec:D^2 < exp (j-i):=by nlinarith [add_one_le_exp (j-i)]
 rw [shift_b,shift_b,shift_a,shift_a,
   show exp j=exp (j-i)*exp i from by rw [← exp_add,sub_add_cancel]]
 constructor
 · have p:0<D:=by linarith
   have v:D<exp (j-i)*D⁻¹:=by rw [← div_eq_mul_inv,lt_div_iff₀ p]; simpa [sq] using dec
   rw [mul_right_comm (exp (j-i)) (exp i) B.a, mul_comm (exp (j-i)*B.a)]
   exact mul_lt_mul_of_pos_left (h.hi.trans_lt (v.trans_le
    (mul_le_mul_of_nonneg_left g.lo (exp_pos _).le))) (exp_pos _)
 rw [le_div_iff₀ (mul_pos (mul_pos (exp_pos _) (exp_pos _)) B.pos'),
   neg_mul,exp_neg,two_mul,exp_add,mul_inv]
 have p:0<D:=by linarith
 have e:=exp_pos (j-i)
 have v:D<exp (j-i)*D⁻¹:=by rw [← div_eq_mul_inv,lt_div_iff₀ p]; simpa [sq] using dec
 have r:=g.hi.trans (v.le.trans (mul_le_mul_of_nonneg_left h.lo e.le))
 field_simp
 nlinarith [mul_le_mul_of_nonneg_left r (exp_pos i).le]
def Close (A:Band) (i:ℝ):=
 |A.a-1| ≤ exp (-3*i) ∧ |A.b-1.5| ≤ exp (-3*i)
lemma close_shift {i:ℝ}
  (ha: |A.a-exp i| ≤ exp (-2*i))
  (hb: |A.b-1.5*exp i| ≤ exp (-2*i)) :
  Close (shift A (-i)) i:=by
 rw [Close,shift_a,shift_b,
  show -3*i = -i + -2*i by nlinarith,exp_add,exp_neg]
 have e:=exp_pos i
 have sc (x y:ℝ) (h:|x-y*exp i|≤exp (-2*i)) :
   |(exp i)⁻¹*x-y|≤(exp i)⁻¹*exp (-2*i):=by
  rw [show (exp i)⁻¹*x-y=(exp i)⁻¹*(x-y*exp i) by field_simp,
   abs_mul,abs_of_pos (inv_pos.mpr e)]
  exact mul_le_mul_of_nonneg_left h (inv_pos.mpr e).le
 exact ⟨sc _ _ (by simpa using ha),sc _ _ hb⟩
lemma short_exp {i:ℝ} (h:2≤ i):exp (-3*i)≤1/7:=by
 rw [neg_mul,exp_neg]
 rw [← one_div (exp _)]
 exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (3*i)])
lemma Close.shelf {i:ℝ} (h:Close A i) (hi:2≤ i) (hd:10≤D) :
  Shelf D A:=by
 have r:=one_div_le_one_div_of_le (by norm_num : (0:ℝ)<10) hd
 rw [one_div D] at r
 obtain ⟨a,b⟩:=abs_le.mp (h.1.trans (short_exp hi))
 obtain ⟨c,e⟩:=abs_le.mp (h.2.trans (short_exp hi))
 constructor <;> linarith
open DirSeries
def cut (j:ℝ):Cut:=
 ⟨(through (2*j)).image Prod.fst,(through (2*j)).image Prod.snd⟩
def Cut.rect (c:Cut):Finset PP:=c.ps ×ˢ c.js
lemma cut_yes {q:PP} {j:ℝ} (h:q.y≤2*j):q∈(cut j).rect:=
 Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ (mem_through.mpr h),
  Finset.mem_image_of_mem _ (mem_through.mpr h)⟩
lemma cut_log {j:ℝ} {p} (h:p∈(cut j).ps):log p.val≤2*j:=by
 obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp h
 change PP at q
 change PNT.logp q.p≤_
 exact (le_mul_of_one_le_left (PNT.logp_pos q.p).le (show (1:ℝ)≤q.k by
  exact_mod_cast (show 1≤q.k from q.k_pos))).trans (mem_through.mp hq)
structure Gaps (L:ℝ) (t:Finset ℝ):Prop where
 pos: ∀ i∈t,0 < i
 gap: ∀ i∈insert 0 t,∀ j∈t,i < j→L≤j-i
variable {L:ℝ} {t:Finset ℝ} {m:ℝ→ℕ} {i j:ℝ}
lemma Gaps.no (h:Gaps L t):0∉t:=fun h0=>(h.pos 0 h0).false
lemma Gaps.nn (h:Gaps L t) (hi:i∈insert 0 t):0≤ i:=
 (Finset.mem_insert.mp hi).elim Eq.ge (fun k=>(h.pos i k).le)
lemma Gaps.le (h:Gaps L t) (hi:i∈t):L≤ i:=by
 simpa using h.gap 0 (by simp) i hi (h.pos i hi)
lemma Gaps.next (h:Gaps L t) (hi:i∈insert 0 t)
  (hj:j∈insert 0 t) (lt:i < j):j∈t:=
 (Finset.mem_insert.mp hj).resolve_left ((h.nn hi).trans_lt lt).ne'
lemma Gaps.mono (h:Gaps L t) {l} (le:l≤L):Gaps l t:=
 ⟨h.pos,fun i hi j hj lt=>le.trans (h.gap i hi j hj lt)⟩
def amp (m:ℝ→ℕ) (i:ℝ):=m i/exp (i/2)
def energyFee (t:Finset ℝ) (f:ℝ→ℝ):= ∑ i∈t,f i^2*i
def Dyad (i:ℝ) (n:ℕ):=
 (∃ k:ℕ,n=2^k) ∧
 exp (0.4*i)≤n∧(n:ℝ)≤2*exp (i/2)
structure Stock (M:ℝ) (t:Finset ℝ) (m:ℝ→ℕ):Prop where
 low:0 < m 0
 high: ∀ i∈t,Dyad i (m i)
 limit:(∑ i∈insert 0 t,amp m i)≤M
lemma amp_nn (m:ℝ→ℕ) (i):0≤amp m i:=
 div_nonneg (Nat.cast_nonneg _) (exp_pos _).le
lemma amp_low (m:ℝ→ℕ):amp m 0=m 0:=by simp [amp]
lemma amp_sq (m:ℝ→ℕ) (i):amp m i^2=(m i:ℝ)^2*exp (-i):=by
 rw [amp,div_pow,sq (exp _),← exp_add,add_halves,exp_neg,div_eq_mul_inv]
lemma Dyad.pos {n} (h:Dyad i n):0 < n:=(Nat.cast_pos (α:=ℝ)).mp ((exp_pos _).trans_le h.2.1)
lemma south_nn (n:ℕ) (A:Band):0≤ south n A:=
 mul_nonneg (Nat.cast_nonneg _) A.mu_pos.le
lemma Shelf.south_amp (h:Shelf D A) (m:ℝ→ℕ) (hi:0≤ i) :
  south (m i) (shift A i)≤D*amp m i:=by
 rw [south,shift_mu,amp]
 have hle:=exp_le_exp.mpr (show i/2≤ i by nlinarith)
 rw [← mul_div_assoc,← mul_div_assoc]
 refine (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) A.mu_pos.le) (exp_pos _) hle).trans ?_
 apply div_le_div_of_nonneg_right _ (exp_pos _).le
 rw [mul_comm]
 exact mul_le_mul_of_nonneg_right h.mu_hi (Nat.cast_nonneg _)
lemma Shelf.south_sq (h:Shelf D A) (m:ℝ→ℕ) (i:ℝ) :
   south (m i) (shift A i)≤D*amp m i^2:=by
 rw [south,shift_mu,amp_sq,exp_neg]
 rcases Nat.eq_zero_or_pos (m i) with e|e
 · rw [e]
   nlinarith
 rw [div_eq_mul_inv,← mul_assoc,← mul_assoc]
 apply mul_le_mul_of_nonneg_right _ (inv_pos.mpr (exp_pos _)).le
 rw [mul_comm (m i:ℝ)]
 exact mul_le_mul h.mu_hi (le_self_pow₀ (by exact_mod_cast (show 1 ≤ m i from e)) (by decide))
   (Nat.cast_nonneg _) (by linarith [h.large])
lemma prior_sub:prior t j⊆insert 0 t:=Finset.insert_subset_insert _ (Finset.filter_subset ..)
lemma Gaps.prior_lt (h:Gaps L t) (hj:j∈t) (hi:i∈prior t j):i < j:=by
 rcases Finset.mem_insert.mp hi with e | hi
 · exact e.trans_lt (h.pos j hj)
 exact (Finset.mem_filter.mp hi).2
lemma order_le (stock:Stock M t m) (g:Gaps L t) (hj:j∈t) :
  orderTotal m (prior t j) j≤M*exp (j/2):=by
 have sub:insert j (prior t j)⊆insert 0 t:=
  Finset.insert_subset (Finset.mem_insert_of_mem hj) prior_sub
 have le:=(Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>amp_nn m i)).trans stock.limit
 refine le_trans ?_ (mul_le_mul_of_nonneg_right le (exp_pos (j/2)).le)
 rw [orderTotal,← Finset.sum_insert (show j∉prior t j from fun h=>(g.prior_lt hj h).false),
  Nat.cast_sum]
 rw [Finset.sum_mul]
 refine Finset.sum_le_sum fun i hi => ?_
 have:i≤j:=(Finset.mem_insert.mp hi).elim Eq.le (fun h=>(g.prior_lt hj h).le)
 have:=exp_le_exp.mpr (show i/2≤j/2 by nlinarith)
 exact le_trans (le_of_eq (div_mul_cancel₀ _ (exp_pos (i/2)).ne').symm)
  (mul_le_mul_of_nonneg_left this (amp_nn m i))
def shifted (b:ℝ→Band) (i:ℝ):=shift (b i) i
structure Shapes (D:ℝ) (t:Finset ℝ) (b:ℝ→Band):Prop where
 shelf: ∀ i∈insert 0 t,Shelf D (b i)
 close: ∀ i∈t,Close (b i) i
namespace Shapes
variable {b:ℝ→Band}
lemma ordered (h:Shapes D t b) (g:Gaps (2*D^2) t) :
  Ordered (shifted b) (insert 0 t) where
 ratio i hi:=(h.shelf _ hi).shift_ratio i
 sep i hi j hj lt:=((h.shelf _ hi).far (h.shelf _ hj)
  (g.gap i hi j (g.next hi hj lt) lt)).1
lemma large (h:Shapes D t b):10≤D:=(h.shelf 0 (by simp)).large
lemma span_le (h:Shapes D t b) (g:Gaps L t) (stock:Stock M t m) :
  spanU (shifted b) m t≤D*M:=by
 refine le_trans ?_ (mul_le_mul_of_nonneg_left stock.limit (by nlinarith [h.large]))
 unfold spanU
 rw [Finset.mul_sum]
 exact Finset.sum_le_sum fun i hi=>(h.shelf i hi).south_amp m (g.nn hi)
lemma span_lo (h:Shapes D t b) (stock:Stock M t m) :
  D⁻¹^3≤ spanU (shifted b) m t:=by
 refine le_trans ?_ (Finset.single_le_sum (fun i _=>south_nn (m i) (shifted b i))
  (Finset.mem_insert_self 0 t))
 rw [shifted,shift_zero]
 exact (h.shelf 0 (by simp)).mu_lo.trans (le_mul_of_one_le_left (b 0).mu_pos.le
  (by exact_mod_cast (show 1 ≤ m 0 from stock.low)))
end Shapes
section
variable (K:Type) [Field K] [NumberField K]
private lemma outrun (D M:ℝ) (hd:10≤D) :
  ∀ᶠ j in atTop,M*exp (j/2)*(2*j) <
   D⁻¹^3/d K*(exp j*D⁻¹):=by
 have hd':0 < D:=by nlinarith
 let c:=D⁻¹^3/d K*D⁻¹
 have hc:0 < c:=mul_pos (div_pos (by positivity) (d_pos K)) (inv_pos.mpr hd')
 have tend:Tendsto (fun j=>c*(exp (j/2)/(j/2))) atTop atTop:=by
  have t:=(tendsto_exp_div_pow_atTop 1).comp
   (tendsto_id.atTop_div_const (by norm_num:(0:ℝ)<2))
  simpa only [Function.comp_def,pow_one,id_eq] using t.const_mul_atTop hc
 filter_upwards [tend.eventually (eventually_gt_atTop (4*M)),eventually_gt_atTop 0]
  with j jh pos
 have:M*(2*j) < c*exp (j/2):=by
  rw [← mul_div_assoc,lt_div_iff₀ (by nlinarith)] at jh
  nlinarith
 nlinarith [exp_pos (j/2),show exp j=exp (j/2)*exp (j/2) by rw [← exp_add,add_halves],c]
lemma gearing (D M:ℝ) (hd:10≤D) :
   ∃ l:ℝ,∀ {t m},Gaps l t→Stock M t m →
    ∀ᶠ w in atTop,
     ∀ b:ℝ→Band,Shapes D t b →
     Ordered (shifted b) (insert 0 t) ∧
     ∀ j∈t,Ready K (shifted b) m (prior t j) j (cut j) (rate K (shifted b) m t) w:=by
 obtain ⟨l,hl⟩:=eventually_atTop.1 ((outrun K D M hd).and (eventually_ge_atTop (2*D^2)))
 refine ⟨l,?_⟩
 intro t m g stock
 have wide: ∀ᶠ w in atTop,∀ j∈t,∃ T≤exp w,
    Safe K (radix ((cut j).unram K) (orderTotal m (prior t j) j)) T:=by
   rw [eventually_all_finset]
   intro j hj
   obtain ⟨T,hT⟩:=safe_exists (K:=K) (radix_pos ((cut j).unram K) (orderTotal m (prior t j) j))
   filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop T)] with w hw
   exact ⟨T,hw,hT⟩
 filter_upwards [wide] with w hw b shape
 have ord:=shape.ordered (g.mono (hl l le_rfl).2)
 refine ⟨ord,?_⟩
 intro j hj
 have hj':j∈insert 0 t:=Finset.mem_insert_of_mem hj
 have dpos:=d_pos K
 have rlo:D⁻¹^3/d K≤rate K (shifted b) m t:=
   div_le_div_of_nonneg_right (shape.span_lo stock) dpos.le
 have rp:0<rate K (shifted b) m t:=(div_pos (pow_pos (inv_pos.mpr (by linarith)) _) dpos).trans_le rlo
 refine ⟨ord.subset (Finset.insert_subset hj' prior_sub),fun i=>g.prior_lt hj,
   by nlinarith,?_,hw _ hj⟩
 intro p hp
 rw [shifted,shift_a]
 refine lt_of_le_of_lt ?_ ((hl _ (g.le hj)).1.trans_le ?_)
 · nlinarith [order_le stock g hj,cut_log (Finset.mem_filter.mp hp).1,g.pos _ hj]
 · gcongr
   exact (shape.shelf _ hj').lo
end
end OAI.NumberTheory.RankCircuits.DES
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
open NumberField WPrism
set_option synthInstance.maxSize 2048 in
structure Atlas (k₀:StationField) (p:Nat.Primes) (n:ℕ) (b:ℝ) where
 g:Mesh p
 J:ℤ
 window:b≤rho p J
 P (v:FinEmb k₀.K p):WPrism v J
 fine:g.err≤Real.exp (-n)
 tiny (v):(P v).μ≤Real.exp (-n)
variable {k₀:StationField} {p:Nat.Primes} {n:ℕ} {b:ℝ}
namespace Atlas
variable (A:Atlas k₀ p n b)
set_option synthInstance.maxSize 2048 in
instance [PrismAPI]:Nonempty (Atlas k₀ p n b):=by
 have pos:=Real.exp_pos (-n)
 obtain ⟨g,hg⟩:=Mesh.fine p pos
 obtain ⟨J,hJ⟩:=rho_high p b
 choose P h using fun v:FinEmb k₀.K p=>PrismAPI.fine v J _ pos
 exact ⟨⟨g,J,hJ,P,hg,fun v=>(h v).le⟩⟩
set_option synthInstance.maxSize 2048 in
def k (_A:Atlas k₀ p n b):= ⌈b^2*n/ell p⌉₊
set_option synthInstance.maxSize 2048 in
structure Chip where
 v:FinEmb k₀.K p
 i:A.g.Tile
namespace Chip
variable {A} (c:A.Chip)
set_option synthInstance.maxSize 2048 in
abbrev P:=A.P c.v
set_option synthInstance.maxSize 2048 in
abbrev cell:=A.g.cell c.i
set_option synthInstance.maxSize 2048 in
def beat:=A.g.depth c.P (b/4*n) c.i
set_option synthInstance.maxSize 2048 in
def D:c.P.Pane:=⟨A.k,8*c.beat⟩
set_option synthInstance.maxSize 2048 in
lemma fits:c.cell.b*(2*b*n)≤c.D.d*c.P.μ:=by
 simp only [D,Nat.cast_mul,Nat.cast_ofNat,beat]
 linarith [A.g.depth_fit c.P (b/4*n) c.i]
end Chip
set_option synthInstance.maxSize 2048 in
def scanner (v) {S} (E:Spectrum.Frame S):Scanner A.g (A.P v) S where
 E:=E
 k:=A.k
 d i:=(⟨v,i⟩:A.Chip).D.d
set_option synthInstance.maxSize 2048 in
lemma fits (v) {S} (E:Spectrum.Frame S):(A.scanner v E).Fits (2*b*n):=
 fun i=>(⟨v,i⟩:A.Chip).fits
end Atlas
namespace Params
variable [PrismAPI] (z:Params) {p:HPrime}
set_option synthInstance.maxSize 2048 in
def atlases:=Transfer.Prog.readType ((_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ) (fun ρ=>(p:Nat.Primes)→Atlas (ρ.1.1.2) p (ρ.1.2) (ρ.2)) (Transfer.Prog.push
 ((_:(_:PUnit.{1})×StationField)×ℕ) (fun ρ=>ℝ) (fixed ℝ) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty
 (z.toAmbient.1)) (z.toSettings.9)) (z.toSettings.6))
set_option synthInstance.maxSize 2048 in
def maps:z.atlases:= @Transfer.Prog.read ((_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ) (fun ρ=>(x:Nat.Primes)→Atlas (ρ.1.1.2) x (ρ.1.2) (ρ.2)) (fun
 (ρ:(_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ)=>fun (x11:Nat.Primes) => @Classical.ofNonempty (Atlas (ρ.1.1.2) x11 (ρ.1.2) (ρ.2)) (((fun hpb0 hpb1=>(by
  (
   rename_i qi1
   exact @Atlas.instNonemptyOfPrismAPI hpb0.fst.fst.snd hpb1 hpb0.fst.snd hpb0.snd qi1))): ∀ (ρ:(_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ) (x:Nat.Primes),Nonempty (Atlas (ρ.1.1.2) x (ρ.1.2) (ρ.2))) ρ x11)) (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×ℕ) (fun ρ=>ℝ) (fixed ℝ) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty (z.toAmbient.1)) (z.toSettings.9)) (z.toSettings.6)) (atlases z) (by
  (
   rename_i qi1
   have q19:=fun (q1:ShelfModel.Stage)=>have q17:=(fun (q2:ShelfModel.Sample→StationField) (q3:Rep q1 z.k q2)=>have q8:=(Transfer.Prog.models_push _ (fun ρ=>StationField)
     (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q15:=(fun (q4:ShelfModel.Sample→ℕ) (q5:Rep q1 z.n q4)=>have q9:=(Transfer.Prog.models_push _ (fun ρ=>ℕ)
     (fixed ℕ) _ z.n _ q4 q8 q5 :); have q13:=(fun (q6:ShelfModel.Sample→ℝ) (q7:Rep q1 z.bar q6)=>have q10:=(Transfer.Prog.models_push _ (fun ρ=>ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :);
    have q11:=(Transfer.Prog.rep_readType _ (fun ρ=>(x:Nat.Primes)→Atlas ρ.1.1.2 x ρ.1.2 ρ.2) _ _ q10 :); have q12:=(@Transfer.Prog.fits q1 ((_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ) (fun ρ =>
     (x:Nat.Primes)→Atlas ρ.1.1.2 x ρ.1.2 ρ.2) (fun ρ x=>Classical.ofNonempty) (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×ℕ) (fun ρ=>ℝ) (fixed ℝ) (Transfer.Prog.push
     ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty z.k) z.n) z.bar) (atlases z) (fun i =>
     ⟨⟨⟨PUnit.unit,q2 i⟩,q4 i⟩,q6 i⟩) q10 q11 :); (Transfer.doneBase q1 _ q12 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q13 :) :); (Transfer.dischargeFixed _ _ _ _ _
     (@Transfer.tr_std q1 Type ℕ) q15 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q17 :)
   exact Transfer.doneClose _ _ q19))
set_option synthInstance.maxSize 2048 in
def platesOf (p:HPrime):=Transfer.Prog.readType ((_:(_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×ℕ)×ℝ) (fun ρ=>Atlas (ρ.1.1.1.2) (ρ.1.1.2)
 (ρ.1.2) (ρ.2)) (Transfer.Prog.push ((_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×ℕ) (fun ρ=>ℝ) (fixed ℝ) (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×Nat.Primes) (fun ρ=>ℕ) (fixed ℕ)
 (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty (z.toAmbient.1)) p) (z.toSettings.9))
 (z.toSettings.6))
set_option synthInstance.maxSize 2048 in
def atlas (p:HPrime):z.platesOf p:=Transfer.Prog.read ((_:(ρ:(_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ)×((p:Nat.Primes)→Atlas (ρ.1.1.2) p (ρ.1.2) (ρ.2)))×Nat.Primes)
 (fun ρ=>Atlas (ρ.1.1.1.1.2) (ρ.2) (ρ.1.1.1.2) (ρ.1.1.2)) (fun ρ=>(ρ.1.2) (ρ.2)) (Transfer.Prog.push
 ((ρ:(_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ)×((p:Nat.Primes)→Atlas (ρ.1.1.2) p (ρ.1.2) (ρ.2))) (fun ρ=>Nat.Primes) hPrimes (Transfer.Prog.push
 ((_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ) (fun ρ=>(p:Nat.Primes)→Atlas (ρ.1.1.2) p (ρ.1.2) (ρ.2)) (atlases z) (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×ℕ)
 (fun ρ=>ℝ) (fixed ℝ) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField) (fixed StationField) Transfer.Prog.empty (z.toAmbient.1))
 (z.toSettings.9)) (z.toSettings.6)) (maps z)) p) (platesOf z p) (by
  (
   rename_i qi1 _
   have q36:=fun (q1:ShelfModel.Stage)=>have q34:=(fun (q2:ShelfModel.Sample→StationField) (q3:Rep q1 z.k q2)=>have q8:=(Transfer.Prog.models_push _ (fun ρ=>StationField)
     (fixed StationField) _ z.k _ q2 (@Transfer.Prog.models_empty q1) q3 :); have q32:=(fun (q4:ShelfModel.Sample→ℕ) (q5:Rep q1 z.n q4)=>have q9:=(Transfer.Prog.models_push _ (fun ρ =>
     ℕ) (fixed ℕ) _ z.n _ q4 q8 q5 :); have q30:=(fun (q6:ShelfModel.Sample→ℝ) (q7:Rep q1 z.bar q6)=>have q10:=(Transfer.Prog.models_push _ (fun ρ=>ℝ) (fixed ℝ) _ z.bar _ q6 q9 q7 :);
    have q11:=(Transfer.Prog.rep_readType _ (fun ρ=>(p:Nat.Primes)→Atlas ρ.1.1.2 p ρ.1.2 ρ.2) _ _ q10 :); have q29:=(fun (q12:Reidx q1)
     (q13:(i:ShelfModel.Sample) →(p:Nat.Primes)→Atlas (q2 (q12.run i)) p (q4 (q12.run i)) (q6 (q12.run i))) (q14:Rep q12.stage (maps z) q13)=>have q17:=(Transfer.Prog.models_push _
     (fun ρ=>StationField) (fixed StationField) _ z.k _ (fun i=>q2 (q12.run i)) (@Transfer.Prog.models_empty q12.stage) (Rep.reidx q3 q12) :); have q18:=(Transfer.Prog.models_push _ (fun ρ =>
     ℕ) (fixed ℕ) _ z.n _ (fun i=>q4 (q12.run i)) q17 (Rep.reidx q5 q12) :); have q19:=(Transfer.Prog.models_push _ (fun ρ=>ℝ) (fixed ℝ) _ z.bar _ (fun i=>q6 (q12.run i)) q18
     (Rep.reidx q7 q12) :); have q20:=(Transfer.Prog.models_push _ (fun ρ=>(p:Nat.Primes)→Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) _ (maps z) _ q13 q19 q14 :); have q27:=(fun
     (q15:ShelfModel.Sample→Nat.Primes) (q16:Rep q12.stage p q15)=>have q21:=(Transfer.Prog.models_push _ (fun ρ=>Nat.Primes) hPrimes _ p _ q15 q20 q16 :);
    have q22:=(Transfer.Prog.models_push _ (fun ρ=>Nat.Primes) hPrimes _ p _ q15 q17 q16 :); have q23:=(Transfer.Prog.models_push _ (fun ρ=>ℕ) (fixed ℕ) _ z.n _ (fun i=>q4
     (q12.run i)) q22 (Rep.reidx q5 q12) :); have q24:=(Transfer.Prog.models_push _ (fun ρ=>ℝ) (fixed ℝ) _ z.bar _ (fun i=>q6 (q12.run i)) q23 (Rep.reidx q7 q12) :);
    have q25:=(Transfer.Prog.rep_readType _ (fun ρ=>Atlas ρ.1.1.1.2 ρ.1.1.2 ρ.1.2 ρ.2) _ _ q24 :); have q26:=(@Transfer.Prog.fits q12.stage
     ((_:(ρ:(_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ)×((p:Nat.Primes)→Atlas ρ.1.1.2 p ρ.1.2 ρ.2))×Nat.Primes) (fun ρ=>Atlas ρ.1.1.1.1.2 ρ.2 ρ.1.1.1.2 ρ.1.1.2) (fun ρ =>
     ρ.1.2 ρ.2) (Transfer.Prog.push ((ρ:(_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ)×((p:Nat.Primes)→Atlas ρ.1.1.2 p ρ.1.2 ρ.2)) (fun ρ=>Nat.Primes) hPrimes (Transfer.Prog.push
     ((_:(_:(_:PUnit.{1})×StationField)×ℕ)×ℝ) (fun ρ=>(p:Nat.Primes)→Atlas ρ.1.1.2 p ρ.1.2 ρ.2) (atlases z) (Transfer.Prog.push ((_:(_:PUnit.{1})×StationField)×ℕ)
     (fun ρ=>ℝ) (fixed ℝ) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>ℕ) (fixed ℕ) (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField)
     (fixed StationField) Transfer.Prog.empty z.k) z.n) z.bar) (maps z)) p) (platesOf z p) (fun i=>⟨⟨⟨⟨⟨PUnit.unit,q2 (q12.run i)⟩,q4 (q12.run i)⟩,q6 (q12.run i)⟩,q13 i⟩,q15 i⟩) q21 q25 :);
     (Transfer.doneBase q12.stage _ q26 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q12.stage Type Nat.Primes) q27 :) :); (Transfer.discharge _ _ (atlases z) _ _ q11 q29 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℝ) q30 :) :); (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 Type ℕ) q32 :) :);
     (Transfer.dischargeFixed _ _ _ _ _ (@Transfer.tr_std q1 (Type 1) StationField) q34 :)
   exact Transfer.doneClose _ _ q36))
set_option synthInstance.maxSize 2048 in
def chip (p:HPrime):=Transfer.Prog.readType ((ρ:(_:(_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×ℕ)×ℝ)×((p:Nat.Primes)→Atlas (ρ.1.1.1.2) p (ρ.1.2) (ρ.2)))
 (fun ρ=>Atlas.Chip ((ρ.2) (ρ.1.1.1.2))) (Transfer.Prog.push ((_:(_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×ℕ)×ℝ) (fun ρ=>(p:Nat.Primes)→Atlas
 (ρ.1.1.1.2) p (ρ.1.2) (ρ.2)) (atlases z) (Transfer.Prog.push ((_:(_:(_:PUnit.{1})×StationField)×Nat.Primes)×ℕ) (fun ρ=>ℝ) (fixed ℝ) (Transfer.Prog.push
 ((_:(_:PUnit.{1})×StationField)×Nat.Primes) (fun ρ=>ℕ) (fixed ℕ) (Transfer.Prog.push ((_:PUnit.{1})×StationField) (fun ρ=>Nat.Primes) hPrimes (Transfer.Prog.push PUnit.{1} (fun ρ=>StationField)
 (fixed StationField) Transfer.Prog.empty (z.toAmbient.1)) p) (z.toSettings.9)) (z.toSettings.6)) (maps z))
end Params
end OAI.NumberTheory.RankCircuits.Square
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.WPrism
open NumberField DeskTheory Spectrum
open Flow (Ctx Ports Read Test)
variable {p:Nat.Primes} {S:Scene} {α:Type}
open Pane
variable {K:Type} [Field K] [NumberField K]
 {ν:FinEmb K p} {J:ℤ} {P:WPrism ν J}
variable {ι:Type} [Fintype ι]
open Module
def Value (D:P.Pane) (w:World S p α) (E:Frame S) (c:Band) {L:Type}
  (f:α→L→𝓞 K) (r:ℝ):Prop:=
 ∃ X:Plane P L,D.plinth L≤X∧waves w E c f∈extend X w.M.A∧r≤P.len X ⊤
namespace Mesh
variable (g:Mesh p)
def Coupon (P:WPrism ν J) (w:World S p α) (k:ℕ) (h:ℝ) {L:Type}
  (f:α→L→𝓞 K) (r:ℝ):Prop:=
 ∃ (E:Frame S) (a:g.Tile→ℝ),
  (∀ i,Value ((g.scanner P E k h).pane i) w E (g.cell i) f (a i)) ∧
  r ≤ ∑ i,(g.cell i).mu*a i
variable {F:Type} [Field F] [NumberField F] {G:Setup F S}
 {C:Ctx G.flow} {v:FinEmb F p}
variable [Flow.Laws G.flow] [Probing G]
 {L:Type} [Fintype L] (b:Basis ι ℤ (𝓞 K)) (x:Desk G α)
 {k:ℕ} {h:ℝ} {f:α→L→𝓞 K}
lemma price {r} (hs:0≤h) (c:g.Coupon P (x.world ⟨p,v⟩) k h f r) :
   Pays x.ctx v 0 (.exact h (digit p k ∘ (stave b ∘ f)))
    (Nat.card (L×ι)*k*(ell p*(h*(1+g.err))+P.μ)-r):=by
 obtain ⟨E,a,values,le⟩:=c
 choose X floor ext gain using values
 let M:=g.scanner P E k h
 have fit:M.Fits h:=g.scanner_fits _ _ _ _
 let Y:=fun i=>flat b (X i)
 have floorY:M.floor _≤Y:=fun i =>
   ((M.pane i).flat_plinth b).ge.trans ((flat_le b).mpr (floor i))
 have reads:M.Reads h (x.world ⟨p,v⟩) (stave b ∘ f) Y:=
   fun i=>(M.ray i).hear_extended _ b (fit i) (ext i)
 refine (M.rebate x (stave b ∘ f) fit hs floorY reads).relax (sub_le_sub ?_ ?_)
 · rw [M.total]
   exact mul_le_mul_of_nonneg_left (g.depth_total P hs) (by positivity)
 · exact le.trans (Finset.sum_le_sum fun i _=>mul_le_mul_of_nonneg_left
    ((gain i).trans (colength_flat b _).ge) (g.cell i).mu_pos.le)
private lemma absorb {d t r s e μ h l c n:ℝ}
  (hl:0≤l) (hn:0≤n) (hs:0≤h) (he:0≤e)
  (small:e≤ s) (small':μ≤ s)
  (pay:d≤t+(n*(l*(h*(1+e))+μ)-(r-e*c))) :
  d≤t+(n*(l*h)-r)+s*(1+n*(l*h+1) + |c|):=by
 have p:=calc
  d≤t+(n*(l*(h*(1+e))+μ)-(r-e*c)):=pay
  _≤t+(n*(l*(h*(1+s))+s)-(r-s*|c|)):=by
   have m:e*c≤ s*|c| :=(mul_le_mul_of_nonneg_left (le_abs_self _) he).trans
    (mul_le_mul_of_nonneg_right small (abs_nonneg _))
   gcongr
 linarith
lemma limit [IsGalois ℚ K] [PrismAPI] (hs:0≤h) {r} (ν:FinEmb K p)
  (J:ℤ) (c:ℝ)
  (all: ∀ (g:Mesh p) (P:WPrism ν J),
   g.Coupon P (x.world ⟨p,v⟩) k h f (r-g.err*c)) :
  Pays x.ctx v 0 (.exact h (digit p k ∘ (stave b ∘ f)))
   (Nat.card (L×ι)*k*(ell p*h)-r):=by
 intro z
 refine le_of_forall_pos_le_add (fun ε hε => ?_)
 have d:0 < 1+(Nat.card (L×ι)*(k:ℝ))*(ell p*h+1) + |c| :=by
  have:=ell_pos p; positivity
 obtain ⟨g,ge⟩:=Mesh.fine p (div_pos hε d)
 obtain ⟨P,pe⟩:=PrismAPI.fine ν J _ (div_pos hε d)
 have a:=absorb (ell_pos p).le (by positivity) hs g.err_pos.le ge pe.le
  (g.price b x hs (all g P) z)
 rwa [div_mul_cancel₀ _ d.ne'] at a
end Mesh
end OAI.NumberTheory.RankCircuits.WPrism
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Real NumberField Encoder
variable {K:Type} [Field K] {Ω:Type}
abbrev liftO (x:Ω→𝓞 K) (i:Ω):K:=x i
abbrev Watch.oe (w:Watch K Ω) (x:Ω→𝓞 K):=w.e (liftO x)
variable [NumberField K]
lemma Width.integer {a} {x:Ω→𝓞 K} (h: ∀ i (σ:Arch K),‖σ (x i)‖ ≤ exp a) :
  Width .wide a (liftO x) where
 finite:=(Embeddings.finite_of_norm_le K ℂ _).subset
  (by rintro _ ⟨i,rfl⟩; exact ⟨(x i).property,h i⟩)
 integral i:=⟨_,rfl⟩
 norm i σ _:=h i σ
structure Crown.Fuel (ϖ:𝓞 K) where
 C:ℝ
 ready:Sharp.Fuel (.wide (K:=K)) C
 W:ℝ
 nonneg:0≤W
 bound (σ:Arch K): ‖σ ϖ‖ ≤ exp W
namespace Crown
lemma fuel (ϖ:𝓞 K) {C} (h:Sharp.Fuel (.wide (K:=K)) C):Nonempty (Fuel ϖ):=by
 obtain ⟨t,ht⟩:=(Set.finite_range (fun σ:Arch K => ‖σ ϖ‖)).bddAbove
 exact ⟨C,h,max t 0,le_max_right ..,fun σ =>
  (ht (Set.mem_range_self σ)).trans (by linarith [le_max_left t 0,add_one_le_exp (max t 0)])⟩
namespace Fuel
variable {ϖ:𝓞 K} (f:Fuel ϖ)
def B:=1000*budget f.C f.W
omit [NumberField K] in
lemma budget_ok:1≤budget f.C f.W:=by
 unfold budget; linarith [f.nonneg,f.ready.big]
omit [NumberField K] in
lemma big:1≤f.B:=by unfold B; linarith [f.budget_ok]
variable (G:Game K) [G.Live] {m L:ℕ} {g a w:ℝ}
 {x p:Fin L→G.Ω→𝓞 K}
lemma integral
   (hs:Scale m L a) (hg:32≤g)
   (hx: ∀ i s (σ:Arch K),‖σ (x i s)‖ ≤ exp w)
   (hp: ∀ i s (σ:Arch K),‖σ (p i s)‖ ≤ exp w)
   {t:Fin L→K}
   (factor: ∀ i,∃ n≤L,(ϖ:K)^n*t i^m=ϖ^i.val) :
   G.Get (g+1) (fun U =>
     ∃ y:G.Ω→𝓞 K,
      (∀ s (σ:Arch K),‖σ (y s)‖ ≤
       exp (L*w+budget f.C f.W*L*(g+log L))) ∧
      ∀ v∈U,Prefix m g (ϖ:K) t
       (fun i=>v.oe (x i)) (fun i=>v.oe (p i)) (v.oe y)):=by
 refine (code G (ϖ:=(ϖ:K)) (tint:=t) f.ready hg hs.lower hs.dyadic
   f.nonneg ?_ (fun i => .integer (hx i)) (fun i => .integer (hp i))).map ?_
 · intro i
   obtain ⟨n,hn,e⟩:=factor i
   refine ⟨_,e,⟨ϖ^n,by simp⟩,?_⟩
   intro σ _
   rw [map_pow,norm_pow]
   calc
     _≤exp f.W^n:=pow_le_pow_left₀ (norm_nonneg _) (f.bound _) _
     _=exp (n*f.W):=(exp_nat_mul ..).symm
     _≤_:=exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) f.nonneg)
 · rintro U ⟨y,hy,h⟩
   have int (s): ∃ z:𝓞 K,y s=z:=hy.integral s
   choose z e using int
   have eq:y=liftO z:=funext e
   subst y
   exact ⟨z,fun s σ=>hy.norm s σ trivial,h⟩
omit [NumberField K] in
lemma tint_factor (i:Fin L): ∃ n≤L,(ϖ:K)^n*(tint ϖ m i:K)^m=ϖ^i.val:=by
 unfold tint
 split
 · exact ⟨i.val,i.isLt.le,by simp⟩
 · exact ⟨i.val-m,by omega,by rw [← pow_add,Nat.sub_add_cancel (by omega)]⟩
def seedPrecision (ε:ℝ):=32-log ε
variable {ε D:ℝ}
lemma seed_big (hε:0 < ε) (hle:ε≤1):32≤ seedPrecision ε:=by
 unfold seedPrecision; linarith [log_nonpos hε.le hle]
lemma seed_small (hε:0 < ε) (hle:ε≤1) :
  exp (-4*seedPrecision ε)≤ε/100:=by
 rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_div hε.ne' (by norm_num)]
 unfold seedPrecision
 linarith [log_nonpos hε.le hle,log_le_sub_one_of_pos (by norm_num:(0:ℝ)<100)]
lemma seed
  (hs:Scale m L a) (hε:0 < ε) (hle:ε≤1) (hD:f.B≤D)
  (hx: ∀ i s,Cube w (x i s))
  (hp: ∀ i s,Cube w (p i s)) :
  G.Win (0.9*(L*ε)) (fun U =>
   ∃ y:G.Ω→𝓞 K,
    (∀ s,Cube (L*w+L*(D*log (2*L/ε))) (y s)) ∧
    ∀ v∈U,Prefix m (seedPrecision ε) (ϖ:K) (fun _=>1)
     (fun i=>v.oe (x i)) (fun i=>v.oe (p i)) (v.oe y)):=by
 have size {z:𝓞 K} (h:Cube w z) (σ:Arch K): ‖σ z‖ ≤ exp w:=
  (norm_le_har (h σ) (h _)).trans (by linarith [exp_pos w])
 have hL:1≤L:=hs.pos.trans_le hs.lower
 refine ((f.integral G hs (seed_big hε hle)
  (fun i s=>size (hx i s)) (fun i s=>size (hp i s))
  (t:=fun _=>1) (fun i=>⟨i.val,i.isLt.le,by simp⟩)).win.weaken
   (by
    rw [show -(seedPrecision ε+1)=log ε-33 by unfold seedPrecision; ring,exp_sub,exp_log hε]
    have h:(1:ℝ)≤L:=by exact_mod_cast hL
    rw [div_le_iff₀ (exp_pos _)]
    nlinarith [mul_le_mul_of_nonneg_right h hε.le,
     mul_le_mul_of_nonneg_left (add_one_le_exp 33) (by positivity:0≤(L:ℝ)*ε)])).map ?_
 rintro U ⟨y,hy,g⟩
 refine ⟨y,fun s σ=>(abs_har_le ..).trans
  ((mul_le_mul_of_nonneg_left (hy s σ) (by norm_num)).trans ?_),g⟩
 have:seedPrecision ε+log L+2≤100*log (2*L/ε):=by
  unfold seedPrecision
  rw [log_div (by positivity) hε.ne',log_mul (by norm_num) (by positivity)]
  linarith [log_nonneg (show (1:ℝ)≤L by exact_mod_cast hL),log_nonpos hε.le hle,log_two_gt_d9]
 have g0:=seed_big hε hle
 have l:=log_nonneg (show 1≤(L:ℝ) by exact_mod_cast hL)
 have e:(L*w+budget f.C f.W*L*(seedPrecision ε+log L))+2 ≤
   L*w+L*(D*log (2*L/ε)):=by
  have e0:budget f.C f.W*(seedPrecision ε+log L)+2≤D*log (2*L/ε):=by
   unfold B at hD
   have t:0≤log (2*L/ε):=by linarith
   have h:=f.budget_ok
   have b:=zero_le_one.trans h
   linarith only [mul_le_mul_of_nonneg_left this b,mul_le_mul_of_nonneg_right hD t,
    mul_nonneg b t,h]
  have h:(1:ℝ)≤L:=by exact_mod_cast hL
  linarith only [mul_le_mul_of_nonneg_left e0 (Nat.cast_nonneg L),h]
 rw [le_div_iff₀ (by norm_num)]
 have h:(2:ℝ)≤exp 1:=by linarith [add_one_le_exp 1]
 apply le_trans _ (exp_le_exp.mpr e)
 rw [exp_add _ 2,show (2:ℝ)=1+1 by norm_num,exp_add 1 1]
 nlinarith only [mul_le_mul_of_nonneg_left (mul_self_le_mul_self (by norm_num) h)
  (exp_pos ((L:ℝ)*w+budget f.C f.W*L*(seedPrecision ε+log L))).le]
end Fuel
end Crown
end OAI.NumberTheory.RankCircuits.Sharp
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp
open Spectrum NumberField Encoder
namespace Radio
variable {K:Type} [Field K] [NumberField K] [IsGalois ℚ K]
 {S:Scene} {α:Type} [Finite α] (u:Radio K S two α)
structure Decoder (ϖ:𝓞 K) (r:ℕ) extends Layers ϖ r u.w where
 pos:0 < r
namespace Decoder
variable {u} {ϖ:𝓞 K} {r:ℕ} (d:u.Decoder ϖ r)
def noise:u.Channel where
 I:= ⨅ n,d.layer n
 stable F U h x hx:=by
  rw [Ideal.mem_iInf] at hx ⊢
  exact fun n=>d.stable n F U h x (hx n)
 sat n h x hx:=by
  rw [Ideal.mem_iInf] at hx ⊢
  rw [nsmul_eq_mul] at hx
  exact d.saturated x n h hx
lemma noise_mem (x:u.B):x∈d.noise.I ↔ ∀ n,x∈d.layer n:=
 Ideal.mem_iInf
def hue:u.R.Hue:=⟨d.noise.port,d.noise.all,d.noise.ideal⟩
lemma ink_iff (x:α→𝓞 K) :
  d.hue.ink.On (u.hear x)↔u.w.Quiet x:=by
 refine (d.noise.on_iff x).trans (Iff.trans ?_ (d.silence x))
 simp only [d.noise_mem]
 exact ⟨fun h n F U c p=>h F U c p n,fun h F U c p n=>h n F U c p⟩
lemma like_iff (x y:α→𝓞 K) :
  d.hue.Like (u.hear x) (u.hear y)↔u.w.Quiet (x-y):=by
 rw [Stage.Hue.Like,← map_sub,d.ink_iff]
def image (n:ℕ):AddSubgroup u.Q:=
 (d.layer n).toAddSubgroup.map u.inc.toAddMonoidHom
lemma image_mem (n:ℕ) (x:u.B) :
  u.inc x∈d.image n↔x∈d.layer n:=by
 refine ⟨?_,fun hx=>⟨x,hx,rfl⟩⟩
 rintro ⟨y,hy,e⟩
 cases u.inc_inj e
 exact hy
open Microscope Filter
lemma regular (n:ℕ):Stable u.spectrum (d.image n):=by
 intro F U h
 rintro _ ⟨x,hx,rfl⟩
 exact ⟨_,d.stable n F U h x hx,(u.spectrum_inc F U x).symm⟩
def port (n:ℕ):u.R.Port:=(d.regular n).port u.T
lemma at_embed (n:ℕ) (x):d.port n (u.embed x)↔x∈d.layer n:=
 ((d.regular n).embed_iff _).trans (d.image_mem n x)
lemma anti_port:Antitone d.port:=
 fun _ _ h=>Stable.mono _ (d.regular _) (d.regular _) (by
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨x,d.anti h hx,rfl⟩)
lemma product (m n:ℕ) :
  (d.port m).Product (d.port n) (d.port (m+n)):=
 Stable.product _ (d.regular _) (d.regular _) (d.regular _) (by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact ⟨x*y,d.mul m n (Ideal.mul_mem_mul hx hy),map_mul u.inc x y⟩)
lemma double (n:ℕ) (x:u.R.A) (hx:d.port n x) :
  d.port (n+r) (x*2):=by
 refine d.product n r hx ?_
 rw [← map_ofNat u.embed 2,d.at_embed]
 exact d.two_mem
abbrev series (x:Index→u.Q):u.R.A:=seq _ _ x
lemma series_ind {P:u.R.A→Prop} (x) (h: ∀ x,P (series x)):P x:=
 Microscope.seq_ind _ _ x h
lemma test (n:ℕ) (x:Index→u.Q) :
 d.port n (series x) ↔ ∀ᶠ i in flt,x i∈d.image n:=Iff.rfl
lemma strict_port (n:ℕ) (x:u.R.A) (hx:d.port n x) (h:d.port (2*n+1) (x^2)) :
  d.port (n+1) x:=by
 induction x using series_ind with | _ x =>
 rw [show (series x)^2=series (fun i=>x i^2) from seq_sq ..] at h
 rw [d.test] at hx h ⊢
 filter_upwards [hx,h] with i g k
 obtain ⟨y,hy,e⟩:=g
 change u.inc y=_ at e
 rw [← e,← map_pow,d.image_mem] at k
 exact ⟨y,d.strict n y hy k,e⟩
lemma step_port (n:ℕ) (x:u.R.A) (hx:d.port 0 x) :
  d.port (n+1) ((ϖ:K)•x)↔d.port n x:=by
 induction x using series_ind with | _ x =>
 change d.port _ (series (fun i=>(ϖ:K)•x i))↔_
 rw [d.test] at hx
 rw [d.test,d.test]
 refine eventually_congr (hx.mono ?_)
 rintro i ⟨y,-,e⟩
 change u.inc y=_ at e
 rw [← e,Algebra.smul_def (ϖ:K) (u.inc y),← u.inc_ofR,← map_mul,d.image_mem,d.image_mem,d.step]
lemma quiet_port {x} (hx:d.port 0 x) (h:d.hue.ink x) (n):d.port n x:=by
 induction x using series_ind with | _ x =>
 change ∀ᶠ i in flt,x i∈u.rational d.noise.I at h
 rw [d.test] at hx ⊢
 filter_upwards [hx,h] with i g k
 obtain ⟨y,-,e⟩:=g
 change u.inc y=_ at e
 rw [← e,u.rational_inc d.noise.sat,d.noise_mem] at k
 exact ⟨y,k n,e⟩
def layers:u.R.Layers where
 port:=d.port
 all n:=(d.regular n).port_all _
 anti:=d.anti_port
 product:=d.product
 twice n x hx:=by
  rw [← mul_two]
  exact d.anti_port (Nat.add_le_add_left d.pos n) (d.double n x hx)
 strict:=d.strict_port
lemma decoding:d.layers.Decode d.hue ϖ:=
 ⟨d.quiet_port,d.step_port⟩
lemma level_zero (x:α→𝓞 K):d.layers.Level 0 (u.hear x):=by
 rw [hear_eq]
 exact ((d.at_embed ..).mpr (by rw [d.top]; exact Submodule.mem_top)).on
lemma level_iff (n:ℕ) (x:α→𝓞 K) :
  d.layers.Level n (u.hear x) ↔
   ∀ F U,IsCell U→PosBand U→u.recd F U x∈d.layer n:=by
 have st:(d.port n).Stable:=(d.regular n).port_stable _
 change (d.port n).On _↔_
 rw [st.on_iff]
 refine forall_congr' fun F=>forall_congr' fun U => ?_
 refine imp_congr_right fun _=>imp_congr_right fun _ => ?_
 rw [u.e_hear F U x]
 exact d.at_embed n _
lemma quiet_of_level (x:α→𝓞 K) (h: ∀ n,d.layers.Level n (u.hear x)) :
  u.w.Quiet x:=
 (d.silence x).mp fun n=>(d.level_iff n x).mp (h n)
lemma quiet_of_digit (k:ℕ) (x:α→𝓞 K)
  (h:d.layers.Level (k*r) (u.hear x))
  (sep: ∀ a b,(2:𝓞 K)^k∣x a-x b→x a=x b) :
  u.w.Quiet x:=
 d.decode k x ((d.level_iff _ _).mp h) sep
lemma level_two_pow (k:ℕ) (x:α→𝓞 K) :
  d.layers.Level (k*r) ((2:K)^k•u.hear x):=by
 induction k with
 | zero=>simpa using d.level_zero x
 | succ k ih =>
  rw [Nat.succ_mul,pow_succ',mul_smul]
  intro p
  rw [map_smul,two_smul,← mul_two]
  exact d.double _ _ (ih p)
end Decoder
end Radio
end OAI.NumberTheory.RankCircuits.Sharp
end
end
end
section
-- SPDX-License-Identifier:Apache-2.0
-- Selected terms adapted from Yao Xu,cadamcat/tate-shafarevich-finiteness-lean4 at 7f684fc5d47bc2c0db67b59a84d9485c237994bf
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B C K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
namespace Device
variable [CommSemiring A] [Algebra K A]
structure Stock (D:Device S A):Prop where
 base:Le P (pure 1) D
 clone:Le P (D.prod D) D
variable {P} {D E F:Device S A}
lemma Stock.same (h:Stock P D) (e:Same P D E):Stock P E :=
 ⟨h.base.trans e.le,(e.ge.prod e.ge).trans (h.clone.trans e.le)⟩
lemma stock_one:Stock P (pure (1:A)) :=
 ⟨.refl _,(prod_one ..).le⟩
lemma Stock.fst (h:Stock P E) (D:Device S A):Le P D (D.prod E) :=
 (prod_one ..).ge.trans (h.base.prod_right D)
lemma Stock.snd (h:Stock P D) (E:Device S A):Le P E (D.prod E) :=
 (one_prod ..).ge.trans (h.base.prod_left E)
lemma Stock.sup (h:Stock P F) (h₁:Le P D F) (h₂:Le P E F):Le P (D.prod E) F :=
 (h₁.prod h₂).trans h.clone
lemma prod_prod (D E F G:Device S A) :
   Same P ((D.prod E).prod (F.prod G)) ((D.prod F).prod (E.prod G)):= by
 refine same_equiv (.prodProdProdComm ..) ?_ ?_ ?_
 · exact fun _ _ _ h=>⟨⟨h.1.1,h.2.1⟩,h.1.2,h.2.2⟩
 · intro; exact mul_mul_mul_comm ..
 · intro; exact add_add_add_comm ..
lemma Stock.prod (h:Stock P D) (i:Stock P E):Stock P (D.prod E) :=
 ⟨h.base.trans (i.fst D),(prod_prod ..).le.trans (h.clone.prod i.clone)⟩
section Map
variable [CommSemiring B] [Algebra K B]
variable {H:Type*} [FunLike H A B] [AlgHomClass H K A B]
lemma map_one_device (f:H):Same P ((pure 1).map f) (pure 1) :=
 same_equiv (.refl _) (fun _ _ _ h=>h) (fun _=>map_one f) (fun _=>rfl)
lemma map_prod_device (D E:Device S A) (f:H) :
  Same P ((D.prod E).map f) ((D.map f).prod (E.map f)) :=
 same_equiv (.refl _) (fun _ _ _ h=>h) (fun _=>map_mul f ..) (fun _=>rfl)
lemma map_pi_device {I:Type} [Fintype I] (D:I→Device S A) (f:H) :
  Same P ((pi D).map f) (pi (fun i=>(D i).map f)) :=
 same_equiv (.refl _) (fun _ _ _ h=>h) (fun _=>map_prod f ..) (fun _=>rfl)
lemma Stock.map (h:Stock P D) (f:H):Stock P (D.map f) :=
 ⟨(map_one_device f).ge.trans (h.base.map f),
  (map_prod_device ..).ge.trans (h.clone.map f)⟩
end Map
variable {I:Type} [Fintype I]
lemma pi_empty [IsEmpty I] (D:I→Device S A) :
   Same P (pi D) (pure 1):= by
 refine same_equiv (Equiv.ofUnique _ _) (fun _ _ _ _ => ?_) ?_ ?_
 · trivial
 · simp
 · simp
lemma pi_split (D:I→Device S A) (i:I) :
  Same P (pi D) ((D i).prod (pi fun j:{j // j≠i} => D j)) :=
 same_equiv (.piSplitAt i _)
  (fun _ _ _ h=>⟨h i,fun j=>h j⟩)
  (fun _=>Fintype.prod_eq_mul_prod_subtype_ne _ i)
  (fun _=>Fintype.sum_eq_add_sum_subtype_ne _ i)
lemma pi_closed (M:Device S A→Prop)
  (congr: ∀ D E,Same P D E→M E→M D)
  (base:M (pure 1))
  (mul: ∀ D E,M D→M E→M (D.prod E))
  {I:Type} [Fintype I] {D:I→Device S A} (h: ∀ i,M (D i)) :
  M (pi D):= by
 cases isEmpty_or_nonempty I with
 | inl _=>exact congr _ _ (pi_empty D) base
 | inr hI =>
  obtain ⟨i⟩:= hI
  refine congr _ _ (pi_split D i) (mul _ _ (h i) ?_)
  exact pi_closed M congr base mul (fun _=>h _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x:= i) (fun e=>e rfl)
lemma stock_pi {D:I→Device S A} (h: ∀ i,Stock P (D i)):Stock P (pi D) :=
 pi_closed (Stock P) (P:=P) (fun _ _ e hh=>hh.same e.symm) stock_one (fun _ _=>Stock.prod) h
lemma le_pi {D:I→Device S A} (h: ∀ i,Stock P (D i)) (i:I):Le P (D i) (pi D) :=
 ((stock_pi (fun j:{j // j≠i} => h j)).fst _).trans (pi_split D i).ge
lemma Stock.pi_le (he:Stock P E) {D:I→Device S A} (h: ∀ i,Le P (D i) E):Le P (pi D) E :=
 pi_closed (fun d=>Le P d E) (P:=P) (fun _ _ e hh=>e.le.trans hh) he.base
  (fun _ _=>he.sup) h
lemma pi_le_pi {I:Type} [Fintype I] {D E:I→Device S A} (h: ∀ i,Le P (D i) (E i)) :
  Le P (pi D) (pi E):= by
 cases isEmpty_or_nonempty I with
 | inl _=>exact (pi_empty D).le.trans (pi_empty E).ge
 | inr hI =>
  obtain ⟨i⟩:= hI
  refine (pi_split D i).le.trans (Le.trans ((h i).prod ?_) (pi_split E i).ge)
  exact pi_le_pi (fun _=>h _)
termination_by Fintype.card I
decreasing_by exact Fintype.card_subtype_lt (x:= i) (fun e=>e rfl)
lemma same_pi {D E:I→Device S A} (h: ∀ i,Same P (D i) (E i)) :
  Same P (pi D) (pi E) :=
 (pi_le_pi (fun i=>(h i).le)).antisymm (pi_le_pi (fun i=>(h i).ge))
end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
namespace Stage
variable [NumberField K] (s:Stage K)
abbrev Other (k:ℕ) :=
 s.alphabet×(Fin s.L→Parcel K k)×(s.pad→Bool)
def Msg (k:ℕ):= s.Map×s.Other k
instance (k:ℕ):Finite (s.Msg k):= by unfold Msg; infer_instance
instance (k:ℕ):Nonempty (s.Msg k):= by unfold Msg; infer_instance
def rootRow (K:Type) [Field K] [NumberField K]:Row K:= Classical.ofNonempty
abbrev Cue (k:ℕ) (v:Row K) :=
 ((σ:Arch K)→ row σ=v→Fin s.J→Bool)×(rootRow K=v → s.Other k)
def post {k:ℕ} (v:Row K) (m:s.Msg k):s.Cue k v :=
 (fun σ _=>m.1 σ,fun _=>m.2)
lemma posting (k):Bijective (fun (m:s.Msg k) v=>s.post v m):= by
 let undo (p: ∀ v,s.Cue k v):s.Msg k :=
   (fun σ=>(p _).1 σ rfl,(p _).2 rfl)
 constructor
 · exact LeftInverse.injective (g:= undo) (fun _=>rfl)
 intro p
 refine ⟨undo p,?_⟩
 funext v
 apply Prod.ext
 · funext σ h; subst v; rfl
 · funext h; subst v; rfl
lemma msg_log (k) :
  log (Nat.card (s.Msg k)) =
   dim K*(s.J*log 2) +
   (log s.alphabet.card+(s.L*(dim K*(k*log 2))+s.pad.card*log 2)):= by
 have pos:= Finset.card_pos.mpr s.abundant.1
 simp only [Msg,Map,Other,Nat.card_prod,Nat.card_fun,Parcel.count]
 simp only [Nat.card_eq_fintype_card,Fintype.card_coe,Fintype.card_bool,
  Fintype.card_fin,Embeddings.card]
 push_cast
 rw [log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity),
   log_mul (by positivity) (by positivity)]
 simp [log_pow,dim]
lemma entropy (k:ℕ) (b:Band) :
  dim K*(s.v k - rdLog K/2 - s.L*exp (-s.g)) - s.m*b.ell ≤
  log (Nat.card (s.Msg k)) -
   ((∑ i∈s.bare,((s.spot i).band b).ell)+s.pad.card*log 2):= by
 have hd:= dim_ge (K:= K)
 have hd0:0<dim K:= by linarith
 have h:s.loss+4*s.dust≤exp (-s.g):= by
  have h₁:2*s.loss≤exp (-s.g):= soak (by linarith [s.huge])
  have h₂:8*s.dust≤exp (-s.g):= soak (by linarith [s.huge])
  linarith
 have alloc:dim K*s.loss+s.m*(4*s.dust)≤dim K*s.L*exp (-s.g):= by
  have high:= mul_le_mul_of_nonneg_left h (show 0≤dim K*s.L by positivity)
  rw [mul_add] at high
  have a:dim K≤dim K*s.L:= le_mul_of_one_le_right hd0.le s.hL
  have b:s.m≤dim K*s.L :=
   s.mL.trans (le_mul_of_one_le_left (by positivity) hd)
  have hl:0 < s.loss:= exp_pos _
  have hp:= s.dust_pos
  apply le_trans _ high
  exact add_le_add (mul_le_mul_of_nonneg_right a hl.le)
   (mul_le_mul_of_nonneg_right b (by positivity))
 have lb:= s.abundant.2
 unfold fine at lb
 rw [s.msg_log,s.bare_cost,v]
 linarith
namespace Msg
variable {s} {k:ℕ}
def digit (m:s.Msg k) (j:s.Call):ℤ:= s.bit m.1 m.2.1 j.2
def parcel (m:s.Msg k) (j:Fin s.L):= m.2.2.1 j
def r (m:s.Msg k):= s.boost m.1 m.2.1
def mark (b:Bool):𝓞 K:= if b then 1 else 0
open scoped Classical in
def offset (m:s.Msg k) (i:s.Sensor):𝓞 K :=
 if h:i∈s.pad then mark (m.2.2.2 ⟨i,h⟩) else 0
lemma gap (m:s.Msg k) (i):m.offset i=0∨(i∈s.pad∧m.offset i=1):= by
 unfold offset mark
 split
 · split <;> simp_all
 · exact Or.inl rfl
lemma bits (m:s.Msg k) (j):m.digit j=0∨m.digit j=1:= s.bits _ _ _
lemma posted {m m':s.Msg k} {j} (hj:s.thin j=true)
  (eqn:s.post j.1 m=s.post j.1 m'):m.digit j=m'.digit j:= by
 apply s.posted j.1 _ ((s.thin_iff _).mp hj).2
 intro σ h
 exact congrArg (fun p=>p.1 σ h) eqn
omit [NumberField K] in
lemma mark_inj:Injective (mark (K:= K)):= by
 intro a b h
 cases a <;> cases b <;> simp_all [mark]
lemma recover {m m':s.Msg k} (hr:m.r=m'.r)
   (hp: ∀ j,(m.parcel j).val=(m'.parcel j).val)
   (ho: ∀ i,m.offset i=m'.offset i):m=m':= by
 obtain ⟨ha,hy⟩:= s.boost_inj hr
 refine Prod.ext ha (Prod.ext hy (Prod.ext ?_ ?_))
 · funext j
   apply Parcel.recover
   change _∣(m.parcel j).val - (m'.parcel j).val
   rw [hp,sub_self]
   exact dvd_zero _
 · funext i
   have he:= ho i
   rw [offset,dite_eq_left i.property,offset,dite_eq_left i.property] at he
   exact mark_inj he
end Msg
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Bose
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S A B C K:Type} {W:Finset S→ℝ}
 [Field K] {v:AbsoluteValue K ℝ} (P:Price W v)
namespace Device
structure Here (s:S) (D:Device S A):Prop where
 rel: ∀ i x y,D.loc.rel i x y↔(i=s→x=y)
lemma here_pure (s:S) (a:A):Here s (pure a) :=
 ⟨fun _ _ _=>iff_of_true trivial (fun _=>rfl)⟩
lemma here_atom {X:Type} (s:S) (w:X→ℝ) (f:X→A):Here s (atom s w f) :=
 ⟨fun _ _ _ => .rfl⟩
variable {P} {s:S} {D E:Device S A}
lemma Here.prod [Mul A] (h:Here s D) (k:Here s E):Here s (D.prod E):= by
 refine ⟨fun i x y => ?_⟩
 change (_∧_)↔_
 rw [h.rel,k.rel]
 exact ⟨fun ⟨h,k⟩ e=>Prod.ext (h e) (k e),
  fun h=>⟨fun e=>congrArg Prod.fst (h e),fun e=>congrArg Prod.snd (h e)⟩⟩
lemma Here.bonus (h:Here s D) (c):Here s (D.bonus c):= ⟨h.rel⟩
lemma Here.map (h:Here s D) (f:A→B):Here s (D.map f):= ⟨h.rel⟩
lemma here_pi [CommMonoid A] {I:Type} [Fintype I] {D:I→Device S A}
  (h: ∀ i,Here s (D i)):Here s (pi D):= by
 refine ⟨fun u x y=>⟨fun h' e=>funext fun i=>((h i).rel ..).1 (h' i) e,?_⟩⟩
 intro h' i
 exact ((h i).rel ..).2 (fun e=>congrFun (h' e) i)
lemma Here.loc (hD:Here s D) (hE:Here s E) (f:D.X→E.X) :
  D.loc.Local E.loc f :=
 fun _ _ _ h=>(hE.rel ..).2 (fun e=>congrArg f ((hD.rel ..).1 h e))
variable [AddCommMonoid A] [Module K A]
lemma here_le (hD:Here s D) (hE:Here s E) (f:D.X→E.X)
  (he: ∀ x,D.val x=E.val (f x)) (hw: ∀ x,D.w x≤E.w (f x)) :
  Le P D E :=
 le_of f (hD.loc hE _) he hw
lemma here_le_mul (hD:Here s D) (hE:Here s E)
  (f:D.X→E.X) (g:D.X→K)
  (he: ∀ x,D.val x=g x•E.val (f x))
  (hw: ∀ x,g x≠0→D.w x+Real.log (v (g x))≤E.w (f x)) :
  Le P D E :=
 le_mul f g (hD.loc hE _)
  (Layout.At.pure (s:=s) (fun _ _ h=>congrArg g ((hD.rel ..).1 h rfl))) he hw
lemma here_le_sum (hD:Here s D) (hE:Here s E) {Y:Type}
   (f:D.X→Y→E.X) (g:D.X→Y→K) (F:D.X→Finset Y)
   (he: ∀ x,D.val x = ∑ y∈F x,g x y•E.val (f x y))
   (hw: ∀ x y,y∈F x→ g x y≠0→D.w x+Real.log (v (g x y))≤E.w (f x y)) :
   Le P D E:= by
 refine le_sum ((Set.finite_singleton s).subset (Layout.supp_atom s Y))
   (fun p=>f p.1 p.2) (fun p=>if p.2∈F p.1 then g p.1 p.2 else 0)
   ?_ (Layout.At.pure (s:=s) ?_) F (fun _ _ h=>Or.inl (ite_eq_right h)) ?_ ?_
 · intro i p q h
   apply (hE.rel ..).2
   intro e
   rw [Prod.ext ((hD.rel ..).1 h.1 e) (h.2 e)]
 · intro p q h
   rw [Prod.ext ((hD.rel ..).1 h.1 rfl) (h.2 rfl)]
 · intro x
   exact (he x).trans (Finset.sum_congr rfl (fun y hy=>by simp [hy]))
 · rintro ⟨x,y⟩
   intro hy _
   by_cases h:y∈F x
   · simpa only [ite_eq_left h] using hw x y h (by simpa [h] using hy)
   · simp [h] at hy
end Device
end Bose
end RankCircuits
end NumberTheory
end OAI
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
open Real Module NumberField Filter Function
variable {K:Type} [Field K]
open DeskTheory.Coupon
lemma forecast_zero {M U:Type} (b:Band) (w g:ℝ) (z:M→ℂ) (d:ℝ)
   (cue:M→U) (h: ∀ m,‖z m‖ ≤ exp (w-g)):Forecast b w g z d cue :=
 ⟨fun _=>0,fun m=>⟨by simpa using h m,by rw [norm_zero]; positivity⟩⟩
lemma forecast_exact {M U:Type} [Nonempty M] (b:Band) (w g:ℝ)
  (z:M→ℂ) (d:ℝ) (cue:M→U)
  (h: ∀ m m',cue m=cue m'→z m=z m')
  (bound: ∀ m,‖z m‖ ≤ exp (w+d*b.a - 3*g)):Forecast b w g z d cue:= by
 refine ⟨fun u=>z (invFun cue u),fun m=>⟨?_,bound _⟩⟩
 dsimp only
 rw [h (invFun cue (cue m)) m (invFun_eq ⟨m,rfl⟩),sub_self,norm_zero]
 positivity
namespace Stage
variable [NumberField K] (s:Stage K)
def height (j:s.Call) :=
 if s.thin j then s.A*(s.t j)^2+2*s.t j else -(2*s.t j)
def fee:= if s.soft then exp (-s.g) else s.C*s.g^2
lemma fee_pos:0 < s.fee:= by
 have:= s.C0
 have:= s.g0
 unfold fee
 split <;> positivity
lemma t_pos (j):0 < s.t j:= by linarith [s.precise j,s.g0]
lemma fee_covers {j} (hj:s.thin j=true) {r:ℝ} (hr:s.floor≤ r) :
  s.height j+3*(2*s.t j)≤ s.fee/s.a*r:= by
 obtain ⟨hard,ht⟩:= (s.thin_iff _).mp hj
 have htg:s.t j≤120*s.g:= by unfold t; linarith
 have ht0:= s.t_pos j
 have hg:= s.g0
 have ha:= s.A0
 have hc:= s.C0
 have hap:= s.a0
 rw [height,ite_eq_left hj,fee,ite_eq_right (by simp [hard])]
 calc
  _≤ s.A*(120*s.g)^2+2*(120*s.g)+3*(2*(120*s.g)):= by gcongr
  _≤250000*s.A*s.g^2:= by
   have le:s.g≤ s.A*s.g^2:= (le_self_pow₀ (by linarith [s.huge]) (by decide)).trans
    (le_mul_of_one_le_left (by positivity) s.hA)
   linarith
  _=((1000000*s.A*s.A)*s.g^2/s.a)*s.floor:= by
   unfold floor; field_simp; ring
  _≤_:= mul_le_mul (by gcongr; exact s.hC) hr s.floor_pos.le (by positivity)
structure Radio (j:s.Call) where
 u:𝓞 K
 c:K
 w:ℝ
 pos:0≤w
 strong:s.A*(s.t j)^2≤w+s.height j
 peak:j.1 u=exp (w+s.height j)
 half:Half c
 hit:c*u=1
 even:2∣u
 weak (σ:Arch K):row σ≠j.1 → ‖σ u‖ ≤ exp (w - s.far j)
lemma radios (w₀:ℝ): ∃ r: ∀ j,s.Radio j,∀ j,w₀≤(r j).w:= by
 have h (j): ∃ r:s.Radio j,w₀≤ r.w:= by
  obtain ⟨w,u,c,hw,peak,half,hit,even,weak⟩:= beacon j.1 (s.height j)
   (max w₀ (max 0 (s.A*(s.t j)^2 - s.height j))) (s.far j)
  obtain ⟨h0,hp,hs⟩:w₀≤w∧0≤w∧s.A*(s.t j)^2≤w+s.height j:= by
   simpa only [max_le_iff,sub_le_iff_le_add] using hw
  exact ⟨⟨u,c,w,hp,hs,peak,half,hit,even,weak⟩,h0⟩
 choose r hr using h
 exact ⟨r,hr⟩
namespace Radio
variable {s} {j:s.Call} (r:s.Radio j) {k:ℕ}
def signal (m:s.Msg k):𝓞 K :=
 if m.digit j=0 then 0 else r.u
lemma signal_even (m:s.Msg k):2∣r.signal m:= by
 unfold signal
 split
 · exact dvd_zero _
 · exact r.even
lemma decode (m:s.Msg k):r.c*r.signal m=m.digit j:= by
 rcases m.bits j with e|e
 · simp [signal,e]
 · simpa [signal,e] using r.hit
lemma level (m:s.Msg k) (σ:Arch K) :
  ‖σ (r.signal m)‖ ≤ ‖σ r.u‖ := by
 unfold signal
 split <;> simp
lemma tiny (σ:Arch K) (quiet: ¬(row σ=j.1∧s.thin j=true)) (m:s.Msg k) :
   ‖σ (r.signal m)‖ ≤ exp (r.w - s.sensitivity j σ):= by
 apply (r.level ..).trans
 rw [sensitivity]
 split
 · rename_i e
   change row σ r.u≤_
   rw [e,r.peak,height,ite_eq_right (fun h=>quiet ⟨e,h⟩)]
   exact le_rfl
 · exact r.weak _ ‹_›
lemma forecast (k:ℕ) (b:Band) (hb:s.floor≤b.a) (σ:Arch K) :
   Forecast b r.w (s.sensitivity j σ) (fun m:s.Msg k=>σ (r.signal m))
     (s.fee/s.a) (s.post (row σ)):= by
 by_cases h:row σ=j.1∧s.thin j=true
 · apply forecast_exact
   · intro m m' eqn
     rw [h.1] at eqn
     simp [signal,Msg.posted h.2 eqn]
   · intro m
     apply (r.level ..).trans
     change row σ r.u≤_
     rw [sensitivity,ite_eq_left h.1,h.1,r.peak,exp_le_exp]
     linarith [s.fee_covers h.2 hb]
 · exact forecast_zero _ _ _ _ _ _ (r.tiny σ h)
open scoped Classical in
def pool :=
 (HR.box (K:= K) 0 (fun σ=>4*exp (r.w+s.sensitivity j σ))).image
  (fun x:𝓞 K=>r.c*x)
def address:Address K where
 focus:= s.focus j
 t:= s.t j
 thin:= s.thin j
 pool:= r.pool
lemma pool_mem (x:𝓞 K) (hx: ∀ σ:Arch K,‖σ x‖ ≤ exp (r.w+s.sensitivity j σ)) :
  r.c*x∈r.pool:= by
 classical
 refine Finset.mem_image.mpr ⟨x,HR.mem_box.mpr (fun σ => ?_),rfl⟩
 rw [Pi.zero_apply,sub_zero]
 linarith [hx σ,abs_har_le σ x]
lemma calibrated (x:K) {a b:ℝ} (hx: ‖s.focus j x‖ ≤ exp a)
  (hab:a≤b+(r.w+s.height j)) :
  ‖s.focus j (r.c*x)‖ ≤ exp b:= by
 have hu: ‖s.focus j r.u‖ = exp (r.w+s.height j) :=
  (InfinitePlace.norm_embedding_eq ..).trans r.peak
 rw [← mul_le_mul_iff_left₀ (exp_pos (r.w+s.height j)),← exp_add,← hu,
  ← norm_mul,← map_mul,mul_right_comm,r.hit,one_mul]
 exact hx.trans (exp_le_exp.mpr hab)
lemma normal (x:𝓞 K) (hx: ∀ σ:Arch K,‖σ x‖ ≤ exp (r.w+s.sensitivity j σ)) :
  r.c*x∈r.pool ∧ ‖s.focus j (r.c*x)‖ ≤
   exp (if s.thin j then -s.A*(s.t j)^2 else 100*s.t j):= by
 refine ⟨r.pool_mem x hx,r.calibrated _ (hx _) ?_⟩
 rw [s.at_focus,height]
 split <;> linarith [s.t_pos j]
lemma special (x:𝓞 K) (hx: ∀ σ:Arch K,‖σ x‖ ≤ 1) :
   r.c*x∈r.pool ∧ ‖s.focus j (r.c*x)‖ ≤ exp (-s.A*(s.t j)^2):= by
 constructor
 · exact r.pool_mem x (fun σ=>(hx _).trans (one_le_exp_iff.mpr (by
    linarith [s.sensitivity_ge j σ,r.pos])))
 · exact r.calibrated _ ((hx _).trans_eq exp_zero.symm) (by linarith [r.strong])
end Radio
end Stage
end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
end
end
end
section
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open Arena HX HX.Obj
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}
variable {P : Board G}
set_option synthInstance.maxSize 2048 in
def Rebate (a : Body P X) (f : (HX.Hom (X) (Y))) (c : Body P Z) : Prop :=
 ∀ i j t u, OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq (P.prec) (a.refund f i j t u) (c.leak i j t u)
set_option synthInstance.maxSize 2048 in
structure Split (a : Body P X) (b : Body P Y) (c : Body P Z) (f : (HX.Hom (X) (Y))) : Prop where
 head : Bridge a b f
 tail : ∃ g, Bridge a c g
 rebate : Rebate a f c
 price : a.Ready → ∀ {l}, PL l → a.price l = b.price l + c.price l
variable {a : Body P X} {b : Body P Y} {c : Body P Z} {f : (HX.Hom (X) (Y))} {g : (HX.Hom (X) (Z))}
set_option synthInstance.maxSize 2048 in
lemma Split.super (s : Split a b c f) (k) :
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (b.energy k + c.energy k) (a.energy k) :=
 (b.fluidity.add c.fluidity).le a.fluidity (fun i j t u => by
  exact AlmostLE.trans (AlmostLE.add (AlmostLE.refl _)
   (AlmostEq.le (AlmostEq.symm (s.rebate i j t u)))) (s.head.refund i j t u)) k
set_option synthInstance.maxSize 2048 in
structure Shifter (f : (HX.Hom (X) (Y))) (g : (HX.Hom (X) (Z))) where
 map : X.Sub → X.Sub
 sup (U V) : map (U ⊔ V) = map U ⊔ map V
 kernel (U) : map U ≤ f.ker
 dim (U) : (map U).dim = (g.image U).dim
namespace Shifter
variable (s : Shifter f g)
set_option synthInstance.maxSize 2048 in
lemma mono : Monotone s.map :=
 fun _ _ l => sup_eq_right.mp (by rw [← s.sup,sup_eq_right.mpr l])
set_option synthInstance.maxSize 2048 in
lemma leak (U V) : (s.map U).leak (s.map V) = (g.image U).leak (g.image V) := by
 rw [Sub.leak_eq, Sub.leak_eq, ← s.sup, s.dim, g.image_sup, s.dim]
set_option synthInstance.maxSize 2048 in
lemma hull {U} (l : (HX.LeAt (NSA.Scale.eye (P.g) _) (s.map U) (U))) : (HX.LeAt (NSA.Scale.eye (P.g) _) (s.map U) (U ⊓ f.ker)) :=
 eye_into l (.of_le (s.kernel U))
set_option synthInstance.maxSize 2048 in
lemma total {U} (l : (HX.LeAt (NSA.Scale.eye (P.g) _) (s.map U) (U))) :
  OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) ((f.image U).dim + (g.image U).dim) (U.dim) := by
 rw [← s.dim]
 have t := AlmostLE.add (P.dim_le (s.hull l)) (AlmostLE.refl (f.image U).dim)
 rw [f.dim_inf_ker_add_image] at t
 rw [add_comm]
 exact t
set_option synthInstance.maxSize 2048 in
lemma stable {U} (h : a.Generated U)
  (m : ∀ k t, (HX.LeAt (NSA.Scale.eye (P.g) _) (s.map (a.sub k t)) (a.sub k t))) :
  (HX.LeAt (NSA.Scale.eye (P.g) _) (s.map U) (U)) := by
 induction h with
 | cut k t => exact m k t
 | sup _ _ i j => rw [s.sup]; exact eye_sup i j
 | inf _ _ i j =>
  exact eye_into ((LeAt.of_le (s.mono inf_le_left)).trans i)
   ((LeAt.of_le (s.mono inf_le_right)).trans j)
set_option synthInstance.maxSize 2048 in
private lemma price79 {r x y z u v w : G.R}
  (h : AlmostLE r (x+z) v) (e : AlmostLE r w (y+u)) :
  AlmostLE r (x-y+(z-u)) (v-w) := by
 have j := AlmostLE.add h e
 unfold AlmostLE at j ⊢
 rw [show x-y+(z-u)-(v-w) = x+z+w-(v+(y+u)) by ring]
 exact j
set_option synthInstance.maxSize 2048 in
set_option maxHeartbeats 520000 in
lemma split (h : Bridge a b f) (k : Bridge a c g)
   (m : ∀ i t, (HX.LeAt (NSA.Scale.eye (P.g) _) (s.map (a.sub i t)) (a.sub i t)))
   (len : ∀ t, OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) ((a.base.cut t).dim) ((b.base.cut t).dim + (c.base.cut t).dim)) :
   Split a b c f := by
 have full (i t) :
    OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (((a.run i).cut t).dim) (
     (f.image ((a.run i).cut t)).dim + (g.image ((a.run i).cut t)).dim) := by
   have l : OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) (((a.run i).cut t).dim) (((b.run i).cut t).dim + ((c.run i).cut t).dim) := by
    rw [a.length i,b.length i,c.length i]
    exact len t
   exact AlmostLE.trans l (AlmostLE.add
    (AlmostEq.le (AlmostEq.symm (P.dim_eq (h.cut i t))))
    (AlmostEq.le (AlmostEq.symm (P.dim_eq (k.cut i t)))))
 have shift (i t) : (HX.EqAt (NSA.Scale.eye (P.g) _) (a.sub i t ⊓ f.ker) (s.map (a.sub i t))) := by
   apply EqAt.symm
   apply P.equal (s.hull (m i t))
   rw [s.dim]
   unfold Body.sub
   have e := f.dim_inf_ker_add_image ((a.run i).cut t)
   have d := AlmostLE.add (full i t) (AlmostLE.refl (-(f.image ((a.run i).cut t)).dim))
   rw [← sub_eq_add_neg,← sub_eq_add_neg,add_comm (f.image _).dim,add_sub_cancel_right] at d
   rwa [← eq_sub_of_add_eq e] at d
 refine ⟨h,⟨g,k⟩,?_,?_⟩
 · intro i j t u
   rw [Body.refund, refund_both]
   apply AlmostEq.trans (P.leak_eq (shift i t) (shift j u))
   rw [s.leak]
   exact k.after i j t u
 · intro r l p
   have d (w) (q : PL w) : b.price w + c.price w ≤ a.price w := by
    obtain ⟨A,v,e,g⟩ := a.witness r q
    apply ((h.gain v e).add (k.gain v e)).le (a.gain r v (a.base_seen r) e (a.fit _))
    intro t
    unfold Body.base
    exact price79 (s.total (s.stable (g t) m)) (full P.o t)
   have n := d (-l) p.neg
   rw [a.price_neg,b.price_neg,c.price_neg] at n
   linarith [d l p]
end Shifter
set_option synthInstance.maxSize 2048 in
lemma dim_push (f : (HX.Hom (X) (Y))) (U : X.Sub) :
 (f.image U).dim = U.dim - (U ⊓ f.ker).dim := by linarith [f.dim_inf_ker_add_image U]
set_option synthInstance.maxSize 2048 in
def Shifter.ofEnd (u : (HX.Hom (X) (X))) (r : u.range ≤ f.ker) (e : u.ker = g.ker) :
  Shifter f g where
 map := u.image
 sup := u.image_sup
 kernel U := (u.image_le_range U).trans r
 dim U := by rw [dim_push,dim_push,e]
variable [C.Rolls]
set_option synthInstance.maxSize 2048 in
def Shifter.ofRoll (t) (r : X.rollIm t ≤ f.ker) (e : X.rollKer t = g.ker) :
  Shifter f g where
 map U := U.roll t
 sup U V := U.roll_sup V t
 kernel U := (Sub.roll_le_rollIm ..).trans r
 dim U := by rw [dim_push,U.dim_roll,e]
set_option synthInstance.maxSize 2048 in
lemma split_roll (h : Bridge a b f) (k : Bridge a c g)
  (t) (r : X.rollIm t ≤ f.ker) (e : X.rollKer t = g.ker)
  (len : ∀ s, OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (P.prec) ((a.base.cut s).dim) ((b.base.cut s).dim + (c.base.cut s).dim)) :
  Split a b c f :=
 (Shifter.ofRoll t r e).split h k (fun _ _ => .of_le (Sub.roll_le_self ..)) len
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
def span (ε x : (NSA.fixed ℝ)) := sts (x/ε)
lemma Size.span {ε x} (s : Size x ε) : HasSt (x / ε) (span ε x) := by
 apply has_sts
 have ne : ε ≠ 0 := fun e => s.1.ne' (Grow.eq_zero (e ▸ s.2.1))
 simpa only [div_eq_mul_inv,mul_inv_cancel₀ ne] using s.2.1.mul (Grow.refl ε⁻¹)
lemma Size.span_pos {ε x} (s : Size x ε) (e : 0 < ε) : 0 < Por.span ε x :=
 (HasSt.zero.lt s.span).mpr (by
  intro h
  have a : Grow 2 1 (x / ε) := by
   simpa only [div_eq_mul_inv,mul_inv_cancel₀ e.ne'] using s.2.2.mul (Grow.refl ε⁻¹)
  apply h
  rw [sub_zero,max_eq_left (div_pos s.1 e).le]
  exact a)
open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
variable [PlaceAPI]
 {z : Archive} {F : Cab z} {ξ ε : (NSA.fixed ℝ)} {r : Grove}
namespace Stage
variable (S : Stage F ξ ε r)
 {a b : Slot} {i j : ℤ} {w h : (NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
def rate (_S : Stage F ξ ε r) (w : (NSA.fixed ℝ)) := z.main.G.res (w * r.panelMass)
set_option synthInstance.maxSize 2048 in
def area (w h : (NSA.fixed ℝ)) := z.main.G.res h * S.rate w
private lemma resarea79 (G : Scale) {x y : Hy ℝ} (m : G.Mod x) (n : G.Mod y)
  (h : Grow 2 x y) : Grow 2 (G.res x) (G.res y) := by
 obtain ⟨k,w⟩ := h
 refine ⟨k,?_⟩
 have two : G.Mod 2 := by simpa only [one_add_one_eq_two] using G.mod_one.add G.mod_one
 simp only [abs_of_pos (show (0:Hy ℝ) < 2 by norm_num),
  abs_of_pos (show (0:G.R) < 2 by norm_num),max_self] at w ⊢
 have b := B35.res m.abs ((two.pow k).mul n.abs) w
 rw [Scale.res_abs m, Scale.res_mul (two.pow k) n.abs,
  Scale.res_pow two,Scale.res_ofNat,Scale.res_abs n] at b
 exact b
include S in
private lemma mat79 : z.main.G.Mod r.panelMass := B35.unif (S.mat.2.1.trans S.xi.2.1) _
set_option synthInstance.maxSize 2048 in
lemma rate_add {u} (W : Size w ε) (U : Size u ε) :
  S.rate (w+u) = S.rate w + S.rate u := by
 unfold rate
 rw [add_mul,Scale.res_add ((S.mod_size W).mul S.mat79) ((S.mod_size U).mul S.mat79)]
set_option synthInstance.maxSize 2048 in
lemma area_size (W : Size w ε) (H : Size h ε) :
   OAI.NumberTheory.RankCircuits.Growth.Grow (2) (S.board.m) (S.area w h) ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (S.area w h) (S.board.m) := by
 change OAI.NumberTheory.RankCircuits.Growth.Grow (2) (z.main.G.res (ε^2*r.panelMass)) (_) ∧ OAI.NumberTheory.RankCircuits.Growth.Grow (2) (_) (z.main.G.res (ε^2*r.panelMass))
 unfold area rate
 have m := ((B35.unif S.e.2.1 z.main.G).pow 2).mul S.mat79
 have n := (S.mod_size H).mul ((S.mod_size W).mul S.mat79)
 rw [← Scale.res_mul (S.mod_size H) ((S.mod_size W).mul S.mat79)]
 refine ⟨resarea79 _ m n ?_,resarea79 _ n m ?_⟩
 · rw [pow_two,mul_assoc]
   exact H.2.2.mul (W.2.2.mul (Grow.refl r.panelMass))
 · rw [pow_two,mul_assoc ε]
   exact H.2.1.mul (W.2.1.mul (Grow.refl r.panelMass))
set_option synthInstance.maxSize 2048 in
lemma area_mass (W : Size w ε) (H : Size h ε) :
  HasSt (S.area w h / S.board.m) (span ε w * span ε h) := by
 have eq : S.area w h / S.board.m =
    z.main.G.res ((w/ε)*(h/ε)) := by
  change z.main.G.res h * z.main.G.res (w*r.panelMass) / z.main.G.res (ε^2*r.panelMass) = _
  have m := ((B35.unif S.e.2.1 z.main.G).pow 2).mul S.mat79
  have nz : ¬ z.main.G.Tiny (ε^2*r.panelMass) := by
    intro u
    have p := S.board.size.1
    change 0 < z.main.G.res (ε^2*r.panelMass) at p
    exact p.ne' (B35.resTiny u)
  rw [← Scale.res_mul (S.mod_size H) ((S.mod_size W).mul S.mat79),
    ← Scale.res_div ((S.mod_size H).mul ((S.mod_size W).mul S.mat79)) m nz]
  · have x := S.mat.1.ne'
    have y := S.e.1.ne'
    congr 1; field_simp
 rw [eq]
 have t := W.span.mul H.span
 apply HasSt.val.mp
 refine HasSt.of_approx t (AlmostEq.symm ?_)
 exact fun q => Scale.res_approx (G:=z.main.G) t.bdd.weaken q.weaken
set_option synthInstance.maxSize 2048 in
structure Block (w h : (NSA.fixed ℝ)) (X : z.main.H.Obj) : Prop where
 width : Size w ε
 depth : Size h ε
 free : X.Free (z.main.G.res h) (S.rate w)
namespace Block
variable {S} {X Y Z : z.main.H.Obj}
set_option synthInstance.maxSize 2048 in
lemma dim (p : S.Block w h X) : X.dim = S.area w h := p.free.dim
set_option synthInstance.maxSize 2048 in
lemma sized (p : S.Block w h X) : S.board.Sized X := by
 rw [Board.Sized,p.dim]; exact S.area_size p.width p.depth
set_option synthInstance.maxSize 2048 in
lemma mass (p : S.Block w h X) (d : Body S.board X) :
  d.mass = span ε w * span ε h :=
 d.mass_st.unique (by rw [p.dim]; exact S.area_mass p.width p.depth)
variable {u v : (NSA.fixed ℝ)}
set_option synthInstance.maxSize 2048 in
lemma kernel (p : S.Block w h X) (q : S.Block w u Y)
   (le : z.main.G.res u ≤ z.main.G.res h) {f} (epi : (f : (HX.Hom (X) (Y))).Surjective) :
   X.rollIm (z.main.G.res u) = f.ker := by
 apply Obj.Sub.eq_of_le_of_dim_ge
 · rw [← Hom.preimage_bot, ← Hom.image_le, Hom.image_rollIm, epi.range,
    Obj.Sub.roll_top,q.free.kill]
 · have d := p.free.depth (z.main.G.res u)
   rw [max_eq_left (S.pos q.depth).le,min_eq_left le,← q.free.dim,Obj.depth] at d
   have k := f.dim_ker_add_range
   rw [epi.range,Sub.dim_top] at k
   linarith
set_option synthInstance.maxSize 2048 in
lemma split (p : S.Block w h X) (q : S.Block w u Y) (r : S.Block w v Z)
   {d : Body S.board X} {e : Body S.board Y} {s : Body S.board Z}
   (sum : h = u + v) {f g} (a : Bridge d e f) (b : Bridge d s g)
   (len : ∀ t, OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (z.main.G.res gS.v) ((d.base.cut t).dim) (
     (e.base.cut t).dim + (s.base.cut t).dim)) :
   Split d e s f := by
 have eq : z.main.G.res h = z.main.G.res u + z.main.G.res v :=
   sum.symm ▸ Scale.res_add (S.mod_size q.depth) (S.mod_size r.depth)
 apply split_roll a b (z.main.G.res u) (p.kernel q _ a.epi).le _ len
 · linarith [S.pos r.depth]
 · rw [p.free.ker,← p.kernel r _ b.epi,eq,add_sub_cancel_left]
   linarith [S.pos q.depth]
end Block
end Stage
end OAI.NumberTheory.RankCircuits.Por
end
end
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Por
open Growth NSA St MeasureTheory Velo
open HX HX.Obj
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj} {P : Board G}
namespace Body
variable {b : Body P X} {k : P.K}
set_option synthInstance.maxSize 2048 in
def pace (b : Body P X) (k : P.K) := sts (b.speed k)
set_option synthInstance.maxSize 2048 in
def fuel (b : Body P X) (k : P.K) := b.mass * b.pace k
set_option synthInstance.maxSize 2048 in
def Finite (b : Body P X) (k : P.K) := OAI.NumberTheory.RankCircuits.Growth.Grow (2) (b.speed k) (1)
set_option synthInstance.maxSize 2048 in
lemma Finite.st (h : b.Finite k) : HasSt (b.speed k) (b.pace k) := has_sts h
set_option synthInstance.maxSize 2048 in
lemma Finite.st_energy (h : b.Finite k) : HasSt (b.energy k) (b.fuel k) :=
 b.energy_st h.st
set_option synthInstance.maxSize 2048 in
lemma Finite.nn (h : b.Finite k) : 0 ≤ b.pace k :=
 (HasSt.zero.le h.st).mpr (AlmostLE.of_le (b.speed_nn _))
set_option synthInstance.maxSize 2048 in
lemma finite_of_energy (l : OAI.NumberTheory.RankCircuits.Growth.Grow (2) (b.energy k) (1)) : b.Finite k := by
 rw [energy_eq] at l
 unfold Finite
 have d : Grow 2 1 (X.dim/P.m) := by
  simpa only [div_eq_mul_inv,mul_inv_cancel₀ P.size.1.ne'] using b.size.1.mul (Grow.refl P.m⁻¹)
 exact Grow.trans (by simpa only [one_mul] using d.mul (Grow.refl (b.speed k))) l
end Body
variable {a : Body P X} {b : Body P Y} {c : Body P Z} {f : (HX.Hom (X) (Y))} {k : P.K}
set_option synthInstance.maxSize 2048 in
lemma Bridge.finite (p : Bridge a b f) (h : a.Finite k) : b.Finite k := by
 apply Body.finite_of_energy
 have t : AlmostLE 2 (b.energy k) (a.energy k) := fun q => p.energy k (Grow.weaken q)
 have u : Much 2 (max (b.energy k - a.energy k) 0) 1 := t
 have e := u.grow.add h.st_energy.bdd
 have q := Grow.of_abs_le (g:=(2:G.R)) (show |b.energy k| ≤
   |max (b.energy k - a.energy k) 0 + a.energy k| by
  rw [abs_of_nonneg (b.energy_nn k)]
  exact le_trans (by linarith [le_max_left (b.energy k - a.energy k) 0]) (le_abs_self _))
 exact q.trans e
set_option synthInstance.maxSize 2048 in
lemma Bridge.fuel (p : Bridge a b f) (h : a.Finite k) :
  b.fuel k ≤ a.fuel k :=
 ((p.finite h).st_energy.le h.st_energy).mpr (fun q => p.energy k (Grow.weaken q))
set_option synthInstance.maxSize 2048 in
lemma Split.fuel (s : Split a b c f) (h : a.Finite k) :
  b.fuel k + c.fuel k ≤ a.fuel k := by
 obtain ⟨_,t⟩ := s.tail
 apply (((s.head.finite h).st_energy.add (t.finite h).st_energy).le h.st_energy).mpr
 exact fun q => s.super k (Grow.weaken q)
end OAI.NumberTheory.RankCircuits.Por
end
end
end
