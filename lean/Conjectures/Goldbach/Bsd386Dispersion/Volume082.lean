import Conjectures.Goldbach.Bsd386Dispersion.Volume073
import Conjectures.Goldbach.Bsd386Dispersion.Volume074
import Conjectures.Goldbach.Bsd386Dispersion.Volume077
import Conjectures.Goldbach.Bsd386Dispersion.Volume078
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.Rank
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology CategoryTheory CategoryTheory MonoidalCategory
open scoped NNReal
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
variable {A:Arith} {X:A.C}
variable [Shifts A] [H.Good A]
namespace Game
lemma smooth [Bundle X] (g:Game X):
  {w | ¬ DifferentiableAt ℝ (g.value ⊤) w}.Countable:=by
 let r w:=size (g.great ⊤ w)
 have m:Monotone r:=fun _ _ h => size_mono (g.great_mono ⊤ h)
 have support w u:g.value ⊤ w+(u-w)*r w≤g.value ⊤ u:=by
  rw [← (g.wins_great ⊤ w).eq]
  unfold r
  rw [← score_add,add_sub_cancel]
  exact g.score_le (g.wins_great ⊤ w).toAllows _
 apply m.countable_not_continuousAt.mono
 intro w bad c
 apply bad
 suffices HasDerivAt (g.value ⊤) (r w) w from this.differentiableAt
 refine hasDerivAt_iff_tendsto_slope.mpr (Metric.tendsto_nhds.mpr (fun ε he => ?_))
 filter_upwards [self_mem_nhdsWithin,
  mem_nhdsWithin_of_mem_nhds (Metric.tendsto_nhds.mp c _ he)] with u (ne:u≠w) h
 rw [slope_def_field,Real.dist_eq,div_sub' (sub_ne_zero.mpr ne),abs_div,
  abs_of_nonneg (by linarith only [support w u]:0≤g.value ⊤ u-_-_),
  div_lt_iff₀ (abs_pos.mpr (sub_ne_zero.mpr ne))]
 rw [Real.dist_eq] at h
 refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right h
  (abs_pos.mpr (sub_ne_zero.mpr ne)))
 rw [← abs_mul]
 refine le_trans ?_ (le_abs_self _)
 linarith only [support u w]
lemma secant {c:ℝ → ℝ} {w r} (diff:HasDerivAt c r w) {ε} (he:0<ε):
  ∃ h δ:ℝ,0<δ ∧
   ∀ {Y : A.C} [Bundle Y] (g : Game Y) (v m : ℝ), 0 < m →
    (∀ s ∈ ({h,-h} : Set ℝ), g.value ⊤ (v+s) ≤ m * (c (w+s) + δ)) →
    ∀ x y,Rational x → Rational y →
     m*(c w-δ)≤g.score v x → m*(c w-δ)≤g.score v y →
     |size x - m*r| < m*ε ∧ dist x y < m*ε := by
 have e:0<ε/8:=by positivity
 have a:=diff.tendsto_slope_zero_right
 have b:=diff.tendsto_slope_zero_left.comp
  (show Tendsto Neg.neg (𝓝[>] 0) (𝓝[<] (0:ℝ)) by simpa using tendsto_neg_nhdsGT (a:=(0:ℝ)))
 obtain ⟨h,hh,p,q⟩:=(eventually_mem_nhdsWithin.and
  ((a.eventually_lt_const (lt_add_of_pos_right _ e)).and
   (b.eventually_const_lt (sub_lt_self _ e)))).exists
 change 0<h at hh
 simp only [Function.comp_apply,smul_eq_mul,inv_neg] at p q
 field_simp at p q
 refine ⟨h,_,mul_pos hh e,fun g v m hm up x y hx hy sx sy => ?_⟩
 have s:=up h (by simp)
 have t:=up (-h) (by simp)
 have P:=mul_lt_mul_of_pos_left p hm
 have Q:=mul_lt_mul_of_pos_left q hm
 have nn:=mul_pos hm (mul_pos hh he)
 constructor
 · have u:=g.score_le (Arena.allows_top hx) (v+h)
   have l:=g.score_le (Arena.allows_top hx) (v+ -h)
   rw [score_add] at u l
   rw [abs_lt]
   constructor
   · rw [← mul_lt_mul_iff_right₀ hh]
     linarith only [nn,l,t,sx,Q]
   · rw [← mul_lt_mul_iff_right₀ hh]
     linarith only [nn,u,s,sx,P]
 · have d:=g.dist_le (Arena.allows_top hx) (Arena.allows_top hy) v h
   rw [sub_eq_add_neg v] at d
   rw [← mul_lt_mul_iff_right₀ hh]
   linarith only [nn,d,s,t,sx,sy,P,Q]
lemma Wins.near [Bundle X] {g:Game X} {w r x} (hx:g.Wins ⊤ w x)
  (diff:HasDerivAt (g.value ⊤) r w) {ε} (he:0<ε):
  ∃ δ>0, ∀ y,Rational y → g.value ⊤ w-δ≤g.score w y →
   |size x-r| < ε∧dist x y<ε:=by
 obtain ⟨_,δ,pos,k⟩:=secant (A:=A) diff he
 refine ⟨δ,pos,fun y hy sy => ?_⟩
 simpa only [one_mul] using k g w 1 one_pos (fun _ _ => by simp [pos.le]) x y hx.rat hy
  (by rw [hx.eq]; simp [pos.le]) (by rwa [one_mul])
lemma Wins.unique [Bundle X] {g:Game X} {w r x y} (hx:g.Wins ⊤ w x)
  (diff:HasDerivAt (g.value ⊤) r w) (hy:g.Wins ⊤ w y):
  size x=r∧x=y:=by
 have e:max |size x-r| (dist x y)≤0:=by
  refine le_of_forall_pos_le_add fun ε he => ?_
  obtain ⟨_,p,k⟩:=hx.near diff he
  rw [zero_add]
  exact (max_lt_iff.mpr (k y hy.rat (by rw [hy.eq]; exact sub_le_self _ p.le))).le
 simpa [sub_eq_zero] using e
end Game
lemma low_rate (z:TimeAxis):
  Tendsto (fun n => (z*low n).R) atTop (𝓝 0):=by
 simpa [TimeType.R,Real.exp_add] using tendsto_low.const_mul z.R
variable [Neutral X]
namespace Demand
variable (d:Demand X) {w:ℝ}
open scoped NNReal
private lemma variation (f:Target X) {z x}
  (diff:DifferentiableAt ℝ ((d.bid z).value ⊤) w)
  (hx:(d.bid z).Wins ⊤ w x):
  Tendsto (fun b:ℝ≥0 => ((d.bid z).value ⊤ w -
   ((d.add f b).bid z).value ⊤ w)/b)
   (𝓝[>] 0) (𝓝 (dirDist x (f.f z))):=by
 let e b:=(d.add f b).bid z
 let y b:=(e b).great ⊤ w
 have hy b:(e b).Wins ⊤ w (y b):=(e b).wins_great ..
 have pc b v:(e b).score w v=(d.bid z).score w v-b*dirDist v (f.f z):=
  charge_score z (d.atZ z) (f.f z,b) w v
 have hi b:(d.bid z).value ⊤ w-(e b).value ⊤ w≤b*dirDist x (f.f z):=by
  have h:=(e b).score_le hx.toAllows w
  rw [pc,hx.eq] at h
  exact sub_le_comm.mp h
 have lim:Tendsto y (𝓝[>] 0) (𝓝 x):=by
  have t:Tendsto (fun b:ℝ≥0 => b*dirDist x (f.f z)) (𝓝[>] 0) (𝓝 0):=by
   rw [← zero_mul (dirDist x (f.f z))]
   exact (NNReal.continuous_coe.continuousWithinAt).mul_const _
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ,pos,k⟩:=hx.near diff.hasDerivAt he
  filter_upwards [t.eventually (ge_mem_nhds pos)] with b small
  rw [dist_comm]
  refine (k _ (hy b).rat ?_).2
  refine (sub_le_comm.mp ((hi b).trans small)).trans ?_
  rw [← (hy b).eq,pc]
  exact sub_le_self _ (mul_nonneg b.2 (dirDist_nonneg ..))
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
  ((continuous_dirDist.tendsto (x,f.f z)).comp (lim.prodMk_nhds tendsto_const_nhds))
  tendsto_const_nhds ?_ ?_
 · filter_upwards [self_mem_nhdsWithin] with b (pos:0<b)
   rw [le_div_iff₀ (show 0<(b:ℝ) from pos), ← (hy b).eq,pc]
   rw [Function.comp_apply]
   linarith only [(d.bid z).score_le (hy b).toAllows w]
 · filter_upwards [self_mem_nhdsWithin] with b (pos:0<b)
   rw [div_le_iff₀ (show 0<(b:ℝ) from pos),mul_comm]
   exact hi b
variable (T:Tape A) [T.Good]
include T
lemma separation (f:Target X) {z u x y}
  (sw:DifferentiableAt ℝ ((d.bid 1).value ⊤) w)
  (hx:(d.bid z).Wins ⊤ w x) (hy:(d.bid u).Wins ⊤ w y):
  dirDist x (f.f z)=dirDist y (f.f u):=by
 apply tendsto_nhds_unique (variation d f (by rwa [d.same T z 1]) hx)
 simp_rw [same T _ z u]
 exact variation d f (by rwa [d.same T u 1]) hy
variable (x:TimeAxis → Cut X) (hx : ∀ z,(d.bid z).Wins ⊤ w (x z))
 (sw:DifferentiableAt ℝ ((d.bid 1).value ⊤) w)
include hx sw
private lemma rank (z):size (x z)=size (x 1):=by
 have der:=sw.hasDerivAt
 let r:=deriv ((d.bid 1).value ⊤) w
 change HasDerivAt _ r w at der
 rw [((hx 1).unique der (hx 1)).1]
 rw [d.same T 1 z] at der
 exact ((hx z).unique der (hx z)).1
private lemma cyl (Y:A.C) [Neutral Y] {f} (hf:Act f) (z):
  dirDist (cylR Y (x z)) (f z)=dirDist (cylR Y (x 1)) (f 1):=by
 let e:Demand (Y ⊗ X):=Tilt.via d
  (fun t => ⟨fun u => cylR Y (t.f u),Act.top.tensor t.act⟩)
 have shape u:e.atZ u=(d.atZ u).via (cylR Y):=by
  simp only [atZ,e,Tilt.via]
  erw [List.map_map,List.map_map]
  rfl
 have value u:(e.bid u).value ⊤=fun a => P2.H.mass Y*(d.bid u).value ⊤ a:=by
  funext a
  rw [bid,bid,shape,value_cyl]
 have winner u:(e.bid u).Wins ⊤ w (cylR Y (x u)):=by
  refine ⟨Arena.allows_top ((rational_top Y).tensor (hx u).rat),?_⟩
  simp only [value]
  rw [← (hx u).eq,bid,bid,shape,score_cyl _ _ _ (hx u).rat]
 exact e.separation T ⟨_,hf⟩ (by rw [value]; exact sw.const_mul _)
  (winner z) (winner 1)
private lemma unvarying (Y:A.C) [Neutral Y] {k f} (hk:Act k)
  (hf:Act f) (inc : ∀ u,cylL (k u) X≤f u) (z):
  dist (box (k z:Cut Y) (x z)) (f z)=dist (box (k 1) (x 1)) (f 1):=by
 have formula u:
   dist (box (k u) (x u)) (f u) =
    2*dirDist (cylR Y (x u)) (f u)+size (f u)-size (box (k u) (x u)):=by
  let a:=box (k u) (x u)
  have e:a⊔f u=cylR Y (x u)⊔f u:=by
   change cylL _ _⊔cylR _ _⊔_=_
   rw [sup_comm (cylL ..),sup_assoc,sup_eq_right.mpr (inc u)]
  change dist a _=_-size a
  rw [LengthLattice.dist_eq,dirDist_eq_size_sup_sub, ← e]
  linarith only [size_inf_add_size_sup a (f u)]
 rw [formula,formula,d.cyl T x hx sw Y hf z,hf.rank z,
  box_size,box_size,hk.rank z,d.rank T x hx sw z]
omit T sw in
private lemma cheap_winner (hw:0<w) (u):Cheap (lo x u):=by
 have b z : -(w*P2.H.mass X)*z.R≤cutDeg (x z):=by
  have k:=(d.bid z).score_le (Arena.allows_top (rational_bot _)) w
  rw [← (hx z).eq,bid,offer_score,offer_score] at k
  simp only [cutDeg_bot,zero_div,size_bot,mul_zero,toll_bot] at k
  rw [← le_div_iff₀ z.R_pos]
  linarith only [k,toll_nonneg (d.atZ z) (x z),
   mul_le_mul_of_nonneg_left (size_cut_le (x z)) hw.le]
 have l:=(low_rate u).const_mul (-(w*P2.H.mass X))
 rw [mul_zero] at l
 exact Free.toCheap ⟨fun _ => (hx _).rat,
  tendsto_of_tendsto_of_tendsto_of_le_of_le l tendsto_const_nhds
   (fun _ => b _) (fun _ => cutDeg_nonpos _)⟩
open Lens in
private lemma unbox (hw:0<w):Act x:=by
 refine Act.unwrap (d.cheap_winner x hx hw) (fun ε he => ?_)
 obtain ⟨_,δ,pos,k⟩:=Game.secant (A:=A) sw.hasDerivAt (half_pos he)
 let η:=min (δ/4) (ε/2)
 have hη:0<η:=by unfold η; positivity
 have small:η≤δ/4:=min_le_left ..
 obtain ⟨ts,err,lsc,eq⟩:=d.repeats hη
 have l:=(error_lower ts).trans err
 have v:P2.H.mass X * √(variance ts)≤η:=
  (le_add_of_nonneg_left (loss_nn ts)).trans err
 have:=deep_ne T 1 hw
 obtain ⟨q,f,U,Y,sol,rat,dy,val,mx,cyl⟩:=
  (upper T w 1 ts lsc (hx 1).rat hη).exists
 have low:=sol.lower 1
 rw [value_congr 1 (eq 1), ← bid] at low mx
 rw [score_congr 1 (eq 1), ← bid,(hx 1).eq] at cyl
 have eqI:dist (cylR _ (x 1)) (q.proj Y)<q.m*(ε/2):=by
  refine (k f 0 _ q.pos (fun s _ => ?_) _ _
   ((rational_top _).tensor (hx 1).rat) (rat.push _) ?_ ?_).2
  · rw [zero_add,mul_add]
    exact (sub_le_iff_le_add'.mp (le_trans (le_abs_self _) (mx s))).trans
     (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by linarith only [small,v,hη]) q.pos.le))
  · rw [← cylR]
    linarith only [(abs_le.mp cyl).1,mul_le_mul_of_nonneg_left
     (show η≤δ by linarith only [small,hη]) q.pos.le]
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [small,hη,l,low]) q.pos.le) val
 have hk:=Act.kernel T w q.lsc.nonneg
 obtain ⟨g,hg,hg1,_⟩:=sol.orbit
 have hu:=(hk.tensor Act.top).sup hg
 have r:q.p.right 1=q.p:=by apply Profile.ext; intro z; simp
 refine ⟨T.obj w,inferInstance,_,q.m,_,hk,q.pos,(fun z => ?_),hu,fun z => ?_⟩
 · rw [hk.rank z,r]; exact q.codim
 · rw [d.unvarying T x hx sw _ hk hu (fun _ => le_sup_left) z,hg1,r]
   have close:=dist_sup_le_add (q.shield X) (q.shield X) Y U
   rw [dist_self,zero_add,dist_comm Y] at close
   refine (dist_triangle ..).trans ((add_le_add
    ((q.dist_box ..).trans eqI.le) (close.trans (dy.trans
     (mul_le_mul_of_nonneg_left (show η≤ε/2 from min_le_right ..) q.pos.le)))).trans_eq ?_)
   ring
end Demand
private lemma both {P:ℝ → Prop} (h:{x | ¬P x}.Countable) (w:ℝ):
  (∃ᶠ x in 𝓝[>] w,P x) ∧ ∃ᶠ x in 𝓝[<] w,P x:=by
 have bad {a b:ℝ} (lt:a<b) (s:Set.Ioo a b⊆{x | ¬P x}):False:=by
  have m:=(h.mono s).measure_zero MeasureTheory.volume
  rw [Real.volume_Ioo] at m
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr lt)).ne' m
 constructor
 · intro k; obtain ⟨_,lt,s⟩:=mem_nhdsGT_iff_exists_Ioo_subset.mp k
   exact bad lt s
 · intro k; obtain ⟨_,lt,s⟩:=mem_nhdsLT_iff_exists_Ioo_subset.mp k
   exact bad lt s
structure Transport (d:Demand X) (a:TimeAxis → Arena X):Prop where
 eq z:(d.bid z).value (a z)=(d.bid 1).value (a 1)
 great w:Act (fun z => (d.bid z).great (a z) w)
 least w:Act (fun z => (d.bid z).least (a z) w)
namespace Transport
open Arena
private lemma recover {d:Demand X} {a}
  (he : ∀ z,(d.bid z).value (a z)=(d.bid 1).value (a 1))
  {P:ℝ → Prop} (c:{w | ¬ P w}.Countable)
  (h : ∀ w,P w → ∃ f,Act f ∧ ∀ z,(d.bid z).Wins (a z) w (f z)):
  Transport d a:=by
 have s w : ∃ f,(P w → Act f) ∧ ∀ z,(d.bid z).Wins (a z) w (f z):=by
  by_cases p:P w
  · simpa [p] using h w p
  · exact ⟨_,fun e => (p e).elim,fun z => Game.wins_great ..⟩
 choose f hf win using s
 exact ⟨he,fun w => Act.closed.mem_of_frequently_of_tendsto ((both c w).1.mono hf)
  (tendsto_pi_nhds.mpr fun z => Game.tendsto_great _ (fun v => win v z) _),
  fun w => Act.closed.mem_of_frequently_of_tendsto ((both c w).2.mono hf)
  (tendsto_pi_nhds.mpr fun z => Game.tendsto_least _ (fun v => win v z) _)⟩
variable (T:Tape A) [T.Good] (d:Demand X)
include T
lemma unconstrained:Transport d (fun _ => ⊤):=by
 refine recover (fun z => d.same T z 1) ((d.bid 1).smooth) fun w sw => ?_
 rcases le_or_gt w 0 with hw|hw
 · refine ⟨_,Act.bot,fun z => ⟨allows_top (rational_bot _), ?_⟩⟩
   exact Eq.trans (by simp [Demand.bid,offer_score])
    (value_zero z (d.atZ z) ⊤ hw).symm
 · have win z:=(d.bid z).wins_great ⊤ w
   exact ⟨_,d.unbox T _ win sw hw,win⟩
private lemma capped (f:Target X):Transport d (fun z => cap (f.f z)):=by
 let e:=d.add f
 have force z w:
   Tendsto (fun u => ((e u).bid z).value ⊤ w) atTop
    (𝓝 ((d.bid z).value (cap (f.f z)) w)) ∧
    Tendsto (fun u => ((e u).bid z).great ⊤ w) atTop
     (𝓝 ((d.bid z).great (cap (f.f z)) w)):=
  force_cap z (d.atZ z) w (f.f z)
 refine recover (fun z => ?_) (P:=fun _ => True) (by simp) fun w _ => ?_
 · exact funext fun w => tendsto_nhds_unique
    ((force z w).1.congr (fun u => congrFun ((unconstrained T (e u)).eq z) w))
    (force 1 w).1
 · exact ⟨_,Act.closed.mem_of_tendsto (tendsto_pi_nhds.mpr (fun z => (force z w).2))
    (.of_forall fun u => (unconstrained T (e u)).great w),fun z => Game.wins_great ..⟩
lemma interval (a:TimeAxis → Arena X) (lo:Act fun z => (a z).lo)
  (hi:Act fun z => (a z).hi):Transport d a:=by
 let e:=d.add ⟨_,lo⟩
 let b z:=cap (a z).hi
 have t u:Transport (e u) b:=capped T _ ⟨_,hi⟩
 have force z w:
   Tendsto (fun u => ((e u).bid z).value (b z) (w+u)-u*size (a z).lo)
    atTop (𝓝 ((d.bid z).value (a z) w)) ∧
    Tendsto (fun u => ((e u).bid z).least (b z) (w+u)) atTop
     (𝓝 ((d.bid z).least (a z) w)):=
  force_lo z (d.atZ z) w (a z)
 refine recover (fun z => ?_) (P:=fun _ => True) (by simp) fun w _ => ?_
 · have sz:size (a z).lo=size (a 1).lo:=lo.rank z
   exact funext fun w => tendsto_nhds_unique
    ((force z w).1.congr (fun u => by rw [(t u).eq z,sz]))
    (force 1 w).1
 · exact ⟨_,Act.closed.mem_of_tendsto (tendsto_pi_nhds.mpr (fun z => (force z w).2))
    (.of_forall fun u => (t u).least _),fun z => Game.wins_least ..⟩
end Transport
namespace Act
variable (T:Tape A) [T.Good]
include T
lemma optimize (a:TimeAxis → Arena X) (lo:Act fun z => (a z).lo)
  (hi:Act fun z => (a z).hi) (r:ℝ):
  (∀ z,betweenH (a z).lo (a z).hi (z.R*r) =
   z.R*betweenH (a 1).lo (a 1).hi r) ∧
  Act (fun z => betweenGE (a z).lo (a z).hi (z.R*r)) ∧
  Act (fun z => betweenGT (a z).lo (a z).hi (z.R*r)):=by
 have tr:=Transport.interval T Demand.empty a lo hi
 simp_rw [← plain_great, ← plain_least]
 refine ⟨fun z => ?_,tr.great _,tr.least _⟩
 have e:(offer 1 []).value (a 1) r=betweenH (a 1).lo (a 1).hi r:=by
  simpa [TimeType.R] using plain_value 1 (a 1) r
 rw [← plain_value, ← e,mul_comm z.R]
 exact congrArg (· * z.R) (congrFun (tr.eq z) r)
end Act
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] {X:A.C} [Neutral X]
namespace Target
variable (f:Target X) (T:Tape A) (w:ℝ)
abbrev cap:=Arena.cap (f.f 1)
variable [H.Good A]
def value (ts:List (Test X)):=
 (offer 1 (bill ts 1)).value f.cap w
@[simp] lemma value_nil:f.value w []=Hcut (f.f 1) w:=plain_cap ..
variable {T} [T.Good] {w} {U Y:Cut (T.obj w ⊗ X)}
private lemma enforce (T:Tape A) [T.Good] (w:ℝ) (us:List (Test X)) {δ} (hd:0<δ):
  ∀ᶠ b:ℝ≥0 in atTop, ∀ ts,Targets ts f → weight ts=b →
   ∃ I,Solution T w (ts ++ us) I ∧
    size I≤f.value w us+error ts+error us+δ:=by
 filter_upwards [(force_cap 1 (bill us 1) w (f.f 1)).1.eventually
  (gt_mem_nhds (lt_add_of_pos_right _ (half_pos hd)))] with b hb ts ht wt
 change _<f.value w us+δ/2 at hb
 obtain ⟨I,s,hI⟩:=rank_upper T w 1 (ts ++ us) (half_pos hd)
 rw [value_congr 1 (c:=(f.f 1,b) :: bill us 1) (by ext; simp [ht.toll_eq,wt])] at hI
 exact ⟨I,s,by linarith [error_append ts us]⟩
def Near (ε:ℝ) (U:Cut (T.obj w ⊗ X)):Prop:=
 size U≤Hcut (f.f 1) w+ε ∧
  ∃ ts,Targets ts f∧loss ts≤ε∧Solution T w ts U
private lemma produce (T:Tape A) [T.Good] (w:ℝ) (us:List (Test X)) {δ} (hd:0<δ):
  ∃ b:ℝ≥0, ∀ ts,Targets ts f → weight ts=b → error ts≤δ →
   ∃ U Y,f.Near (3*δ) U∧Solution T w ts U∧Solution T w us Y ∧
    size (U⊓Y)≤f.value w us+error us+3*δ:=by
 obtain ⟨b,h,g⟩:=((f.enforce T w [] hd).and (f.enforce T w us hd)).exists
 refine ⟨b,fun ts ht wt err => ?_⟩
 obtain ⟨V,s,k⟩:=h ts ht wt
 rw [List.append_nil] at s
 rw [value_nil,show error ([]:List (Test X))=0 by simp [error]] at k
 obtain ⟨I,t₀,l⟩:=g ts ht wt
 obtain ⟨W,Y,t,y,rfl⟩:=solution_append.mp t₀
 obtain ⟨U,r,v,z⟩:=simultaneous s t (rational_top _).visible y.visible hd
 rw [inf_top_eq,inf_top_eq] at v
 exact ⟨U,Y,⟨by linarith,ts,ht,by linarith [error_lower ts],r⟩,r,y,by linarith⟩
private lemma joint (T:Tape A) [T.Good] (w:ℝ) (us:List (Test X)) {δ} (hd:0<δ):
  ∃ U Y,f.Near δ U∧Solution T w us Y∧size (U⊓Y)≤f.value w us+error us+δ:=by
 have p:0<δ/3:=by positivity
 obtain ⟨b,h⟩:=f.produce T w us p
 rw [show 3*(δ/3)=δ by ring] at h
 obtain ⟨ts,t,k,e,-⟩:=repeat_one f b p
 obtain ⟨U,Y,n,-,s,l⟩:=h ts t k e
 exact ⟨U,Y,n,s,l⟩
private lemma append_value {ts} (t:Targets ts f) (us) (w):
  f.value w us=f.value w (ts ++ us):=by
 have h x (hx:f.cap.Allows x):
   (offer 1 (bill (ts ++ us) 1)).score w x=(offer 1 (bill us 1)).score w x:=by
  have:dirDist x (f.f 1)=0:=dirDist_eq_zero.mpr hx.right
  simp [offer_score,t.toll_eq,this]
 apply le_antisymm
 · exact Game.value_le _ fun x hx => by rw [← h x hx]; exact Game.score_le _ hx w
 · exact Game.value_le _ fun x hx => by rw [h x hx]; exact Game.score_le _ hx w
variable {f} {ε δ:ℝ}
private lemma Near.lower (h:f.Near ε U) {us} (s:Solution T w us Y):
  f.value w us ≤ size (U ⊓ Y) + ε + loss us := by
 obtain ⟨ts,t,e,r⟩:=h.2
 rw [append_value f t]
 refine le_trans ?_ ((r.append s).lower 1 |>.trans ?_)
 · exact Game.value_le _ fun _ hx => Game.score_le _ (Arena.allows_top hx.rat) _
 rw [loss_append]
 linarith
lemma Near.close (h:f.Near ε U) (g:f.Near δ Y):dist U Y≤3*(ε+δ):=by
 obtain ⟨ts,t,e,r⟩:=g.2
 have k:=h.lower r
 have l:=f.append_value t [] w
 rw [value_nil,List.append_nil] at l
 rw [dist_eq_dirDist_add,dirDist,dirDist,inf_comm Y]
 linarith [h.1,g.1]
variable (f T w)
private lemma limit:
  ∃ G:Cut (T.obj w ⊗ X), ∀ ε U,f.Near ε U → dist G U≤3*ε:=by
 let d (n:ℕ):=1/(n+1:ℝ)
 have lim:Tendsto d atTop (𝓝 0):=tendsto_one_div_add_atTop_nhds_zero_nat
 choose s _ h using fun n => f.joint T w [] (show 0<d n by unfold d; positivity)
 obtain ⟨G,hG⟩:=cauchySeq_tendsto_of_complete (u:=s) (by
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨n,hn⟩:=eventually_atTop.mp ((tendsto_order.1 lim).2 (ε/6) (by positivity))
  exact ⟨n,fun i hi j hj => ((h i).1.close (h j).1).trans_lt (by linarith [hn i hi,hn j hj])⟩)
 refine ⟨G,fun ε U k => ?_⟩
 simpa using le_of_tendsto_of_tendsto' (hG.dist tendsto_const_nhds)
  ((lim.add_const ε).const_mul 3) (fun n => (h n).1.close k)
def sectionCut:=(limit f T w).choose
variable {f T w} in
lemma Near.distance (h:f.Near ε U):dist (f.sectionCut T w) U≤3*ε:=
 (limit f T w).choose_spec _ _ h
variable {T w} in
lemma lower {ts} (s:Solution T w ts Y):
  f.value w ts ≤ size (f.sectionCut T w ⊓ Y) + loss ts := by
 refine le_of_forall_pos_le_add fun δ hd => ?_
 obtain ⟨U,_,h,-⟩:=f.joint T w [] (show 0<δ/4 by positivity)
 have l:=h.distance
 rw [dist_comm] at l
 have:=(size_sub_le_dist ..).trans ((dist_inf_right_le _ _ Y).trans l)
 linarith [h.lower s]
lemma upper (ts) (he:0<ε):
  ∃ Y,Solution T w ts Y∧size (f.sectionCut T w⊓Y)≤f.value w ts+error ts+ε:=by
 obtain ⟨U,Y,h,s,l⟩:=f.joint T w ts (show 0<ε/4 by positivity)
 have:=(size_sub_le_dist ..).trans ((dist_inf_right_le _ _ Y).trans h.distance)
 exact ⟨Y,s,by linarith⟩
lemma rank:size (f.sectionCut T w)=Hcut (f.f 1) w:=by
 apply le_antisymm
 · refine le_of_forall_pos_le_add fun ε he => ?_
   obtain ⟨Y,s,k⟩:=f.upper T w [] he
   cases s
   simpa [error] using k
 · simpa using f.lower (Solution.nil (T:=T) (w:=w))
end Target
omit [Shifts A] in
lemma Cheap.clear {U:Cut X} (h:Cheap (fun _ => U)):Clear U:=by
 obtain ⟨v,g,l⟩:=h.approx
 have:Tendsto v atTop (𝓝 U):=tendsto_iff_dist_tendsto_zero.mpr (by simpa [dist_comm U] using l)
 obtain ⟨r,d⟩:=le_cutDeg_of_tendsto this g.cheap (.of_forall fun n => ⟨g.rat n,le_rfl⟩)
 exact ⟨r,(cutDeg_nonpos _).antisymm d⟩
namespace Target
variable [H.Good A] (f:Target X) (T:Tape A) [T.Good] (w:ℝ)
lemma clear:Clear (f.sectionCut T w):=by
 suffices h:Act (fun _ => f.sectionCut T w) from Cheap.clear (h.cheap 1)
 refine Act.close fun ε he => ?_
 obtain ⟨U,_,⟨k,ts,t,e,s⟩,-⟩:=f.joint T w [] (show 0<ε/3 by positivity)
 obtain ⟨g,a,o,r⟩:=s.orbit
 refine ⟨g,a,fun z => ?_⟩
 have h:f.Near (ε/3) (g z):=⟨by rw [a.rank z,o]; exact k,ts,t,e,r z⟩
 linarith [h.distance]
lemma singleton (t:Test X) (z):
  f.value w [t] - t.loss ≤ size (f.sectionCut T w ⊓ t.rect T w z) ∧
  size (f.sectionCut T w⊓t.rect T w z)≤f.value w [t]+error [t]:=by
 constructor
 · rw [sub_le_iff_le_add]
   simpa using f.lower (.cons t z (.nil (T:=T) (w:=w)))
 · refine le_of_forall_pos_le_add fun ε he => ?_
   obtain ⟨Y,s,k⟩:=f.upper T w [t] he
   cases s with
   | cons _ y r =>
     cases r
     rw [inf_top_eq] at k
     have e:=((Act.clear (f.clear T w)).inf (t.rect_act T w)).rank
     rwa [e z, ← e y]
private lemma prior_value {m:Profile} (hm:m.Basic):
  f.value w [prior hm]=Hcut (f.f 1) (w-m.mu):=by
 have h (x:Cut X):(offer 1 (bill [prior hm] 1)).score w x =
   (offer 1 []).score (w-m.mu) x:=by
  rw [offer_score,offer_score,toll_bill]
  simp [prior,Test.b]
  ring
 rw [← plain_cap]
 apply le_antisymm
 · exact Game.value_le _ fun x hx => by rw [h]; exact Game.score_le _ hx _
 · exact Game.value_le _ fun x hx => by rw [← h]; exact Game.score_le _ hx _
lemma prior_size {m:Profile} (hm:m.Basic):
  size (f.sectionCut T w⊓cylL (T.kernel w m) X)=Hcut (f.f 1) (w-m.mu):=by
 have l:=f.singleton T w (prior hm) 1
 rw [prior_value] at l
 simp [Test.loss,prior,error,Test.radius,Test.rect] at l
 exact l.2.antisymm l.1
lemma leak {p:Profile} (hp:p.Basic) {e:ℝ} (he:0≤e)
  (h:Margin f.f p e) (z):
  dirDist (f.sectionCut T w) (box (T.kernel w (p.right z)) (f.f z))≤p.mu*e:=by
 let t:Test X:=⟨f,p,hp,e,he,h⟩
 have l:=(f.singleton T w t z).1
 have k:=f.append_value (show Targets [t] f by simp [Targets,t]) [] w
 rw [value_nil,List.append_nil] at k
 rw [← k, ← f.rank T] at l
 change dirDist _ (t.rect T w z)≤t.loss
 linarith [size_inf_add_dirDist (f.sectionCut T w) (t.rect T w z)]
variable {F:Level}
lemma thin (lev:Function.FactorsThrough f.f F.resTime) {ε} (he:0<ε):
  ∃ δ>0, ∀ w z {p:Profile},p.Basic → p.Within F z δ →
  dirDist (f.sectionCut T w) (box (T.kernel w p) (f.f z))≤p.mu*ε:=by
 obtain ⟨d,hd,h⟩:=f.act.thin_level lev he
 refine ⟨d,hd,fun w z p hp wi => ?_⟩
 simpa [Profile.right_right] using f.leak T w (hp.right z⁻¹) he.le (h _ (by simpa using wi.right z⁻¹)) z
variable {T w} {Y U:Cut (T.obj w ⊗ X)}
omit [H.Good A] [T.Good] in
private lemma sum {ts:List (Test X)} (s:Solution T w ts U) {e:ℝ}
  (h : ∀ t∈ts, ∀ z,dirDist Y (t.rect T w z)≤t.b*e):
  dirDist Y U≤weight ts*e:=by
 induction s with
 | nil => simp [weight]
 | @cons t z ts U _ ih =>
   specialize ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
   rw [dirDist_inf,show weight (t::ts)=t.b+weight ts by simp [weight],add_mul]
   exact add_le_add (h t (by simp) z) ((dirDist_mono inf_le_left le_rfl).trans ih)
lemma passes (lev:Function.FactorsThrough f.f F.resTime):
  T.Passes F f.f Y ↔ Y≤f.sectionCut T w:=by
 refine ⟨fun h => dirDist_eq_zero.mp (le_antisymm ?_ (dirDist_nonneg ..)), ?_⟩
 · refine le_of_forall_pos_le_add fun ε he => ?_
   have hd:0<ε/12:=by positivity
   obtain ⟨b,k⟩:=f.produce T w [] hd
   obtain ⟨e,he',eb⟩:=shrink (b:ℝ) hd
   obtain ⟨d,hd',p⟩:=h e he'
   obtain ⟨ts,t,wt,l,m⟩:=repeat_level f lev b hd hd'
   obtain ⟨U,_,n,s,-⟩:=k ts t wt l
   have g:dirDist Y U≤weight ts*e:=by
    refine sum s fun u hu z => ?_
    obtain ⟨-,a,i⟩:=m u hu
    rw [Test.rect,t u hu]
    simpa [Test.b,box,cylL,cylR] using p z (u.basic.right z) (a.right z) (by simpa using i.right z)
   rw [wt,mul_comm] at g
   refine (dirDist_triangle Y U _).trans ?_
   have l:=n.distance
   rw [dist_comm] at l
   linarith only [he,g.trans eb,(dirDist_le_dist ..).trans l]
 · intro h ε he
   obtain ⟨δ,d,k⟩:=f.thin T lev he
   exact ⟨δ,d,fun z _ p _ i => (dirDist_mono h le_rfl).trans (k w z p i)⟩
end Target
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H.Packet
open Filter MeasureTheory Real
def angleCost (C:ℕ):=300000+3200000*(sourceCost C+1)
lemma angleCost_pos (C):0<angleCost C:=by
 have:=sourceCost_pos C
 unfold angleCost; positivity
namespace Port
variable {τ:Dial} (p:Port τ) (S:Surface) {a:ℝ} (ha:0<a)
  (Y:Aspect) (s:Slit τ)
def target:Hood where
 f u:=p.bill S a (τ.T/10) Y.target (s.atFrame u)
 cap:=τ.T/10*(s.share*(S.d*log p.n))
 nonneg u:=p.nonneg S ha.le (by have:=τ.pos; positivity) _ _
 bounded u:=by
  rw [← s.share_at u]
  exact S.bill_upper ha.le (by have:=τ.pos; positivity) p.safe
def claim:=
 (p.target S ha Y s).mean-300000*S.d*(p.m*s.share)
lemma claim_one {X:Set ℝ} (c:Frame → Sector) (v:Frame)
  (hit : ∀ u, ∀ x∈X,τ.Hits x (c u) (s.atFrame (u*v))):
  Receipt X (p.claim S ha Y s) (fun u x => p.bill S a (τ.T/2) (τ.source Y x) (c u)):=by
 refine Receipt.shift _ v _ ?_
 intro u x hx
 filter_upwards [s.around (hit u x hx)] with w close
 rw [← s.share_at w]
 exact p.turn S ha Y close
lemma collective (g:Spread s.e τ.η)
  (large:2*g.k*τ.T≤1000*τ.η*p.m)
  (l r:ℝ) (hl:0≤l) (lr:l≤r) (hr:r≤1) (near:r≤l+τ.η):
  Receipt (Set.Icc l r) (s.k*p.claim S ha Y s) (fun u x =>
   1000*τ.η*(p.bill S a (τ.T/2) (τ.source Y x) (.full (u.turn s.e))+S.d*p.m)):=by
 obtain ⟨f,mono,low,last,hits⟩:=s.grid hl lr hr near
 let B x:=p.bill S a (τ.T/2) (τ.source Y x)
 have toll x:Toll (B x) (2*(τ.T/2)*S.d):=
  p.toll S ha (half_pos τ.pos).le (τ.mild Y x)
 let c j a b (u:Frame):=Sector.slab (u.turn s.e) (u.turn (g.n j)) (f a) (f b)
 have fine j (i:Fin s.k):Receipt (Set.Icc l r) (p.claim S ha Y s)
   (fun u x => B x (c j i (i.val+1) u)):=by
  obtain ⟨v,h⟩:=hits _ (g.perp j) i
  exact p.claim_one S ha Y s _ v h
 have broad j:Receipt (Set.Icc l r) (s.k*p.claim S ha Y s)
   (fun u x => B x (c j 0 s.k u)):=
  (Receipt.fin (fine j)).mono (fun u x _ =>
   (toll x).slab_partition ((u.inner_map_map ..).trans (g.perp j)) f mono s.k)
 refine (Receipt.weighted broad g.nn g.one).mono ?_
 intro u x _
 simp only [c,last]
 apply ((toll x).incidence g.nn g.one (u.turn s.e) (fun j => u.turn (g.n j)) _ _
  (mul_nonneg (by norm_num) τ.η_pos.le) (g.incidence u low)).trans
 rw [Fintype.card_fin]
 have sd:=S.pos
 unfold B
 linear_combination S.d*large
open intervalIntegral
lemma angle {C:ℕ} {R:ℝ} (h:p.Smooth S C R) (hr:1≤R)
  (g:Spread s.e τ.η) (large:2*g.k*τ.T≤1000*τ.η*p.m):
  (p.target S ha Y s).mean≤angleCost C*S.d*R*p.m*s.share:=by
 have d:=S.pos
 have m:=p.pos
 have e:=τ.η_pos
 have paid:s.k*p.claim S ha Y s ≤
   1000*τ.η*((sourceCost C+1)*S.d*R*p.m):=by
  refine Receipt.average τ.η_pos (p.collective S ha Y s g large) (fun u => ?_)
  obtain ⟨f,i,v,w⟩:=h.majorant hr Y (u.turn s.e) ha
  refine ⟨fun x => 1000*τ.η*(f x+S.d*p.m),
   (i.add intervalIntegrable_const).const_mul _, ?_, ?_⟩
  · rw [intervalIntegral.integral_const_mul,integral_add i intervalIntegrable_const,
     intervalIntegral.integral_const,sub_zero,one_smul]
    linear_combination (1000*τ.η)*v+(1000*τ.η*S.d*p.m)*hr
  · intro x hx
    exact mul_le_mul_of_nonneg_left (add_le_add (w x hx) le_rfl) (by positivity)
 have cost:=sourceCost_pos C
 have share:=s.share_pos
 have R0:=zero_lt_one.trans_le hr
 rw [angleCost]
 apply le_of_mul_le_mul_left _ s.k_pos
 unfold claim at paid
 linear_combination paid+(1000*((sourceCost C+1)*S.d*R*p.m))*s.k_low +
  (s.k*300000*S.d*p.m*s.share)*hr
end Port
def Port.Success {τ:Dial} (p:Port τ) (S:Surface) (C:ℕ) (R:ℝ) (e:Axis):Prop:=
 ∀ {a},(ha:0<a) → (Y:Aspect) → (s:Slit τ) → s.e=e →
  (p.target S ha Y s).mean≤angleCost C*S.d*R*p.m*s.share
lemma Rig.angle {S:Surface} {C:ℕ} {R:ℝ} (h:Rig S C R)
  (τ:Dial) (e:Axis):
  ∀ᶠ m in atTop, ∃ p:Port τ,p.m=m∧p.Success S C R e:=by
 obtain ⟨g⟩:=spread e τ.η_pos (by linarith [τ.tiny])
 have threshold:=tendsto_natCast_atTop_atTop (R:=ℝ)
 filter_upwards [h.smooth τ,threshold.eventually
  (eventually_ge_atTop (2*g.k*τ.T/(1000*τ.η)))] with m good large
 obtain ⟨p,rfl,hp⟩:=good
 refine ⟨p,rfl,?_⟩
 intro a ha Y s eq
 subst e
 exact p.angle S ha Y s hp h.grain g
  ((div_le_iff₀' (mul_pos (by norm_num) τ.η_pos)).mp large)
end CurveBSD.BSD.H.Packet
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] [H.Good A] {X:A.C} [Neutral X]
namespace Magnet
variable (z:TimeAxis) (t:Cut X) (b:ℝ≥0)
abbrev g:=offer z [(t,2*b)]
def M:=(g z t b).value ⊤ b-b*size t
def point:=(g z t b).great ⊤ b
lemma rat:Rational (point z t b):=((g z t b).wins_great ⊤ b).rat
omit [Shifts A] [H.Good A] [Neutral X] in
private lemma score (x:Cut X):
  (g z t b).score b x-b*size t=cutDeg x/z.R-b*dist x t:=by
 simp only [g,offer_score,toll_cons,toll_nil,NNReal.coe_mul,NNReal.coe_ofNat,
  dist_eq_dirDist_add,dirDist,inf_comm t x]
 ring
lemma competitor {x:Cut X} (hx:Rational x):
  cutDeg x/z.R-b*dist x t≤M z t b:=by
 rw [← score]
 exact sub_le_sub ((g z t b).score_le (Arena.allows_top hx) b) le_rfl
lemma deg:M z t b≤cutDeg (point z t b)/z.R:=by
 rw [M, ← ((g z t b).wins_great ⊤ b).eq,score]
 exact sub_le_self _ (by positivity)
lemma distance:b*dist (point z t b) t ≤ -M z t b:=by
 rw [M, ← ((g z t b).wins_great ⊤ b).eq,score,neg_sub]
 rw [le_sub_iff_add_le]
 exact add_le_of_nonpos_right
  (div_nonpos_of_nonpos_of_nonneg (cutDeg_nonpos _) z.R_pos.le)
lemma nonpos:M z t b≤0:=
 (deg ..).trans (div_nonpos_of_nonpos_of_nonneg (cutDeg_nonpos _) z.R_pos.le)
lemma top_iff (s:ℝ):(∀ b,s≤M z t b) ↔ Rational t∧s≤cutDeg t/z.R:=by
 constructor
 · intro h
   have lim:Tendsto (point z t) atTop (𝓝 t):=by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
     (eventually_gt_atTop (-s/ε))] with b (lt:_<(b:ℝ))
    by_contra! fail
    linarith only [distance z t b,h b,(div_lt_iff₀ he).mp lt,
     mul_le_mul_of_nonneg_left fail b.coe_nonneg]
   rw [le_div_iff₀ z.R_pos]
   exact le_cutDeg_of_tendsto_of_frequently lim tendsto_const_nhds
    (.of_forall fun b => ⟨rat z t b,(le_div_iff₀ z.R_pos).mp ((h b).trans (deg ..))⟩)
 · rintro ⟨r,h⟩ b
   exact h.trans (by simpa using competitor z t b r)
lemma test_point (h : ∀ ε>(0:ℝ), ∀ᶠ b:ℝ≥0 in atTop, -M z t b<b*ε):
  Tendsto (point z t) atTop (𝓝 t):=by
 refine Metric.tendsto_nhds.mpr fun ε he => ?_
 filter_upwards [h ε he] with b lt
 exact lt_of_mul_lt_mul_left ((distance ..).trans_lt lt) b.2
lemma test:Visible t ↔
  ∀ ε>(0:ℝ), ∀ᶠ b:ℝ≥0 in atTop, -M z t b<b*ε:=by
 constructor
 · intro v ε he
   obtain ⟨x,hx,lt⟩:=Metric.mem_closure_iff.mp v ε he
   filter_upwards [(NNReal.tendsto_coe_atTop.mpr tendsto_id).eventually
    (eventually_gt_atTop (-(cutDeg x/z.R)/(ε-dist x t)))] with b (hb:_<(b:ℝ))
   rw [dist_comm] at lt
   linarith only [competitor z t b hx,(div_lt_iff₀ (sub_pos.mpr lt)).mp hb]
 · exact fun h => isClosed_visible.mem_of_tendsto (test_point z t h)
    (.of_forall fun b => (rat z t b).visible)
variable (T:Tape A) [T.Good]
include T
lemma transport (f:Target X):
  Act (fun z => point z (f.f z) b) ∧ ∀ z,M z (f.f z) b=M 1 (f.f 1) b:=by
 have u:=Transport.unconstrained T (Demand.empty.add f (2*b))
 refine ⟨u.great b,fun z => ?_⟩
 rw [M,M,f.act.rank z]
 exact congrArg (· - _) (congrFun (u.eq z) b)
omit T
lemma spectator (Y:A.C) [Neutral Y]:
  M z (cylR Y t) b=P2.H.mass Y*M z t b:=by
 rw [M,M,mul_sub,g,g, ← value_cyl]
 rw [cylR,size_tensorCut,size_cut_top,mul_left_comm (P2.H.mass Y)]
 rfl
lemma cheap_iff {f:ℝ → Cut X}:
  Cheap f ↔ (∀ n,Visible (f n))∧Tendsto (fun n => M 1 (f n) 1) atTop (𝓝 0):=by
 constructor
 · intro h
   obtain ⟨u,free,d⟩:=h.approx
   refine ⟨h.visible,tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
    (fun n => competitor 1 (f n) 1 (free.rat n)) (fun n => nonpos ..)⟩
   simpa [TimeType.R,dist_comm] using free.cheap.sub d
 · rintro ⟨v,h⟩
   refine ⟨v,_,Free.of_lb (fun n => rat 1 (f n) 1) h
    (fun n => by simpa [TimeType.R] using deg 1 (f n) 1), ?_⟩
   refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ _ from neg_zero (G:=ℝ) ▸ h.neg)
    (fun _ => dist_nonneg) (fun n => ?_)
   simpa [dist_comm] using distance 1 (f n) 1
end Magnet
open Magnet
lemma Cheap.uncyl {Y:A.C} [Neutral Y] {f:ℝ → Cut X}
  (h : Cheap (fun n => cylR Y (f n))) (pos : 0 < P2.H.mass Y) : Cheap f := by
 rw [cheap_iff] at *
 constructor
 · intro n
   refine (test 1 _).mpr fun ε he => ?_
   filter_upwards [(test 1 _).mp (h.1 n) _ (mul_pos pos he)] with b lt
   rw [spectator,← mul_neg,mul_left_comm (b:ℝ)] at lt
   exact (mul_lt_mul_iff_right₀ pos).mp lt
 · simpa [spectator,← mul_assoc,pos.ne'] using h.2.const_mul (P2.H.mass Y)⁻¹
namespace Act
variable {f:TimeAxis → Cut X}
lemma uncyl {Y:A.C} [Neutral Y]
  (h : Act (fun z => cylR Y (f z))) (pos : 0 < P2.H.mass Y) : Act f := by
 refine unwrap (fun y => Cheap.uncyl (Y:=Y) (h.cheap y) pos)
  (fun ε he => ⟨Y,inferInstance,_,_,_,bot,pos,by simp,h,fun z => ?_⟩)
 rw [bot_box,cylR,dist_self]
 positivity
variable (T:Tape A) [T.Good]
include T
lemma density (hf:Act f):
  f∈closure {x | Act x∧Rational (x 1)}:=
 mem_closure_of_tendsto
  (tendsto_pi_nhds.mpr fun z => test_point z _ ((test z _).mp (hf.visible z)))
  (.of_forall fun b => ⟨(transport b T ⟨f,hf⟩).1,rat ..⟩)
lemma exact_degree (hf:Act f)
  (rat:Rational (f 1)) (z:TimeAxis):
  Rational (f z)∧cutDeg (f z)=z.R*cutDeg (f 1):=by
 have eq b:M z (f z) b=M 1 (f 1) b:=(transport b T ⟨f,hf⟩).2 z
 have e s:(Rational (f z)∧s≤cutDeg (f z)/z.R) ↔ s≤cutDeg (f 1):=by
  rw [← top_iff]
  simp_rw [eq,top_iff]
  simp [TimeType.R,rat]
 obtain ⟨r,lo⟩:=(e _).mpr le_rfl
 exact ⟨r,((div_eq_iff z.R_pos.ne').mp (((e _).mp ⟨r,le_rfl⟩).antisymm lo)).trans
  (mul_comm ..)⟩
end Act
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable {p q:Profile} (T:Tape A) (a b:ℝ)
namespace FramePair
def move (m:FramePair p) (z:TimeAxis):FramePair p where
 f:=m.f.right z
 g:=m.g.right z
 first:=m.first.right z
 second:=m.second.right z
 test:=by
  intro x y hx hy
  have l:=m.test (x*z⁻¹) (y*z⁻¹) hx hy
  rw [TimeType.mul_R,TimeType.mul_R,mul_inv_rev, ← mul_assoc,mul_inv_cancel_right] at l
  apply le_of_mul_le_mul_left _ (TimeType.R_pos z⁻¹)
  rw [Profile.right_apply,Profile.right_apply]
  linear_combination l
private lemma surj (z:TimeAxis):Function.Surjective (fun m:FramePair p => m.move z):=by
 rintro ⟨f,g,u,v,h⟩
 refine ⟨move ⟨f,g,u,v,h⟩ z⁻¹, ?_⟩
 simp [move,Profile.right_right]
def flip (m:FramePair p):FramePair p.transpose where
 f:=m.g
 g:=m.f
 first:=m.second
 second:=m.first
 test:=by
  intro x y hx hy
  rw [Profile.transpose_apply,mul_inv_rev,inv_inv]
  have:=m.test y x hy hx
  rw [add_comm]
  refine this.trans_eq ?_
  simp
  field_simp [y.R_ne_zero]
end FramePair
private lemma wall_flip_le (p:Profile):
  pushCut (β_ _ _).hom (wall T a b p)≤wall T b a p.transpose:=by
 refine le_iInf fun m => ?_
 have e:=wall_le T a b m.flip.first m.flip.second m.flip.test
 change _≤box (T.kernel a m.g) (T.kernel b m.f) at e
 rw [Profile.transpose_transpose] at e
 exact (pushCut_mono _ e).trans_eq (box_swap ..)
lemma wall_flip (p:Profile):
  pushCut (β_ _ _).hom (wall T a b p)=wall T b a p.transpose:=by
 refine (wall_flip_le ..).antisymm ?_
 have e:=pushCut_mono (β_ _ _).hom (wall_flip_le T b a p.transpose)
 rwa [← pushCut_comp,SymmetricCategory.symmetry,pushCut_id,
  Profile.transpose_transpose] at e
private def net (s:Finset (FramePair p)) (z:TimeAxis):=
 s.inf fun m => frame T a b (m.move z)
private lemma finish (p:Profile) (z):
  Tendsto (fun s:Finset (FramePair p) => net T a b s z) atTop (𝓝 (wall T a b p)):=by
 suffices e:(⨅ s:Finset (FramePair p),net T a b s z)=wall T a b p by
  rw [← e]; exact tendsto_atTop_iInf (fun _ _ h => Finset.inf_mono h)
 rw [wall, ← (FramePair.surj z).iInf_comp]
 exact le_antisymm (le_iInf fun m => iInf_le_of_le {m} (by simp [net]))
  (le_iInf fun s => Finset.le_inf fun m _ => iInf_le _ m)
variable [Shifts A] [H.Good A] [T.Good]
private lemma active (s:Finset (FramePair p)):Act (net T a b s):=by
 classical
 unfold net
 induction s using Finset.induction_on with
 | empty => simpa using (Act.top (X:=T.obj a ⊗ T.obj b))
 | @insert m s _ ih =>
   simp_rw [Finset.inf_insert]
   exact ((Act.kernel T a m.first.nonneg).pair (Act.kernel T b m.second.nonneg)).inf ih
lemma wall_clear (p:Profile):Clear (wall T a b p):=by
 have h:Act (fun _ => wall T a b p):=
  Act.closed.mem_of_tendsto (tendsto_pi_nhds.mpr (finish T a b p)) (.of_forall (active T a b))
 exact Cheap.clear (h.cheap 1)
lemma wall_prior {f g m n : Profile} (hm : 0 ≤ m) (hn : 0 ≤ n)
  (hf:f.Basic) (hg:g.Basic) (h:p.TestPair f g):
  wall T a b p⊓((BSD.P2.H.tensorCut (T.kernel a m) (T.kernel b n))) ≤
   box (T.kernel a (m+f)) (T.kernel b (n+g)):=by
 have l:=(Fuse.kernel T a hm hf.nonneg).transfer (Fuse.kernel T b hn hg.nonneg)
  (wall_clear T a b p)
 rw [Profile.right_one,Profile.right_one,dirDist_eq_zero.mpr (wall_le T a b hf hg h)] at l
 exact dirDist_eq_zero.mp (l.antisymm (dirDist_nonneg ..))
variable {F:Level} {δ η:ℝ} {r:Profile}
private lemma pay_frame (w:Profile.Wiggle F q p δ η) (hp:0≤p)
  (hr:r.Lsc) (i:r.Within F 1 δ) (m:FramePair q):
  Pay (box (T.kernel a r) (T.kernel b p)) r.nu
   (fun n => frame T a b (m.move (low n))) 0:=by
 have v:Visible (T.kernel b p):=by simpa using (Act.kernel T b hp).visible 1
 have c:Cheap (fun n => T.kernel b (m.g.right (low n))):=by
  simpa [lo_def] using (Act.kernel T b m.second.nonneg).cheap 1
 refine (pay_test T a hr i.height m.first v c le_rfl w.pos ?_).raise (by simp)
 intro G x hx h d hd le
 rw [mul_zero]
 refine le_of_eq (dirDist_eq_zero.mpr ?_)
 have cond y (hy : 0 < m.g y) :
   d≤(p (y*G.θ)+(0:Profile) y-m.g y)*(y*G.θ).R:=by
  rw [mul_comm]
  simpa using le.trans (w.duration i hx hy.le (m.test x y hx hy) h).le
 simpa using G.fuse_low T b hd.le hp le_rfl m.second.nonneg cond
private lemma Pay.fixed {X:A.C} [Neutral X] {U V Y:Cut X} {ξ}
  (h:Pay U ξ (fun _ => V) 0) (hy:Rational Y) (le:Y≤U):
  cutChi Y ξ≤cutChi (Y⊓V) ξ:=by
 obtain ⟨d,_,pos,lim⟩:=exists_seq_strictAnti_tendsto (0:ℝ)
 choose _ S rat dst price using fun n => (h.use _ (pos n)).exists
 have t:Tendsto (fun n => Y⊓S n) atTop (𝓝 (Y⊓V)):=
  tendsto_const_nhds.inf_nhds (tendsto_iff_dist_tendsto_zero.mpr
   (squeeze_zero (fun n => dist_nonneg) dst lim))
 have l:=le_cutDeg_of_tendsto t
  (((continuous_size.continuousAt.tendsto.comp t).const_mul ξ).const_sub
   (cutChi Y ξ) |>.sub lim) (.of_forall fun n =>
    ⟨hy.inf (rat n),by
     have k:=price n Y hy le
     change cutChi Y ξ≤cutDeg _+_+_+_ at k
     simp only [Function.comp_apply]
     linarith⟩)
 change cutChi Y ξ≤cutDeg _+_
 linarith [l.2]
lemma compare (w:Profile.Wiggle F q p δ η) (hp:0≤p)
  (hr:r.Lsc) (i:r.Within F 1 δ)
  {Y} (hy:Rational Y) (le:Y≤box (T.kernel a r) (T.kernel b p)):
  cutChi Y r.nu≤cutChi (Y⊓wall T a b q) r.nu:=by
 refine Pay.fixed ?_ hy le
 refine Pay.close fun d hd => ?_
 obtain ⟨s,e⟩:=((Metric.tendsto_nhds.mp (finish T a b q 1)) d hd).exists
 refine ⟨fun n => net T a b s (low n), ?_, .of_forall fun n => ?_⟩
 · refine Pay.lower ((Pay.fin (s:=s) (fun m _ => pay_frame T a b w hp hr i m)).raise ?_)
    (sub_le_self _ hd.le)
   simpa using hd.le
 · rw [(active T a b s).isometry (Act.clear (wall_clear T a b q))]
   exact e.le
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] [H.Good A] {X Y:A.C} [Neutral X] [Neutral Y]
variable (T:Tape A) [T.Good] {f:TimeAxis → Cut X}
omit [H.Good A] in
private lemma codim {p:Profile} (hp:0≤p) {w:ℝ} (hw:p.mu≤w) (z):
  P2.H.mass (T.obj w)-size (T.kernel w (p.right z))=p.mu:=by
 rw [T.mass_obj,T.size_kernel w ((Profile.right_nonneg ..).mpr hp),Profile.mu_right,
  posPart_eq_self.mpr ((Profile.mu_nonneg hp).trans hw),
  posPart_eq_self.mpr (sub_nonneg.mpr hw)]
 ring
private lemma read (h:T.Photograph f):Act f:=by
 refine Act.unwrap (fun y => ?_) (fun ε he => ?_)
 · refine Free.toCheap ⟨fun _ => (h.scale _).1,?_⟩
   change Tendsto (fun n => cutDeg (f (y*low n))) _ _
   rw [show (fun n => cutDeg (f (y*low n)))=_ from funext fun n => (h.scale _).2]
   simpa using (low_rate y).mul_const (cutDeg (f 1))
 · obtain ⟨w,p,U,hp,pos,le,c,d⟩:=h.resolve ε he
   have a:=Act.kernel T w hp
   exact ⟨_,inferInstance,_,_,_,a,pos,codim T hp le,(a.tensor Act.top).sup (Act.clear c),d⟩
private lemma final_slope {x : Cut X} (hx : Rational x) {δ m : ℝ} (hd : 0 < δ) (hm : 0 ≤ m) :
  ∃ w,m≤w∧m*(size x-δ)≤Hcut x w-Hcut x (w-m):=by
 obtain ⟨u,hu,p⟩ : ∃ u,0<u ∧ -cutDeg x≤u*δ:=by
  exact ⟨max 1 (-cutDeg x/δ),by positivity,(div_le_iff₀ hd).mp (le_max_right ..)⟩
 refine ⟨u+m,by linarith,?_⟩
 rw [add_sub_cancel_right, ← plain_cap, ← plain_cap]
 let g:=offer (X:=X) 1 []
 let y:=g.great (Arena.cap x) u
 have win:g.Wins _ u y:=Game.wins_great ..
 have sz : size x - δ ≤ size y := by
  have h:=(g.score_le (Arena.allows_cap hx le_rfl) u).trans_eq win.eq.symm
  simp [g,offer_score] at h
  apply le_of_mul_le_mul_left _ hu
  linarith [cutDeg_nonpos y]
 refine (mul_le_mul_of_nonneg_left sz hm).trans ?_
 have s:=g.score_le win.toAllows (u+m)
 rw [Game.score_add,win.eq] at s
 exact le_sub_iff_add_le'.mpr s
private lemma write (t:Target X) (hr:Rational (t.f 1)):T.Photograph t.f:=by
 refine ⟨t.act.exact_degree T hr,fun ε he => ?_⟩
 have d:0<ε/3:=by positivity
 obtain ⟨F,u,hu,m⟩:=t.act.thin d
 have:(Lens.focus T 1 1 F).NeBot:=Lens.focus_ne _ _ _ one_pos
 obtain ⟨q,hq⟩:=(Lens.near (T:=T) (w:=1) (z:=1) (F:=F) hu).exists
 let p:=q.p
 have hp:p.Basic:=q.lsc.toBasic
 have pos:0<p.mu:=q.pos
 obtain ⟨w,le,s⟩:=final_slope hr d pos.le
 refine ⟨w,p,_,hp.nonneg,pos,le,t.clear T w,fun z => ?_⟩
 let k:=T.kernel w (p.right z)
 let B:=box k (t.f z)
 let K:=cylL k X
 let U:=t.sectionCut T w
 change dist B (K⊔U)≤_
 rw [sup_comm]
 have l:dirDist (U⊔K) B≤p.mu*(ε/3):=by
  rw [dirDist_sup_of_le _ (show K≤B from le_sup_left)]
  exact t.leak T w hp d.le (m p hq) z
 have a:size (U⊓K)=Hcut (t.f 1) (w-p.mu):=by
  simpa using t.prior_size T w (hp.right z)
 have b:size B=size K+p.mu*size (t.f 1):=by
  have c:P2.H.mass (T.obj w)-size k=p.mu:=codim T hp.nonneg le z
  rw [box_size,t.act.rank z,show size K=size k*P2.H.mass X by simp [K,cylL], ← c]
  ring
 rw [dirDist] at l
 rw [dist_eq_dirDist_add,dirDist,dirDist,inf_comm B]
 linarith only [l,a,b,s,size_inf_add_size_sup U K,show size U=_ from t.rank T w]
lemma intrinsic:
  f∈closure {g | T.Photograph g} ↔ Act f:=
 ⟨fun h => (closure_minimal (fun _ => read T) Act.closed) h,fun h =>
  closure_mono (s:={x | Act x∧Rational (x 1)}) (fun _ ⟨a,r⟩ => write T ⟨_,a⟩ r) (h.density T)⟩
end BSD.P2.Tape.K10.Far
namespace BSD.P2.Tape
open CurveBSD.BSD.P2.H SharedCat K10.Far
variable {A:Arith} [Shifts A] [H.Good A] {T:Tape A} [T.Good] {F:Level}
variable {X Y:A.C} [Neutral X] [Neutral Y] {f g:TimeAxis → Cut X} {s t:Cut X}
lemma Orbit.act (h:T.Orbit F s f):Act f:=
 (intrinsic T).mp h.core_family
lemma orbit (a:Act f) (one:f 1=s) (fac:Function.FactorsThrough f F.resTime):
  T.Orbit F s f:=⟨one,fac,(intrinsic T).mpr a⟩
private lemma translation_aux (T:Tape A) [T.Good] (F:Level) (X:A.C) [Neutral X]:
  T.Translation F X where
 continuous h:=h.act.continuous
 move h z:=orbit (h.act.move z) (by simp) fun _ _ e => h.factors (by rw [map_mul,map_mul,e])
 isometry h g z:=(h.act.isometry g.act z).trans (by rw [h.one,g.one])
 degree h r z:=by
  rw [← h.one] at r ⊢
  exact h.act.exact_degree T r z
 clear h:=orbit (Act.clear h) rfl fun _ _ _ => rfl
 inf h g:=orbit (h.act.inf g.act) (by rw [h.one,g.one])
  fun _ _ e => congrArg₂ _ (h.factors e) (g.factors e)
 sup h g:=orbit (h.act.sup g.act) (by rw [h.one,g.one])
  fun _ _ e => congrArg₂ _ (h.factors e) (g.factors e)
 tensor h g:=orbit (h.act.tensor g.act) (by rw [h.one,g.one])
  fun _ _ e => congrArg₂ _ (h.factors e) (g.factors e)
 push u _ _ h:=orbit (h.act.push u) (congrArg _ h.one) fun _ _ e => congrArg _ (h.factors e)
 pull u _ _ h:=orbit (h.act.pull u) (congrArg _ h.one) fun _ _ e => congrArg _ (h.factors e)
 uncyl:=by
  intro Y _ s f h pos
  have inj:Function.Injective (cylR Y (Y:=X)):=by
   intro x y e
   have g:=dist_box_right (⊥:Cut Y) x y
   rw [bot_box,bot_box] at g
   change dist (cylR Y x) (cylR Y y)=_ at g
   rw [e,dist_self,size_bot,sub_zero] at g
   exact dist_eq_zero.mp ((mul_eq_zero.mp g.symm).resolve_left pos.ne')
  exact orbit (h.act.uncyl pos) (inj h.one) (fun _ _ e => inj (h.factors e))
 optimize:=by
  intro s t f g hf hg hr le r
  rw [← hf.one] at hr le ⊢
  rw [← hg.one] at le ⊢
  let a z:Arena X:=⟨f z,g z,dirDist_eq_zero.mp (by
   rw [hf.act.dir hg.act]; exact dirDist_eq_zero.mpr le),(hf.act.exact_degree T hr z).1⟩
  obtain ⟨e,h,k⟩:=Act.optimize T a hf.act hg.act r
  have R {x y} (p:F.resTime x=F.resTime y):x.R=y.R:=by simpa using congrArg TimeType.R p
  refine ⟨e,orbit h (by simp) ?_,orbit k (by simp) ?_⟩
  all_goals
   intro x y p
   simp [hf.factors p,hg.factors p,R p]
lemma deliver (T:Tape A) [T.Good] (F:Level):T.Translations F where
 translation:=translation_aux T F
 kernel w _ hp hF:=orbit (Act.kernel T w hp) (by simp) fun _ _ e =>
  congrArg _ (by apply Profile.ext; intro z; simp; apply hF; simp [e])
end BSD.P2.Tape
end CurveBSD
end
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory
namespace BSD.P2.Tape
open CurveBSD.BSD.P2.H SharedCat
variable {A:Arith}
section
variable {T:Tape A} {F E:Level} {X:A.C} {s:Cut X} {f:TimeAxis → Cut X}
lemma Orbit.mono (hs:T.Orbit F s f) (h:F≤E):T.Orbit E s f:=
 { hs with
   factors:=fun _ _ e => hs.factors (by simpa using congrArg (Level.restrTime h) e) }
lemma Orbit.core (hs:T.Orbit F s f):T.Core F s:=⟨f,hs⟩
lemma Core.mono (hs:T.Core F s) (h:F≤E):T.Core E s:=
 let ⟨_,hm⟩:=hs; (hm.mono h).core
end
lemma isClosed_orbit (T:Tape A) (F:Level) (X:A.C):
  IsClosed {p:Cut X×(TimeAxis → Cut X) | T.Orbit F p.1 p.2}:=by
 refine isClosed_iff_frequently.mpr ?_
 rintro ⟨s,f⟩ h
 constructor
 · have c:Continuous (fun p:Cut X×(TimeAxis → Cut X) => p.2 1):=by fun_prop
   exact isClosed_iff_frequently.mp (isClosed_eq c continuous_fst)
    (s,f) (h.mono fun _ h' => h'.one)
 · intro x y e
   exact isClosed_iff_frequently.mp (isClosed_eq
    ((continuous_apply x).comp continuous_snd) ((continuous_apply y).comp continuous_snd))
    (s,f) (h.mono fun _ h' => h'.factors e)
 · exact isClosed_iff_frequently.mp (isClosed_closure.preimage continuous_snd)
    (s,f) (h.mono fun _ h' => h'.core_family)
variable [Shifts A] [H.Good A] (T:Tape A) [T.Good]
lemma translations (F:Level):T.Translations F:=by
 exact deliver T F
lemma orbit_kernel {F:Level} (w:ℝ) {p:Profile} (hp:0≤p) (hF:p.AtLevel F):
  T.Orbit F (T.kernel w p) (fun z => T.kernel w (p.right z)):=
 (T.translations _).kernel w hp hF
variable {X Y:A.C} [Neutral X] [Neutral Y]
variable {s t:Cut X} {u:Cut Y}
lemma orbit_clear (F:Level) (hs:Clear s):T.Orbit F s (fun _ => s):=
 ((T.translations _).translation X).clear hs
variable {T} {F E:Level} {f g:TimeAxis → Cut X}
lemma Orbit.continuous (hs:T.Orbit F s f):Continuous f:=
 ((T.translations _).translation X).continuous hs
lemma Orbit.dist (hs:T.Orbit F s f) (ht:T.Orbit E t g) (z):dist (f z) (g z)=dist s t:=
 ((T.translations (F⊔E)).translation X).isometry (hs.mono le_sup_left) (ht.mono le_sup_right) z
lemma Orbit.unique (hs:T.Orbit F s f) (ht:T.Orbit E s g):f=g:=by
 funext z
 rw [← dist_eq_zero,hs.dist ht,dist_self]
lemma Orbit.move (hs:T.Orbit F s f) (z):T.Orbit F (f z) (fun y => f (z*y)):=
 ((T.translations _).translation X).move hs z
lemma Orbit.degree (hs:T.Orbit F s f) (hr:Rational s) (z):
  Rational (f z)∧cutDeg (f z)=z.R*cutDeg s:=
 ((T.translations _).translation X).degree hs hr z
lemma Orbit.rational_iff (hs:T.Orbit F s f) (z):
  Rational (f z) ↔ Rational s:=by
 refine ⟨fun h => ?_,fun h => (hs.degree h z).1⟩
 simpa only [mul_inv_cancel,hs.one] using ((hs.move z).degree h z⁻¹).1
lemma Orbit.inf (hs:T.Orbit F s f) (ht:T.Orbit F t g):
  T.Orbit F (s⊓t) (fun z => f z⊓g z):=
 ((T.translations _).translation X).inf hs ht
lemma Orbit.sup (hs:T.Orbit F s f) (ht:T.Orbit F t g):
  T.Orbit F (s⊔t) (fun z => f z⊔g z):=
 ((T.translations _).translation X).sup hs ht
lemma Orbit.tensor (hs:T.Orbit F s f) {g:TimeAxis → Cut Y} (ht:T.Orbit F u g):
  T.Orbit F ((BSD.P2.H.tensorCut s u)) (fun z => (BSD.P2.H.tensorCut (f z) (g z))):=
 ((T.translations _).translation X).tensor hs ht
lemma Orbit.push (hs:T.Orbit F s f) (a:X ⟶ Y):
  T.Orbit F (pushCut a s) (fun z => pushCut a (f z)):=
 ((T.translations _).translation X).push a hs
lemma Orbit.pull (hs:T.Orbit F s f) (a:Y ⟶ X):
  T.Orbit F (pullCut a s) (fun z => pullCut a (f z)):=
 ((T.translations _).translation X).pull a hs
lemma Orbit.uncyl (h:T.Orbit F (H.cylR Y s) (fun z => H.cylR Y (f z)))
  (hm : 0 < P2.H.mass Y) : T.Orbit F s f :=
 ((T.translations _).translation X).uncyl h hm
lemma Orbit.betweenGE (hs:T.Orbit F s f) (r:ℝ):
  T.Orbit F (H.betweenGE ⊥ s r) (fun z => H.betweenGE ⊥ (f z) (z.R*r)):=
 (((T.translations _).translation X).optimize (T.orbit_clear _ (clear_bot X)) hs
  (rational_bot _) bot_le r).2.1
lemma orbit_bot (T:Tape A) [T.Good] (F:Level) (X:A.C) [Neutral X]:
  T.Orbit F (⊥:Cut X) (fun _ => ⊥):=
 T.orbit_clear F (clear_bot X)
lemma orbit_top (T:Tape A) [T.Good] (F:Level) (X:A.C) [Neutral X]:
  T.Orbit F (⊤:Cut X) (fun _ => ⊤):=
 T.orbit_clear F (clear_top X)
lemma Orbit.cylL (hs:T.Orbit F s f) (Y:A.C) [Neutral Y]:
  T.Orbit F (H.cylL s Y) (fun z => H.cylL (f z) Y):=hs.tensor (T.orbit_top F Y)
lemma Orbit.cylR (hs:T.Orbit F s f) (Y:A.C) [Neutral Y]:
  T.Orbit F (H.cylR Y s) (fun z => H.cylR Y (f z)):=(T.orbit_top F Y).tensor hs
lemma Orbit.size (hs:T.Orbit F s f) (z):size (f z)=size s:=by
 simpa using hs.dist (T.orbit_bot F X) z
lemma Orbit.dirDist (hs:T.Orbit F s f) (ht:T.Orbit E t g) (z):
  dirDist (f z) (g z)=dirDist s t:=by
 have hi:=((hs.mono (le_sup_left (b:=E))).inf (ht.mono le_sup_right)).size z
 rw [SharedCat.dirDist,SharedCat.dirDist,hs.size,hi]
lemma Orbit.tr_eq (hs:T.Orbit F s f) (z):T.tr z s=f z:=by
 obtain ⟨_,h⟩:=Classical.epsilon_spec
  (p:=fun g => ∃ F,T.Orbit F s g) ⟨f,F,hs⟩
 exact congrFun (h.unique hs) z
lemma Core.orbit (hs:T.Core F s):T.Orbit F s (fun z => T.tr z s):=by
 obtain ⟨f,hf⟩:=hs
 rwa [show (fun z => T.tr z s)=f from funext hf.tr_eq]
lemma Core.tr_mem (hs:T.Core F s) (z):T.Core F (T.tr z s):=
 (hs.orbit.move z).core
lemma Core.tr_one (hs:T.Core F s):T.tr 1 s=s:=hs.orbit.one
lemma Core.tr_tr (hs:T.Core F s) (y z):T.tr z (T.tr y s)=T.tr (y*z) s:=
 (hs.orbit.move y).tr_eq z
lemma Core.continuous_tr (hs:T.Core F s):Continuous fun z => T.tr z s:=
 hs.orbit.continuous
lemma Core.tr_congr (hs:T.Core F s) {y z} (h:F.resTime y=F.resTime z):
  T.tr y s=T.tr z s:=
 hs.orbit.factors h
lemma Core.size_tr (hs:T.Core F s) (z):size (T.tr z s)=size s:=
 hs.orbit.size z
lemma Core.dist_tr (hs:T.Core F s) (ht:T.Core E t) (z):
  dist (T.tr z s) (T.tr z t)=dist s t:=
 hs.orbit.dist ht.orbit z
lemma Core.rational_tr (hs:T.Core F s) (z):Rational (T.tr z s) ↔ Rational s:=
 hs.orbit.rational_iff z
lemma Core.degree_tr (hs:T.Core F s) (hr:Rational s) (z):
  cutDeg (T.tr z s)=z.R*cutDeg s:=
 (hs.orbit.degree hr z).2
lemma Core.inf (hs:T.Core F s) (ht:T.Core F t):
  T.Core F (s⊓t):=
 (hs.orbit.inf ht.orbit).core
lemma Core.tr_inf (hs:T.Core F s) (ht:T.Core F t) (z):
  T.tr z (s⊓t)=T.tr z s⊓T.tr z t:=
 (hs.orbit.inf ht.orbit).tr_eq z
lemma Core.tensor (hs:T.Core F s) (ht:T.Core F u):
  T.Core F ((BSD.P2.H.tensorCut s u)):=
 (hs.orbit.tensor ht.orbit).core
lemma Core.cylL (hs:T.Core F s) (Y:A.C) [Neutral Y]:
  T.Core F (H.cylL s Y):=
 (hs.orbit.cylL Y).core
lemma Core.cylR (hs:T.Core F s) (Y:A.C) [Neutral Y]:
  T.Core F (H.cylR Y s):=
 (hs.orbit.cylR Y).core
lemma Core.tr_cylR (hs:T.Core F s) (Y:A.C) [Neutral Y] (z):
  T.tr z (H.cylR Y s)=H.cylR Y (T.tr z s):=
 (hs.orbit.cylR Y).tr_eq z
lemma Core.push (hs:T.Core F s) (a:X ⟶ Y):
  T.Core F (pushCut a s):=
 (hs.orbit.push a).core
lemma Core.tr_push (hs:T.Core F s) (a:X ⟶ Y) (z):
  T.tr z (pushCut a s)=pushCut a (T.tr z s):=
 (hs.orbit.push a).tr_eq z
lemma Core.pull (hs:T.Core F s) (a:Y ⟶ X):
  T.Core F (pullCut a s):=
 (hs.orbit.pull a).core
lemma Core.tr_pull (hs:T.Core F s) (a:Y ⟶ X) (z):
  T.tr z (pullCut a s)=pullCut a (T.tr z s):=
 (hs.orbit.pull a).tr_eq z
lemma Core.betweenGE (hs:T.Core F s) (r:ℝ):
  T.Core F (H.betweenGE ⊥ s r):=(hs.orbit.betweenGE r).core
variable (T)
lemma core_kernel (w:ℝ) {p:Profile} (hp:0≤p) (hF:p.AtLevel F):
  T.Core F (T.kernel w p):=
 (T.orbit_kernel w hp hF).core
lemma tr_kernel (w:ℝ) {p:Profile} (hp:0≤p) (z):
  T.tr z (T.kernel w p)=T.kernel w (p.right z):=
 let ⟨_,hF⟩:=p.level
 (T.orbit_kernel w hp hF).tr_eq z
lemma core_clear (F:Level) (hs:Clear s):T.Core F s:=
 (T.orbit_clear F hs).core
lemma tr_clear (hs:Clear s) (z):T.tr z s=s:=
 (T.orbit_clear Classical.ofNonempty hs).tr_eq z
lemma core_bot (F:Level):T.Core F (⊥:Cut X):=
 (T.orbit_bot F X).core
@[simp] lemma tr_bot (z):T.tr z (⊥:Cut X)=⊥:=
 (T.orbit_bot Classical.ofNonempty X).tr_eq z
lemma core_top (F:Level):T.Core F (⊤:Cut X):=
 (T.orbit_top F X).core
@[simp] lemma tr_top (z):T.tr z (⊤:Cut X)=⊤:=
 (T.orbit_top Classical.ofNonempty X).tr_eq z
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] [H.Good A] {T:Tape A} [T.Good] {F:Level}
variable {X:A.C} [Neutral X] {f g:TimeAxis → Cut X} {s t:Cut X}
lemma gamma (h:T.Orbit F s f) (w:ℝ):
  T.Γ w s=Target.sectionCut ⟨f,h.act⟩ T w:=by
 refine le_antisymm (sSup_le ?_) (le_sSup (show _∈_ from ?_))
 · rintro Y ⟨E,g,hg,p⟩
   obtain rfl:=h.unique hg
   exact (Target.passes ⟨_,h.act⟩ hg.factors).mp p
 · exact ⟨F,f,h,(Target.passes ⟨_,h.act⟩ h.factors).mpr le_rfl⟩
private lemma passes_iff (h:T.Orbit F s f) {w} {Y:Cut (T.obj w ⊗ X)}:
  T.Passes F f Y ↔ Y≤T.Γ w s:=by
 rw [gamma h]
 exact Target.passes ⟨_,h.act⟩ h.factors
private lemma passes_gamma (h:T.Orbit F s f) (w):T.Passes F f (T.Γ w s):=
 (passes_iff h).mpr le_rfl
private lemma size_gamma (h:T.Orbit F s f) (w):size (T.Γ w s)=Hcut s w:=by
 rw [gamma h,Target.rank]
 exact congrArg (fun x => Hcut x w) h.one
omit [Shifts A] in
private lemma Hcut_le_box (s:Cut X) (w:ℝ):
  Hcut s w≤w⁺ * size s:=by
 refine Hcut_le (fun x _ hx => ?_)
 exact (add_le_of_nonpos_left (cutDeg_nonpos x)).trans
  (mul_le_mul (le_posPart w) (size_mono hx) (size_nonneg x) (posPart_nonneg w))
private lemma of_clear {s:Cut X} (hs:Clear s) (w:ℝ):
  T.Γ w s=cylR _ s:=by
 have h:=T.orbit_clear Classical.ofNonempty hs
 refine (eq_of_le_of_size_le ((passes_iff h).mp ?_) ?_).symm
 · refine fun ε hε => ⟨1,by norm_num,fun z p hp _ _ => ?_⟩
   rw [dirDist_of_le le_sup_right]
   exact mul_nonneg (Profile.mu_nonneg hp.nonneg) hε.le
 · rw [size_gamma h,cylR,size_tensorCut,size_cut_top,mass_obj]
   exact Hcut_le_box s w
private lemma gamma_mono (hf:T.Orbit F s f) {g} (hg:T.Orbit F t g) (h : ∀ z,f z≤g z) (w:ℝ):
  T.Γ w s≤T.Γ w t:=by
 refine (passes_iff hg).mp (fun ε hε => ?_)
 obtain ⟨δ,hδ,hl⟩:=passes_gamma hf w ε hε
 exact ⟨δ,hδ,fun z _ hp hF hw =>
  (dirDist_mono le_rfl (orCut_mono le_rfl (h z))).trans (hl z hp hF hw)⟩
private lemma gamma_inf (hf:T.Orbit F s f) {g} (hg:T.Orbit F t g) (w:ℝ):
  T.Γ w (s⊓t)=T.Γ w s⊓T.Γ w t:=by
 have h:=hf.inf hg
 refine le_antisymm (le_inf (gamma_mono h hf (fun _ => inf_le_left) _)
  (gamma_mono h hg (fun _ => inf_le_right) _)) ?_
 refine (passes_iff h).mp (fun ε hε => ?_)
 obtain ⟨a,ha,ha'⟩:=passes_gamma hf w _ (half_pos hε)
 obtain ⟨b,hb,hb'⟩:=passes_gamma hg w _ (half_pos hε)
 refine ⟨_,lt_min ha hb,fun z p hp hF hw => ?_⟩
 change dirDist _ (orCut _ (f z⊓g z))≤_
 rw [orCut_inf_right]
 refine (dirDist_inf_le ..).trans ((add_le_add (ha' z hp hF (hw.mono (min_le_left _ _)))
  (hb' z hp hF (hw.mono (min_le_right _ _)))).trans ?_)
 rw [← mul_add,add_halves]
private lemma gamma_pull (hf:T.Orbit F s f) {Y:A.C} [Neutral Y] {w v:ℝ}
  (u:T.obj w ⟶ T.obj v)
  (hu : ∀ {p:Profile},p.Basic → p.AtLevel F → pullCut u (T.kernel v p)=T.kernel w p)
  (t:Y ⟶ X):
  T.Γ w (pullCut t s)=pullCut (u ⊗ₘ t) (T.Γ v s):=by
 refine eq_of_forall_le_iff (fun U => ?_)
 rw [← pushCut_le_iff, ← passes_iff (hf.pull t), ← passes_iff hf]
 unfold Passes
 refine forall_congr' (fun ε => forall_congr' (fun _ => exists_congr (fun δ =>
  and_congr_right (fun _ => forall_congr' (fun z => forall_congr' (fun p =>
  forall_congr' (fun hp => forall_congr' (fun hF => ?_))))))))
 have hpull:pullCut (u ⊗ₘ t) (cylL (T.kernel v p) X⊔cylR _ (f z)) =
   cylL (T.kernel w p) Y⊔cylR _ (pullCut t (f z)):=by
  change pullCut _ (orCut _ (f z))=_
  rw [pullCut_orCut,hu hp hF]
  rfl
 rw [dirDist_pushCut,hpull]
private lemma Hcut_left (s:Cut X) (w:ℝ) (Y:A.C) [Neutral Y]:
  Hcut (cylL s Y) w≤Hcut s w*P2.H.mass Y:=by
 rw [mul_comm]
 have e:=cap_lift_bound Y s 0 w
 rw [zero_add,(deviation_eq_zero_iff ..).mpr (semistable_zero Y),zero_mul,
  abs_nonpos_iff,sub_eq_zero] at e
 rw [← e]
 refine Hcut_le ?_
 intro x hx h
 let t:=(β_ X Y).hom
 have hm:pushCut t x≤cylR Y s:=
  (pushCut_mono t h).trans (pushCut_braiding s _).le
 have he:=(hx.push t).le_Hcut hm w
 rw [cutChi,hx.cutDeg_push_iso,size_pushCut_mono] at he
 exact he
private lemma gamma_cyl (hf:T.Orbit F s f) (w:ℝ) (Y:A.C) [Neutral Y]:
  T.Γ w (cylL s Y) =
   pushCut (α_ _ _ _).hom (cylL (T.Γ w s) Y):=by
 have hc:=hf.cylL Y
 refine (eq_of_le_of_size_le ?_ ?_).symm
 · refine (passes_iff hc).mp (fun ε hε => ?_)
   obtain ⟨c,hcp,hcY⟩:=shrink (P2.H.mass Y) hε
   obtain ⟨δ,hδ,h⟩:=passes_gamma hf w c hcp
   refine ⟨δ,hδ,fun z p hp hF hw => ?_⟩
   have ht:cylL (T.kernel w p) (X ⊗ Y)⊔cylR _ (cylL (f z) Y) =
     pushCut (α_ _ _ _).hom (cylL (cylL (T.kernel w p) X⊔cylR _ (f z)) Y):=by
    unfold cylL cylR
    rw [sup_tensorCut,pushCut_sup,pushCut_associator,pushCut_associator,tensorCut_top_top]
   rw [ht]
   apply (dirDist_pushCut_le ..).trans
   rw [cylL,cylL,dirDist_tensorCut_right,size_cut_top]
   apply (mul_le_mul_of_nonneg_right (h z hp hF hw) (mass_nonneg _)).trans
   rw [mul_assoc]
   exact mul_le_mul_of_nonneg_left hcY (Profile.mu_nonneg hp.nonneg)
 · rw [size_gamma hc,size_pushCut_mono,cylL,cylL,size_tensorCut,
    size_cut_top,size_gamma hf]
   exact Hcut_left s w Y
lemma deliver (T:Tape A) [T.Good] (F:Level) (X:A.C) [Neutral X]:
  T.Sections F X where
 clear h w:=by rw [gamma h]; exact Target.clear ..
 size h:=size_gamma h
 passes_iff h:=passes_iff h
 prior_size h w _ hm:=by
  rw [gamma h,Target.prior_size _ _ _ hm]
  exact congrArg (fun x => Hcut x _) h.one
 prior_leak h ε he:=by
  obtain ⟨δ,d,k⟩:=Target.thin ⟨_,h.act⟩ T h.factors he
  refine ⟨δ,d,fun w z _ _ hm _ hp _ i => ?_⟩
  rw [gamma h]
  exact (h.act.transfer T w (Target.clear ..) hm.nonneg hp.nonneg z).trans (k w z hp i)
 of_clear hs:=of_clear hs
 inf h g:=gamma_inf h g
 cyl h:=gamma_cyl h
 pull u _ _ h w:=by
  rw [← id_tensorHom]
  exact gamma_pull h _ (fun _ _ => pullCut_id _) u
 pull_tape h _ _ u hu:=by simpa using (gamma_pull h u hu (𝟙 _)).symm
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory
namespace BSD.P2.Tape
open CurveBSD.BSD.P2.H SharedCat
variable {A:Arith} [Shifts A] [H.Good A] (T:Tape A) [T.Good]
lemma sections (F:Level) (X:A.C) [Neutral X]:T.Sections F X:=by
 exact K10.Far.deliver T F X
variable {T} {X Y:A.C} [Neutral X] [Neutral Y] {s t:Cut X} {F E:Level}
lemma Core.clear_Γ (hs:T.Core F s) (w:ℝ):Clear (T.Γ w s):=
 (T.sections _ X).clear hs.orbit w
lemma Core.size_Γ (hs:T.Core F s) (w:ℝ):
  size (T.Γ w s)=Hcut s w:=
 (T.sections _ X).size hs.orbit w
lemma Core.size_Γ_inf_kernel (hs:T.Core F s) (w) {m:Profile} (hm:m.Basic):
  size (T.Γ w s⊓H.cylL (T.kernel w m) X)=Hcut s (w-m.mu):=
 (T.sections _ X).prior_size hs.orbit w hm
lemma Core.Γ_leak (hs:T.Core F s) {ε:ℝ} (hε:0<ε):
  ∃ δ>0, ∀ w z {m p:Profile},
   m.Basic → m.AtLevel F → p.Basic → p.AtLevel F → p.Within F z δ →
   dirDist (T.Γ w s⊓H.cylL (T.kernel w m) X)
    (H.cylL (T.kernel w (m+p)) X⊔H.cylR _ (T.tr z s))≤p.mu*ε:=
 (T.sections _ X).prior_leak hs.orbit ε hε
lemma Core.Γ_inf (hs:T.Core F s) (ht:T.Core E t) (w):
  T.Γ w (s⊓t)=T.Γ w s⊓T.Γ w t:=by
 replace hs:=hs.mono (le_sup_left (b:=E))
 replace ht:=ht.mono (le_sup_right (a:=F))
 exact (T.sections _ X).inf hs.orbit ht.orbit w
lemma Core.Γ_mono (hs:T.Core F s) (ht:T.Core E t) (h:s≤t) (w):
  T.Γ w s≤T.Γ w t:=by
 rw [← inf_eq_left, ← hs.Γ_inf ht,inf_eq_left.mpr h]
lemma Core.Γ_cylL (hs:T.Core F s) (w) (Y:A.C) [Neutral Y]:
  T.Γ w (H.cylL s Y)=pushCut (α_ _ _ _).hom (H.cylL (T.Γ w s) Y):=
 (T.sections _ X).cyl hs.orbit w Y
lemma Core.Γ_pull (hs:T.Core F s) (w) (u:Y ⟶ X):
  T.Γ w (pullCut u s)=pullCut (_ ◁ u) (T.Γ w s):=
 (T.sections _ X).pull u hs.orbit w
lemma Core.pull_Γ (hs:T.Core F s) {w v} (u:T.obj w ⟶ T.obj v)
  (hu : ∀ {p:Profile},p.Basic → p.AtLevel F → pullCut u (T.kernel v p)=T.kernel w p):
  pullCut (u ▷ X) (T.Γ v s)=T.Γ w s:=
 (T.sections _ X).pull_tape hs.orbit u hu
lemma Core.pull_incl_Γ (hs:T.Core F s) {w v} {P:Pole}
  (hP:0≤P) (ha:P.IsPin) (hv:v=w+P.width):
  pullCut (T.incl w v P ▷ X) (T.Γ v s)=T.Γ w s:=
 hs.pull_Γ _ fun hp _ => T.pull_incl_kernel hP ha hv hp.nonneg
lemma Core.pull_radix_Γ (hs:T.Core F s) {w v} (r:Nat.Primes) (h:w≤v):
  pullCut (T.radix r w v ▷ X) (T.Γ v s)=T.Γ w s:=
 hs.pull_Γ _ fun hp _ => T.pull_radix_kernel r h hp.nonneg
variable (T)
lemma Γ_of_clear (hs:Clear s) (w):T.Γ w s=cylR _ s:=
 (T.sections Classical.ofNonempty X).of_clear hs w
end BSD.P2.Tape
end CurveBSD
end
noncomputable section
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CategoryTheory CategoryTheory Limits
open scoped NNReal
universe u v w
variable {I:Type w}
open MonoidalCategory
structure Spot (I:Type w) (C:Type u) where
 grade:I
 obj:C
namespace Spot
variable {C:Type u} [Category.{v} C] [Preadditive C]
variable {X Y Z:Spot I C}
structure Hom (X Y:Spot I C) where
 base:X.obj ⟶ Y.obj
 off:X.grade≠Y.grade → base=0
lemma hom_ext {f g:Hom X Y} (h:f.base=g.base):f=g:=by
 cases f
 cases g
 congr
instance:Category.{v} (Spot I C) where
 Hom:=Hom
 id X:=⟨𝟙 X.obj,fun h => (h rfl).elim⟩
 comp {X Y Z} f g:=⟨f.base ≫ g.base,fun h => by
  by_cases k:X.grade=Y.grade
  · rw [g.off (fun e => h (k.trans e)),comp_zero]
  · rw [f.off k,zero_comp]⟩
 id_comp _:=hom_ext (Category.id_comp _)
 comp_id _:=hom_ext (Category.comp_id _)
 assoc _ _ _:=hom_ext (Category.assoc ..)
def subgroup (X Y:Spot I C):AddSubgroup (X.obj ⟶ Y.obj) :=
 { carrier:={f | X.grade≠Y.grade → f=0}
 , zero_mem' _:=rfl
 , add_mem' hx hy h:=by rw [hx h,hy h,add_zero]
 , neg_mem' hx h:=by rw [hx h,neg_zero] }
def homEquiv:(X ⟶ Y) ≃ subgroup X Y where
 toFun f:=⟨f.base,f.off⟩
 invFun f:=⟨f.1,f.2⟩
instance:Preadditive (Spot I C) :=
 { homGroup _ _:=homEquiv.addCommGroup
 , add_comp _ _ _ f g h:=hom_ext (Preadditive.add_comp _ _ _ f.base g.base h.base)
 , comp_add _ _ _ f g h:=hom_ext (Preadditive.comp_add _ _ _ f.base g.base h.base) }
lemma off (f:X ⟶ Y) (h:X.grade≠Y.grade):f=0:=hom_ext (f.off h)
def ofEq (h:X.grade=Y.grade) (f:X.obj ⟶ Y.obj):X ⟶ Y:=⟨f,fun k => (k h).elim⟩
def iso (h:X.grade=Y.grade) (e:X.obj ≅ Y.obj):X ≅ Y where
 hom:=ofEq h e.hom
 inv:=ofEq h.symm e.inv
 hom_inv_id:=hom_ext e.hom_inv_id
 inv_hom_id:=hom_ext e.inv_hom_id
variable (C) in
def atGrade (i:I):C ⥤ Spot I C where
 obj x:=⟨i,x⟩
 map f:=ofEq rfl f
 map_id _:=rfl
 map_comp _ _:=rfl
variable [AddCommMonoid I] [MonoidalCategory C] [MonoidalPreadditive C]
open MonoidalPreadditive
abbrev mul (X Y:Spot I C):Spot I C:=⟨X.grade+Y.grade,X.obj ⊗ Y.obj⟩
def tensor {X' Y':Spot I C} (f:X ⟶ X') (g:Y ⟶ Y'):mul X Y ⟶ mul X' Y' where
 base:=f.base ⊗ₘ g.base
 off h:=by
  by_cases k:X.grade=X'.grade
  · rw [g.off (fun e => h (congrArg₂ (· + ·) k e)),tensor_zero]
  · rw [f.off k,zero_tensor]
instance:MonoidalCategory (Spot I C) where
 tensorObj:=mul
 tensorUnit:=⟨0,𝟙_ C⟩
 tensorHom:=tensor
 whiskerLeft X _ _ f:=⟨X.obj ◁ f.base,fun h => by
  rw [f.off (fun e => h (congrArg (X.grade + ·) e)),whiskerLeft_zero]⟩
 whiskerRight f X:=⟨f.base ▷ X.obj,fun h => by
  rw [f.off (fun e => h (congrArg (· + X.grade) e)),zero_whiskerRight]⟩
 associator X Y Z:=iso (add_assoc ..) (α_ X.obj Y.obj Z.obj)
 leftUnitor X:=iso (zero_add _) (λ_ X.obj)
 rightUnitor X:=iso (add_zero _) (ρ_ X.obj)
 tensorHom_def f g:=hom_ext (tensorHom_def f.base g.base)
 id_tensorHom_id X Y:=hom_ext (id_tensorHom_id X.obj Y.obj)
 tensorHom_comp_tensorHom f g f' g':=
  hom_ext (tensorHom_comp_tensorHom f.base g.base f'.base g'.base)
 whiskerLeft_id X Y:=hom_ext (whiskerLeft_id X.obj Y.obj)
 id_whiskerRight X Y:=hom_ext (id_whiskerRight X.obj Y.obj)
 associator_naturality f g h:=hom_ext (associator_naturality f.base g.base h.base)
 leftUnitor_naturality f:=hom_ext (leftUnitor_naturality f.base)
 rightUnitor_naturality f:=hom_ext (rightUnitor_naturality f.base)
 pentagon X Y Z W:=hom_ext (pentagon X.obj Y.obj Z.obj W.obj)
 triangle X Y:=hom_ext (triangle X.obj Y.obj)
instance:MonoidalPreadditive (Spot I C) :=
 { whiskerLeft_zero {X Y Z}:=hom_ext (whiskerLeft_zero (X:=X.obj) (Y:=Y.obj) (Z:=Z.obj))
 , zero_whiskerRight {X Y Z}:=
    hom_ext (zero_whiskerRight (X:=X.obj) (Y:=Y.obj) (Z:=Z.obj))
 , whiskerLeft_add {X} _ _ f g:=hom_ext (whiskerLeft_add (X:=X.obj) f.base g.base)
 , add_whiskerRight {X} _ _ f g:=hom_ext (add_whiskerRight (X:=X.obj) f.base g.base) }
open BraidedCategory
instance [BraidedCategory C]:BraidedCategory (Spot I C) where
 braiding X Y:=iso (add_comm ..) (β_ X.obj Y.obj)
 braiding_naturality_right X _ _ f:=hom_ext (braiding_naturality_right X.obj f.base)
 braiding_naturality_left f X:=hom_ext (braiding_naturality_left f.base X.obj)
 hexagon_forward X Y Z:=hom_ext (hexagon_forward X.obj Y.obj Z.obj)
 hexagon_reverse X Y Z:=hom_ext (hexagon_reverse X.obj Y.obj Z.obj)
instance [SymmetricCategory C]:SymmetricCategory (Spot I C) where
 symmetry X Y:=hom_ext (SymmetricCategory.symmetry X.obj Y.obj)
def core:(atGrade C (0:I)).CoreMonoidal where
 εIso:=Iso.refl _
 μIso X Y:=iso (add_zero _) (Iso.refl _)
 μIso_hom_natural_left f X:=hom_ext ((Category.comp_id _).trans (Category.id_comp (f ▷ X)).symm)
 μIso_hom_natural_right X f:=hom_ext ((Category.comp_id _).trans (Category.id_comp (X ◁ f)).symm)
 associativity X Y Z:=hom_ext (by
  change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom =
   (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _
  simp)
 left_unitality X:=hom_ext (by
  change (λ_ X).hom=𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom
  simp)
 right_unitality X:=hom_ext (by
  change (ρ_ X).hom=X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom
  simp)
instance:(atGrade C (0:I)).Monoidal:=core.toMonoidal
instance [BraidedCategory C]:(atGrade C (0:I)).Braided where
 braided X Y:=hom_ext ((Category.id_comp (β_ X Y).hom).trans (Category.comp_id _).symm)
end Spot
namespace Pieces
open Spot
variable [AddCommMonoid I] (w:Multiplicative I →* ℝ≥0ˣ) (C:Type u)
variable [Category.{v} C] [Abelian C]
def place (X:Spot I C):Pieces w C:=
 (single w C X.grade).obj X.obj
variable {C} {X Y Z:Spot I C}
lemma inGrade (X:Spot I C):Slices.InGrade X.grade (place w C X):=
 Slices.inGrade_single ..
lemma off_place (h:X.grade≠Y.grade) (f:place w C X ⟶ place w C Y):f=0:=
 (inGrade ..).zero (inGrade ..) h _
def placeMap (f:X ⟶ Y):place w C X ⟶ place w C Y:=by
 classical
 rcases X with ⟨i,x⟩
 rcases Y with ⟨j,y⟩
 by_cases h:i=j
 · subst j
   exact (single w C i).map f.base
 · exact 0
lemma placeMap_eq {i:I} {x y:C} (f:(⟨i,x⟩:Spot I C) ⟶ ⟨i,y⟩):
  placeMap w f=(single w C i).map f.base:=by simp [placeMap]; rfl
variable (C)
def inclusion:Spot I C ⥤ Pieces w C where
 obj:=place w C
 map:=placeMap w
 map_id X:=by
  rcases X with ⟨i,x⟩
  rw [placeMap_eq]
  exact (single w C i).map_id _
 map_comp {X Y Z} f g:=by
  rcases X with ⟨i,x⟩
  rcases Y with ⟨j,y⟩
  rcases Z with ⟨k,z⟩
  obtain rfl | h:=eq_or_ne i k
  · obtain rfl | h:=eq_or_ne i j
    · rw [placeMap_eq,placeMap_eq,placeMap_eq]
      exact (single w C i).map_comp f.base g.base
    · rw [off_place (f:=placeMap w f) (h:=h),zero_comp,Spot.off f h,zero_comp,
       placeMap_eq]
      exact (single w C i).map_zero _ _
  · exact (off_place w h _).trans (off_place w h _).symm
lemma inclusion_single (i:I):
  atGrade C i ⋙ inclusion w C=single w C i:=
 CategoryTheory.Functor.ext (by intro; rfl) (fun _ _ f => by
  change placeMap w ((atGrade C i).map f)=𝟙 _ ≫ _ ≫ 𝟙 _
  erw [Category.id_comp,Category.comp_id]
  exact placeMap_eq ..)
instance:(inclusion w C).Additive where
 map_add:=by
  rintro ⟨i,x⟩ ⟨j,y⟩ f g
  change placeMap w (f+g)=placeMap w f+placeMap w g
  obtain rfl | h:=eq_or_ne i j
  · rw [placeMap_eq,placeMap_eq,placeMap_eq]
    exact (single w C i).map_add
  · exact (off_place w h _).trans (off_place w h _).symm
instance:(inclusion w C).Faithful where
 map_injective:=by
  rintro ⟨i,x⟩ ⟨j,y⟩ f g h
  obtain rfl | e:=eq_or_ne i j
  · change placeMap w f=placeMap w g at h
    rw [placeMap_eq,placeMap_eq] at h
    exact Spot.hom_ext ((single w C i).map_injective h)
  · rw [Spot.off f e,Spot.off g e]
instance:(inclusion w C).Full where
 map_surjective:=by
  rintro ⟨i,x⟩ ⟨j,y⟩ f
  obtain rfl | h:=eq_or_ne i j
  · refine ⟨Spot.ofEq rfl ((single w C i).preimage f), ?_⟩
    exact (placeMap_eq ..).trans ((single w C i).map_preimage f)
  · exact ⟨0,((inclusion w C).map_zero _ _).trans (off_place w h f).symm⟩
lemma generates:AdditiveClosure.Generates (inclusion w C):=by
 intro P base add X
 exact Slices.induction (fun i Y h => base (A:=⟨i,Y.pieces i⟩) h.fromSingle)
  (fun s _ => add s) X
variable [MonoidalCategory C] [MonoidalPreadditive C]
section
variable [BraidedCategory C]
def extension:AdditiveClosure.Extension (inclusion w C):=
 (generates w C).extend.some
instance:MonoidalCategory (Pieces w C):=(extension w C).mon
instance:BraidedCategory (Pieces w C):=(extension w C).braid
instance:MonoidalPreadditive (Pieces w C):=(extension w C).preadd
instance:(inclusion w C).Braided:=(extension w C).braided
open Functor.Monoidal Functor.LaxMonoidal
instance:(single w C 0).Braided:=
 (inclusion_single w C 0) ▸ (inferInstance:(atGrade C 0 ⋙ inclusion w C).Braided)
def singleTensor (i j:I) (x y:C):
  (single w C i).obj x ⊗ (single w C j).obj y ≅
  (single w C (i+j)).obj (x ⊗ y):=
 μIso (inclusion w C) ⟨i,x⟩ ⟨j,y⟩
lemma singleTensor_naturality (i j:I) {x x' y y':C} (f:x ⟶ x') (g:y ⟶ y'):
  ((single w C i).map f ⊗ₘ (single w C j).map g) ≫ (singleTensor w C i j x' y').hom =
   (singleTensor w C i j x y).hom ≫ (single w C (i+j)).map (f ⊗ₘ g):=by
 have h:=μ_natural (inclusion w C) ((atGrade C i).map f) ((atGrade C j).map g)
 change (placeMap w ((atGrade C i).map f) ⊗ₘ placeMap w ((atGrade C j).map g)) ≫ _ =
  _ ≫ placeMap w (((atGrade C i).map f) ⊗ₘ ((atGrade C j).map g)) at h
 erw [placeMap_eq,placeMap_eq,placeMap_eq] at h
 exact h
lemma singleTensor_naturality_assoc (i j:I) {x x' y y':C} (f:x ⟶ x') (g:y ⟶ y')
  {BXZ} (BXw:_ ⟶ BXZ):
  ((single w C i).map f ⊗ₘ (single w C j).map g) ≫ (singleTensor w C i j x' y').hom ≫ BXw=(singleTensor w C i j x y).hom ≫ (single w C (i+j)).map (f ⊗ₘ g) ≫ BXw:=by
 apply BX.Follow.two
 apply singleTensor_naturality <;> assumption
def tensorLeftSingle (i j:I) (x:C):
  single w C j ⋙ tensorLeft ((single w C i).obj x) ≅
   tensorLeft x ⋙ single w C (i+j):=
 NatIso.ofComponents (singleTensor w C i j x) (fun f => by
  have h:=singleTensor_naturality w C i j (𝟙 x) f
  rw [(single w C i).map_id,id_tensorHom,id_tensorHom] at h
  exact h)
section Exact
variable [TensorExact C]
lemma tensorLeft_single (i:I) (x:C):
  PreservesFiniteLimits (tensorLeft ((single w C i).obj x)) ∧
  PreservesFiniteColimits (tensorLeft ((single w C i).obj x)):=by
 refine Slices.exact_of_single _ fun j => ?_
 have:=comp_preservesFiniteLimits (tensorLeft x) (single w C (i+j))
 have:=comp_preservesFiniteColimits (tensorLeft x) (single w C (i+j))
 exact ⟨preservesFiniteLimits_of_natIso (tensorLeftSingle w C i j x).symm,
  preservesFiniteColimits_of_natIso (tensorLeftSingle w C i j x).symm⟩
open MonoidalPreadditive
lemma tensorLeft_exact (X:Pieces w C):
  PreservesFiniteLimits (tensorLeft X)∧PreservesFiniteColimits (tensorLeft X):=by
 refine exact_of_sum (tensorLeft X)
  (fun i => tensorLeft ((single w C i).obj (X.pieces i)))
  (fun i => (tensoringLeft _).map ((Slices.outPart _ _ i).app X))
  (fun i => (tensoringLeft _).map ((Slices.inPart _ _ i).app X))
  (fun i => tensorLeft_single ..)
  (fun Y => ⟨X.support, ?_⟩)
 change _=𝟙 ((tensorRight Y).obj X)
 erw [← (tensorRight Y).map_id, ← Slices.total X (Finset.Subset.refl _),
  (tensorRight Y).map_sum]
 exact Finset.sum_congr rfl fun _ _ => ((tensorRight Y).map_comp ..).symm
lemma tensorRight_exact (X:Pieces w C):
  PreservesFiniteLimits (tensorRight X)∧PreservesFiniteColimits (tensorRight X):=by
 obtain ⟨_,_⟩:=tensorLeft_exact w C X
 let e:=BraidedCategory.tensorLeftIsoTensorRight X
 exact ⟨preservesFiniteLimits_of_natIso e,preservesFiniteColimits_of_natIso e⟩
instance:TensorExact (Pieces w C) where
 leftColim X:=(tensorLeft_exact w C X).2
 rightColim X:=(tensorRight_exact w C X).2
 flat X:=⟨(tensorLeft_exact w C X).1,(tensorRight_exact w C X).1⟩
end Exact
section
variable [Length C] [Length.Multiplicative C]
open Length.Multiplicative
private lemma frame_len {A:Type*} [Category* A] [Abelian A] [Length A]
  {x y z:A} (s:SumFrame x y z):len z=len x+len y:=
 (len_iso (s.bin.iso (BinSum.std ..))).trans (len_biprod ..)
instance:Length.Multiplicative (Pieces w C) where
 len_tensor X Y:=by
  refine Slices.induction (P:=fun X => len (X ⊗ Y)=len X*len Y) (fun i X hx => ?_) ?_ X
  · refine Slices.induction (P:=fun Y => len (X ⊗ Y)=len X*len Y) (fun j Y hy => ?_) ?_ Y
    · rw [← len_iso (hx.fromSingle ⊗ᵢ hy.fromSingle),
       len_iso (singleTensor w C i j ..),len_single,
       weight_add,len_tensor,hx.len,hy.len]
      exact mul_mul_mul_comm _ _ _ _
    · intro A B S s _ h k
      exact (frame_len (s.image (tensorLeft X))).trans
       ((congrArg₂ (· + ·) h k).trans (by rw [frame_len s,mul_add]))
  · intro A B S s _ h k
    exact (frame_len (s.image (tensorRight Y))).trans
     ((congrArg₂ (· + ·) h k).trans (by rw [frame_len s,add_mul]))
 len_unit:=by rw [len_iso (εIso (embed w C)),embed_lenPres w C _,len_unit]
end
end
instance [SymmetricCategory C]:SymmetricCategory (Pieces w C) where
 symmetry:=(extension w C).symmetry SymmetricCategory.symmetry
def twist (i:I):Pieces w C:=
 (single w C i).obj (𝟙_ C)
variable [BraidedCategory C]
variable [Length C] [Length.Multiplicative C]
omit [BraidedCategory C] [MonoidalPreadditive C] in
@[simp] lemma len_twist (i:I):len (twist w C i)=weight w i:=by
 rw [twist,len_single,Length.Multiplicative.len_unit,mul_one]
def allWeights:Multiplicative (Additive ℝ≥0ˣ) →* ℝ≥0ˣ where
 toFun i:=i.toAdd.toMul
 map_one':=rfl
 map_mul' _ _:=rfl
def gradeOf {r:ℝ} (hr:0<r):Additive ℝ≥0ˣ:=
 Additive.ofMul (Units.mk0 ⟨r,hr.le⟩ (ne_of_gt (show 0<r from hr)))
@[simp] lemma weight_gradeOf {r:ℝ} (hr:0<r):
  weight allWeights (gradeOf hr)=r:=rfl
end Pieces
end CurveBSD.BSD.SharedCat
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory Finset
open scoped Classical
namespace BSD.P2.H
open SharedCat
variable {A:Arith}
private lemma lower_bundle (d:Depth A) (X:A.C) (h:Bundle (X ⊗ d.obj)):
  Bundle X:=by
 refine bundle_iff_hom.mpr fun Y hy f => (tensorRight d.obj).map_injective ?_
 rw [Functor.map_zero]
 exact h.eq_zero_of_torsion (X:=Y ⊗ d.obj) inferInstance _
private lemma enlarge {X:A.C} [Bundle X] (d:Depth A) (S:Subobject X) (hs:d.down X≤S):
  ∃ Y:A.C, ∃ f:X ⟶ Y,Bundle Y∧IsIso (A.η.map f) ∧
   S.push f=d.down Y ∧
   deg Y-mass X*d.cost=subdeg S ∧
   ∀ v:Depth A,v.Coprm d → IsIso (v.redMap f):=by
 let F:=tensorRight d.obj
 let Y:=F.objPreimage (S:A.C)
 let e:Y ⊗ d.obj ≅ (S:A.C):=F.objObjPreimageIso _
 have:Bundle Y:=lower_bundle d _ (.of_mono e.hom inferInstance)
 let k:=d.lift X ≫ Subobject.ofLE _ _ hs
 let f:X ⟶ Y:=F.preimage (k ≫ e.inv)
 have hk:k ≫ S.arrow=d.tr X:=by simp [k,d.lift_arrow]
 have massEq:mass Y=mass X:=by
  rw [← d.mass_tensor_obj Y,mass_iso e]
  refine le_antisymm (mass_le_of_mono S.arrow) ?_
  rw [← d.mass_down X]
  exact mass_le_of_mono (Subobject.ofLE _ _ hs)
 have:IsIso (A.η.map k):=isIso_of_mono_of_len_le _ (by
  change mass _ ≤ mass _
  rw [← mass_iso e,d.mass_tensor_obj,d.mass_tensor_obj,massEq])
 have eq:S.arrow ≫ f=e.inv ≫ d.tr Y:=by
  apply generic_map_injective
  rw [← cancel_epi (A.η.map k)]
  have step:f ▷ d.obj=k ≫ e.inv:=F.map_preimage _
  rw [← A.η.map_comp, ← A.η.map_comp, ← Category.assoc,hk,d.naturality,step,Category.assoc]
 have push:S.push f=d.down Y:=by
  change imageSubobject (S.arrow ≫ f)=_
  rw [eq,Subobject.image_comp_epi]; rfl
 refine ⟨Y,f,inferInstance,?_,push,?_,?_⟩
 · have:IsIso (A.η.map S.arrow ≫ A.η.map f):=by
    rw [← A.η.map_comp,eq,A.η.map_comp]
    infer_instance
   have:Epi (A.η.map f):=epi_of_epi (A.η.map S.arrow) _
   exact isIso_of_epi_of_len_le _ massEq.ge
 · rw [← massEq, ← d.deg_tensor_obj,deg_iso e]
 · intro v hv
   have:=hv.epi_redMap f (push.ge.trans (Subobject.push_le_image _ _))
   apply isIso_of_epi_of_deg_le
   · rw [Torsion.mass_zero inferInstance,Torsion.mass_zero inferInstance]
   · rw [v.deg_red,v.deg_red,massEq]
private lemma pay {X Y:A.C} [Bundle Y] (d:Depth A) (f:X ⟶ Y) (U:Cut X):
  ∃ Z:A.C, ∃ g:Y ⟶ Z,Bundle Z∧IsIso (A.η.map g) ∧
   deg Z=deg Y+d.leak f U ∧
   d.thru (f ≫ g) U=⊥ ∧
   ∀ v:Depth A,v.Coprm d → IsIso (v.redMap g):=by
 let S:=d.down Y⊔(sat U).push f
 have hs:d.down Y≤S:=le_sup_left
 obtain ⟨Z,g,b,i,push,price,hg⟩:=enlarge d S hs
 refine ⟨Z,g,b,i,?_,?_,hg⟩
 · have h:S.push (d.π Y)=d.thru f U:=by
    have h0:(d.down Y).push (d.π Y)=⊥:=by
     rw [← le_bot_iff,Subobject.push_le_iff_le_pull,Subobject.pull_bot,d.kernel_π]
    rw [show S=_⊔_ from rfl,Subobject.push_sup,h0,bot_sup_eq,← Subobject.push_comp]; rfl
   rw [d.leak_eq, ← h,d.size_push_π,inf_eq_right.mpr hs,d.subdeg_down,← price]
   ring
 · rw [d.thru_eq_bot,Subobject.push_comp, ← push]
   exact Subobject.push_mono _ le_sup_right
lemma patch {X Y:A.C} [Bundle Y] (f:X ⟶ Y)
  {I:Type*} (s:Finset I) (d:I → Depth A) (U:I → Cut X):
  ∃ Z:A.C, ∃ g:Y ⟶ Z,Bundle Z∧IsIso (A.η.map g) ∧
   deg Z≤deg Y + ∑ i∈s,(d i).leak f (U i) ∧
   (∀ i∈s,(d i).thru (f ≫ g) (U i)=⊥) ∧
   ∀ v:Depth A,(∀ i∈s,v.Coprm (d i)) → IsIso (v.redMap g):=by
 induction s using Finset.induction_on with
 | empty =>
   refine ⟨Y,𝟙 _,inferInstance,inferInstance,by simp,by simp,?_⟩
   intro v _
   rw [Depth.redMap_id]; infer_instance
 | insert i s hi ih =>
   obtain ⟨Z,g,b,k,p,paid,free⟩:=ih
   obtain ⟨W,h,c,l,q,new,ok⟩:=pay (d i) (f ≫ g) (U i)
   refine ⟨W,g ≫ h,c,?_,?_,?_,?_⟩
   · rw [Functor.map_comp]; infer_instance
   · rw [q,sum_insert hi,add_left_comm (deg Y),add_comm _ (deg Y+_)]
     exact add_le_add p ((d i).leak_comp f (U i) g)
   · intro j hj
     rw [← Category.assoc]
     rcases mem_insert.mp hj with rfl|hj
     · exact new
     rw [Depth.thru_comp,paid j hj,Subobject.push_bot]
   · intro v hv
     have:=free v (fun j hj => hv j (mem_insert_of_mem hj))
     have:=ok v (hv i (mem_insert_self ..))
     rw [Depth.redMap_comp]; infer_instance
end BSD.P2.H
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD
open CategoryTheory CategoryTheory Limits SharedCat Count CountCat Filter Topology
open scoped ENNReal
namespace Count
structure Copies (σ τ:Scale) where
 blocks:Index
 factor:ℝ
 pos:0<factor
 same:τ.f=σ.f
 k:τ.k=σ.k
 limit:Tendsto (fun n => σ.s n*blocks.card n/τ.s n) τ.f (𝓝 factor)
namespace Copies
variable {σ τ:Scale} (C:Copies σ τ)
lemma resize {x:ℕ → ℝ} {L:ℝ}
  (hx:Tendsto (fun n => x n/σ.s n) σ.f (𝓝 L)):
  Tendsto (fun n => x n*C.blocks.card n/τ.s n) τ.f (𝓝 (L*C.factor)):=by
 rw [← C.same] at hx
 apply (hx.mul C.limit).congr
 intro n
 rw [← mul_div_assoc, ← mul_assoc,div_mul_cancel₀ _ (σ.s_pos n).ne']
lemma rate_pow {x:ℕ → ℕ} (hx:rate σ x ≠ ∞):
  rate τ (fun n => x n^C.blocks.card n)=rate σ x*ENNReal.ofReal C.factor:=by
 have h:=C.resize (tendsto_rate_real hx)
 apply tendsto_nhds_unique (tendsto_rate ..)
 have ht:=ENNReal.tendsto_ofReal h
 rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hx] at ht
 apply ht.congr
 intro n
 rw [Nat.cast_pow,Real.log_pow,mul_comm]
variable {A B:ℕ → Type}
def many (f : ∀ n,A n → B n) : ∀ n,(C.blocks n → A n) → (C.blocks n → B n):=
 fun n => Pi.map (fun _ => f n)
lemma cost_many {f : ∀ n,A n → B n} (hf:cost σ f ≠ ∞):
  cost τ (C.many f)=cost σ f*ENNReal.ofReal C.factor:=by
 unfold cost
 rw [← C.rate_pow hf]
 congr 1
 funext n
 rw [many,Set.range_piMap,← Nat.card_coe_set_eq,
  Nat.card_congr (Equiv.Set.univPi _),Nat.card_fun,Nat.card_coe_set_eq,
  Nat.card_eq_fintype_card]; rfl
lemma cost_many_zero {f : ∀ n,A n → B n} (hf:cost σ f=0):
  cost τ (C.many f)=0:=by
 rw [C.cost_many (by simp [hf]),hf,zero_mul]
lemma almostAdd_many [∀ n,Finite (A n)] [∀ n,AddCommGroup (A n)]
  [∀ n,AddCommGroup (B n)] {f : ∀ n,A n → B n} (hf:AlmostAdd σ f):
  AlmostAdd τ (C.many f):=by
 let d n (x:A n×A n):=f n (x.1+x.2)-(f n x.1+f n x.2)
 apply le_antisymm _ zero_le
 rw [← C.cost_many_zero (f:=d) hf]
 exact cost_reindex_le τ (C.many d) (fun n (z:(C.blocks n → A n)×(C.blocks n → A n)) b => (z.1 b,z.2 b))
lemma rate_card (X:CountCat σ):
  rate τ (fun n => Nat.card (C.blocks n → X n))=X.weight*ENNReal.ofReal C.factor:=by
 rw [weight,← C.rate_pow X.bounded]
 congr 1
 funext n
 rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=C.blocks n)]
 rfl
def obj (X:CountCat σ):CountCat τ where
  val n:=C.blocks n → X n
  bounded:=by
    rw [rate_card]
    exact ENNReal.mul_ne_top X.bounded ENNReal.ofReal_ne_top
  thin:=by
    obtain ⟨I,m,hI,hm,he⟩:=X.thin
    let J:Index:=⟨fun n => C.blocks n×I n⟩
    refine ⟨J,fun n j => m n j.2, ?_,fun _ j => hm _ j.2, ?_⟩
    · have ht:=C.resize hI
      rw [zero_mul] at ht
      apply ht.congr
      intro n
      simp [J,Index.card,mul_comm]
    · intro n
      refine ⟨(AddEquiv.piCongrRight (fun _ => (he n).some)).trans ?_⟩
      exact { toFun:=fun f j => f j.1 j.2
              invFun:=fun f i j => f (i,j)
              left_inv:=fun _ => rfl
              right_inv:=fun _ => rfl
              map_add':=fun _ _ => rfl }
variable {X Y:CountCat σ}
def map (u:X ⟶ Y):C.obj X ⟶ C.obj Y:=
 byRep _ _ (C.many (exists_rep u).choose)
lemma many_sub [∀ n,AddCommGroup (B n)] (f g : ∀ n,A n → B n):
  C.many (f-g)=C.many f-C.many g:=by
 funext n i j; rfl
lemma rep_map {u:X ⟶ Y} {f} (hf:Rep u f):Rep (C.map u) (C.many f):=by
 let g:=(exists_rep u).choose
 have hg:Rep u g:=(exists_rep u).choose_spec
 have h:Rep (C.map u) (C.many g):=rep_byRep (C.almostAdd_many hg.almostAdd)
 apply h.congr
 have ht:=C.cost_many_zero ((hg.eq_iff hf).mp rfl)
 rw [C.many_sub] at ht; exact ht
lemma map_eq {u:X ⟶ Y} {f} (hf:Rep u f)
  {v:C.obj X ⟶ C.obj Y} (hv:Rep v (C.many f)):C.map u=v:=
 hom_ext_universal ((C.rep_map hf).trans hv.symm)
def functor:CountCat σ ⥤ CountCat τ where
 obj:=C.obj
 map:=C.map
 map_id _:=C.map_eq Rep.id Rep.id
 map_comp u v:=by
  obtain ⟨f,hf⟩:=exists_rep u
  obtain ⟨g,hg⟩:=exists_rep v
  exact C.map_eq (hf.comp hg) ((C.rep_map hf).comp (C.rep_map hg))
instance:C.functor.Additive where
 map_add {X Y} u v:=by
  obtain ⟨f,hf⟩:=exists_rep u
  obtain ⟨g,hg⟩:=exists_rep v
  exact C.map_eq (hf.add hg) ((C.rep_map hf).add (C.rep_map hg))
lemma exact:PreservesFiniteLimits C.functor∧PreservesFiniteColimits C.functor:=by
 apply (C.functor.exact_tfae.out 1 4).mp
 intro S hS
 have:=hS.mono_f
 obtain ⟨r,hr⟩:=has_retraction S.f
 let e:=ShortComplex.Splitting.ofExactOfRetraction S hS.exact r hr hS.epi_g
 exact (e.map C.functor).shortExact
instance:PreservesFiniteLimits C.functor:=C.exact.1
instance:PreservesFiniteColimits C.functor:=C.exact.2
lemma len_obj (X:CountCat σ):len (C.functor.obj X)=len X*C.factor:=by
 rw [len_eq,len_eq]
 change (rate τ (fun n => Nat.card (C.blocks n → X n))).toReal=_
 rw [rate_card,ENNReal.toReal_mul,ENNReal.toReal_ofReal C.pos.le]
end Copies
structure Transfer {σ τ:Scale} (X:CountCat σ) (X':CountCat τ) where
 func:CountCat σ ⥤ CountCat τ
 [additive:func.Additive]
 [lim:PreservesFiniteLimits func]
 [colim:PreservesFiniteColimits func]
 iso:func.obj X ≅ X'
 factor:ℝ
 pos:0<factor
 len_obj (Y):len (func.obj Y)=len Y*factor
noncomputable instance projection2086L182p1:BsdAux.TypeOf (@Transfer.additive) := @Transfer.additive
noncomputable instance projection2086L182p2:BsdAux.TypeOf (@Transfer.lim) := @Transfer.lim
noncomputable instance projection2086L182p3:BsdAux.TypeOf (@Transfer.colim) := @Transfer.colim
variable {σ τ:Scale} {X Y:CountCat σ} {X' Y':CountCat τ}
def Copies.transfer (C:Copies σ τ) (e:C.functor.obj X ≅ X'):Transfer X X' where
 func:=C.functor
 iso:=e
 factor:=C.factor
 pos:=C.pos
 len_obj:=C.len_obj
namespace Transfer
open Subobject
variable (T:Transfer X X')
def cut (S:Subobject X):Subobject X':=
 (S.fmap T.func).push T.iso.hom
lemma size_cut (S):size (T.cut S)=size S*T.factor:=by
 rw [cut,size_push_of_mono,fmap_eq_mk,size_mk,T.len_obj]
 rfl
lemma cut_bot:T.cut ⊥=⊥:=by rw [cut,fmap_bot,push_bot]
lemma cut_top:T.cut ⊤=⊤:=by
 rw [cut,fmap_top,← pull_top T.iso.hom,push_pull_of_epi]
lemma cut_inf (S S'):T.cut (S⊓S')=T.cut S⊓T.cut S':=by
 simp only [cut,fmap_inf,push_inf]
lemma cut_sup (S S'):T.cut (S⊔S')=T.cut S⊔T.cut S':=by
 simp only [cut,fmap_sup,push_sup]
lemma monotone_cut:Monotone T.cut:=
 fun _ _ e => inf_eq_left.mp (by rw [← cut_inf,inf_eq_left.mpr e])
lemma continuous_cut:Continuous T.cut:=by
 refine (LipschitzWith.of_dist_le_mul (K:=⟨T.factor,T.pos.le⟩) (fun S S' => ?_)).continuous
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq,← cut_inf,← cut_sup,
   size_cut,size_cut,← sub_mul,mul_comm]
 exact le_rfl
lemma cut_image (f:Y ⟶ X) (f':Y' ⟶ X') (a:T.func.obj Y ⟶ Y') [Epi a]
  (h:T.func.map f ≫ T.iso.hom=a ≫ f'):
  T.cut (imageSubobject f)=imageSubobject f':=by
 rw [cut,fmap_image,← image_comp,h,image_comp_epi]
lemma cut_kernel (f:X ⟶ Y) (f':X' ⟶ Y') (a:T.func.obj Y ⟶ Y') [Mono a]
  (h:T.func.map f ≫ a=T.iso.hom ≫ f'):
  T.cut (kernelSubobject f)=kernelSubobject f':=by
 have he:kernelSubobject (T.func.map f ≫ a)=kernelSubobject (T.func.map f):=by
  rw [kernel_comp,kernel_eq_bot_iff.mpr inferInstance,pull_bot]
 rw [cut,fmap_kernel,← he,congrArg (fun u => kernelSubobject u) h,kernel_comp,push_pull_of_epi]
end CurveBSD.BSD.P2.Count.Transfer
end
namespace CurveBSD.BSD.H.Model
open Ink P2 Count
variable (p:Nat.Primes) {R:Type*} [CommRing R] [Algebra (Ink p) R]
def slab (a:R) (d:ℝ):Ideal R:=
 Ideal.span {a,algebraMap (Ink p) R (shade p d)}
variable {a b x:R} {d e:ℝ}
lemma mem_slab:
  x∈slab p a d ↔ ∃ y z:R,x=a*y+shade p d•z:=by
 simp [slab,Ideal.mem_span_pair,Algebra.smul_def,mul_comm,eq_comm]
lemma slab_le {I:Ideal R}:
  slab p a d≤I ↔ a∈I∧algebraMap (Ink p) R (shade p d)∈I:=by
 simp [slab,Ideal.span_le,Set.insert_subset_iff]
lemma slab_mem (a:R) (d):a∈slab p a d:=((slab_le p).mp le_rfl).1
lemma shade_mem_slab (a:R) (d):
  algebraMap (Ink p) R (shade p d)∈slab p a d:=((slab_le p).mp le_rfl).2
lemma slab_mono (ha : a ∣ b) (hd : d ≤ e) : slab p b e ≤ slab p a d := by
 rw [slab_le]
 exact ⟨Ideal.mem_of_dvd _ ha (slab_mem p a d),
  Ideal.mem_of_dvd _ (map_dvd _ (shade_dvd p hd)) (shade_mem_slab p a d)⟩
variable (σ:Scale) (β:ℤ → R)
def cellIdeal (D:ℝ) (B:FreqBox) (n:ℕ) (r:ℝ):Ideal R:=
 ⨅ j, ⨅ (_:r∈slice p B j),slab p (β j^rounds σ B.h n) (σ.k n*r*D)
lemma cell_on (D:ℝ) {B:FreqBox} (n:ℕ) {r:ℝ} {j:ℤ} (hj:r∈slice p B j):
  cellIdeal p σ β D B n r=slab p (β j^rounds σ B.h n) (σ.k n*r*D):=
 le_antisymm (iInf₂_le j hj) (le_iInf₂ fun _ hi => (slice_unique p B hj hi) ▸ le_rfl)
lemma cell_off (D:ℝ) {B:FreqBox} (n:ℕ) {r:ℝ} (h : ∀ j,r∉slice p B j):
  cellIdeal p σ β D B n r=⊤:=
 top_le_iff.mp (le_iInf₂ fun j hj => (h j hj).elim)
lemma cell_duration (h:d≤e) (B:FreqBox) (n:ℕ) {r:ℝ} (hr:0≤r):
  cellIdeal p σ β e B n r≤cellIdeal p σ β d B n r:=
 iInf_mono fun _ => iInf_mono fun _ =>
  slab_mono p dvd_rfl (mul_le_mul_of_nonneg_left h (by positivity))
end CurveBSD.BSD.H.Model
section
open Filter
namespace CurveBSD
namespace BSD.H
open Ink MeasureTheory Filter Model
namespace Tests
variable {p:Nat.Primes} {D E:Type} [AddCommGroup D] [AddCommGroup E]
 (F G:Tests p D ℝ)
def gap (k t:ℝ) := ∫ r,F.loss G r (k*r*t) ∂ringMeasure p
def energy (k:ℝ):=area (F.gap G k) (G.gap F k)
lemma gap_zero_of_le (h : ∀ r∈belt p,G.kernel r≤F.kernel r) (k t:ℝ):
  F.gap G k t=0:=integral_eq_zero_of_ae ((belt_ae p).mono fun r hr => F.loss_of_le G (h r hr) _)
lemma energy_eq_zero (h : ∀ r∈belt p,F.kernel r=G.kernel r) (k:ℝ):
  F.energy G k=0:=by
 unfold energy area
 simp [F.gap_zero_of_le G (fun r hr => (h r hr).ge),G.gap_zero_of_le F (fun r hr => (h r hr).le)]
lemma gap_vanish {k t m:ℝ} (hf:F.Ribbon m) (hm:m≤k*t):
  F.gap G k t=0:=by
 refine integral_eq_zero_of_ae ?_
 filter_upwards [belt_ae p] with r hr
 refine F.loss_vanish G ((slide_anti ?_ _).trans (hf.slide_le hr))
 rw [mul_right_comm k]
 exact mul_le_mul_of_nonneg_right hm (belt_pos p hr).le
open Set Topology
variable {F G} [Finite D] (hd:Dies p D) {m n k:ℝ}
include hd
lemma loss_integrable (hf:F.Ribbon m) (hg:G.Ribbon n) (k t:ℝ):
  Integrable (fun r => F.loss G r (k*r*t)) (ringMeasure p):=
 F.integrable_loss G hd hf.tame hg.tame (((ring_integrable p).const_mul _).mul_const _)
lemma declines (hf:F.Ribbon m) (hg:G.Ribbon n) (hk:0≤k):
  Declines (Real.log (Nat.card D)*k) (F.gap G k):=by
 intro s t hs hst
 have hi:=loss_integrable hd hf hg k
 have hm {r} (hr:r∈belt p):0≤k*r:=mul_nonneg hk (belt_pos p hr).le
 refine ⟨integral_mono_ae (hi t) (hi s) ((belt_ae p).mono fun r hr =>
  F.loss_anti G r (mul_le_mul_of_nonneg_left hst (hm hr))), ?_⟩
 rw [mul_assoc,← linear_integral p,gap,gap,← integral_add (hi t)
  (((ring_integrable p).const_mul _).const_mul _)]
 refine integral_mono_ae (hi s) ((hi t).add (((ring_integrable p).const_mul _).const_mul _)) ?_
 filter_upwards [belt_ae p] with r hr
 have h:=F.loss_sub G hd r (k*r*s) (k*r*t)
 have he:((k*r*t)⁺ - (k*r*s)⁺)⁺ = k*(t-s)*r:=by
  rw [posPart_of_nonneg (mul_nonneg (hm hr) hs),posPart_of_nonneg (mul_nonneg (hm hr) (hs.trans hst)),
   ← mul_sub,posPart_of_nonneg (mul_nonneg (hm hr) (sub_nonneg.mpr hst)),mul_right_comm]
 rw [he] at h
 exact sub_le_iff_le_add'.mp h
lemma gap_integrable (hf:F.Ribbon m) (hg:G.Ribbon n) (hk:0<k):
  IntegrableOn (F.gap G k) (Ici 0):=
 (declines hd hf hg hk.le).integrable (div_nonneg hf.nn hk.le)
  fun _ ht => F.gap_vanish G hf ((div_le_iff₀' hk).mp ht)
variable {ι:Type*} {l:Filter ι} [l.NeBot] [l.IsCountablyGenerated]
def Stabilizes (l:Filter ι) (A:ι → Tests p D ℝ) (F:Tests p D ℝ):Prop:=
 ∀ᵐ r ∂ringMeasure p, ∀ᶠ i in l,(A i).kernel r=F.kernel r
variable {A B:ι → Tests p D ℝ}
 (fa : ∀ᶠ i in l,Ribbon (A i) m) (gb : ∀ᶠ i in l,Ribbon (B i) n)
 (sf:Stabilizes l A F) (sg:Stabilizes l B G)
include fa gb sf sg
omit [l.NeBot] in
lemma gap_limit (k t:ℝ):
  Tendsto (fun i => (A i).gap (B i) k t) l (𝓝 (F.gap G k t)):=by
 refine tendsto_integral_filter_of_dominated_convergence
  (fun r => Real.log (Nat.card D)/Real.log p*(m*r)) ?_ ?_
   (((ring_integrable p).const_mul _).const_mul _) ?_
 · filter_upwards [fa,gb] with i a b using (loss_integrable hd a b k t).1
 · filter_upwards [fa] with i a
   filter_upwards [belt_ae p] with r hr
   rw [Real.norm_of_nonneg (loss_nonneg ..)]
   exact (loss_le_weight ..).trans (a.weight_le hd hr)
 · filter_upwards [sf,sg] with r f g
   refine tendsto_const_nhds.congr' ?_
   filter_upwards [f,g] with i a b
   simp only [loss,a,b]
private lemma half_limit (hk:0<k):
  Tendsto (fun i => ∫ t in Ici 0,(A i).gap (B i) k t) l (𝓝 (∫ t in Ici 0,F.gap G k t)):=
 Declines.integral_lim tendsto_const_nhds
  ((fa.and gb).mono fun _ h => declines hd h.1 h.2 hk.le)
  (fun t _ => gap_limit hd fa gb sf sg k t)
  (div_nonneg fa.exists.choose_spec.nn hk.le)
  (fa.mono fun _ a _ ht => gap_vanish _ _ a ((div_le_iff₀' hk).mp ht))
lemma energy_limit (hk:0<k):
  Tendsto (fun i => (A i).energy (B i) k) l (𝓝 (F.energy G k)):=
 ((half_limit hd fa gb sf sg hk).add (half_limit hd gb fa sg sf hk)).const_mul _
end Tests
namespace Model.Profile
variable {p:Nat.Primes} {D E:Type} [AddCommGroup D] [AddCommGroup E]
 (f g:Profile p D) (k:ℝ)
def cost:=(f.tests k).bill
def gap:=(f.tests k).gap (g.tests k) k
def energy:=(f.tests k).energy (g.tests k) k
lemma cost_def:f.cost k = ∫ r,len ⊤ (f.ker k r) ∂ringMeasure p:=rfl
lemma gap_def (t:ℝ):f.gap g k t =
  ∫ r,len (slide (k*r*t) (g.ker k r)) (f.ker k r) ∂ringMeasure p:=rfl
@[simp] lemma thin (r:ℝ):Thin (f.ker k r):=Tests.thin _ _
lemma integrable:Integrable (fun r => len ⊤ (f.ker k r)) (ringMeasure p):=
 (f.tests k).integrable_weight (f.threshold_integrable k)
lemma cost_nonneg:0≤f.cost k:=Tests.bill_nonneg _
lemma cost_le (h : ∀ r∈belt p,f.ker k r≤g.ker k r):g.cost k≤f.cost k:=
 integral_mono_ae (g.integrable k) (f.integrable k)
  ((belt_ae p).mono fun r hr => len_mono (f.thin k r) le_rfl (h r hr))
@[simp] lemma cost_empty:(empty:Profile p D).cost k=0:=by simp [cost_def]
lemma cost_comp_of_surj {e:E →+ D} (he:Function.Surjective e):
  (f.comp e).cost k=f.cost k:=
 (f.tests k).bill_comp_of_surj he
variable {k}
lemma ribbon (hk:0≤k) : ∃ m,(f.tests k).Ribbon m:=
 let ⟨_,ht,h⟩:=f.exists_cap; ⟨_,h.ribbon hk ht⟩
variable [Finite D] (hd:Dies p D)
include hd
variable {f} in
lemma Cap.cost_le {t:ℝ} (h:f.Cap t) (hk:0≤k) (ht:0≤t):
  f.cost k≤Real.log (Nat.card D)*k*t:=by
 rw [mul_assoc]
 exact (h.ribbon hk ht).bill_le hd
lemma cost_full (hk:0≤k) {t:ℝ} (ht:0≤t):
  (full p D t).cost k=Real.log (Nat.card D)*k*t:=by
 rw [mul_assoc]
 refine Tests.bill_of_slide hd (mul_nonneg hk ht) fun r hr => ?_
 rw [mul_right_comm]
 exact ker_full hd hr ..
lemma cost_shift (hk:0≤k) {t:ℝ} (ht:0≤t):
  (f.shift t).cost k=Real.log (Nat.card D)*k*t+f.cost k:=by
 rw [mul_assoc]
 refine Tests.bill_of_shift hd (f.ribbon hk).choose_spec (mul_nonneg hk ht) fun r hr => ?_
 rw [mul_right_comm]
 exact f.ker_shift hd hk hr _
lemma gap_cost (hk:0≤k) (t:ℝ):f.gap g k t =
  ((g.shift t).concat f).cost k-(g.shift t).cost k:=by
 rw [gap_def,cost_def,cost_def,← integral_sub (integrable ..) (integrable ..)]
 refine integral_congr_ae ?_
 filter_upwards [belt_ae p] with r hr
 rw [ker_concat,len_top_inf (thin _ _ _) (thin _ _ _),ker_shift _ hd hk hr]
 ring
lemma declines (hk:0≤k):Declines (Real.log (Nat.card D)*k) (f.gap g k):=
 Tests.declines hd (f.ribbon hk).choose_spec (g.ribbon hk).choose_spec hk
omit [Finite D] hd in
lemma gap_vanish (hk : 0 ≤ k) {s t : ℝ} (h : f.Cap s) (hs : 0 ≤ s) (ht : s ≤ t) :
  f.gap g k t=0:=
 Tests.gap_vanish _ _ (h.ribbon hk hs) (mul_le_mul_of_nonneg_left ht hk)
end BSD.H.Model.Profile
namespace BSD.H
open Ink MeasureTheory Filter Model
namespace Tests
variable {p:Nat.Primes} {D E:Type} [AddCommGroup D] [AddCommGroup E]
 (F G:Tests p D ℝ)
def cross (r d:ℝ):ℝ:=
 if 0≤d then Real.log (Nat.card D)/Real.log p*d+G.weight r+F.loss G r d
 else F.weight r+G.loss F r (-d)
section
variable [Finite D] (hd:Dies p D)
include hd
lemma joint {T:Type*} (r d:T → ℝ) (x:T):
  ((F.reindex r).concat ((G.reindex r).shift d)).weight x =
   F.cross G (r x) (d x):=by
 unfold cross
 split
 · exact forward _ _ hd (by assumption)
 · exact backward _ _ hd (le_of_not_ge (by assumption))
lemma cross_neg (r:ℝ) {d} (h:0≤d):
  F.cross G r (-d)=F.weight r+G.loss F r d:=by
 rw [← joint F G hd (fun r => r) (fun _ => -d) r,
  backward _ _ hd (t:=fun _ => -d) (neg_nonpos.mpr h)]
 simp only [neg_neg]
 rfl
end
open SlopeLaw (law)
private lemma rad_belt (p:Nat.Primes):
  ∀ᵐ r ∂(Collar.unit p).radial, |r| ∈ belt p:=
 (Collar.ae _).mono fun _ hr =>
  ⟨hr.1,by simpa [Collar.b,Collar.unit] using hr.2.le⟩
private lemma rad_int (p:Nat.Primes):Integrable (fun r => r) (Collar.unit p).radial:=
 (Collar.abs_integrable _).mono' measurable_id.aestronglyMeasurable (Eventually.of_forall fun _ => le_rfl)
private lemma rad_reduce {f g:ℝ → ℝ} (hi:Integrable f (Collar.unit p).radial)
  (h : ∀ r,0≤r → f r=g r) (hn : ∀ r,r≤0 → f r=0):
  ∫ r,f r ∂(Collar.unit p).radial = ∫ r,g r ∂ringMeasure p:=by
 rw [Collar.radial_integral _ hi,Collar.sun_unit,
  integral_eq_zero_of_ae (f:=fun r => f (-r))
   ((belt_ae p).mono fun r hr => hn _ (neg_nonpos.mpr (belt_pos p hr).le)),add_zero]
 exact integral_congr_ae ((belt_ae p).mono fun r hr => h r (belt_pos p hr).le)
def subtotal (H y:ℝ):=
 ∫ r,F.cross G r (H*(|r| * y)) ∂(Collar.unit p).radial
variable {F G} {m n:ℝ}
lemma Ribbon.rad_tame (hf:F.Ribbon m) (df:F.Dim):F.Tame (Collar.unit p).radial:=
 hf.tame_signed df (rad_int p) (rad_belt p)
lemma rad_bill (hf:F.Ribbon m) (df:F.Dim):
  ∫ r,F.weight r ∂(Collar.unit p).radial=F.bill:=
 rad_reduce (hf.rad_tame df).integrable (fun _ _ => rfl)
  fun _ hr => by rw [weight,df.kernel hr,len_top]
variable [Finite D] (hd:Dies p D) (hf:F.Ribbon m) (hg:G.Ribbon n) (df:F.Dim) (dg:G.Dim)
include hd hf hg df dg
private lemma rad_loss_int (H y:ℝ):
  Integrable (fun r => F.loss G r (H*(|r| * y))) (Collar.unit p).radial:=
 F.integrable_loss G hd (hf.rad_tame df) (hg.rad_tame dg)
  (((Collar.abs_integrable _).mul_const _).const_mul _)
lemma rad_gap (H y:ℝ) {k:ℝ} (hk:0<k):
  ∫ r,F.loss G r (H*(|r| * y)) ∂(Collar.unit p).radial=F.gap G k (H*y/k):=
 rad_reduce (rad_loss_int hd hf hg df dg H y)
  (fun r hr => by rw [abs_of_nonneg hr,show k*r*(H*y/k)=H*(r*y) by field_simp])
  (fun _ hr => by rw [loss,df.kernel hr,len_top])
variable {k H y:ℝ}
lemma subtotal_neg (hk:0<k) (hp:0≤H) (hy:0≤y):
  F.subtotal G H (-y)=F.bill+G.gap F k (H*y/k):=by
 rw [← rad_bill hf df, ← rad_gap hd hg hf dg df H y hk,
  ← integral_add (hf.rad_tame df).integrable (rad_loss_int hd hg hf dg df H y)]
 refine integral_congr_ae (Eventually.of_forall fun r => ?_)
 simp only [mul_neg]
 exact cross_neg F G hd r (by positivity)
lemma subtotal_pos (hk:0<k) (hp:0≤H) (hy:0≤y):
  F.subtotal G H y =
   2*Real.log (Nat.card D)*H*y+G.bill+F.gap G k (H*y/k):=by
 let d:=Real.log (Nat.card D)/Real.log p
 have hi:=(((Collar.unit p).abs_integrable.mul_const y).const_mul H).const_mul d
 have he : ∫ r,d*(H*(|r| * y)) ∂(Collar.unit p).radial =
   2*Real.log (Nat.card D)*H*y:=by
  rw [integral_const_mul,integral_const_mul,integral_mul_const,Collar.abs_integral]
  unfold d
  have:=Real.log_pos (p_one p)
  field_simp
 rw [← he, ← rad_bill hg dg, ← rad_gap hd hf hg df dg H y hk,
  ← integral_add hi (hg.rad_tame dg).integrable,
  ← integral_add (f:=fun r => d*(H*(|r| * y))+G.weight r)
   (hi.add (hg.rad_tame dg).integrable) (rad_loss_int hd hf hg df dg H y)]
 exact integral_congr_ae (Eventually.of_forall fun r => ite_eq_left (by positivity))
lemma cross_integrable {T:Type*} [MeasurableSpace T] {μ:Measure T} {r d:T → ℝ}
  (hr:Integrable r μ) (hb : ∀ᵐ x ∂μ, |r x| ∈ belt p)
  (hd':Integrable d μ):
  Integrable (fun x => F.cross G (r x) (d x)) μ:=
 ((hf.tame_signed df hr hb).concat ((hg.tame_signed dg hr hb).shift hd')).integrable.congr
  (Eventually.of_forall (joint F G hd r d))
lemma cross_prod (H:ℝ):
  Integrable (fun ry => F.cross G ry.1 (H*(|ry.1| * ry.2))) ((Collar.unit p).radial.prod law):=
 cross_integrable hd hf hg df dg ((rad_int p).comp_fst _)
  (Measure.quasiMeasurePreserving_fst.ae (rad_belt p))
  (((Collar.abs_integrable _).mul_prod SlopeLaw.integrable).const_mul _)
lemma subtotal_expands (hk:0<k):
  Expands (Real.log (Nat.card D)) (k*F.energy G k)
   (fun H => (∫ y,F.subtotal G H y ∂law)-(F.bill+G.bill)/2):=by
 apply gap_expands hk (gap_integrable hd hf hg hk) (gap_integrable hd hg hf hk)
 · exact fun H _ => (cross_prod hd hf hg df dg H).integral_prod_right
 · intro H hH y hy
   rw [subtotal_pos hd hf hg df dg hk hH.le hy.le,
    subtotal_neg hd hf hg df dg hk hH.le hy.le]
   ring
open scoped RealInnerProductSpace
variable {e f:Axis}
def crossTests (F G:Tests p D ℝ) (e f:Axis) (H:ℝ):=
 (F.reindex (horizontal e)).concat
  ((G.reindex (horizontal e)).shift fun q => H*horizontal f q)
lemma contraction (hef:⟪(e:Base),(f:Base)⟫=0) (H:ℝ):
  Integrable (F.crossTests G e f H).weight ((Collar.unit p).shell e) ∧
   ∫ q,(F.crossTests G e f H).weight q ∂(Collar.unit p).shell e =
    ∫ y,F.subtotal G H y ∂law:=by
 rw [show (F.crossTests G e f H).weight =
   (fun q => F.cross G (horizontal e q) (H*horizontal f q)) from
    funext (joint F G hd (horizontal e) (fun q => H*horizontal f q))]
 have hi:=cross_prod hd hf hg df dg H
 obtain ⟨ha,hb⟩:=(Collar.unit p).lift hef (fun r z => F.cross G r (H*z)) hi
 exact ⟨ha,hb.trans (integral_prod_symm _ hi)⟩
lemma expands (hef:⟪(e:Base),(f:Base)⟫=0) (hk:0<k):
  Expands (Real.log (Nat.card D)) (k*F.energy G k)
   (fun H => (∫ q,(F.crossTests G e f H).weight q ∂(Collar.unit p).shell e)
    - (F.bill+G.bill)/2):=
 (subtotal_expands hd hf hg df dg hk).congr fun H _ =>
  congrArg (· - _) (contraction hd hf hg df dg hef H).2.symm
end BSD.H.Tests
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
structure Nest (σ:Scale) extends Therm.{0} σ where
 [cat : ∀ A,CAT0 (pt A)]
 [complete : ∀ A,CompleteSpace (pt A)]
 [zero : ∀ A,Zero (pt A)]
 tr (A):Splitter (pt A)
 tr_origin (A t):(tr A).shift t 0=c t A
 speed_sq (A):(tr A).speed^2=A.rate
 dist_tensor {A B} (x x':pt A) (y y':pt B):
  dist ((Device.ten _ x y)) ((Device.ten _ x' y'))^2=dist x x'^2+dist y y'^2
 tensor_mix {A B} (x x':pt A) (y y':pt B) (s:ℝ):
  (Device.ten _ (mix s x x') (mix s y y'))=mix s ((Device.ten _ x y)) ((Device.ten _ x' y'))
 swap {A B} {z:pt (A ⊗ B)}:
  Device.Swap z → ∃ x y,z=(Device.ten _ x y)
namespace Nest
noncomputable instance projection2274L38p1:BsdAux.TypeOf (@cat) := @cat
noncomputable instance projection2274L38p2:BsdAux.TypeOf (@complete) := @complete
noncomputable instance projection2274L38p3:BsdAux.TypeOf (@zero) := @zero
@[simp] theorem rewrite2274L39p1:BsdAux.TypeOf (@tr_origin) := @tr_origin
variable {σ:Scale} (W:Nest σ) {A B C:Label σ}
instance:Nonempty (W.pt A):=⟨0⟩
@[simp] theorem c_zero (A):W.c 0 A=0:=by rw [← tr_origin,Splitter.shift_zero]
@[simp] theorem act_zero (e:A ≅ B):(Device.act _ e (0:W.pt A))=0:=by
 rw [← W.c_zero A,W.act_c,W.c_zero]
@[simp] theorem tensor_zero (A B):(Device.ten _ (0:W.pt A) (0:W.pt B))=0:=by
 simpa using (W.c_tensor 0 A B).symm
lemma norm_tensor (x:W.pt A) (y:W.pt B):
  dist 0 ((Device.ten _ x y))^2=dist 0 x^2+dist 0 y^2:=by
 simpa using W.dist_tensor 0 x 0 y
lemma act_mix (e:A ≅ B) (s:ℝ) (x y:W.pt A):
  (Device.act _ e (mix s x y))=mix s ((Device.act _ e x)) ((Device.act _ e y)):=
 map_mix_of_dist _ 1 (by simp) ..
abbrev move (t:ℝ) (x:W.pt A):W.pt A:=
 (W.tr A).shift t x
@[simp] theorem move_c (s t:ℝ) (A):W.move s (W.c t A)=W.c (s+t) A:=by
 rw [← tr_origin,move, ← Splitter.shift_add,tr_origin]
lemma act_move (e:A ≅ B) (s:ℝ) (x:W.pt A):
  (Device.act _ e (W.move s x))=W.move s ((Device.act _ e x)):=
 Splitter.map_shift _ _ _ (W.continuous_act e) (W.act_mix e) 0 (by simp) ..
@[simp] theorem move_neg_move (t:ℝ) (x:W.pt A):
  W.move (-t) (W.move t x)=x:=Splitter.shift_neg_shift ..
@[simp] theorem move_move_neg (t:ℝ) (x:W.pt A):
  W.move t (W.move (-t) x)=x:=Splitter.shift_shift_neg ..
lemma tensor_move (s:ℝ) (x:W.pt A) (y:W.pt B):
  (Device.ten _ (W.move s x) (W.move s y))=W.move s ((Device.ten _ x y)):=
 Splitter.map₂_shift _ _ _ _ (W.continuous_ten A B) (fun _ _ _ _ _ => W.tensor_mix ..)
  0 0 (by simp [← W.c_tensor]) ..
@[simp] theorem emit_move (t:ℝ) (x:W.pt A) (f:Label.Map A B) (y:W.pt B):
  Emit (W.move t x) f (W.move t y) ↔ Emit x f y:=by
 rw [Emit,tensor_move,act_move, ← dist_eq_zero,move,move,
  Splitter.dist_shift_shift,dist_eq_zero]
 rfl
lemma low_move (s t:ℝ) (x:W.pt A):
  W.Low (s+t) (W.move s x) ↔ W.Low t x:=by
 rw [Therm.Low, ← move_c]
 exact emit_move ..
lemma high_move (s t:ℝ) (x:W.pt A):
  W.High (s+t) (W.move s x) ↔ W.High t x:=by
 rw [Therm.High, ← move_c]
 exact emit_move ..
lemma bounds_move (s t u:ℝ) (x:W.pt A):
  W.Bounds (s+t) (s+u) (W.move s x) ↔ W.Bounds t u x:=by
 exact ⟨fun h => ⟨(W.low_move ..).mp h.low,(W.high_move ..).mp h.high⟩,
  fun h => ⟨(W.low_move ..).mpr h.low,(W.high_move ..).mpr h.high⟩⟩
lemma emitter_move (t:ℝ) {x:W.pt A} (h:W.Emitter x):
  W.Emitter (W.move t x):=by
 obtain ⟨a,b,hb⟩:=h.capped.exists_bounds
 exact ⟨((W.bounds_move ..).mpr hb).capped,(W.emit_move ..).mpr h.self_emit⟩
def length (x:W.pt A):ℝ:=(W.tr A).coord 0 x
lemma continuous_length (A):Continuous (W.length (A:=A)):=by
 unfold length
 exact CurveBSD.Continuous.splitCoord (W.tr A) continuous_const continuous_id'
@[simp] theorem length_zero (A):W.length (0:W.pt A)=0:=by simp [length]
@[simp] theorem length_move (t:ℝ) (x:W.pt A):
  W.length (W.move t x)=W.length x+t*A.rate:=by
 simp only [length,move,Splitter.coord_shift,speed_sq]
@[simp] theorem length_c (t:ℝ) (A):W.length (W.c t A)=t*A.rate:=by
 simpa only [move,tr_origin,length_zero,zero_add] using W.length_move t (0:W.pt A)
lemma pair_c (x:W.pt A) (t:ℝ):pair x (W.c t A)=t*W.length x:=by
 rw [← tr_origin]; exact Splitter.pair_shift_zero ..
lemma dist_move_sq (s:ℝ) (x y:W.pt A):
  dist (W.move s x) y^2=dist x y^2 +
   2*s*(W.length x-W.length y)+s^2*A.rate:=by
 rw [dist_comm,move,Splitter.dist_shift_sq,dist_comm,speed_sq,length,length,
  Splitter.coord_sub]
@[simp] theorem norm_act (e:A ≅ B) (x:W.pt A):dist 0 ((Device.act _ e x))=dist 0 x:=by
 simpa using W.dist_act e 0 x
lemma pair_act (e:A ≅ B) (x y:W.pt A):pair ((Device.act _ e x)) ((Device.act _ e y))=pair x y:=by
 simp [pair]
lemma pair_tensor (x x':W.pt A) (y y':W.pt B):
  pair ((Device.ten _ x y)) ((Device.ten _ x' y'))=pair x x'+pair y y':=by
 simp only [pair,norm_tensor,dist_tensor]
 ring
@[simp] theorem length_act (e:A ≅ B) (x:W.pt A):
  W.length ((Device.act _ e x))=W.length x:=by
 simpa [pair_c] using W.pair_act e x (W.c 1 A)
@[simp] theorem length_tensor (x:W.pt A) (y:W.pt B):
  W.length ((Device.ten _ x y))=W.length x+W.length y:=by
 simpa [← W.c_tensor,pair_c] using W.pair_tensor x (W.c 1 A) y (W.c 1 B)
lemma closed_emit (f:Label.Map A B):
  IsClosed {p:W.pt A×W.pt B | Emit p.1 f p.2}:=by
 unfold Emit
 exact isClosed_eq ((W.continuous_act _).comp (W.continuous_ten A B))
  (W.continuous_ten A B)
lemma emit_mix {x x':W.pt A} {y y':W.pt B} {f:Label.Map A B}
  (h:Emit x f y) (h':Emit x' f y') (s:ℝ):
  Emit (mix s x x') f (mix s y y'):=by
 rw [Emit,tensor_mix,act_mix,h,h']
lemma emit_flow (D:Direction (W.pt A)) (E:Direction (W.pt B))
  {x:W.pt A} {y:W.pt B} {f:Label.Map A B}
  (h:Emit x f y)
  (g : ∀ t≥0,Emit (D.flow 0 t) f (E.flow 0 t)) (t:ℝ):
  Emit (D.flow x t) f (E.flow y t):=
 Direction.flow_rel D E (r:=fun x y => Emit x f y)
  (W.closed_emit f) (fun s _ _ _ _ h h' => W.emit_mix h h' s) 0 0 g h t
lemma hot_anchor (A) {t} (ht:0≤t):
  (W.tr A).dir.flow 0 t=W.c t A:=by
 rw [Splitter.dir_flow _ _ ht,tr_origin]
lemma origin_emit (f:Label.Map A B):Emit (0:W.pt A) f 0:=by
 simp [Emit]
lemma anchor_emit_zero {t} (ht:0≤t) (f:Label.Map A B):
  Emit (W.c t A) f 0:=by
 simpa using (W.control ht).emit f
lemma emit_move_left {x:W.pt A} {y:W.pt B} {f:Label.Map A B}
  (h:Emit x f y) {t:ℝ} (ht:0≤t):
  Emit (W.move t x) f y:=by
 rw [move, ← Splitter.dir_flow _ _ ht]
 exact W.emit_flow _ 0 h (fun s hs => by rw [W.hot_anchor _ hs]; exact W.anchor_emit_zero hs f) t
lemma joint_bounds {x:W.pt A} {y:W.pt B}
  (hx:W.Capped x) (hy:W.Capped y):
  ∃ a b,W.Bounds a b x∧W.Bounds a b y:=by
 obtain ⟨a,b,hx⟩:=hx.exists_bounds
 obtain ⟨c,d,hy⟩:=hy.exists_bounds
 exact ⟨min a c,max b d,hx.mono (min_le_left ..) (le_max_left ..),
  hy.mono (min_le_right ..) (le_max_right ..)⟩
lemma bounds_mix {x y:W.pt A} {a b}
  (hx:W.Bounds a b x) (hy:W.Bounds a b y) (s:ℝ):
  W.Bounds a b (mix s x y):=by
 constructor
 · unfold Therm.Low; simpa using W.emit_mix hx.low hy.low s
 · unfold Therm.High; simpa using W.emit_mix hx.high hy.high s
lemma emitter_mix {x y:W.pt A} (hx:W.Emitter x) (hy:W.Emitter y) (s:ℝ):
  W.Emitter (mix s x y):=by
 obtain ⟨a,b,hx',hy'⟩:=W.joint_bounds hx.capped hy.capped
 exact ⟨(W.bounds_mix hx' hy' s).capped,W.emit_mix hx.self_emit hy.self_emit s⟩
class Conic (W:Nest σ):Prop where
 cone : ∀ A,IsCone (W.pt A)
noncomputable instance projection2274L215p1:BsdAux.TypeOf (@Conic.cone) := @Conic.cone
variable [Conic W]
lemma act_scale (e:A ≅ B) (t:ℝ) (x:W.pt A):
  (Device.act _ e (scale t x))=scale t ((Device.act _ e x)):=
 map_scale_of_mix _ (W.act_zero e) (W.act_mix e) ..
lemma tensor_scale (t:ℝ) (x:W.pt A) (y:W.pt B):
  (Device.ten _ (scale t x) (scale t y))=scale t ((Device.ten _ x y)):=
 map₂_scale _ (W.tensor_zero ..) (fun _ _ _ _ _ => W.tensor_mix ..) ..
theorem scale_c {s : ℝ} (hs : 0 ≤ s) (t A) :
  scale s (W.c t A)=W.c (s*t) A:=by
 rw [← tr_origin,Splitter.scale_shift_zero _ hs,tr_origin]
lemma emit_scale {x:W.pt A} {y:W.pt B} {f:Label.Map A B}
  (h:Emit x f y) (s:ℝ):Emit (scale s x) f (scale s y):=by
 rw [Emit,tensor_scale,act_scale,h]
theorem bounds_scale {x : W.pt A} {a b} (h : W.Bounds a b x) {s : ℝ} (hs : 0 ≤ s) :
  W.Bounds (s*a) (s*b) (scale s x):=
 ⟨by rw [Therm.Low, ← W.scale_c hs]; exact W.emit_scale h.low s,
  by rw [Therm.High, ← W.scale_c hs]; exact W.emit_scale h.high s⟩
lemma emitter_scale {x:W.pt A} (h:W.Emitter x) (s:ℝ):
  W.Emitter (scale s x):=by
 obtain ⟨a,b,hb⟩:=h.capped.exists_bounds
 exact ⟨by simpa using (W.bounds_scale hb (le_max_right s 0)).capped,
  W.emit_scale h.self_emit s⟩
end Nest
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open Filter
namespace CurveBSD.BSD.H2
open CAT
open P2.Count (Scale)
open CategoryTheory MonoidalCategory
namespace Nest
variable {σ:Scale} (W:Nest σ) {A B C:Label σ}
lemma axisRay (D:Direction (W.pt A)) (B):
  Ray (fun t => (Device.ten _ (D.flow 0 t) (0:W.pt B))) D.speed:=by
 intro s t hs ht
 rw [Device.dist_ten_right,D.ray 0 hs ht]
def axis (D:Direction (W.pt A)) (B):Direction (W.pt (A ⊗ B)):=
 (W.axisRay D B).dir
lemma axis_origin (D:Direction (W.pt A)) (B) {t} (ht:0≤t):
  (W.axis D B).flow 0 t=(Device.ten _ (D.flow 0 t) (0:W.pt B)):=by
 simpa [axis] using (W.axisRay D B).dir_flow ht
lemma axis_tensor (D:Direction (W.pt A)) (x:W.pt A) (y:W.pt B) (t:ℝ):
  (W.axis D B).flow ((Device.ten _ x y)) t=(Device.ten _ (D.flow x t) y):=
 (D.map₂_flow 0 _ _ (W.continuous_ten A B) (fun _ _ _ _ _ => W.tensor_mix ..) 0 0
  (fun s hs => by rw [tensor_zero,W.axis_origin D B hs]; rfl) x y t).symm
def heat (t:ℝ) (z:W.pt (A ⊗ B)):W.pt (A ⊗ B):=
 (W.axis (W.tr A).dir B).flow z t
def cool (t:ℝ) (z:W.pt (A ⊗ B)):W.pt (A ⊗ B):=
 (W.axis (W.tr A).rev.dir B).flow z t
def bake (t:ℝ) (z:W.pt (A ⊗ B)):W.pt (A ⊗ B):=
 W.cool t (W.heat t z)
variable {t:ℝ}
lemma dist_bake (t:ℝ) (z w:W.pt (A ⊗ B)):
  dist (W.bake t z) (W.bake t w)≤dist z w:=
 (Direction.short ..).trans (Direction.short ..)
lemma heat_tensor (ht:0≤t) (x:W.pt A) (y:W.pt B):
  W.heat t ((Device.ten _ x y))=(Device.ten _ (W.move t x) y):=by
 rw [heat,axis_tensor,Splitter.dir_flow _ _ ht,move]
lemma cool_tensor (ht:0≤t) (x:W.pt A) (y:W.pt B):
  W.cool t ((Device.ten _ x y))=(Device.ten _ (W.move (-t) x) y):=by
 rw [cool,axis_tensor,Splitter.dir_flow _ _ ht,Splitter.rev_shift,move]
lemma bake_tensor (ht:0≤t) (x:W.pt A) (y:W.pt B):
  W.bake t ((Device.ten _ x y))=(Device.ten _ x y):=by
 rw [bake,W.heat_tensor ht,W.cool_tensor ht,move_neg_move]
lemma hot_origin (A B) {t} (ht:0≤t):
  (W.axis (W.tr A).dir B).flow 0 t=(Device.ten _ (W.c t A) (0:W.pt B)):=by
 rw [W.axis_origin _ _ ht,W.hot_anchor _ ht]
lemma cold_anchor (A) {t} (ht:0≤t):
  (W.tr A).rev.dir.flow 0 t=W.c (-t) A:=by
 rw [Splitter.dir_flow _ _ ht,Splitter.rev_shift,tr_origin]
lemma cold_origin (A B) {t} (ht:0≤t):
  (W.axis (W.tr A).rev.dir B).flow 0 t=(Device.ten _ (W.c (-t) A) (0:W.pt B)):=by
 rw [W.axis_origin _ _ ht,W.cold_anchor _ ht]
variable {z w:W.pt (A ⊗ B)}
lemma emits_heat (h:Emits z w) (t:ℝ):
  Emits (W.heat t z) (W.heat t w):=
 W.emit_flow _ _ h (fun s hs => by
  rw [W.hot_origin _ _ hs]
  exact Emits.tensor (W.low_c le_rfl) (W.origin_emit _)) t
lemma emits_bake (h:Emits z w) (t:ℝ):
  Emits (W.bake t z) (W.bake t w):=
 W.emit_flow _ _ (W.emits_heat h t) (fun s hs => by
  rw [W.cold_origin _ _ hs]
  exact Emits.tensor (W.low_c le_rfl) (W.origin_emit _)) t
lemma emits_heat_left (h:Emits z w) (t:ℝ):
  Emits (W.heat t z) w:=
 W.emit_flow _ 0 h (fun s hs => by
  rw [W.hot_origin _ _ hs,Direction.zero_flow, ← W.tensor_zero A B]
  exact Emits.tensor (W.anchor_emit_zero hs _) (W.origin_emit _)) t
lemma emits_move_heat (h:Emits z w) (ht:0≤t):
  Emits (W.move t z) (W.heat t w):=by
 rw [move, ← Splitter.dir_flow _ _ ht]
 exact W.emit_flow _ _ h (fun s hs => by
  rw [W.hot_origin _ _ hs,W.hot_anchor _ hs,W.c_tensor]
  exact Emits.tensor (W.low_c le_rfl) (W.anchor_emit_zero hs _)) t
lemma emit_inr_axis {f:Label.Map C B} {x:W.pt C}
  (h:Emit x (fun n a => (0,f n a)) z)
  (D:Direction (W.pt A)) (t:ℝ):
  Emit x (fun n a => (0,f n a)) ((W.axis D B).flow z t):=
 W.emit_flow 0 _ h (fun s hs => by
  rw [W.axis_origin _ _ hs]
  exact (W.origin_emit f).inr _) t
lemma emit_inr_bake {f:Label.Map C B} {x:W.pt C}
  (h:Emit x (fun n a => (0,f n a)) z) (t:ℝ):
  Emit x (fun n a => (0,f n a)) (W.bake t z):=
 W.emit_inr_axis (W.emit_inr_axis (f:=f) h _ t) _ t
lemma emit_fst_heat {f:Label.Map A C} {x:W.pt C}
  (h:Emit z (fun n a => f n a.1) x) (ht:0≤t):
  Emit (W.heat t z) (fun n a => f n a.1) (W.move t x):=by
 rw [move, ← Splitter.dir_flow _ _ ht]
 exact W.emit_flow _ _ h (fun s hs => by
  rw [W.hot_origin _ _ hs,W.hot_anchor _ hs]
  exact ((W.control le_rfl).emit f).fst _) t
lemma emit_fst_bake {f:Label.Map A C} {x:W.pt C}
  (h:Emit z (fun n a => f n a.1) x) (ht:0≤t):
  Emit (W.bake t z) (fun n a => f n a.1) x:=by
 have e:(W.tr C).rev.dir.flow (W.move t x) t=x:=by
  rw [Splitter.dir_flow _ _ ht,Splitter.rev_shift]
  exact W.move_neg_move ..
 rw [← e]
 exact W.emit_flow _ _ (W.emit_fst_heat (f:=f) h ht) (fun s hs => by
  rw [W.cold_origin _ _ hs,W.cold_anchor _ hs]
  exact ((W.control le_rfl).emit f).fst _) t
lemma heat_split {a b} (h:Emits z z) (hz:W.Bounds a b z)
  (ht:0≤t) (gap:b≤t+a):
  ∃ x y,W.heat t z=(Device.ten _ x y):=by
 have f:Emit (W.heat t z) (fun _ p => (p.1,0)) z:=by
  have e:=W.emit_fst_heat (f:=A.identity) (hz.low.emit _) ht
  rw [move_c] at e
  refine e.comp ((hz.high.mono gap).emit (fun _ x => (x,0))) ?_
  exact fun _ _ _ => Prod.ext rfl (add_zero _).symm
 have g:Emit (W.heat t z) (fun _ p => (0,p.2)) z:=
  ((W.emits_heat_left h t).sub f).congr fun n p => Prod.ext (sub_self p.1) (sub_zero p.2)
 exact W.swap (W.swap_of_emit (W.emit_inr_axis (C:=A ⊗ B) (f:=fun _ p => p.2) g _ t))
open Filter Filter Topology
def Grade (z:W.pt (A ⊗ B)) (x:W.pt A) (y:W.pt B):Prop:=
 Tendsto (fun t => W.bake t z) atTop (𝓝 ((Device.ten _ x y)))
lemma grade_tensor (x:W.pt A) (y:W.pt B):W.Grade ((Device.ten _ x y)) x y:=
 tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ h => (W.bake_tensor h x y).symm)
lemma grade_c (A B) (s):W.Grade (W.c s (A ⊗ B)) (W.c s A) (W.c s B):=by
 rw [W.c_tensor]; exact W.grade_tensor ..
namespace Grade
variable {W} {x x':W.pt A} {y y':W.pt B} (h:W.Grade z x y)
include h
lemma tendsto:Tendsto (fun t => W.bake t z) atTop (𝓝 ((Device.ten _ x y))):=h
lemma unique (k:W.Grade z x' y'):x=x'∧y=y':=
 W.ten_injective (tendsto_nhds_unique h k)
lemma short (k:W.Grade w x' y'):dist ((Device.ten _ x y)) ((Device.ten _ x' y'))≤dist z w:=
 le_of_tendsto (h.tendsto.dist k.tendsto) (.of_forall fun t => W.dist_bake t z w)
lemma dist_le (k:W.Grade w x' y'):
  dist x x'^2+dist y y'^2≤dist z w^2:=by
 rw [← W.dist_tensor]
 exact pow_le_pow_left₀ dist_nonneg (h.short k) _
lemma length:W.length x+W.length y=W.length z:=by
 suffices d:W.length z-W.length ((Device.ten _ x y))=0 by
  rw [← W.length_tensor]
  exact (sub_eq_zero.mp d).symm
 have f (s:ℝ):
   s*(W.length z-W.length ((Device.ten _ x y))) ≤
    (dist 0 z^2-dist 0 ((Device.ten _ x y))^2)/2:=by
  have e:=pow_le_pow_left₀ dist_nonneg ((W.grade_c A B s).short h) 2
  have eqn:W.c s (A ⊗ B)=W.move s 0:=(W.tr_origin ..).symm
  rw [← W.c_tensor,eqn,dist_move_sq,dist_move_sq] at e
  linarith only [e]
 by_contra g
 have:=f (((dist 0 z^2-dist 0 ((Device.ten _ x y))^2)/2+1)/(W.length z-W.length ((Device.ten _ x y))))
 rw [div_mul_cancel₀ _ g] at this
 linarith only [this]
lemma mono (k:W.Grade w x' y') (e:Emits z w):
  Emits x x'∧Emits y y':=
 (W.emits_tensor_iff ..).mp ((W.closed_emit _).mem_of_tendsto
  (h.tendsto.prodMk_nhds k.tendsto) (.of_forall fun t => W.emits_bake e t))
lemma bounds {a b} (hz:W.Bounds a b z):W.Bounds a b x∧W.Bounds a b y:=
 have l:=h.mono (W.grade_c ..) hz.low
 have r:=(W.grade_c ..).mono h hz.high
 ⟨⟨l.1,r.1⟩,⟨l.2,r.2⟩⟩
lemma emitter (hz:W.Emitter z):W.Emitter x∧W.Emitter y:=by
 obtain ⟨a,b,g⟩:=hz.capped.exists_bounds
 have t:=h.bounds g
 have e:=h.mono h hz.self_emit
 exact ⟨⟨t.1.capped,e.1⟩,⟨t.2.capped,e.2⟩⟩
lemma fst {v:W.pt C} (f:Label.Map A C) (e:Emit z (fun n a => f n a.1) v):
  Emit x f v:=
 (Emit.fst_iff x y f v).mp ((W.closed_emit _).mem_of_tendsto
  (h.tendsto.prodMk_nhds tendsto_const_nhds)
  ((eventually_ge_atTop _).mono fun _ ht => W.emit_fst_bake (f:=f) e ht))
lemma inr {v:W.pt C} (f:Label.Map C B) (e:Emit v (fun n a => (0,f n a)) z):
  Emit v f y:=
 (Emit.inr_iff v f x y).mp ((W.closed_emit _).mem_of_tendsto
  (tendsto_const_nhds.prodMk_nhds h.tendsto)
  (.of_forall fun t => W.emit_inr_bake (f:=f) e t))
end Grade
lemma grade_of_heat {x:W.pt A} {y:W.pt B} (ht:0≤t)
  (h:W.heat t z=(Device.ten _ (W.move t x) y)):
  W.Grade z x y:=by
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [eventually_ge_atTop t] with s hs
 symm
 have d:=sub_nonneg.mpr hs
 have e:W.heat s z=(Device.ten _ (W.move s x) y):=calc
  _=W.heat (t+(s-t)) z:=by rw [add_sub_cancel]
  _=W.heat (s-t) (W.heat t z):=Direction.flow_add _ _ ht d
  _=_:=by rw [h,W.heat_tensor d,move,move, ← Splitter.shift_add,
   sub_add_cancel,move]
 rw [bake,e,W.cool_tensor (ht.trans hs),move_neg_move]
lemma exists_grade_emitter (hz:W.Emitter z):
  ∃ x y,W.Grade z x y∧Emit z (fun _ a => a.1) x∧Emit y (fun _ a => (0,a)) z:=by
 obtain ⟨a,b,hb⟩:=hz.capped.exists_bounds
 let t:=max (b-a) 0
 have ht:0≤t:=le_max_right ..
 obtain ⟨u,y,e⟩:=W.heat_split hz.self_emit hb ht (sub_le_iff_le_add.mp (le_max_left ..))
 let x:=W.move (-t) u
 have g:W.heat t z=(Device.ten _ (W.move t x) y):=by rw [e,W.move_move_neg]
 have k:=W.grade_of_heat ht g
 obtain ⟨kx,ky⟩:=k.emitter hz
 refine ⟨x,y,k, ?_, ?_⟩
 · rw [← W.emit_move t]
   have h:=W.emits_move_heat hz.self_emit ht
   rw [g] at h
   exact h.comp ((W.emitter_move t kx).self_emit.fst y) (fun _ _ _ => rfl)
 · have h:=W.emits_heat_left hz.self_emit t
   rw [g] at h
   exact (ky.self_emit.inr _).trans h
end Nest
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.P2.Clone
open SharedCat Gauss
universe u
structure Card (C D:TensorCat.{u}) where
 x:C
 y:D
 tag:Subobject x → Subobject y → Prop
variable {C D:TensorCat.{u}}
namespace Card
def Reads (a:Card C D):Prop:=
 ∃ R,RoomLink R∧R ⊤ ⊤ ∧ ∀ ⦃U V⦄,a.tag U V → R U V
abbrev tensor (a b:Card C D):Card C D where
 x:=a.x ⊗ b.x
 y:=a.y ⊗ b.y
 tag S T:=
  (∃ U V,a.tag U V∧S=U.tensor ⊤∧T=V.tensor ⊤) ∨
  (∃ U V,b.tag U V∧S=Subobject.tensor ⊤ U∧T=Subobject.tensor ⊤ V)
@[simp] lemma tensor_x (a b:Card C D):(a.tensor b).x=a.x ⊗ b.x:=rfl
@[simp] lemma tensor_y (a b:Card C D):(a.tensor b).y=a.y ⊗ b.y:=rfl
lemma tag_left {a:Card C D} (b:Card C D) {U V} (h:a.tag U V):
  (a.tensor b).tag (U.tensor (⊤:Subobject b.x)) (V.tensor (⊤:Subobject b.y)):=
 .inl ⟨_,_,h,rfl,rfl⟩
lemma tag_right (a:Card C D) {b:Card C D} {U V} (h:b.tag U V):
  (a.tensor b).tag ((⊤:Subobject a.x).tensor U) ((⊤:Subobject a.y).tensor V):=
 .inr ⟨_,_,h,rfl,rfl⟩
end Card
def polar (P:Card C D → Prop) (z:Card C D):Prop:=
 z.Reads ∧ ∀ a,P a → (a.tensor z).Reads
structure World (C D:TensorCat.{u}) where
 keeps:Card C D → Prop
 reads {a}:keeps a → a.Reads
 tensor {a b}:keeps a → keeps b → keeps (a.tensor b)
 saturate {a}:(∀ z,polar keeps z → (a.tensor z).Reads) → keeps a
structure Desk (C:TensorCat.{u}) where
 D:TensorCat.{u}
 gaussian:Gaussian D
 world:World C D
def Desk.Covers (d:Desk C) (x:C) (L:Subobject x → Prop):Prop:=
 ∃ y tag,d.world.keeps ⟨x,y,tag⟩ ∧ ∀ U,L U → ∃ V,tag U V
lemma Desk.Covers.sub {d:Desk C} {x:C} {L L':Subobject x → Prop}
  (h:d.Covers x L) (h' : ∀ U,L' U → L U):d.Covers x L':=by
 obtain ⟨y,tag,w,t⟩:=h
 exact ⟨y,tag,w,fun U u => t U (h' U u)⟩
end BSD.P2.Clone
end CurveBSD
end
section
namespace CurveBSD.BSD.P2
namespace Canvas
section
variable {I J K L S D:Type} [Field D]
open Classical in
def block (e:I ≃ K×S) (f:J ≃ L×S)
  (A:Matrix L K D):Matrix J I D:=
 .of fun j i => if (e i).2=(f j).2 then A (f j).1 (e i).1 else 0
variable (e:I ≃ K×S) (f:J ≃ L×S) (A:Matrix L K D)
lemma block_entry (j i):
  block e f A j i=0∨block e f A j i=A (f j).1 (e i).1:=by
 rw [block,Matrix.of_apply]; split <;> simp
variable [Fintype I] [Fintype K]
lemma block_mulVec (x:I → D) (j:J):
  (block e f A).mulVec x j =
   A.mulVec (fun k => x (e.symm (k,(f j).2))) (f j).1:=by
 classical
 let v (k:K):=e.symm (k,(f j).2)
 have hev (k):e (v k)=(k,(f j).2):=e.apply_symm_apply _
 unfold Matrix.mulVec dotProduct
 refine (Fintype.sum_of_injective v ?_ _ _ ?_ ?_).symm
 · exact fun _ _ h => (Prod.mk.inj (e.symm.injective h)).1
 · intro i hi
   have:(e i).2≠(f j).2:=fun h =>
    hi ⟨(e i).1,e.injective (by rw [hev, ← h])⟩
   dsimp only
   rw [block,Matrix.of_apply,ite_eq_right this,zero_mul]
 · intro k
   dsimp only
   rw [block,Matrix.of_apply,hev,ite_eq_left rfl]
lemma block_mulVec_zero (x:I → D):
  (block e f A).mulVec x=0 ↔
  ∀ s,A.mulVec (fun k => x (e.symm (k,s)))=0:=by
 constructor
 · intro h s
   funext l
   have:=congrFun h (f.symm (l,s))
   rwa [block_mulVec,f.apply_symm_apply] at this
 · intro h
   funext j; rw [block_mulVec,h]; rfl
open Module in
lemma rank_block [Finite S] (e:I ≃ K×S) (f:J ≃ L×S) (A:Matrix L K D):
  (block e f A).rank=Nat.card S*A.rank:=by
 let R:=(block e f A).mulVecLin.range
 let T:=A.mulVecLin.range
 have h (x:R) (s:S):(fun l => x.1 (f.symm (l,s)))∈T:=by
  obtain ⟨y,hy⟩:=x.2
  refine ⟨fun k => y (e.symm (k,s)), ?_⟩
  funext l
  rw [← hy,Matrix.mulVecLin_apply,Matrix.mulVecLin_apply,block_mulVec,
   f.apply_symm_apply]
 let g:R →ₗ[D] (S → T):={
  toFun:=fun x s => ⟨_,h x s⟩
  map_add':=fun _ _ => rfl
  map_smul':=fun _ _ => rfl
 }
 have hi:Function.Injective g:=by
  intro x y he
  apply Subtype.ext
  funext j
  obtain ⟨⟨l,s⟩,rfl⟩:=f.symm.surjective j
  exact congrFun (congrArg Subtype.val (congrFun he s)) l
 have hs:Function.Surjective g:=by
  intro y
  choose x hx using fun s => (y s).2
  let z (i:I):=x (e i).2 (e i).1
  refine ⟨⟨_,z,rfl⟩, ?_⟩
  funext s
  apply Subtype.ext
  funext l
  change (block e f A).mulVec z (f.symm (l,s))=(y s).1 l
  rw [block_mulVec,f.apply_symm_apply, ← hx]
  simp [z]
 change finrank D R=Nat.card S*finrank D T
 cases nonempty_fintype S
 rw [(LinearEquiv.ofBijective g ⟨hi,hs⟩).finrank_eq,finrank_pi_fintype]
 simp [Nat.card_eq_fintype_card]
end
variable {ι:Type} [DecidableEq ι]
 (P:ι → Pencil) (a:ι → ℚ) (i:ι) (b:(P i).Point) (n:ℕ)
def strip (u m:ℕ):Matrix (Fin m) ((P i).HMon (degrees P a n i)) Qbar:=
 .of fun j k => PowerSeries.coeff (u+j) ((P i).term b k.1)
omit [DecidableEq ι] in
lemma strip_zero (m):strip P a i b n 0 m=(P i).taylor b (degrees P a n i) m:=by
 ext j k; rw [strip,Matrix.of_apply,zero_add]; rfl
def matrix (u m:ℕ):Matrix (Window P a i n m) (Box P a n) Qbar:=
 block (split P a i n) (Equiv.refl _) (strip P a i b n u m)
lemma matrix_entry (u m:ℕ) (j k):
  matrix P a i b n u m j k=0 ∨
   matrix P a i b n u m j k =
    PowerSeries.coeff (u+j.1) ((P i).term b (k i).1):=
 block_entry ..
lemma split_update (m k):
  (split P a i n).symm (k,((split P a i n) m).2)=Function.update m i k:=by
 apply (split P a i n).injective
 rw [Equiv.apply_symm_apply]
 exact Prod.ext (Function.update_self i k m).symm
  (funext fun j => by
   change m j=Function.update m i k j
   rw [Function.update_of_ne j.2])
variable [Fintype ι]
lemma matrix_mulVec_zero (u m:ℕ) (z:Box P a n → Qbar):
  (matrix P a i b n u m).mulVec z=0 ↔
  ∀ y,(strip P a i b n u m).mulVec (fun k => z (Function.update y i k))=0:=by
 simp_rw [matrix,block_mulVec_zero, ← split_update]
 refine ⟨fun h y => h _,fun h s => ?_⟩
 let k:(P i).HMon (degrees P a n i):=Classical.ofNonempty
 simpa only [Equiv.apply_symm_apply] using h ((split P a i n).symm (k,s))
lemma vanish_matrix (m z):
  Vanish P (degrees P a n) i b m z ↔
   (matrix P a i b n 0 m).mulVec z=0:=by
 rw [matrix_mulVec_zero,strip_zero,vanish_iff]
lemma vanish_extend {u v z}
  (h:Vanish P (degrees P a n) i b u z)
  (hs:(matrix P a i b n u (v-u)).mulVec z=0):
  Vanish P (degrees P a n) i b v z:=by
 rw [matrix_mulVec_zero] at hs
 rw [vanish_iff] at h ⊢
 intro y
 funext j
 by_cases hj:j.val<u
 · exact congrFun (h y) ⟨_,hj⟩
 let k:Fin (v-u):=⟨j.val-u,by omega⟩
 have he:u+k=j.val:=Nat.add_sub_of_le (le_of_not_gt hj)
 have he':(P i).taylor b (degrees P a n i) v j=strip P a i b n u (v-u) k:=by
  funext x; rw [Pencil.taylor,strip,Matrix.of_apply,Matrix.of_apply,he]
 rw [Matrix.mulVec,he']
 exact congrFun (hs y) k
variable {P} {d:ι → ℕ} {i} {b} {r:ℕ} {z z':Frame P d → Qbar}
omit [Fintype ι] [DecidableEq ι] in
lemma vanish_zero:Vanish P d i b 0 z:=by
 intro y
 exact Subsingleton.elim _ _
omit [Fintype ι] [DecidableEq ι] in
lemma Vanish.sub (h:Vanish P d i b r z) (h':Vanish P d i b r z'):
  Vanish P d i b r (z-z'):=by
 intro y
 exact (Matrix.mulVec_sub _ _ _).trans (by rw [h y,h' y,sub_self])
end CurveBSD.BSD.P2.Canvas
end
end
