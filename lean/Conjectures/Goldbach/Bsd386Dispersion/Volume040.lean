import Conjectures.Goldbach.Bsd386Dispersion.Volume021
import Conjectures.Goldbach.Bsd386Dispersion.Volume032
import Conjectures.Goldbach.Bsd386Dispersion.Volume037
import Conjectures.Goldbach.Bsd386Dispersion.Volume038
import Conjectures.Goldbach.Bsd386Dispersion.Volume039
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.Analysis.Normed.Group.Uniform
import Mathlib.Topology.Algebra.Ring.Basic
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
open World
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z}
variable {w r:World v} {x y:Run v}
variable {c:ι → Base} {P:Page}
 {d:Plane} {h:ℝ} {U:Cell}
lemma steep {μ:Measure Plane} {f g:Plane → ℝ}
  (cf:Continuous f) (cg:Continuous g) (nf : ∀ q,0≤f q)
  (away : ∀ S:Set Plane,MeasurableSet S → Sᶜ∈𝓝 0 → Integrable (S.indicator f) μ)
  (pos : ∀ q∈U,0<g q)
  {ε:ℝ} (hε:0<ε):
  ∀ᶠ n:ℝ in atTop, ∃ e:Plane → ℝ,Integrable e μ∧(∀ q,0≤e q) ∧
   (∫ q,e q ∂μ)<ε ∧ ∀ q∈U,f q≤n*g q+e q:=by
 classical
 let S (n:ℝ):Set Plane:=U∩{q | n*g q<f q}
 have meas n:MeasurableSet (S n):=
  U.measurableSet.inter (measurableSet_lt (measurable_const.mul cg.measurable) cf.measurable)
 obtain ⟨N,far⟩ : ∃ N,(S N)ᶜ∈𝓝 0:=by
  by_cases m:0∈U
  · obtain ⟨N,hN⟩:=exists_gt (f 0/g 0)
    rw [div_lt_iff₀ (pos 0 m)] at hN
    have lt : ∀ᶠ q in 𝓝 0,f q<N*g q:=
     (isOpen_lt cf (continuous_const.mul cg)).mem_nhds hN
    exact ⟨N,lt.mono fun _ h k => h.not_gt k.2⟩
  · exact ⟨0,(Cell.eventually_notMem m).mono fun _ h k => h k.1⟩
 let e n:=(S n).indicator f
 have non n q:0≤e n q:=Set.indicator_nonneg (fun q _ => nf q) _
 have integ:=away (S N) (meas N) far
 have em n:AEStronglyMeasurable (e n) μ:=
  (cf.measurable.indicator (meas n)).aestronglyMeasurable
 have major : ∀ᶠ n in atTop, ∀ᵐ q ∂μ, ‖e n q‖ ≤ e N q:=by
  filter_upwards [eventually_ge_atTop N] with n h
  refine .of_forall fun q => ?_
  rw [Real.norm_of_nonneg (non _ _)]
  by_cases m:q∈S n
  · have k:q∈S N:=
     ⟨m.1,lt_of_le_of_lt (mul_le_mul_of_nonneg_right h (pos q m.1).le) m.2⟩
    simp [e,m,k]
  · simpa [e,m] using non N q
 have lim:Tendsto (fun n => ∫ q,e n q ∂μ) atTop (𝓝 0):=by
  rw [← integral_zero Plane ℝ (μ:=μ)]
  apply tendsto_integral_filter_of_dominated_convergence _ (.of_forall em) major integ
  refine .of_forall fun q => tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (f q/g q)] with n h
  refine (Set.indicator_of_notMem (s:=S n) (fun m => ?_) f).symm
  exact (not_lt.mpr ((div_le_iff₀ (pos q m.1)).mp h)) m.2
 filter_upwards [lim.eventually_lt_const hε,major,eventually_ge_atTop 0] with n hi mj nn
 refine ⟨_,integ.mono' (em n) mj,non n,hi,fun q m => ?_⟩
 by_cases l:n*g q<f q
 · have:q∈S n:=⟨m,l⟩
   rw [show e n q=f q by simp [e,this]]
   linarith [mul_nonneg nn (pos q m).le]
 · linarith [non n q]
lemma Weight.separated (wx:Weight w c P d h x) (p:Part w c P U x y)
  (l : ∀ q∈U,h<⟪d,q⟫):Like w c y 0:=by
 intro b
 rw [sub_zero]
 apply Cheap.val
 intro r le
 apply Cap.of_all_gt
 intro ε hε
 obtain ⟨a,k⟩:=wx
 have ev:=steep (μ:=Lam) (f:=fun _ => max (b-a) 0)
  (g:=fun q => ⟪d,q⟫-h) (U:=U)
  continuous_const (by fun_prop) (fun _ => le_max_right ..)
  (fun _ m far => (integrable_indicator_iff m).mpr
   (integrableOn_const (Lam_finite far).ne))
  (fun q m => sub_pos.mpr (l q m)) hε
 obtain ⟨n,nn,e,ie,ne,lt,pos⟩:=((eventually_ge_atTop 0).and ev).exists
 have read:Read w c P Set.univ y (fun q => b-e q):=by
  apply p.read _ (a:=b) (fun q => sub_le_self _ (ne q))
  refine ((k n nn).read (S:=U)).weaken fun q m => ?_
  rw [real_inner_smul_left]
  linarith [le_trans (le_max_left ..) (pos q m)]
 exact Cap.mono ((read.mono le).flat_toll ie (.of_forall ne)) lt.le
open scoped Pointwise in
private lemma distribute {J:Type*} {s:Finset J} {V:J → Set Plane}
  (ne : ∀ j∈s,(V j).Nonempty)
  (l : ∀ q ∈ ∑ j∈s,V j,⟪d,q⟫≤h):
  ∃ g:J → ℝ, ∑ j∈s,g j≤h ∧ ∀ j∈s, ∀ q∈V j,⟪d,q⟫≤g j:=by
 classical
 induction s using Finset.induction_on generalizing h with
 | empty =>
   refine ⟨0, ?_,by simp⟩
   simpa using l 0 (by simp)
 | @insert i s hi ih =>
   rw [Finset.sum_insert hi] at l
   simp only [Finset.mem_insert,forall_eq_or_imp] at ne
   have ne':(∑ j∈s,V j).Nonempty:=by
    choose! q mq using ne.2
    exact ⟨_,(Set.mem_finsetSum ..).mpr ⟨q,fun {j} => mq j,rfl⟩⟩
   let S:=(fun q => ⟪d,q⟫) '' V i
   have upper q (m:q ∈ ∑ j∈s,V j):h-⟪d,q⟫∈upperBounds S:=by
    rintro _ ⟨a,ma,rfl⟩
    have n:=l (a+q) (Set.add_mem_add ma m)
    rwa [le_sub_iff_add_le,← inner_add_right]
   obtain ⟨g,lg,mg⟩:=ih ne.2 (h:=h-sSup S) (by
    intro q m
    linarith [csSup_le (ne.1.image _) (upper q m)])
   let k:=Function.update g i (sSup S)
   have ki:k i=sSup S:=Function.update_self ..
   have ks j (m:j∈s):k j=g j:=
    Function.update_of_ne (by rintro rfl; contradiction) _ _
   refine ⟨k,?_,?_⟩
   · rw [Finset.sum_insert hi,ki,Finset.sum_congr rfl ks]
     linarith
   · simp only [Finset.mem_insert,forall_eq_or_imp]
     constructor
     · intro q m
       obtain ⟨a,ma⟩:=ne'
       exact ki.symm ▸ le_csSup (s:=S) ⟨_,upper a ma⟩ ⟨_,m,rfl⟩
     · intro j m; rw [ks j m]; exact mg j m
open scoped Pointwise in
lemma separate_sum {J:Type*} {s:Finset J} {V:J → Cell}
  (dis : ¬ ∃ q:J → Plane,(∀ j∈s,q j∈V j) ∧ ∑ j∈s,q j∈U):
  ∃ d:Plane, ∃ g:J → ℝ,(∀ j∈s, ∀ q∈V j,⟪d,q⟫≤g j) ∧
   ∀ q∈U, ∑ j∈s,g j<⟪d,q⟫:=by
 classical
 let S j:Set Plane:=V j
 by_cases ne : ∀ j∈s,(S j).Nonempty
 · have dj:Disjoint (U:Set Plane) (∑ j∈s,S j):=by
    rw [Set.disjoint_left]
    intro x mx h
    obtain ⟨q,m,rfl⟩:=(Set.mem_finsetSum ..).mp h
    exact dis ⟨q,fun _ => m,mx⟩
   obtain ⟨f,b,lt,le⟩:=geometric_hahn_banach_open U.convex U.isOpen
    (convex_sum S (fun _ _ => Cell.convex _)) dj
   let d := -(InnerProductSpace.toDual ℝ Plane).symm f
   have eval q:⟪d,q⟫ = -f q:=by
    simp [d,InnerProductSpace.toDual_symm_apply]
   obtain ⟨g,l,m⟩:=distribute ne (h := -b) (d:=d)
    (fun q m => by rw [eval]; exact neg_le_neg (le q m))
   exact ⟨d,g,m,fun q m => by rw [eval]; exact l.trans_lt (neg_lt_neg (lt q m))⟩
 · obtain ⟨i,ne⟩:=not_forall.mp ne
   obtain ⟨mi,no⟩:=Classical.not_imp.mp ne
   refine ⟨0,fun j => if i=j then -1 else 0,?_,?_⟩
   · intro j _ q m
     have e:i≠j:=by rintro rfl; exact no ⟨_,m⟩
     simp [e]
   · simp [mi]
lemma Weight.absorb (wx:Weight w c P d h x) (ne:h≠0)
  (p:Part w c P (.cut d h) x y):Like w c y x:=by
 have l:=wx.separated (p.opp_cut ne) (fun q m => by
  rwa [Cell.mem_cut (neg_ne_zero.mpr ne),inner_neg_left,neg_lt_neg_iff] at m)
 suffices Like w c x y from this.symm
 intro b; simpa using l b
private def Big (t:Temp) (U:Cell) (a:Pair Plane):Prop:=
 ∃ e:Plane → ℝ,Integrable e (nu t)∧(∀ q,0≤e q) ∧
  (∫ q,e q ∂nu t)≤1/t ∧ ∀ q∈U,t*(1 + ‖q‖)≤a.eval q+e q
private lemma big (t:Temp) (d:Plane) (b:ℝ)
  (l : ∀ q∈U,0<⟪d,q⟫+b):
  ∀ᶠ n:ℝ in atTop,Big t U (n•d, -(t:ℝ)+n*b):=by
 have ht:=tpos t
 let f (q:Plane):=(t:ℝ)*(2+‖q‖)
 have cf:Continuous f:=by unfold f; fun_prop
 have away (S:Set Plane) (m:MeasurableSet S) (z:Sᶜ∈𝓝 0):
   Integrable (S.indicator f) (nu t):=by
  refine integrable_nu_of _ (cf.measurable.indicator m) ?_ ⟨2*t,?_⟩
  · filter_upwards [z] with q h using Set.indicator_of_notMem h _
  · intro q
    by_cases h:q∈S
    · rw [Set.indicator_of_mem h]
      unfold f; rw [abs_of_nonneg (by positivity)]
      nlinarith [norm_nonneg q]
    · rw [Set.indicator_of_notMem h,abs_zero]; positivity
 filter_upwards [steep cf (by fun_prop) (fun q => by unfold f; positivity)
  away l (one_div_pos.mpr ht)] with n h
 rcases h with ⟨e,i,ne,le,p⟩
 refine ⟨e,i,ne,le.le,fun q m => ?_⟩
 simp only [Pair.eval,real_inner_smul_left]
 have:=p q m
 unfold f at this
 linarith
private lemma big_gone {a:Temp → Pair Plane}
  (big : ∀ t,Big t U (a t))
  (free:Free w (tap x fun i => (a (z.t i)).mapX (place c P i))):
  Gone w c P d U x:=by
 choose e ie ne le pos using big
 intro b
 refine ⟨_,free,fun i => e (z.t i),⟨.of_forall fun _ => ie _,
  .of_forall fun _ => .of_forall (ne _),?_⟩,?_⟩
 · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (z.grow.const_div_atTop 1) (fun _ => integral_nonneg (ne _)) (fun _ => le _)
 filter_upwards [z.grow.eventually (eventually_ge_atTop b),
  z.grow.eventually (eventually_ge_atTop ‖d‖)] with i hb hd
 refine .of_forall fun q m => in_span _ (List.mem_singleton_self _) ?_
 linarith [pos (z.t i) q m,real_inner_le_norm d q,
  mul_le_mul_of_nonneg_right hd (norm_nonneg q)]
def splitOut {R:Type} [AddCommGroup R] (flag:Bool) (x y:R):R:=
 if flag then x+y else -y
@[simp] lemma splitRun (flag:Bool) (x y:Run v) (i):
  splitOut flag x y i=splitOut flag (x i) (y i):=by cases flag <;> rfl
def rowX (v:View K z) (r:ι → Row):Run v:=
 fun i => Signal.X (r i)
structure Splitter (U:Cell) where
 m:Temp → Mask Plane Unit
 flag:Bool
 proper (t):(m t).Proper
 low (t q):(m t).profile q ≤ -(t:ℝ)
 piece {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z}
   {w:World v} {x:Run v} {c P} (r:ι → Unit → Row)
   (l : ∀ᶠ i in z.ul, ∀ j,loc (r i j)=(m (z.t i)).loc (place c P i) j)
   (h : ∀ᶠ i in z.ul,(m (z.t i)).taps (place c P i) (r i) (x i)⊆w.t i):
  Piece w c P U x (splitOut flag x (rowX v (fun i => r i ())))
private lemma splitter_pos (D:Plane) {b:ℝ} (hb:0<b):
  Nonempty (Splitter (Cell.cut D b)):=by
 let U:=Cell.cut D b
 let V:=Cell.cut (-D) (-b)
 have one (t:Temp) : ∃ a k:Pair Plane,Big t V a∧Big t U k ∧
   (Mask.tent a k).Proper ∧ ∀ q,(Mask.tent a k).profile q ≤ -(t:ℝ):=by
  have x:=big t D (-b) (U:=V) (by
   intro q h
   have:=(Cell.mem_cut (neg_ne_zero.mpr hb.ne')).mp h
   rw [inner_neg_left] at this
   linarith)
  have y:=big t (-D) b (U:=U) (by
   intro q h
   rw [inner_neg_left]
   linarith [(Cell.mem_cut hb.ne').mp h])
  obtain ⟨n,nn,ba,bk⟩:=((eventually_gt_atTop 0).and (x.and y)).exists
  refine ⟨_,_,ba,bk,(Mask.tent_proper _ _).mpr (Or.inl ?_),?_⟩
  · dsimp; linarith [mul_pos nn hb]
  · intro q
    simp only [Mask.tent_profile,Pair.eval,real_inner_smul_left,inner_neg_left]
    rw [min_le_iff]; by_contra! no; linarith [no.1,no.2]
 choose a k ba bk proper low using one
 refine ⟨⟨fun t => Mask.tent (a t) (k t),true,proper,low,?_⟩⟩
 intro ι K _ z v w x c P r l inc d
 let y:=rowX v (fun i => r i ())
 change Patch _ _ _ _ U x (x+y)
 constructor
 · rw [show x-(x+y) = -y by abel]
   refine Gone.neg (big_gone bk ?_)
   intro s _
   apply Cap.of_le
   filter_upwards [l] with i l
   have e:loc (r i ())=(k (z.t i)).mapX (place c P i):=l ()
   unfold price joint factor
   rw [append_t,tap_t,← e]
   exact le_of_eq (Bose.price_row _ _ _ _ (r i ()))
 · refine (big_gone ba (x:=x+y) ?_).ae ?_
   · apply Free.of_le
     apply tap_le.mpr
     filter_upwards [inc] with i inc
     apply inc
     apply List.mem_append_left
     exact List.mem_map.mpr ⟨a _,List.mem_cons_self,by simp [Mask.tested,y,rowX]⟩
   · filter_upwards [Cell.ae_mem_cut_or D hb.ne'] with q h n using h.resolve_left n
lemma splitter (D:Plane) {b:ℝ} (hb:b≠0):
  Nonempty (Splitter (Cell.cut D b)):=by
 rcases lt_or_gt_of_ne hb with l | g
 · obtain ⟨s⟩:=splitter_pos (-D) (neg_pos.mpr l)
   refine ⟨⟨s.m,!s.flag,s.proper,s.low,?_⟩⟩
   intro ι K _ z v w x c P r l inc
   have p:=(s.piece r l inc).opp_cut (neg_ne_zero.mpr hb)
   rw [neg_neg,neg_neg] at p
   have rule (y:Run v) (f:Bool):splitOut (!f) x y=x-splitOut f x y:=by
    cases f <;> simp [splitOut]
   rwa [rule]
 · exact splitter_pos D g
end BSD.H.BN
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
open World
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z}
variable {w r:World v} {x y:Run v}
variable {I:Type} [Fintype I]
private lemma rename_vec {L:Type} {f:Row → Row} {x:Vec K L}
  (h : ∀ r∈Signal.vars x,f r=r):Signal.rename f x=x:=by
 funext l
 rw [Signal.rename_apply]
 exact MvPolynomial.hom_congr_vars (f₁:=(MvPolynomial.rename f).toRingHom)
  (f₂:=RingHom.id _) (p₁:=x l)
  (by ext c; simp) (fun i hi _ => by simp [h i ⟨l,hi⟩]) rfl
private lemma rename_tape {L:Type} {f:Row → Row} {s:Tape K L}
  (h : ∀ r∈Bose.vars s,f r=r):Bose.rename f s=s:=by
 refine Eq.trans ?_ (List.map_id s)
 apply List.map_congr_left
 intro a m
 exact Prod.ext (rename_vec fun r mr => h r ⟨_,m,mr⟩) rfl
lemma fresh_rows (u:I → Pair Point) {S:Set Row} (f:S.Finite):
  ∃ r:I → Row,Function.Injective r∧(∀ i,loc (r i)=u i) ∧
   Disjoint S (Set.range r):=by
 obtain ⟨n,hn⟩:=Countable.exists_injective_nat I
 let e:=Set.Infinite.natEmbedding _ (f.image Prod.snd).infinite_compl
 refine ⟨fun i => (u i,e (n i)),fun _ _ h =>
  hn (e.injective (Subtype.ext (congrArg Prod.snd h))),fun _ => rfl,?_⟩
 rw [Set.disjoint_left]
 rintro _ m ⟨i,rfl⟩
 exact (e (n i)).property ⟨_,m,rfl⟩
structure Job (v:View K z) (I:Type) where
 c:ι → Base
 P:Page
 M:ι → Mask Plane I
 x:Run v
namespace Job
variable (j:Job v I)
def base (i:ι):ℝ:=(j.M i).base (z.t i)
def taps (u:ι → I → Row):World v:=
 ⟨fun i => (j.M i).taps (place j.c j.P i) (u i) (j.x i)⟩
def proper:Prop := ∀ᶠ i in z.ul,(j.M i).Proper
structure Fresh (w:World v) (u:I → Row) (i:ι):Prop where
 inj:Function.Injective u
 loc (k):BN.loc (u k)=(j.M i).loc (place j.c j.P i) k
 dis:Disjoint (Set.range u) (w.vars i)
 dis_x:Disjoint (Set.range u) (Signal.vars (j.x i))
def Fits (w:World v) (u:ι → I → Row):Prop:=
 ∀ᶠ i in z.ul,j.Fresh w (u i) i
def Upper (w:World v) (d:ℝ):Prop:=
 ∀ u,j.Fits w u → Toll w (j.taps u) j.base d
lemma exists_fits (w:World v) {S:ι → Set Row} (f : ∀ i,(S i).Finite):
  ∃ u,j.Fits w u ∧ ∀ i,Disjoint (S i) (Set.range (u i)):=by
 choose u inj loc dis using fun i =>
  fresh_rows ((j.M i).loc (place j.c j.P i))
   (((f i).union (w.finite i)).union (Signal.finite_vars (j.x i)))
 simp only [Set.disjoint_union_left] at dis
 exact ⟨u,.of_forall fun i => ⟨inj i,loc i,(dis i).1.2.symm,(dis i).2.symm⟩,
  fun i => (dis i).1.1⟩
lemma any_fits (w:World v) : ∃ u,j.Fits w u:=by
 obtain ⟨u,h,_⟩:=j.exists_fits w (fun _ => Set.finite_empty)
 exact ⟨u,h⟩
lemma vars_taps (u) (i):
  (j.taps u).vars i⊆Set.range (u i)∪Signal.vars (j.x i):=
 Mask.vars_taps _ _ _ _
variable {j} {u s:ι → I → Row} {d:ℝ}
omit [Fintype I] in
lemma Fits.mono (h:j.Fits w u) (l:r≤w):j.Fits r u:=by
 filter_upwards [h,World.le.mp l] with i hi li
 refine { hi with dis:=hi.dis.mono_right ?_ }
 rintro _ ⟨a,m,x⟩
 exact ⟨_,li m,x⟩
lemma Fresh.factor_eq {i} (h:j.Fresh w (u i) i) (k:j.Fresh w (s i) i):
  (j.taps u ++ w).factor i=(j.taps s ++ w).factor i:=by
 let f:=Function.extend (u i) (s i) id
 let g:=Function.extend (s i) (u i) id
 let S:=Signal.vars (j.x i)∪w.vars i
 have ff (t):f (u i t)=s i t:=h.inj.extend_apply _ _ _
 have gg (t):g (s i t)=u i t:=k.inj.extend_apply _ _ _
 have fs r (m:r∈S):f r=r:=
  Function.extend_apply' _ _ _ (Set.disjoint_right.mp (h.dis_x.union_right h.dis) m)
 have gs r (m:r∈S):g r=r:=
  Function.extend_apply' _ _ _ (Set.disjoint_right.mp (k.dis_x.union_right k.dis) m)
 have sub:(j.taps u ++ w).vars i⊆Set.range (u i)∪S:=by
  rw [append_vars]
  rw [show S=_ from rfl, ← Set.union_assoc]
  exact Set.union_subset_union (j.vars_taps ..) (Set.Subset.refl _)
 have inv:Set.LeftInvOn g f ((j.taps u ++ w).vars i):=by
  intro r m
  rcases sub m with ⟨t,rfl⟩ | n
  · rw [ff,gg]
  · rw [fs _ n,gs _ n]
 have lc r (m:r∈(j.taps u ++ w).vars i):BN.loc (f r)=BN.loc r:=by
  rcases sub m with ⟨t,rfl⟩ | n
  · rw [ff,k.loc,h.loc]
  · rw [fs _ n]
 have ren:Bose.rename f ((j.taps u ++ w).t i)=(j.taps s ++ w).t i:=by
  rw [append_t,append_t,Bose.rename,List.map_append]
  change Bose.rename f ((j.M i).taps _ _ _) ++ Bose.rename f _=_
  rw [Mask.rename_taps,rename_vec (fun _ m => fs _ (Or.inl m)),
   rename_tape (fun _ m => fs _ (Or.inr m)),show (fun t => f (u i t))=s i by exact funext ff]
  rfl
 exact (Bose.fac_rename _ _ inv.injOn lc).symm.trans (congrArg (Bose.fac _ _) ren)
lemma Fits.upper (h:j.Fits w u) (k:Toll w (j.taps u) j.base d):
  j.Upper w d:=by
 intro s fit
 refine Cap.congr k ?_ .rfl
 filter_upwards [h,fit] with i hi fi
 unfold price joint
 rw [hi.factor_eq fi]
lemma Fits.bill (h:j.Fits w u) (hp:j.proper):
  Bill w (j.taps u) j.base:=by
 apply Cap.of_le_base
 filter_upwards [h,hp,v.ok] with i hi hm ok
 have le:w.price i + ↑(j.base i)≤(j.taps u ++ w).price i:=
  Mask.le_price_taps ok.realizes (tpos _) (place_iso _ _ _) hm
   (v.s i).bg loc hi.inj hi.loc
   (fun _ => Set.disjoint_left.mp hi.dis ⟨_,rfl⟩)
   (fun _ => Set.disjoint_left.mp hi.dis_x ⟨_,rfl⟩)
 apply le_trans _ (add_le_add le le_rfl)
 rw [add_assoc,← EReal.coe_add,Pi.neg_apply,add_neg_cancel,EReal.coe_zero,add_zero]
lemma Fits.peel {S:ι → Set Row} (h:j.Fits w u) (hp:j.proper)
  (k:Toll w (j.taps u) j.base 0)
  (dis : ∀ᶠ i in z.ul,Disjoint (S i) (Set.range (u i))):
  Peel S w (j.taps u ++ w):=by
 refine ⟨right,_,fun _ => Set.finite_range _,dis,fun t d _ _ hi => hi.peel k ?_⟩
 refine Fits.bill ?_ hp
 filter_upwards [h,d] with i hi di
 refine { hi with dis := ?_ }
 rw [append_vars]
 exact di.symm.union_right hi.dis
lemma Upper.peel (h:j.Upper r d)
  (p:Peel (fun i => Signal.vars (j.x i)) w r):j.Upper w d:=by
 obtain ⟨l,R,fin,dis,g⟩:=p
 obtain ⟨u,fit,fr⟩:=j.exists_fits r fin
 refine (fit.mono l).upper (g _ ?_ (h u fit))
 filter_upwards [dis] with i di
 exact ((fr i).symm.union_left di).mono_left (j.vars_taps ..)
lemma Upper.of_all_gt (h : ∀ d',d<d' → j.Upper w d'):j.Upper w d:=
 fun u fit => Cap.of_all_gt fun _ l => h _ l u fit
lemma upper_read {f g:Plane → ℝ} (hp:j.proper)
  (rd:Read w j.c j.P Set.univ j.x f)
  (hg:Integrable g Lam) (ng : ∀ᵐ q ∂volume,0≤g q)
  (l : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume,(j.M i).profile q-g q≤f q):
  j.Upper w (∫ q,g q ∂Lam):=by
 obtain ⟨s,hs,e,he,h⟩:=rd.spend hg ng l
 obtain ⟨u,fit⟩:=j.any_fits (s ++ w)
 refine (fit.mono right).upper (Toll.drop ?_ hs.toll)
 apply Cap.of_limit he.tendsto
 filter_upwards [fit,hp,h,he.integrable,v.ok] with i hi hm h ig ok
 rw [EReal.coe_add,← add_assoc]
 exact Mask.price_taps_le ok.realizes (tpos _) (place_iso _ _ _) hm
  (v.s i).bg loc hi.inj hi.loc
  (fun _ => Set.disjoint_left.mp hi.dis ⟨_,rfl⟩)
  (fun _ => Set.disjoint_left.mp hi.dis_x ⟨_,rfl⟩) ig h
lemma upper_low {b:ℝ} (hp:j.proper)
  (ch:Cheap w (locs j.c) b j.x) (l : ∀ᶠ i in z.ul, ∀ q,(j.M i).profile q≤b):
  j.Upper w 0:=by
 simpa using upper_read hp ch.flat (integrable_zero ..) (by simp)
  (by filter_upwards [l] with i l; simp [l])
lemma read {f:Plane → ℝ} {S:Set Plane} (t:j.taps u≤w)
  (h : ∀ᶠ i in z.ul, ∀ k,loc (u i k)=(j.M i).loc (place j.c j.P i) k)
  (l : ∀ᶠ i in z.ul, ∀ q∈S,f q≤(j.M i).profile q):
  Read w j.c j.P S j.x f:=by
 let r:World v:=⟨fun i =>
  Finset.univ.toList.map fun k => (Signal.X (u i k),loc (u i k))⟩
 have hr:Free w r:=by
  intro s _
  apply Cap.of_le
  exact .of_forall fun i => Shot.batch (σ:=v.s i) (by
   intro _ m _ _
   obtain ⟨_,_,rfl⟩:=List.mem_map.mp m
   exact le_of_eq (Bose.price_row ..))
 refine Read.of_free ((Free.of_le t).append hr) ?_
 filter_upwards [h,l] with i h l
 refine .of_forall fun q m => Mask.read _ _ (u i) _ _
  (List.subset_append_left ..) (fun k => List.mem_append_right _ ?_) q (l q m)
 rw [← h]
 exact List.mem_map.mpr ⟨_,by simp,rfl⟩
end Job
variable {U:Cell} {S:ι → Set Row} {P:Page} {c:ι → Base}
namespace Splitter
def job (sp:Splitter U) (c:ι → Base) (P:Page) (x:Run v):Job v Unit:=
 ⟨c,P,fun i => sp.m (z.t i),x⟩
variable (sp:Splitter U)
lemma proper_job:(sp.job c P x).proper:=
 .of_forall fun _ => sp.proper _
lemma upper (b:Bounded w c x):(sp.job c P x).Upper w 0:=by
 obtain ⟨a,h⟩:=b.cheap
 refine Job.upper_low sp.proper_job h ?_
 filter_upwards [z.grow.eventually (eventually_ge_atTop (-a))] with i l q
 exact (sp.low (z.t i) q).trans (neg_le.mp l)
include sp in
lemma split (f : ∀ i,(S i).Finite) (b:Bounded w c x):
  ∃ r y,Peel S w r∧Piece r c P U x y:=by
 let j:=sp.job c P x
 obtain ⟨u,h,d⟩:=j.exists_fits w f
 refine ⟨_,_,h.peel sp.proper_job (sp.upper b u h) (.of_forall d),
  sp.piece u (Filter.Eventually.mono h fun _ hi => hi.loc) (.of_forall fun _ => List.subset_append_left ..)⟩
end Splitter
lemma split (P:Page) (U:Cell) (f : ∀ i,(S i).Finite) (b:Bounded w c x):
  ∃ r y,Peel S w r∧Piece r c P U x y:=by
 induction U using Cell.induction_on with
 | top => exact ⟨_,_,.refl,.top⟩
 | inf_cut U d _ h ih =>
   obtain ⟨r,y,l,p⟩:=ih
   obtain ⟨sp⟩:=splitter d h
   obtain ⟨s,u,k,g⟩:=sp.split (P:=P) f (p.part.bounded (b.mono l.le))
   exact ⟨s,u,l.trans k,(p.mono k.le).inf g⟩
end BSD.H.BN
namespace BSD.H.BN
open World
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι} {v:View K z}
variable {w r:World v} {x y:Run v}
variable {c:ι → Base} {P:Page}
 {U:Cell} {a b:ℝ} {f g H:Plane → ℝ}
def Window (w:World v) (c:ι → Base) (P:Page) (x:Run v)
  (U:Cell) (b:ℝ):Prop:=
 ∀ ⦃r⦄,w≤r → ∃ s,Peel (fun i => Signal.vars (x i)) r s ∧
  Read s c P U x (fun _ => b)
lemma window_of_piece (bx:Bounded w c x) (l:b<a)
  (high : ∀ r y,w≤r → Piece r c P U x y → Val r c a y):
  Window w c P x U b:=by
 intro r le
 obtain ⟨s,y,p,g⟩:=split P U (fun i => Signal.finite_vars (x i)) (bx.mono le)
 exact ⟨s,p,g.part.to_read (high s y (le.trans p.le) g b l)⟩
def OpenAt (w:World v) (c:ι → Base) (P:Page) (x:Run v) (q:Plane) (b:ℝ):Prop:=
 ∀ a<b, ∃ U:Cell,q∈U∧Window w c P x U a
def Payable (w:World v) (c:ι → Base) (P:Page) (x:Run v)
  (f H:Plane → ℝ):Prop:=
 ∃ r,Peel (fun i => Signal.vars (x i)) w r ∧
  Read r c P Set.univ x (fun q => f q-H q)
lemma Read.payable (rd:Read w c P Set.univ x (fun q => f q-H q)):
  Payable w c P x f H:=
 ⟨_,.refl,rd⟩
private lemma refine_cost (mf:Measurable f) (m:Measurable H) (n : ∀ q,0≤H q)
  (p:Payable w c P x f H)
  {J:Type} {U:J → Cell} {b:J → ℝ} (h : ∀ j,Window w c P x (U j) (b j))
  (t:Finset J):
  ∃ g:Plane → ℝ,Measurable g∧(∀ q,0≤g q)∧g≤H ∧
   (∀ j ∈ t, ∀ q ∈ U j, g q ≤ max (f q - b j) 0) ∧ Payable w c P x f g := by
 classical
 induction t using Finset.induction_on with
 | empty => exact ⟨_,m,n,le_rfl,by simp,p⟩
 | @insert j t _ ih =>
   obtain ⟨g,mg,ng,lg,kg,r,pr,rd⟩:=ih
   let k:=(U j:Set Plane).piecewise (fun q => min (g q) (max (f q-b j) 0)) g
   have le:k≤g:=by
    intro q
    simp only [k,Set.piecewise]
    split
    · exact min_le_left ..
    · exact le_rfl
   refine ⟨k,?_,?_,le.trans lg,?_,?_⟩
   · exact Measurable.piecewise (U j).measurableSet (mg.min ((mf.sub_const _).max measurable_const)) mg
   · intro q; simp only [k,Set.piecewise]; split
     · exact le_min (ng _) (le_max_right ..)
     · exact ng q
   · simp only [Finset.mem_insert,forall_eq_or_imp]
     exact ⟨fun q m => by unfold k; rw [Set.piecewise_eq_of_mem _ _ _ m]; exact min_le_right ..,
      fun i m q u => (le q).trans (kg i m q u)⟩
   · obtain ⟨s,ps,h⟩:=h j pr.le
     refine ⟨_,pr.trans ps,(rd.mono ps.le).glue h (.of_forall fun q _ => ?_)⟩
     simp only [k,Set.piecewise]
     split
     · rcases le_total (g q) (max (f q-b j) 0) with l|l
       · exact Or.inl ⟨trivial,by rw [min_eq_left l]⟩
       · exact Or.inr ⟨by assumption,by
          rw [min_eq_right l]
          linarith [le_max_left (f q-b j) 0]⟩
     · exact Or.inl ⟨trivial,le_rfl⟩
structure Envelope (w:World v) (c:ι → Base) (P:Page) (x:Run v)
  (f H g:Plane → ℝ):Prop where
 mf:Measurable f
 base:Payable w c P x f H
 m:Measurable H
 nn : ∀ q,0≤H q
 iH:Integrable H Lam
 ig:Integrable g Lam
 bound : ∀ᵐ q ∂Lam,0≤g q ∧
  (g q<H q → OpenAt w c P x q (f q-g q))
lemma Envelope.payable (e:Envelope w c P x f H g)
  {d:ℝ} (hd:(∫ q,g q ∂Lam)<d):
  ∃ k:Plane → ℝ,Payable w c P x f k∧(∀ q,0≤k q) ∧
   Integrable k Lam∧(∫ q,k q ∂Lam)≤d:=by
 let J:={jb:Cell×ℝ // Window w c P x jb.1 jb.2}
 let U (j:J):=j.1.1
 let b (j:J):=j.1.2
 let s j:=(U j:Set Plane) ×ˢ Set.Iio (b j)
 obtain ⟨T,hT,cov⟩:=TopologicalSpace.isOpen_iUnion_countable s
  fun j => (U j).isOpen.prod isOpen_Iio
 have:=hT.to_subtype
 choose k mk nk lk kk pk using refine_cost e.mf e.m e.nn e.base
  (J:=T) (U:=fun j => U j) (b:=fun j => b j) (fun j => j.val.property)
 have ik t:Integrable (k t) Lam:=
  e.iH.mono' (mk t).aestronglyMeasurable (.of_forall fun q => by
   rw [Real.norm_of_nonneg (nk _ _)]; exact lk t q)
 have lim:Tendsto (fun t => ∫ q,max (g q) (k t q) ∂Lam)
   atTop (𝓝 (∫ q,g q ∂Lam)):=by
  apply tendsto_integral_filter_of_dominated_convergence (g⊔H)
   (.of_forall fun t => (e.ig.sup (ik t)).aestronglyMeasurable)
   _ (e.ig.sup e.iH)
  · filter_upwards [e.bound] with q h
    refine tendsto_order.2 ⟨fun a la => .of_forall fun _ => la.trans_le (le_max_left ..),
     fun a la => ?_⟩
    rcases le_or_gt (H q) (g q) with l | l
    · exact .of_forall fun t => max_lt la (((lk t q).trans l).trans_lt la)
    have mem:(q,f q-a) ∈ ⋃ j,s j:=by
     obtain ⟨b,l₁,l₂⟩:=exists_between (show f q-a<f q-g q by linarith)
     obtain ⟨C,m,w⟩:=h.2 l b l₂
     exact Set.mem_iUnion.mpr ⟨⟨(C,b),w⟩,m,l₁⟩
    rw [← cov,Set.mem_iUnion₂] at mem
    obtain ⟨j,mj,u,l⟩:=mem
    change f q-a<b j at l
    filter_upwards [eventually_finset_mem_atTop (⟨j,mj⟩:T)] with t mt
    exact max_lt la ((kk t _ mt q u).trans_lt
     (max_lt (show f q-b j<a by linarith) (lt_of_le_of_lt h.1 la)))
  · exact .of_forall fun t => .of_forall fun q => by
     change ‖max (g q) (k t q)‖ ≤ _
     rw [Real.norm_of_nonneg ((nk t q).trans (le_max_right ..))]
     exact max_le_max le_rfl (lk t q)
 obtain ⟨t,l⟩:=(lim.eventually_le_const hd).exists
 exact ⟨_,pk t,nk t,ik t,le_trans (integral_mono (ik t) (e.ig.sup (ik t))
  (fun _ => le_max_right ..)) l⟩
lemma Envelope.toll (e:Envelope w c P x (fun _ => b) H g):
  Toll w (tap x fun i => (locs c i,b)) 0 (∫ q,g q ∂Lam):=by
 apply Cap.of_all_gt
 intro d hd
 obtain ⟨k,⟨_,p,h⟩,n,i,l⟩:=e.payable hd
 exact p.tap ((h.flat_toll i (.of_forall n)).weaken l)
variable {I:Type} [Fintype I] {j:Job v I}
lemma Envelope.upper (e:Envelope w j.c j.P j.x f H g) (hp:j.proper)
  (bound : ∀ᶠ i in z.ul, ∀ q,(j.M i).profile q≤f q):
  j.Upper w (∫ q,g q ∂Lam):=by
 apply Job.Upper.of_all_gt
 intro d hd
 obtain ⟨k,⟨_,p,h⟩,n,i,l⟩:=e.payable hd
 have u:=Job.upper_read hp h i (.of_forall n) (bound.mono fun _ h =>
  .of_forall fun q => sub_le_sub (h q) le_rfl)
 exact fun r fit => (u.peel p r fit).weaken l
lemma Job.upper_germ (hp:j.proper) (mf:Measurable f)
  (bound : ∀ᶠ i in z.ul, ∀ q,(j.M i).profile q≤f q)
  (ch:Cheap w (locs j.c) b j.x)
  (finite:Integrable (fun q => max (f q-b) 0) Lam)
  (ig:Integrable g Lam)
  (high : ∀ᵐ q ∂Lam,0≤g q∧OpenAt w j.c j.P j.x q (f q-g q)):
  j.Upper w (∫ q,g q ∂Lam):=by
 refine Envelope.upper ⟨mf,?_,(mf.sub_const b).max measurable_const,
  fun _ => le_max_right ..,finite,ig,high.mono fun _ h => ⟨h.1,fun _ => h.2⟩⟩ hp bound
 exact (ch.flat.weaken (fun q _ => by linarith [le_max_left (f q-b) 0])).payable
lemma Patch.toll_germ (p:Part w c P U x y) (bx:Bounded w c x)
  (away:0∉U) (ig:Integrable g Lam)
  (high : ∀ᵐ q ∂Lam,0≤g q∧(q∈U → OpenAt w c P y q (b-g q))):
  Toll w (tap y fun i => (locs c i,b)) 0 (∫ q,g q ∂Lam):=by
 obtain ⟨a,h⟩:=bx.cheap
 let H:=(U:Set Plane).indicator fun _ => max (b-a) 0
 have i:Integrable H Lam:=
  (integrable_indicator_iff U.measurableSet).mpr
   (integrableOn_const (Lam_finite (Cell.eventually_notMem away)).ne)
 have n q:0≤H q:=Set.indicator_nonneg (fun _ _ => le_max_right ..) _
 refine Envelope.toll (P:=P) (H:=H) ⟨measurable_const,?_,measurable_const.indicator U.measurableSet,
  n,i,ig,?_⟩
 · exact (p.read (h.flat.weaken (fun q m => by
    unfold H; rw [Set.indicator_of_mem m]; linarith [le_max_left (b-a) 0]))
    (fun q => sub_le_self _ (n q))).payable
 · filter_upwards [high] with q h
   exact ⟨h.1,fun lt => h.2 (by
    by_contra m; exact lt.not_ge (by simpa [H,m] using h.1))⟩
end BSD.H.BN
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι}
section Local
variable {v:View K z} {α:Type}
def Render (w:World v) (c:ι → Base) (u:α → Run v):
  Word K α → Run v → Prop
 | .const k,x => Like w c x (algebraMap K (Run v) k)
 | .atom i,x => Like w c x (u i)
 | .add t s,x => ∃ y z,Render w c u t y∧Render w c u s z∧x=y+z
 | .mul t s,x => ∃ y z,Render w c u t y∧Render w c u s z∧x=y*z
 | .proj P U t,x => ∃ y,Render w c u t y∧Part w c P U y x
namespace Render
variable {w r:World v} {c:ι → Base} {u:α → Run v}
 {x y:Run v} {t s:Word K α}
lemma atom (i:α):Render w c u (.atom i) (u i):=by
 rw [Render]; exact Like.refl
lemma scalar (k:K):Render w c u (.const k) (algebraMap K (Run v) k):=by
 rw [Render]; exact Like.refl
lemma add (h:Render w c u t x) (l:Render w c u s y):
  Render w c u (.add t s) (x+y):=by rw [Render]; exact ⟨_,_,h,l,rfl⟩
lemma mul (h:Render w c u t x) (l:Render w c u s y):
  Render w c u (.mul t s) (x*y):=by rw [Render]; exact ⟨_,_,h,l,rfl⟩
lemma proj {P:Page} {U:Cell} (h:Render w c u t x) (p:Part w c P U x y):
  Render w c u (.proj P U t) y:=by rw [Render]; exact ⟨_,h,p⟩
lemma mono (h:Render w c u t x) (le:w≤r):Render r c u t x:=by
 induction t generalizing x with
 | atom | const =>
   rw [Render] at h ⊢; exact h.mono le
 | add _ _ a b =>
   rw [Render] at h
   rcases h with ⟨_,_,h,l,rfl⟩
   exact (a h).add (b l)
 | mul _ _ a b =>
   rw [Render] at h
   rcases h with ⟨_,_,h,l,rfl⟩
   exact (a h).mul (b l)
 | proj _ _ _ ih =>
   rw [Render] at h
   obtain ⟨_,h,p⟩:=h
   exact (ih h).proj (p.mono le)
lemma lower (h:Render w c u t x) (d:α → ℝ) (hu : ∀ i,Val w c (d i) (u i)):
  Val w c (t.lower d) x:=by
 induction t generalizing x with
 | atom =>
   rw [Render] at h; rw [Word.lower]; exact h.symm.val (hu _)
 | const =>
   rw [Render] at h; rw [Word.lower]; exact h.symm.val (.scalar (.of_log _))
 | add _ _ a b =>
   rw [Render] at h
   rcases h with ⟨_,_,h,l,rfl⟩
   rw [Word.lower]
   exact ((a h).lower (min_le_left ..)).add ((b l).lower (min_le_right ..))
 | mul _ _ a b =>
   rw [Render] at h
   rcases h with ⟨_,_,h,l,rfl⟩
   rw [Word.lower]
   exact (a h).mul (b l)
 | proj _ _ _ ih =>
   rw [Render] at h
   obtain ⟨_,h,p⟩:=h
   rw [Word.lower]
   exact p.val (ih h)
lemma bounded (h:Render w c u t x) (hu : ∀ i,Bounded w c (u i)):
  Bounded w c x:=by
 choose d hd using hu
 exact (h.lower d hd).bounded
lemma like (h:Render w c u t x) (k:Render w c u t y)
  (hu : ∀ i,Bounded w c (u i)):Like w c x y:=by
 induction t generalizing x y with
 | atom | const =>
   rw [Render] at h k; exact h.trans k.symm
 | add _ _ a b =>
   rw [Render] at h k
   rcases h with ⟨_,_,h,l,rfl⟩
   rcases k with ⟨_,_,k,m,rfl⟩
   exact (a h k).add (b l m)
 | mul _ _ a b =>
   rw [Render] at h k
   rcases h with ⟨_,_,h,l,rfl⟩
   rcases k with ⟨_,_,k,m,rfl⟩
   exact (a h k).mul (b l m) (h.bounded hu) (l.bounded hu)
 | proj _ _ _ ih =>
   rw [Render] at h k
   obtain ⟨_,h,p⟩:=h
   obtain ⟨_,k,g⟩:=k
   exact p.like g (ih h k)
lemma exists_peel {S:ι → Set Row} (f : ∀ i,(S i).Finite)
  (hu : ∀ i,Bounded w c (u i)) (t:Word K α):
  ∃ r,Peel S w r ∧ ∃ x,Render r c u t x:=by
 induction t generalizing w with
 | atom => exact ⟨_,.refl,_,.atom _⟩
 | const => exact ⟨_,.refl,_,.scalar _⟩
 | add _ _ a b =>
   obtain ⟨_,p,_,h⟩:=a hu
   obtain ⟨_,q,_,k⟩:=b fun i => (hu i).mono p.le
   exact ⟨_,p.trans q,_,(h.mono q.le).add k⟩
 | mul _ _ a b =>
   obtain ⟨_,p,_,h⟩:=a hu
   obtain ⟨_,q,_,k⟩:=b fun i => (hu i).mono p.le
   exact ⟨_,p.trans q,_,(h.mono q.le).mul k⟩
 | proj P U _ ih =>
   obtain ⟨_,p,_,h⟩:=ih hu
   obtain ⟨_,_,q,k⟩:=split P U f (h.bounded fun i => (hu i).mono p.le)
   exact ⟨_,p.trans q,_,(h.mono q.le).proj k.part⟩
end Render
end Local
structure Arena (K:Type) [NontriviallyNormedField K] (z:Zoom ι) where
 J:Type 1
 view:J → View K z
 seed (j:J):World (view j)
 anchor : ∃ j,(seed j).Sound
namespace Arena
structure State (A:Arena K z) where
 j:A.J
 w:World (A.view j)
 ok:A.seed j≤w
variable {A:Arena K z}
abbrev State.R (s:A.State):=Run (A.view s.j)
def State.up (s:A.State) {w:World (A.view s.j)} (l:s.w≤w):A.State:=
 ⟨_,w,s.ok.trans l⟩
def gen (A:Arena K z):Filter A.State where
 sets:={P | ∀ (s:A.State) {S:ι → Set Row},(∀ i,(S i).Finite) →
  ∃ w, ∃ p:Peel S s.w w, ∀ ⦃r⦄ (l:w≤r),s.up (p.le.trans l)∈P}
 univ_sets:=fun s _ _ => ⟨_,.refl,fun _ _ => trivial⟩
 sets_of_superset:=by
  intro _ _ h l s _ f
  obtain ⟨_,p,g⟩:=h s f
  exact ⟨_,p,fun _ m => l (g m)⟩
 inter_sets:=by
  intro _ _ h k s _ f
  obtain ⟨_,p,g⟩:=h s f
  obtain ⟨_,q,l⟩:=k (s.up p.le) f
  exact ⟨_,p.trans q,fun _ m => ⟨g (q.le.trans m),l m⟩⟩
lemma peel {P:A.State → Prop} (h : ∀ᶠ s in A.gen,P s) (s:A.State)
  {S:ι → Set Row} (f : ∀ i,(S i).Finite):
  ∃ w, ∃ p:Peel S s.w w,P (s.up p.le):=by
 obtain ⟨_,p,g⟩:=h s f
 exact ⟨_,p,g le_rfl⟩
instance (A:Arena K z):A.gen.NeBot:=by
 obtain ⟨j,_⟩:=A.anchor
 refine ⟨fun e => ?_⟩
 have h : ∀ᶠ s in A.gen,False:=by simp [e]
 obtain ⟨_,_,no⟩:=peel h ⟨j,_,le_rfl⟩ (fun _ => Set.finite_empty)
 exact no
lemma val {c:ι → Base} {b:ℝ} {P:A.State → Prop}
  (h : ∀ᶠ s in A.gen,P s) (s:A.State) (x:s.R)
  (k : ∀ ⦃w⦄ (l:s.w≤w),P (s.up l) → Val w c b x):
  Val s.w c b x:=by
 intro a ha r l
 obtain ⟨_,p,g⟩:=peel h (s.up l) (fun i => Signal.finite_vars (x i))
 exact p.tap (Free.toll (k (l.trans p.le) g a ha))
lemma scalar {c:ι → Base} {b:ℝ} {t:K}
  (h : ∀ᶠ s in A.gen,Val s.w c b (algebraMap K s.R t)):
  Deep b t:=by
 obtain ⟨j,hj⟩:=A.anchor
 exact (val h ⟨j,_,le_rfl⟩ (c:=c) (b:=b)
  (algebraMap K _ t) (fun _ _ g => g)).deep hj
end Arena
structure Focus (A:Arena K z) (c:ι → Base) (α:Type) where
 atom (j:A.J):α → Run (A.view j)
 bound (a:α) : ∃ b, ∀ j,Val (A.seed j) c b (atom j a)
namespace Focus
variable {A:Arena K z} {c:ι → Base} {α:Type} (F:Focus A c α)
abbrev In (s:A.State) (t:Word K α) (x:s.R):Prop:=
 Render s.w c (F.atom s.j) t x
lemma bounded (s:A.State) (i):Bounded s.w c (F.atom s.j i):=by
 obtain ⟨_,h⟩:=F.bound i
 exact ((h s.j).mono s.ok).bounded
lemma floor (t:Word K α):
  ∃ b, ∀ s x,F.In s t x → Val s.w c b x:=by
 choose d h using F.bound
 exact ⟨t.lower d,fun s x g => g.lower d fun i => (h i _).mono s.ok⟩
lemma realized (t:Word K α):
  ∀ᶠ s in A.gen, ∃ x,F.In s t x:=by
 intro s S f
 obtain ⟨_,p,_,h⟩:=Render.exists_peel f (F.bounded s) t
 exact ⟨_,p,fun _ l => ⟨_,h.mono l⟩⟩
lemma uniq {s:A.State} {x y t} (h:F.In s t x) (k:F.In s t y):
  Like s.w c x y:=
 h.like k (F.bounded s)
def Level (b:ℝ) (t:Word K α):Prop:=
 ∀ s x,F.In s t x → Val s.w c b x
lemma level_iff (t:Word K α) (b:ℝ):
  F.Level b t ↔ ∀ᶠ s in A.gen, ∃ x,F.In s t x∧Val s.w c b x:=by
 constructor
 · intro h
   filter_upwards [F.realized t] with s ⟨x,k⟩
   exact ⟨x,k,h s x k⟩
 · intro h s x k
   refine Arena.val h s x ?_
   rintro w l ⟨y,g,v⟩
   exact (F.uniq g (k.mono l)).val v
end Focus
abbrev Wpoly (K:Type) [NontriviallyNormedField K] (α:Type):=
 MvPolynomial (Word K α) K
def letter {α:Type} (t:Word K α):Wpoly K α:=MvPolynomial.X t
namespace Focus
variable {A:Arena K z} {c:ι → Base} {α:Type} (F:Focus A c α)
open Classical in
def rep (s:A.State) (t:Word K α):s.R:=
 if h : ∃ x,F.In s t x then h.choose else 0
def poly (s:A.State):Wpoly K α →ₐ[K] s.R:=
 MvPolynomial.aeval (F.rep s)
lemma letter_ok (t:Word K α):
  ∀ᶠ s in A.gen,F.In s t (F.poly s (letter t)):=by
 filter_upwards [F.realized t] with s h
 simpa [poly,letter,rep,h] using h.choose_spec
lemma poly_ok (p:Wpoly K α):
  ∃ t, ∀ᶠ s in A.gen,F.In s t (F.poly s p):=by
 induction p using MvPolynomial.induction_on with
 | C k =>
   refine ⟨.const k,.of_forall fun s => ?_⟩
   rw [← MvPolynomial.algebraMap_eq,AlgHom.commutes]
   exact .scalar _
 | add _ _ hp hq =>
   obtain ⟨t,hp⟩:=hp
   obtain ⟨u,hq⟩:=hq
   refine ⟨.add t u,?_⟩
   filter_upwards [hp,hq] with _ h k; rw [map_add]; exact h.add k
 | mul_X _ u ih =>
   obtain ⟨t,h⟩:=ih
   refine ⟨.mul t u,?_⟩
   filter_upwards [h,F.letter_ok u] with _ h k; rw [map_mul]; exact h.mul k
def High (b:ℝ) (p:Wpoly K α):Prop:=
 ∀ᶠ s in A.gen,Val s.w c b (F.poly s p)
lemma high_iff {p:Wpoly K α} {t} (h : ∀ᶠ s in A.gen,F.In s t (F.poly s p))
  (b):F.High b p ↔ F.Level b t:=by
 constructor
 · intro l; rw [F.level_iff]
   filter_upwards [l,h] with _ g k using ⟨_,k,g⟩
 · intro l
   filter_upwards [h] with s k using l s _ k
lemma high_letter (t:Word K α) (b):F.High b (letter t) ↔ F.Level b t:=
 F.high_iff (F.letter_ok t) _
lemma exists_high (p:Wpoly K α) : ∃ b,F.High b p:=by
 obtain ⟨t,h⟩:=F.poly_ok p
 obtain ⟨b,k⟩:=F.floor t
 exact ⟨b,(F.high_iff h _).mpr k⟩
lemma high_of_lt {p:Wpoly K α} {b} (l : ∀ a<b,F.High a p):F.High b p:=by
 obtain ⟨t,h⟩:=F.poly_ok p
 exact (F.high_iff h _).mpr fun s x k =>
  Val.of_lt fun a e => (F.high_iff h a).mp (l a e) s x k
end Focus
end BSD.H.BN
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter MeasureTheory
open scoped RealInnerProductSpace Topology
namespace BSD.H.BN
structure Foundation (K:Type) [NontriviallyNormedField K] where
 X:Type
 [ring:NormedCommRing X]
 [alg:NormedAlgebra K X]
 [one:NormOneClass X]
 [ultra:IsUltrametricDist X]
 [complete:CompleteSpace X]
 pow (x:X) (n:ℕ) : ‖x^n‖ = ‖x‖^n
noncomputable instance projection1129L33p1:BsdAux.TypeOf (@Foundation.ring) := @Foundation.ring
noncomputable instance projection1129L33p2:BsdAux.TypeOf (@Foundation.alg) := @Foundation.alg
noncomputable instance projection1129L33p3:BsdAux.TypeOf (@Foundation.one) := @Foundation.one
noncomputable instance projection1129L33p4:BsdAux.TypeOf (@Foundation.ultra) := @Foundation.ultra
noncomputable instance projection1129L33p5:BsdAux.TypeOf (@Foundation.complete) := @Foundation.complete
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι}
structure Filtration (K R:Type) [NontriviallyNormedField K] [CommRing R]
  [Algebra K R] where
 high:ℝ → R → Prop
 mono {a b x}:high b x → a≤b → high a x
 closed {x b}:(∀ a<b,high a x) → high b x
 bound x : ∃ b,high b x
 scalar b k:high b (algebraMap K R k) ↔ Deep b k
 add {b x y}:high b x → high b y → high b (x+y)
 neg {b x}:high b x → high b (-x)
 mul {a b x y}:high a x → high b y → high (a+b) (x*y)
 pow {x} (n:ℕ):n≠0 → ∀ b,high (n*b) (x^n) ↔ high b x
namespace Filtration
open Real
variable {R:Type} [CommRing R] [Algebra K R]
 (p:Filtration K R)
def n (x:R):ℝ:=sInf {t | ∃ b,p.high b x∧t=exp (-b)}
lemma n0 (x:R):0≤p.n x:=
 le_csInf (by obtain ⟨b,h⟩:=p.bound x; exact ⟨_,_,h,rfl⟩)
  (by rintro _ ⟨_,_,rfl⟩; positivity)
lemma iff (x:R) (b:ℝ):p.high b x ↔ p.n x≤exp (-b):=by
 constructor
 · intro h
   exact csInf_le ⟨0,by rintro _ ⟨_,_,rfl⟩; positivity⟩ ⟨_,h,rfl⟩
 · intro l
   apply p.closed
   intro a ha
   have ne:=p.bound x
   obtain ⟨_,⟨_,h,rfl⟩,k⟩:=exists_lt_of_csInf_lt
    (by obtain ⟨_,h⟩:=ne; exact ⟨_,_,h,rfl⟩)
    ((show sInf _≤_ from l).trans_lt (exp_lt_exp.mpr (neg_lt_neg ha)))
   exact p.mono h (neg_lt_neg_iff.mp (exp_lt_exp.mp k)).le
lemma via {x y:ℝ} (y0:0≤y)
  (h : ∀ b:ℝ,y≤exp (-b) → x≤exp (-b)):x≤y:=by
 apply le_of_forall_gt_imp_ge_of_dense
 intro z lt
 simpa [exp_log (y0.trans_lt lt)] using h (-log z)
  (by simpa [exp_log (y0.trans_lt lt)] using lt.le)
lemma by_cuts {x y:ℝ} (x0:0≤x) (y0:0≤y)
  (h : ∀ b:ℝ,x≤exp (-b) ↔ y≤exp (-b)):x=y:=
 le_antisymm (via y0 fun b => (h b).mpr) (via x0 fun b => (h b).mp)
lemma nat_scalar (k:K):p.n (algebraMap K R k) = ‖k‖ :=
 by_cuts (p.n0 _) (norm_nonneg _) fun b => (p.iff _ b).symm.trans (p.scalar _ _)
lemma nz:p.n 0=0:=by simpa using p.nat_scalar 0
lemma no:p.n 1=1:=by simpa using p.nat_scalar 1
lemma na (x y : R) : p.n (x+y) ≤ max (p.n x) (p.n y) := by
 apply via ((p.n0 _).trans (le_max_left ..))
 intro b
 rw [max_le_iff,←p.iff,←p.iff,←p.iff]
 exact fun h => p.add h.1 h.2
lemma nn (x:R):p.n (-x)=p.n x:=by
 apply by_cuts (p.n0 _) (p.n0 _)
 intro b
 rw [←p.iff,←p.iff]
 exact ⟨fun h => by simpa using p.neg h,p.neg⟩
lemma nm (x y:R):p.n (x*y)≤p.n x*p.n y:=by
 have t:Tendsto (fun ε => (p.n x+ε)*(p.n y+ε)) (𝓝[>] (0:ℝ)) (𝓝 (p.n x*p.n y)):=by
  have c:Continuous (fun ε => (p.n x+ε)*(p.n y+ε)):=by fun_prop
  exact tendsto_nhdsWithin_of_tendsto_nhds (by simpa using c.tendsto 0)
 apply ge_of_tendsto t
 filter_upwards [self_mem_nhdsWithin] with ε he
 have h (x:R):p.n x+ε=exp (- -log (p.n x+ε)):=by
  rw [neg_neg,exp_log (add_pos_of_nonneg_of_pos (p.n0 _) he)]
 rw [h x,h y,←exp_add,←neg_add,←p.iff]
 apply p.mul <;> rw [p.iff,←h] <;> exact le_add_of_nonneg_right (le_of_lt he)
lemma np (x:R) (m:ℕ):p.n (x^m)=p.n x^m:=by
 by_cases e:m=0
 · simp [e,p.no]
 apply by_cuts (p.n0 _) (pow_nonneg (p.n0 _) _)
 intro b
 obtain ⟨a,rfl⟩ : ∃ a:ℝ,b=m*a:=⟨_,(mul_div_cancel₀ b (by positivity)).symm⟩
 rw [← p.iff,p.pow _ e,p.iff,← mul_neg,exp_nat_mul]
 exact (pow_le_pow_iff_left₀ (p.n0 _) (exp_pos _).le e).symm
open UniformSpace
private lemma lift_normed {S:Type} [SeminormedCommRing S] [NormedAlgebra K S]
  (add : ∀ x y:S, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
  (pow : ∀ x:S, ∀ n:ℕ, ‖x^n‖ = ‖x‖^n)
  (one : ‖(1:S)‖ = 1):
  ∃ (B:Foundation K) (f:S →ₐ[K] B.X),DenseRange f ∧ ∀ x, ‖f x‖ = ‖x‖ := by
 have u:IsUltrametricDist (Completion S):=by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  intro x y
  induction x,y using Completion.induction_on₂ with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih => simpa only [←Completion.coe_add,Completion.norm_coe] using add _ _
 have o:NormOneClass (Completion S):=
  ⟨by rw [←Completion.coe_one,Completion.norm_coe]; exact one⟩
 let f:S →ₐ[K] Completion S:=
  { Completion.coeRingHom with commutes':=fun _ => rfl }
 have pp (x:Completion S) (n:ℕ) : ‖x^n‖ = ‖x‖^n:=by
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
  | ih x =>
    rw [show (x:Completion S)^n = ↑(x^n) from (map_pow f x n).symm,
     Completion.norm_coe,Completion.norm_coe,pow]
 exact ⟨{ X:=Completion S,pow:=pp },f,Completion.denseRange_coe,Completion.norm_coe⟩
lemma lift:
  ∃ (B:Foundation K) (f:R →ₐ[K] B.X),DenseRange f ∧
   ∀ b x,Deep b (f x) ↔ p.high b x:=by
 let k:RingSeminorm R:=
  ⟨⟨p.n,p.nz,fun x y => (p.na x y).trans (max_le (le_add_of_nonneg_right (p.n0 _))
   (le_add_of_nonneg_left (p.n0 _))),p.nn⟩,p.nm⟩
 let:SeminormedCommRing R:=
  { (inferInstance:CommRing R),k.toSeminormedRing with }
 let:NormedAlgebra K R:=
  ⟨fun r x => by
   rw [Algebra.smul_def]
   change p.n _ ≤ ‖r‖ * p.n x
   rw [← p.nat_scalar]
   exact p.nm _ _⟩
 obtain ⟨B,f,d,e⟩:=lift_normed (K:=K) (S:=R) p.na p.np p.no
 exact ⟨B,f,d,fun b x => by rw [Deep,e,p.iff]; rfl⟩
end Filtration
namespace Focus
variable {A:Arena K z} {c:ι → Base} {α:Type} (F:Focus A c α)
def filtration:Filtration K (Wpoly K α) where
 high:=F.High
 mono h l:=Filter.Eventually.mono h (fun _ v => Val.lower v l)
 closed:=F.high_of_lt
 bound:=F.exists_high
 scalar b k:=by
  simp only [High,AlgHom.commutes]
  exact ⟨Arena.scalar,fun h => .of_forall fun _ => .scalar h⟩
 add h k:=by
  filter_upwards [h,k] with _ h k
  rw [map_add]; exact h.add k
 neg h:=by
  filter_upwards [h] with _ h
  rw [map_neg]; exact h.neg
 mul h k:=by
  filter_upwards [h,k] with _ h k
  rw [map_mul]; exact h.mul k
 pow {x} n hn b:=by
  simp only [High,map_pow]
  obtain ⟨_,l⟩:=F.exists_high x
  exact ⟨fun h => by
   filter_upwards [l,h] with _ k h using h.of_pow hn k.bounded,
   fun h => h.mono fun _ v => v.pow _⟩
structure Stage extends Foundation K where
 den:Word K α → X
 dense:DenseRange den
 deep b t:Deep b (den t) ↔ F.Level b t
 scalar k:den (.const k)=algebraMap K X k
 add t s:den (.add t s)=den t+den s
 mul t s:den (.mul t s)=den t*den s
lemma stage:Nonempty (Stage F):=by
 obtain ⟨B,f,d,h⟩:=F.filtration.lift
 change ∀ b p,Deep b (f p) ↔ F.High b p at h
 have match_poly {p:Wpoly K α} {t}
   (k : ∀ᶠ s in A.gen,F.In s t (F.poly s p)):f (letter t)=f p:=by
  refine Deep.eq fun b => ?_
  rw [← map_sub,h]
  filter_upwards [F.letter_ok t,k] with _ x y
  rw [map_sub]; exact F.uniq x y b
 refine ⟨⟨B,fun t => f (letter t),?_,fun b t => (h _ _).trans (F.high_letter t b),?_,?_,?_⟩⟩
 · apply Dense.mono _ d
   rintro _ ⟨p,rfl⟩
   obtain ⟨_,ok⟩:=F.poly_ok p
   exact ⟨_,match_poly ok⟩
 · intro k
   rw [←f.commutes]
   exact match_poly (.of_forall fun _ => by rw [AlgHom.commutes]; exact Render.scalar _)
 · intro t s
   rw [← map_add]
   apply match_poly
   filter_upwards [F.letter_ok t,F.letter_ok s] with _ v w
   rw [map_add]; exact v.add w
 · intro t s
   rw [← map_mul]
   apply match_poly
   filter_upwards [F.letter_ok t,F.letter_ok s] with _ v w
   rw [map_mul]; exact v.mul w
namespace Stage
variable {F} (D:Stage F)
lemma neg (t:Word K α):D.den t.neg = -D.den t:=by
 simp [Word.neg,Word.smul,D.mul,D.scalar]
lemma sub (t s:Word K α):D.den (t.sub s)=D.den t-D.den s:=by
 simp [Word.sub,D.add,D.neg,sub_eq_add_neg]
lemma render_sub {s:A.State} {t u} {x y} (h:F.In s t x) (k:F.In s u y):
  F.In s (t.sub u) (x-y):=by
 simpa [Word.sub,Word.neg,Word.smul,sub_eq_add_neg] using h.add ((Render.scalar (-1)).mul k)
omit F in
private lemma extend {X Y:Type} [MetricSpace X] [MetricSpace Y] [CompleteSpace Y]
  {d:α → X} {f:α → Y} (hd:DenseRange d)
  (l : ∀ a b,dist (f a) (f b)≤dist (d a) (d b)):
  ∃ g:X → Y,Continuous g ∧ ∀ a,g (d a)=f a:=by
 let:=PseudoMetricSpace.induced d inferInstance
 have i:=(show Isometry d from fun _ _ => rfl).isUniformInducing
 have lip:LipschitzWith 1 f:=
  .of_dist_le_mul fun a b => (l a b).trans (by simp; exact le_rfl)
 exact ⟨_,(uniformContinuous_uniformly_extend i hd lip.uniformContinuous).continuous,
  uniformly_extend_of_ind i hd lip.uniformContinuous⟩
lemma projection (P:Page) (U:Cell):
  ∃ g:D.X → D.X,Continuous g ∧ ∀ t,g (D.den t)=D.den (.proj P U t):=by
 apply extend D.dense
 intro t u
 rw [dist_eq_norm,dist_eq_norm]
 refine Deep.norm_le_of_forall (fun b h => ?_) (norm_nonneg _)
 rw [←D.sub,D.deep] at h ⊢
 rw [F.level_iff]
 filter_upwards [F.realized (.proj P U t),F.realized (.proj P U u)]
  with s ⟨x,k⟩ ⟨y,l⟩
 refine ⟨_,render_sub k l,?_⟩
 unfold Focus.In at k l
 rw [Render] at k l
 obtain ⟨_,k,p⟩:=k
 obtain ⟨_,l,q⟩:=l
 exact (p.sub q).val (h s _ (render_sub k l))
end Stage
end Focus
end BSD.H.BN
end CurveBSD
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Subobject
namespace CurveBSD
open CurveBSD
namespace BSD.SharedCat.Len
open CategoryTheory CategoryTheory Limits
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {M:Type*} [AddCommMonoid M] [PartialOrder M]
variable (L:Len C M)
variable {X Y Z:C}
def defect (S T:Subobject X):M:=
 L (T.grade S)
lemma len_grade (S T:Subobject X):L (S.grade T)=L.defect T S:=rfl
lemma defect_eq_rk (S T:Subobject X):
  L.defect S T=L.rk (S.arrow ≫ T.proj):=rfl
lemma defect_eq_size_push (S T:Subobject X):
  L.defect S T=L.size (S.push T.proj):=rfl
lemma defect_nonneg (S T:Subobject X):0≤L.defect S T:=L.len_nonneg _
open CategoryTheory.Subobject CategoryTheory.Subobject
lemma size_push_of_mono (f:X ⟶ Y) [Mono f] (S:Subobject X):
  L.size (S.push f)=L.size S:=
 L.rk_of_mono (S.arrow ≫ f)
lemma size_push_eq_defect (f:X ⟶ Y) (S:Subobject X):
  L.size (S.push f)=L.defect S (kernelSubobject f):=by
 let K:=kernelSubobject f
 let g:K.quot ⟶ Y:=cokernel.desc _ f (le_kernel_iff.mp le_rfl)
 have hg:K.proj ≫ g=f:=cokernel.π_desc _ _ _
 have:Mono g:=by
  rw [← kernel_eq_bot_iff]
  apply pull_injective K.proj
  rw [← kernel_comp,hg,pull_proj_bot]
 calc
  _=L.size (S.push (K.proj ≫ g)):=by rw [hg]
  _=L.size (S.push K.proj):=by rw [push_comp,L.size_push_of_mono]
  _=_:=rfl
lemma defect_push (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y):
  L.defect (S.push f) T=L.defect S (T.pull f):=by
 rw [L.defect_eq_size_push, ← push_comp,L.size_push_eq_defect,
  kernel_comp, ← pull_bot,pull_proj_bot]
lemma defect_of_le {S T:Subobject X} (h:S≤T):L.defect S T=0:=by
 have:S.push T.proj=⊥:=by rwa [push_eq_bot_iff, ← pull_bot,pull_proj_bot]
 rw [L.defect_eq_size_push,this,L.size_bot]
@[simp] theorem defect_self (S:Subobject X):L.defect S S=0:=L.defect_of_le le_rfl
@[simp] theorem defect_bot (S:Subobject X):L.defect S ⊥=L.size S:=by
 let B:Subobject X:=⊥
 have:Mono B.proj:=kernel_eq_bot_iff.mp (by rw [← pull_bot,pull_proj_bot])
 exact L.size_push_of_mono B.proj S
@[simp] theorem defect_top_left (S:Subobject X):L.defect ⊤ S=L S.quot:=by
 rw [L.defect_eq_size_push,push_top,L.size_imageSubobject,L.rk_of_epi]
lemma defect_sup_of_le (S:Subobject X) {T U:Subobject X} (h:T≤U):
  L.defect (S⊔T) U=L.defect S U:=by
 have:T.push U.proj=⊥:=by rwa [push_eq_bot_iff, ← pull_bot,pull_proj_bot]
 rw [L.defect_eq_size_push,push_sup,this,sup_bot_eq, ← L.defect_eq_size_push]
lemma defect_inf_of_le (T:Subobject X) {S U:Subobject X} (h:S≤U):
  L.defect S (U⊓T)=L.defect S T:=by
 have:U.pull S.arrow=⊤:=by rwa [pull_eq_top_iff, ← push_top,push_arrow_top]
 have h₁:=L.defect_push S.arrow ⊤ (U⊓T)
 have h₂:=L.defect_push S.arrow ⊤ T
 rw [push_arrow_top,pull_inf,this,top_inf_eq] at h₁
 rw [push_arrow_top] at h₂
 exact h₁.trans h₂.symm
lemma size_pull_arrow (S T:Subobject X):
  L.size (T.pull S.arrow)=L.size (S⊓T):=by
 rw [← L.size_push_of_mono S.arrow,push_pull, ← push_top,push_arrow_top]
lemma size_inf_add_defect (S T:Subobject X):
  L.size (S⊓T)+L.defect S T=L.size S:=by
 have h:=L.defect_push S.arrow ⊤ T
 rw [push_arrow_top,L.defect_top_left] at h
 rw [h, ← L.size_pull_arrow]
 exact L.size_add_len_quot _
lemma size_add_defect (S T:Subobject X):
  L.size T+L.defect S T=L.size (S⊔T):=by
 simpa only [inf_eq_right.mpr (le_sup_right:T≤S⊔T),L.defect_sup_of_le S le_rfl]
  using L.size_inf_add_defect (S⊔T) T
lemma size_inf_add_size_sup (S T:Subobject X):
  L.size (S⊓T)+L.size (S⊔T)=L.size S+L.size T:=by
 rw [← L.size_add_defect,add_comm (L.size T), ← add_assoc,L.size_inf_add_defect]
lemma defect_sup (S T U:Subobject X):
  L.defect (S⊔T) U=L.defect T U+L.defect S (U⊔T):=by
 rw [L.defect_eq_size_push,push_sup, ← L.size_add_defect,L.defect_push,
  pull_push, ← pull_bot,pull_proj_bot, ← L.defect_eq_size_push]
lemma defect_add_defect {S T U:Subobject X} (h:T≤S) (k:U≤T):
  L.defect S T+L.defect T U=L.defect S U:=by
 rw [add_comm]
 simpa only [sup_eq_left.mpr h,sup_eq_right.mpr k] using (L.defect_sup S T U).symm
lemma defect_inf (S T U:Subobject X):
  L.defect S (T⊓U)=L.defect S T+L.defect (S⊓T) U:=by
 calc
  _=L.defect S (S⊓T⊓U):=by rw [inf_assoc,L.defect_inf_of_le _ le_rfl]
  _=L.defect S (S⊓T)+L.defect (S⊓T) (S⊓T⊓U):=
   (L.defect_add_defect inf_le_left inf_le_left).symm
  _=_:=by rw [L.defect_inf_of_le _ le_rfl,L.defect_inf_of_le _ le_rfl]
lemma size_inf_add_size_push (f:X ⟶ Y) (S:Subobject X):
  L.size (S⊓kernelSubobject f)+L.size (S.push f)=L.size S:=by
 rw [L.size_push_eq_defect,L.size_inf_add_defect]
lemma size_pull (f:X ⟶ Y) (T:Subobject Y):
  L.size (T.pull f) =
   L.size (kernelSubobject f)+L.size (imageSubobject f⊓T):=by
 rw [← L.size_inf_add_size_push f,push_pull,
  inf_eq_right.mpr (kernel_le_pull f T)]
lemma defect_push_of_mono (f:X ⟶ Y) [Mono f] (S T:Subobject X):
  L.defect (S.push f) (T.push f)=L.defect S T:=by
 rw [L.defect_push,pull_push_of_mono]
lemma defect_pull_of_epi (f:X ⟶ Y) [Epi f] (S T:Subobject Y):
  L.defect (S.pull f) (T.pull f)=L.defect S T:=by
 rw [← L.defect_push,push_pull_of_epi]
lemma rk_comp_eq_defect (f:X ⟶ Y) (g:Y ⟶ Z):
  L.rk (f ≫ g)=L.defect (imageSubobject f) (kernelSubobject g):=by
 rw [← L.size_imageSubobject,image_comp,L.size_push_eq_defect]
lemma size_inf_add_rk_comp (f:X ⟶ Y) (g:Y ⟶ Z):
  L.size (imageSubobject f⊓kernelSubobject g)+L.rk (f ≫ g)=L.rk f:=by
 rw [L.rk_comp_eq_defect,L.size_inf_add_defect,L.size_imageSubobject]
lemma rk_comp_mono (f:X ⟶ Y) (g:Y ⟶ Z) [Mono g]:
  L.rk (f ≫ g)=L.rk f:=by
 rw [← L.size_imageSubobject,image_comp,L.size_push_of_mono,L.size_imageSubobject]
lemma rk_epi_comp (f:X ⟶ Y) (g:Y ⟶ Z) [Epi f]:
  L.rk (f ≫ g)=L.rk g:=by
 rw [← L.size_imageSubobject,image_comp,
  image_eq_top_iff.mpr inferInstance,push_top,L.size_imageSubobject]
@[simp] theorem rk_neg (f:X ⟶ Y):L.rk (-f)=L.rk f:=by
 rw [← L.size_imageSubobject, ← push_top,push_neg,push_top,L.size_imageSubobject]
lemma rk_sub_comm (f g:X ⟶ Y):L.rk (f-g)=L.rk (g-f):=by
 rw [← L.rk_neg,neg_sub]
section Faithful
variable (hL:L.Faithful)
include hL
lemma defect_eq_zero (S T:Subobject X):L.defect S T=0 ↔ S≤T:=by
 rw [L.defect_eq_size_push,L.size_eq_zero hL,push_eq_bot_iff, ← pull_bot,pull_proj_bot]
end Faithful
section Ordered
variable [IsOrderedAddMonoid M]
lemma defect_mono_left {S T:Subobject X} (h:S≤T) (U:Subobject X):
  L.defect S U≤L.defect T U:=
 L.size_mono (push_mono U.proj h)
lemma defect_antitone_right {T U:Subobject X} (S:Subobject X) (h:T≤U):
  L.defect S U≤L.defect S T:=
 calc
  _≤L.defect S (U⊓T):=by
    rw [L.defect_inf]
    exact le_add_of_nonneg_right (L.defect_nonneg _ _)
  _=_:=by rw [inf_eq_right.mpr h]
lemma defect_triangle (S T U:Subobject X):
  L.defect S U≤L.defect S T+L.defect T U:=
 calc
  _≤L.defect S (T⊓U):=L.defect_antitone_right _ inf_le_right
  _≤_:=by rw [L.defect_inf]; exact add_le_add le_rfl (L.defect_mono_left inf_le_right _)
lemma defect_le_size (S T:Subobject X):L.defect S T≤L.size S:=
 (L.defect_antitone_right _ bot_le).trans_eq (L.defect_bot _)
lemma size_sup_le (S T:Subobject X):
  L.size (S⊔T)≤L.size S+L.size T:=by
 rw [← L.size_inf_add_size_sup]
 exact le_add_of_nonneg_left (L.size_nonneg _)
lemma defect_sup_le (S T U V:Subobject X):
  L.defect (S⊔T) (U⊔V)≤L.defect S U+L.defect T V:=by
 rw [L.defect_sup,add_comm]
 exact add_le_add (L.defect_antitone_right _ (le_sup_left.trans le_sup_left))
  (L.defect_antitone_right _ le_sup_right)
lemma defect_inf_le (S T U V:Subobject X):
  L.defect (S⊓T) (U⊓V)≤L.defect S U+L.defect T V:=by
 rw [L.defect_inf]
 exact add_le_add (L.defect_mono_left inf_le_left _)
  (L.defect_mono_left (inf_le_left.trans inf_le_right) _)
lemma defect_push_le (f:X ⟶ Y) (S T:Subobject X):
  L.defect (S.push f) (T.push f)≤L.defect S T:=by
 rw [L.defect_push]
 exact L.defect_antitone_right _ (le_pull_push ..)
lemma defect_pull_le (f:X ⟶ Y) (S T:Subobject Y):
  L.defect (S.pull f) (T.pull f)≤L.defect S T:=by
 rw [← L.defect_push]
 exact L.defect_mono_left (push_pull_le ..) _
lemma size_push_le (f:X ⟶ Y) (S:Subobject X):
  L.size (S.push f)≤L.size S:=
 L.rk_le_len_source (S.arrow ≫ f)
lemma size_push_le_rk (f:X ⟶ Y) (S:Subobject X):
  L.size (S.push f)≤L.rk f:=
 L.size_mono (push_le_image ..)
lemma rk_comp_le_left (f:X ⟶ Y) (g:Y ⟶ Z):
  L.rk (f ≫ g)≤L.rk f:=by
 rw [← L.size_imageSubobject,image_comp]
 exact L.size_push_le ..
lemma rk_comp_le_right (f:X ⟶ Y) (g:Y ⟶ Z):
  L.rk (f ≫ g)≤L.rk g:=by
 rw [← L.size_imageSubobject,image_comp]
 exact L.size_push_le_rk ..
lemma rk_add_le (f g:X ⟶ Y):L.rk (f+g)≤L.rk f+L.rk g:=by
 simp only [← L.size_imageSubobject, ← push_top]
 exact (L.size_mono (push_add_le ..)).trans (L.size_sup_le ..)
lemma rk_sub_le (f g:X ⟶ Y):L.rk (f-g)≤L.rk f+L.rk g:=by
 rw [sub_eq_add_neg]
 simpa only [L.rk_neg] using L.rk_add_le f (-g)
lemma rk_sub_triangle (f g h:X ⟶ Y):
  L.rk (f-h)≤L.rk (f-g)+L.rk (g-h):=by
 simpa only [sub_add_sub_cancel] using L.rk_add_le (f-g) (g-h)
lemma defect_push_mixed_le (f g:X ⟶ Y) (S T:Subobject X):
  L.defect (S.push f) (T.push g)≤L.rk (f-g)+L.defect S T:=by
 let U:=T.push g
 have h:S.push f≤S.push g⊔S.push (f-g):=by
  simpa only [add_sub_cancel] using push_add_le g (f-g) S
 refine (L.defect_mono_left h U).trans ?_
 rw [L.defect_sup]
 exact add_le_add
  ((L.defect_le_size ..).trans (L.size_push_le_rk ..))
  ((L.defect_antitone_right _ le_sup_left).trans (L.defect_push_le ..))
lemma defect_pull_mixed_le (f g:X ⟶ Y) (S T:Subobject Y):
  L.defect (S.pull f) (T.pull g)≤L.rk (f-g)+L.defect S T:=by
 rw [← L.defect_push]
 refine (L.defect_triangle _ ((S.pull f).push f) _).trans ?_
 refine add_le_add ?_ (L.defect_mono_left (push_pull_le ..) _)
 rw [L.rk_sub_comm f]
 simpa only [L.defect_self,add_zero] using L.defect_push_mixed_le g f (S.pull f) (S.pull f)
end Ordered
end BSD.SharedCat.Len
namespace BSD.SharedCat
open CategoryTheory CategoryTheory
variable {C:Type u} [Category.{v} C] [Abelian C]
lemma Len.isSize (L:Len C ℝ) (hL:L.Faithful) (X:C):
  IsSize (L.size:Subobject X → ℝ) where
 bot:=L.size_bot _
 strictMono:=fun _ _ h => lt_of_not_ge fun k =>
  h.ne (L.eq_of_le_of_size_le hL h.le k Contravariant.AddLECancellable)
 modular:=L.size_inf_add_size_sup
abbrev Length.ofLen (L:Len C ℝ) (hL:L.Faithful):Length C where
 chosen:=L
 faithful:=hL
 isSize:=L.isSize hL
end BSD.SharedCat
end CurveBSD
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
variable {C:Type u} [Category.{v} C] [Abelian C] [Length C]
variable {X Y Z:C}
lemma dirDist_eq_defect (S T:Subobject X):
  dirDist S T=(Length.std C).defect S T:=
 sub_eq_of_eq_add' ((Length.std C).size_inf_add_defect S T).symm
lemma len_grade (S T:Subobject X):len (S.grade T)=dirDist T S:=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).len_grade S T
lemma dirDist_eq_size_push (S T:Subobject X):
  dirDist S T=size (S.push T.proj):=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).defect_eq_size_push S T
lemma size_push_of_mono (f:X ⟶ Y) [Mono f] (S:Subobject X):
  size (S.push f)=size S:=
 (Length.std C).size_push_of_mono f S
lemma size_push_eq_dirDist (f:X ⟶ Y) (S:Subobject X):
  size (S.push f)=dirDist S (kernelSubobject f):=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).size_push_eq_defect f S
lemma dirDist_push (f:X ⟶ Y) (S:Subobject X) (T:Subobject Y):
  dirDist (S.push f) T=dirDist S (T.pull f):=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).defect_push f S T
lemma size_inf_add_size_push (f:X ⟶ Y) (S:Subobject X):
  size (S⊓kernelSubobject f)+size (S.push f)=size S:=
 (Length.std C).size_inf_add_size_push f S
lemma size_pull (f:X ⟶ Y) (T:Subobject Y):
  size (T.pull f) =
   size (kernelSubobject f)+size (imageSubobject f⊓T):=
 (Length.std C).size_pull f T
lemma dirDist_push_of_mono (f:X ⟶ Y) [Mono f] (S T:Subobject X):
  dirDist (S.push f) (T.push f)=dirDist S T:=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).defect_push_of_mono f S T
lemma dirDist_pull_of_epi (f:X ⟶ Y) [Epi f] (S T:Subobject Y):
  dirDist (S.pull f) (T.pull f)=dirDist S T:=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).defect_pull_of_epi f S T
lemma rk_comp_eq_dirDist (f:X ⟶ Y) (g:Y ⟶ Z):
  rk (f ≫ g)=dirDist (imageSubobject f) (kernelSubobject g):=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).rk_comp_eq_defect f g
lemma rk_comp_mono (f:X ⟶ Y) (g:Y ⟶ Z) [Mono g]:
  rk (f ≫ g)=rk f:=
 (Length.std C).rk_comp_mono f g
lemma rk_epi_comp (f:X ⟶ Y) (g:Y ⟶ Z) [Epi f]:
  rk (f ≫ g)=rk g:=
 (Length.std C).rk_epi_comp f g
@[simp] theorem rk_neg (f:X ⟶ Y):rk (-f)=rk f:=
 (Length.std C).rk_neg f
lemma rk_sub_comm (f g:X ⟶ Y):rk (f-g)=rk (g-f):=
 (Length.std C).rk_sub_comm f g
lemma dirDist_push_le (f:X ⟶ Y) (S T:Subobject X):
  dirDist (S.push f) (T.push f)≤dirDist S T:=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).defect_push_le f S T
lemma dirDist_pull_le (f:X ⟶ Y) (S T:Subobject Y):
  dirDist (S.pull f) (T.pull f)≤dirDist S T:=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).defect_pull_le f S T
lemma size_push_le (f:X ⟶ Y) (S:Subobject X):
  size (S.push f) ≤ size S :=
 (Length.std C).size_push_le f S
theorem rk_comp_le_left (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk (f ≫ g) ≤ rk f :=
  (Length.std C).rk_comp_le_left f g
theorem rk_comp_le_right (f : X ⟶ Y) (g : Y ⟶ Z) :
    rk (f ≫ g) ≤ rk g :=
  (Length.std C).rk_comp_le_right f g
lemma rk_add_le (f g:X ⟶ Y):rk (f+g)≤rk f+rk g:=
 (Length.std C).rk_add_le f g
lemma rk_sub_triangle (f g h:X ⟶ Y):
  rk (f-h)≤rk (f-g)+rk (g-h):=
 (Length.std C).rk_sub_triangle f g h
lemma dirDist_push_mixed_le (f g:X ⟶ Y) (S T:Subobject X):
  dirDist (S.push f) (T.push g)≤rk (f-g)+dirDist S T:=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).defect_push_mixed_le f g S T
lemma dirDist_pull_mixed_le (f g:X ⟶ Y) (S T:Subobject Y):
  dirDist (S.pull f) (T.pull g)≤rk (f-g)+dirDist S T:=by
 simp only [dirDist_eq_defect]
 exact (Length.std C).defect_pull_mixed_le f g S T
lemma dist_push_le (f:X ⟶ Y) (S T:Subobject X):
  dist (S.push f) (T.push f)≤dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add]
 exact add_le_add (dirDist_push_le ..) (dirDist_push_le ..)
lemma dist_pull_le (f:X ⟶ Y) (S T:Subobject Y):
  dist (S.pull f) (T.pull f)≤dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add]
 exact add_le_add (dirDist_pull_le ..) (dirDist_pull_le ..)
lemma dist_push_of_mono (f:X ⟶ Y) [Mono f] (S T:Subobject X):
  dist (S.push f) (T.push f)=dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,
  dirDist_push_of_mono,dirDist_push_of_mono]
lemma dist_pull_of_epi (f:X ⟶ Y) [Epi f] (S T:Subobject Y):
  dist (S.pull f) (T.pull f)=dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,
  dirDist_pull_of_epi,dirDist_pull_of_epi]
lemma lipschitzWith_push (f:X ⟶ Y):LipschitzWith 1 (Subobject.push f):=
 .of_dist_le_mul fun S T => by simpa using dist_push_le f S T
lemma lipschitzWith_pull (f:X ⟶ Y):LipschitzWith 1 (Subobject.pull f):=
 .of_dist_le_mul fun S T => by simpa using dist_pull_le f S T
lemma continuous_push (f:X ⟶ Y):Continuous (Subobject.push f):=
 (lipschitzWith_push f).continuous
lemma continuous_pull (f:X ⟶ Y):Continuous (Subobject.pull f):=
 (lipschitzWith_pull f).continuous
lemma dist_push_mixed_le (f g:X ⟶ Y) (S T:Subobject X):
  dist (S.push f) (T.push g)≤2*rk (f-g)+dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,two_mul, add_add_add_comm (rk _)]

 exact add_le_add (dirDist_push_mixed_le ..)
  (by rw [rk_sub_comm]; exact dirDist_push_mixed_le ..)
lemma dist_pull_mixed_le (f g:X ⟶ Y) (S T:Subobject Y):
  dist (S.pull f) (T.pull g)≤2*rk (f-g)+dist S T:=by
 rw [dist_eq_dirDist_add,dist_eq_dirDist_add,two_mul, add_add_add_comm (rk _)]

 exact add_le_add (dirDist_pull_mixed_le ..)
  (by rw [rk_sub_comm]; exact dirDist_pull_mixed_le ..)
lemma dist_imageSubobject_le (f g:X ⟶ Y):
  dist (imageSubobject f) (imageSubobject g)≤2*rk (f-g):=by
 simpa only [Subobject.push_top,dist_self,add_zero] using dist_push_mixed_le f g ⊤ ⊤
lemma dist_kernelSubobject_le (f g:X ⟶ Y):
  dist (kernelSubobject f) (kernelSubobject g)≤2*rk (f-g):=by
 simpa only [Subobject.pull_bot,dist_self,add_zero] using dist_pull_mixed_le f g ⊥ ⊥
variable [Length.Complete C] {ι:Type*} [Nonempty ι]
lemma pull_iSup_directed (f:X ⟶ Y) {S:ι → Subobject Y} (h:Directed (· ≤ ·) S):
  Subobject.pull f (⨆ i,S i) = ⨆ i,(S i).pull f:=
 map_iSup_directed (fun _ _ k => Subobject.pull_mono f k) (continuous_pull f) h
end CurveBSD.BSD.SharedCat
end
section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {X Y:C}
def graphIncl (f:X ⟶ Y):X ⟶ X ⊞ Y:=biprod.lift (𝟙 X) f
def graphProj (f:X ⟶ Y):X ⊞ Y ⟶ Y:=biprod.snd-biprod.fst ≫ f
@[simp] theorem graphIncl_fst (f:X ⟶ Y):
  graphIncl f ≫ biprod.fst=𝟙 X:=biprod.lift_fst ..
@[simp] lemma graphIncl_fst_assoc (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  graphIncl f ≫ biprod.fst ≫ BXw=BXw:=by
 apply BX.Follow.cancel
 apply graphIncl_fst <;> assumption
@[simp] theorem graphIncl_snd (f:X ⟶ Y):
  graphIncl f ≫ biprod.snd=f:=biprod.lift_snd ..
@[simp] lemma graphIncl_snd_assoc (f:X ⟶ Y)
  {BXZ} (BXw:_ ⟶ BXZ):
  graphIncl f ≫ biprod.snd ≫ BXw=f ≫ BXw:=by
 apply BX.Follow.one
 apply graphIncl_snd <;> assumption
instance (f:X ⟶ Y):Mono (graphIncl f):=mono_of_mono_fac (graphIncl_fst f)
def graphSub (f:X ⟶ Y):Subobject (X ⊞ Y):=Subobject.mk (graphIncl f)
lemma graphIncl_graphProj (f g:X ⟶ Y):
  graphIncl f ≫ graphProj g=f-g:=by simp [graphProj,Preadditive.comp_sub]
lemma graphSub_eq_image (f:X ⟶ Y):graphSub f=imageSubobject (graphIncl f):=
 (imageSubobject_mono _).symm
lemma graphSub_eq_kernel (f:X ⟶ Y):graphSub f=kernelSubobject (graphProj f):=by
 apply le_antisymm
 · rw [graphSub_eq_image,Subobject.image_le_kernel_iff,graphIncl_graphProj,sub_self]
 · apply Subobject.mk_le_mk_of_comm (kernel.ι (graphProj f) ≫ biprod.fst)
   have h:kernel.ι (graphProj f) ≫ (biprod.snd-biprod.fst ≫ f)=0:=
    kernel.condition (graphProj f)
   rw [Preadditive.comp_sub,sub_eq_zero] at h
   apply biprod.hom_ext
   · simp
   · simpa using h.symm
instance (f:X ⟶ Y):IsIso ((graphSub f).arrow ≫ biprod.fst):=by
 rw [graphSub, ← Subobject.underlyingIso_hom_comp_eq_mk,Category.assoc,graphIncl_fst]
 infer_instance
lemma mem_range_graphSub (S:Subobject (X ⊞ Y)):
  S∈Set.range graphSub ↔ IsIso (S.arrow ≫ biprod.fst):=by
 constructor
 · rintro ⟨f,rfl⟩
   infer_instance
 intro h
 let i:=asIso (S.arrow ≫ biprod.fst)
 refine ⟨i.inv ≫ S.arrow ≫ biprod.snd,Eq.symm ?_⟩
 refine Subobject.eq_mk_of_comm _ i ?_
 apply biprod.hom_ext
 · rw [Category.assoc,graphIncl_fst,Category.comp_id]
   rfl
 · rw [Category.assoc,graphIncl_snd,i.hom_inv_id_assoc]
lemma mono_arrow_comp_iff (S:Subobject X) (f:X ⟶ Y):
  Mono (S.arrow ≫ f) ↔ S⊓kernelSubobject f=⊥:=by
 rw [← Subobject.kernel_eq_bot_iff, ← (Subobject.push_injective S.arrow).eq_iff,
  Subobject.push_bot,Subobject.kernel_comp,Subobject.push_pull,
  ← Subobject.push_top,Subobject.push_arrow_top]
lemma epi_arrow_comp_iff (S:Subobject X) (f:X ⟶ Y):
  Epi (S.arrow ≫ f) ↔ S.push f=⊤:=
 Subobject.image_eq_top_iff.symm
lemma isIso_arrow_comp_iff (S:Subobject X) (f:X ⟶ Y):
  IsIso (S.arrow ≫ f) ↔ S⊓kernelSubobject f=⊥∧S.push f=⊤:=by
 rw [← mono_arrow_comp_iff, ← epi_arrow_comp_iff]
 exact ⟨fun _ => ⟨inferInstance,inferInstance⟩,fun ⟨_,_⟩ => isIso_of_mono_of_epi _⟩
lemma range_graphSub:
  Set.range graphSub={S:Subobject (X ⊞ Y) |
   S⊓kernelSubobject biprod.fst=⊥∧S.push biprod.fst=⊤}:=by
 ext S
 rw [mem_range_graphSub,isIso_arrow_comp_iff,Set.mem_ofPred_eq]
namespace Len
variable {M:Type*} [AddCommMonoid M] [PartialOrder M]
variable (L:Len C M)
lemma defect_graphSub (f g:X ⟶ Y):
  L.defect (graphSub f) (graphSub g)=L.rk (f-g):=by
 rw [graphSub_eq_image f,graphSub_eq_kernel g, ← L.rk_comp_eq_defect,graphIncl_graphProj]
end Len
end CurveBSD.BSD.SharedCat
end
end
section
section
noncomputable section
universe v u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory CategoryTheory Limits Filter Topology
open scoped NNReal
variable {C:Type u} [Category.{v} C] [Abelian C] [Length C]
variable {X Y Z:C}
namespace RankMetric
scoped instance:NormedAddCommGroup (X ⟶ Y) where
 norm:=rk
 dist f g:=rk (f-g)
 dist_self f:=by simp
 dist_comm:=rk_sub_comm
 dist_triangle:=rk_sub_triangle
 eq_of_dist_eq_zero h:=sub_eq_zero.mp ((rk_eq_zero _).mp h)
 dist_eq f g:=by rw [add_comm, ← sub_eq_add_neg,rk_sub_comm]
scoped instance:NormedAddCommGroup (End X):=
 NormedAddCommGroup.induced _ _ (End.addEquiv (X:=X)) End.addEquiv.injective
def endAsHom:End X ≃ᵢ (X ⟶ X) where
 toEquiv:=End.homEquiv
 isometry_toFun:=Isometry.of_dist_eq (fun _ _ => rfl)
end RankMetric
open scoped RankMetric
lemma dist_eq_rk (f g:X ⟶ Y):dist f g=rk (f-g):=rfl
namespace RankMetric
lemma lipschitzWith_pre (f:X ⟶ Y):LipschitzWith 1 (fun g:Y ⟶ Z => f ≫ g):=
 .of_dist_le_mul fun g g' => by
  rw [dist_eq_rk,dist_eq_rk,NNReal.coe_one,one_mul, ← Preadditive.comp_sub]
  exact rk_comp_le_right ..
lemma lipschitzWith_post (g:Y ⟶ Z):LipschitzWith 1 (fun f:X ⟶ Y => f ≫ g):=
 .of_dist_le_mul fun f f' => by
  rw [dist_eq_rk,dist_eq_rk,NNReal.coe_one,one_mul, ← Preadditive.sub_comp]
  exact rk_comp_le_left ..
lemma lipschitzWith_comp:
  LipschitzWith (1+1) (fun p:(X ⟶ Y)×(Y ⟶ Z) => p.1 ≫ p.2):=
 LipschitzWith.uncurry lipschitzWith_post lipschitzWith_pre
lemma continuous_comp:
  Continuous (fun p:(X ⟶ Y)×(Y ⟶ Z) => p.1 ≫ p.2):=
 lipschitzWith_comp.continuous
scoped instance:IsTopologicalRing (End X) where
 continuous_add:=continuous_add
 continuous_neg:=continuous_neg
 continuous_mul:=
  let e:=endAsHom (X:=X)
  e.symm.continuous.comp ((continuous_comp (X:=X) (Y:=X) (Z:=X)).comp
   ((e.continuous.comp continuous_snd).prodMk (e.continuous.comp continuous_fst)))
lemma lipschitzWith_imageSubobject:
  LipschitzWith 2 (fun f:X ⟶ Y => imageSubobject f):=
 .of_dist_le_mul fun f g => by rw [dist_eq_rk,NNReal.coe_ofNat]; exact dist_imageSubobject_le ..
lemma lipschitzWith_kernelSubobject:
  LipschitzWith 2 (fun f:X ⟶ Y => kernelSubobject f):=
 .of_dist_le_mul fun f g => by rw [dist_eq_rk,NNReal.coe_ofNat]; exact dist_kernelSubobject_le ..
lemma continuous_imageSubobject:
  Continuous (fun f:X ⟶ Y => imageSubobject f):=
 lipschitzWith_imageSubobject.continuous
lemma continuous_kernelSubobject:
  Continuous (fun f:X ⟶ Y => kernelSubobject f):=
 lipschitzWith_kernelSubobject.continuous
lemma lipschitzWith_push_pair:
  LipschitzWith (2+1) (fun p:(X ⟶ Y)×Subobject X => p.2.push p.1):=
 LipschitzWith.uncurry
  (fun S => .of_dist_le_mul fun f g => by simpa [dist_eq_rk] using dist_push_mixed_le f g S S)
  lipschitzWith_push
lemma lipschitzWith_pull_pair:
  LipschitzWith (2+1) (fun p:(X ⟶ Y)×Subobject Y => p.2.pull p.1):=
 LipschitzWith.uncurry
  (fun S => .of_dist_le_mul fun f g => by simpa [dist_eq_rk] using dist_pull_mixed_le f g S S)
  lipschitzWith_pull
lemma continuous_push_pair:
  Continuous (fun p:(X ⟶ Y)×Subobject X => p.2.push p.1):=
 lipschitzWith_push_pair.continuous
lemma continuous_pull_pair:
  Continuous (fun p:(X ⟶ Y)×Subobject Y => p.2.pull p.1):=
 lipschitzWith_pull_pair.continuous
lemma continuous_imageSubobject_of
  {α:Type*} [TopologicalSpace α] {f:α → (X ⟶ Y)} (h:Continuous f):
  Continuous (fun a => imageSubobject (f a)):=
 continuous_imageSubobject.comp h
lemma continuous_kernelSubobject_of
  {α:Type*} [TopologicalSpace α] {f:α → (X ⟶ Y)} (h:Continuous f):
  Continuous (fun a => kernelSubobject (f a)):=
 continuous_kernelSubobject.comp h
end RankMetric
lemma dirDist_graphSub (f g:X ⟶ Y):
  dirDist (graphSub f) (graphSub g)=rk (f-g):=by
 rw [dirDist_eq_defect]
 exact (Length.std C).defect_graphSub f g
lemma dist_graphSub (f g:X ⟶ Y):
  dist (graphSub f) (graphSub g)=2*rk (f-g):=by
 rw [dist_eq_dirDist_add,dirDist_graphSub,dirDist_graphSub,rk_sub_comm g,two_mul]
lemma isClosed_range_graphSub:
  IsClosed (Set.range (graphSub:(X ⟶ Y) → _)):=by
 rw [range_graphSub,Set.ofPred_and]
 exact (isClosed_eq (continuous_id.inf continuous_const) continuous_const).inter
  (isClosed_eq (continuous_push _) continuous_const)
namespace RankMetric
lemma lipschitzWith_graphSub:LipschitzWith 2 (graphSub:(X ⟶ Y) → _):=
 .of_dist_le_mul fun f g => by rw [dist_graphSub,dist_eq_rk,NNReal.coe_ofNat]
lemma continuous_graphSub:Continuous (graphSub:(X ⟶ Y) → _):=
 lipschitzWith_graphSub.continuous
lemma isUniformEmbedding_graphSub:IsUniformEmbedding (graphSub:(X ⟶ Y) → _):=
 (AntilipschitzWith.of_le_mul_dist (K:=1) fun f g => by
  rw [NNReal.coe_one,one_mul,dist_eq_rk, ← dirDist_graphSub]
  exact dirDist_le_dist _ _).isUniformEmbedding lipschitzWith_graphSub.uniformContinuous
scoped instance [Length.Complete C]:CompleteSpace (X ⟶ Y):=
 isUniformEmbedding_graphSub.isUniformInducing.completeSpace isClosed_range_graphSub.isComplete
scoped instance [Length.Complete C]:CompleteSpace (End X):=
 (endAsHom (X:=X)).completeSpace
end RankMetric
end CurveBSD.BSD.SharedCat
end
end
end
noncomputable section
section
open Representation
namespace CurveBSD
open scoped RepNotation ComplexConjugate
open Representation Representation
namespace BSD.Common.ArtinRep
variable (K F:Type) [Field K] [NumberField K] [Field F] [NumberField F]
section Extension
variable [Algebra K F]
noncomputable local instance projection563L30p1:BsdAux.TypeOf (@restrict_finiteIndex) := @restrict_finiteIndex
variable {K F}
lemma coindWith_equiv (A:ArtinRep F) (i j:AlgebraicClosure K →ₐ[K] AlgebraicClosure F):
  Nonempty ((Representation.Equiv ((A.coindWith i).ρ) ((A.coindWith j).ρ))):=by
 obtain ⟨σ,hσ⟩:=exists_gal_precomp i j
 refine ⟨coindConj _ _ _ σ (fun τ => ?_)⟩
 change GalAbs.restrict i τ*σ=σ*GalAbs.restrict j τ
 rw [GalAbs.restrict_conj j i σ hσ]
 simp
lemma character_coind_with (A:ArtinRep F) (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure F):
  (A.coind K).character=induceCharacter (GalAbs.restrict i).toMonoidHom A.character:=
 (char_iso (A.coindWith_equiv _ i).some).trans
  (character_coind _ _ (GalAbs.restrict_injective i))
variable (K)
lemma Combo.coind_aux {A:ArtinRep F} {ι:Type} [Fintype ι] {B:ι → ArtinRep F} {c:ι → ℤ}
  (h:Combo A B c):
  Combo (A.coind K) (fun i => (B i).coind K) c:=by
 have he:A.character = ∑ i,(c i:ℂ)•(B i).character:=by
  ext x; simpa using h x
 intro g
 simp [character_coind_with _ (GalAbs.lift K F),he]
variable [IsGalois K F]
omit [NumberField K] [NumberField F] in
lemma range_restrict_eq_ker (i:AlgebraicClosure K →ₐ[K] AlgebraicClosure F)
  (j:F →ₐ[K] AlgebraicClosure K):
  (GalAbs.restrict i).range=(GalAbs.quotient j).ker:=by
 rw [GalAbs.quotient_ker_eq j (GalAbs.embedding i)]
 ext σ
 rw [GalAbs.mem_range_restrict,GalAbs.mem_quotient_ker]
variable (F)
lemma character_coind_triv_galois (j:F →ₐ[K] AlgebraicClosure K) (g:GalAbs K)
  [Decidable (GalAbs.quotient j g=1)]:
  ((triv F).coind K).character g =
   if GalAbs.quotient j g=1 then (Module.finrank K F:ℂ) else 0:=by
 classical
 let i:=GalAbs.lift K F
 have:(GalAbs.restrict i).toMonoidHom.range.Normal:=by
  rw [range_restrict_eq_ker _ i j]
  infer_instance
 rw [character_coind_with (triv F) i,
  show (triv F).character=1 from funext character_triv,induceCharacter_one_normal,
  GalAbs.index_range_restrict i,range_restrict_eq_ker _ i j]
 simp
lemma regular_aux:
  Combo ((triv F).coind K)
   (fun r:Irr Gal(F/K) => r.artin) (fun r => (r.d:ℤ)):=by
 classical
 intro g
 let j:F →ₐ[K] AlgebraicClosure K:=IsAlgClosed.lift
 rw [character_coind_triv_galois _ _ j]
 simp [Irr.character_artin _ j,Irr.sum_d_mul_char, ← IsGalois.card_aut_eq_finrank]
end Extension
lemma coind_self_equiv (A:ArtinRep K):Nonempty ((Representation.Equiv ((A.coind K).ρ) A.ρ)):=by
 let i:AlgebraicClosure K →ₐ[K] AlgebraicClosure K := .id K _
 obtain ⟨e⟩:=A.coindWith_equiv (GalAbs.lift K K) i
 refine ⟨e.trans ?_⟩
 change (Representation.Equiv (Representation.coind (GalAbs.restrict i).toMonoidHom A.ρ) A.ρ)
 have he:(GalAbs.restrict i).toMonoidHom=MonoidHom.id _:=
  MonoidHom.ext fun σ => AlgEquiv.ext fun x => GalAbs.restrict_apply i σ x
 rw [he]
 exact coindId _
variable {L:Type} [Field L] [NumberField L] [Algebra K F] [Algebra F L]
  [Algebra K L] [IsScalarTower K F L]
lemma coind_coind_equiv (A:ArtinRep L):
  Nonempty ((Representation.Equiv (((A.coind F).coind K).ρ) ((A.coind K).ρ))):=by
 let i:=GalAbs.lift K F
 let j:=GalAbs.lift F L
 let k:=(j.restrictScalars K).comp i
 have he:(GalAbs.restrict i).toMonoidHom.comp (GalAbs.restrict j).toMonoidHom =
   (GalAbs.restrict k).toMonoidHom:=by
  refine MonoidHom.ext fun σ => AlgEquiv.ext fun x => k.injective ?_
  change j (i (GalAbs.restrict i (GalAbs.restrict j σ) x)) =
   k (GalAbs.restrict k σ x)
  rw [GalAbs.restrict_apply,GalAbs.restrict_apply,GalAbs.restrict_apply]
  rfl
 refine ⟨(coindTrans _ _ _).trans ?_⟩
 rw [he]
 exact (A.coindWith_equiv k _).some
lemma character_coind_coind (A:ArtinRep L):
  ((A.coind F).coind K).character=(A.coind K).character:=
 char_iso (A.coind_coind_equiv K F).some
end BSD.Common.ArtinRep
end CurveBSD
end
namespace CurveBSD
open Module
namespace BSD.Common.ArtinRep
variable {F:Type} [Field F] (A:ArtinRep F)
abbrev imageOrder:ℕ:=Nat.card A.Image
lemma imageOrder_pos [CharZero F]:0<A.imageOrder:=
 letI:=A.finite_image
 Nat.card_pos
lemma pow_imageOrder [CharZero F] (g:GalAbs F):A.ρ g^A.imageOrder=1:=by
 change A.faithful (g:A.Image)^_=_
 rw [← map_pow,imageOrder,pow_card_eq_one',map_one]
variable (h:A.dim=1)
include h
lemma trace_smul_one (c:ℂ):
  LinearMap.trace ℂ A (c•1)=c:=by
 simp [LinearMap.trace_one,show finrank ℂ A=1 from h]
lemma action (g:GalAbs F):
  A.ρ g=A.character g•1:=by
 have:Nontrivial A:=Module.nontrivial_of_finrank_pos (h.symm ▸ Nat.zero_lt_one)
 have hd:finrank ℂ (Module.End ℂ A)=1:=by
  simp [Module.End,Module.finrank_linearMap,show finrank ℂ A=1 from h]
 obtain ⟨c,hc⟩:=(finrank_eq_one_iff_of_nonzero' 1 one_ne_zero).mp hd (A.ρ g)
 change _=LinearMap.trace ℂ A (A.ρ g)•1
 rw [← hc,trace_smul_one _ h]
lemma character_mul (g g':GalAbs F):
  A.character (g*g')=A.character g*A.character g':=by
 change LinearMap.trace ℂ A (A.ρ _)=_
 rw [map_mul,action _ h,action _ h,smul_mul_smul_comm,one_mul,trace_smul_one _ h]
def linearCharacter:GalAbs F →* ℂ where
 toFun:=A.character
 map_mul':=character_mul A h
 map_one':=by simp [h]
lemma character_eq_one_iff (g:GalAbs F):
  A.character g=1 ↔ g∈A.ρ.ker:=by
 change _ ↔ A.ρ g=1
 constructor
 · intro hg
   rw [action _ h,hg,one_smul]
 · intro hg
   change LinearMap.trace ℂ A _=_
   rw [hg, ← one_smul ℂ (1:Module.End ℂ A),trace_smul_one _ h]
lemma commute (g g':GalAbs F):Commute (A.ρ g) (A.ρ g'):=by
 rw [action _ h]
 exact (Commute.one_left _).smul_left _
def power (n:ℕ):ArtinRep F where
 carrier:=A
 ρ:={
  toFun:=fun g => A.ρ g^n
  map_one':=by simp
  map_mul':=fun g g' => by rw [map_mul,(A.commute h g g').mul_pow]
 }
 openKer:=Subgroup.isOpen_mono (by
  intro g hg
  change A.ρ g^n=1
  rw [show A.ρ g=1 from hg,one_pow]) A.openKer
@[simp] lemma dim_power (n:ℕ):(A.power h n).dim=1:=h
@[simp] lemma power_one:A.power h 1=A:=by
 rcases A with ⟨⟨V,ρ⟩,hk⟩
 dsimp [power]
 congr
@[simp] lemma character_power (n:ℕ) (g:GalAbs F):
  (A.power h n).character g=A.character g^n:=by
 change LinearMap.trace ℂ A (A.ρ g^n)=_
 rw [action _ h,smul_pow,one_pow,trace_smul_one _ h]
lemma character_pow_imageOrder [CharZero F] (g:GalAbs F):
  A.character g^A.imageOrder=1:=by
 change A.linearCharacter h g^_=_
 rw [← map_pow]
 apply (character_eq_one_iff _ h _).mpr
 change A.ρ _=1
 rw [map_pow,pow_imageOrder]
lemma sum_power_character [CharZero F] (g:GalAbs F) [Decidable (g∈A.ρ.ker)]:
  ∑ i:Fin A.imageOrder,(A.power h (i.val+1)).character g =
   if g∈A.ρ.ker then (A.imageOrder:ℂ) else 0:=by
 simp_rw [character_power]
 split
 · rename_i hg
   simp [(A.character_eq_one_iff h g).mpr hg]
 · rename_i hg
   have he:=geom_sum_mul (A.character g) A.imageOrder
   rw [character_pow_imageOrder A h g,sub_self,mul_eq_zero] at he
   have hn:=sub_ne_zero.mpr ((A.character_eq_one_iff h g).not.mpr hg)
   simp_rw [pow_succ]
   rw [← Finset.sum_mul,Fin.sum_univ_eq_sum_range (fun i => A.character g^i),
    he.resolve_right hn,zero_mul]
variable [NumberField F]
lemma power_combo:
  ∃ (E:Type) (_:Field E) (_:NumberField E) (_:Places E),
   Combo ((triv E).coind ℚ)
    (fun i:Fin A.imageOrder => (A.power h (i.val+1)).coind ℚ) (fun _ => 1):=by
 classical
 obtain ⟨E,hE⟩:=GalAbs.exists_quotient_ker_eq A.ρ.ker A.openKer
 let:NumberField E:=NumberField.of_module_finite F E
 have hd:Module.finrank F E=A.imageOrder:=by
  rw [← IsGalois.card_aut_eq_finrank]
  unfold imageOrder Image
  rw [← hE]
  exact Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective
   (GalAbs.quotient E.val).toMonoidHom (GalAbs.quotient_surjective E.val)).symm.toEquiv
 have hc:Combo ((triv E).coind F)
   (fun i:Fin A.imageOrder => A.power h (i.val+1)) (fun _ => 1):=by
  intro g
  have hg:GalAbs.quotient E.val g=1 ↔ g∈A.ρ.ker:=by rw [← hE]; rfl
  rw [character_coind_triv_galois F E E.val,hd]
  simp only [Int.cast_one,one_mul,hg]
  exact (A.sum_power_character h g).symm
 refine ⟨E,inferInstance,inferInstance,Places.canonical E,fun g => ?_⟩
 rw [← character_coind_coind ℚ F (triv E)]
 exact hc.coind_aux ℚ g
lemma cyclic_aux:
  ∃ (E:Type) (_:Field E) (_:NumberField E) (_:Places E)
   (n:ℕ) (B:Fin n → ArtinRep F),
   (∀ i,(B i).dim=1)∧(∃ i,B i=A) ∧
   Combo ((triv E).coind ℚ) (fun i => (B i).coind ℚ) (fun _ => 1):=by
 obtain ⟨E,_,_,_,hc⟩:=A.power_combo h
 exact ⟨E,inferInstance,inferInstance,inferInstance,A.imageOrder,
  fun i => A.power h (i.val+1),fun _ => h,
  ⟨⟨0,A.imageOrder_pos⟩,A.power_one h⟩,hc⟩
end BSD.Common.ArtinRep
end CurveBSD
section
open CurveBSD
namespace CurveBSD
open CurveBSD
open scoped RepNotation
namespace BSD.Common
variable (K:Type) [Field K] [NumberField K]
 {F:Type} [Field F] [NumberField F] [Algebra K F]
 {L:Type} [Field L] [NumberField L] [Algebra F L] [Algebra K L]
 [IsScalarTower K F L]
namespace FiniteRep
abbrev galCoind (U:FiniteRep ℂ Gal(L/F)):FiniteRep ℂ Gal(L/K):=
 of (Representation.coind (AlgEquiv.restrictScalarsHom K) U.ρ)
omit [NumberField F] in
lemma character_galCoind (U:FiniteRep ℂ Gal(L/F)):
  (U.galCoind K).character =
   Representation.induceCharacter (AlgEquiv.restrictScalarsHom K) U.character:=
 Representation.character_coind _ _ (AlgEquiv.restrictScalars_injective K)
variable [IsGalois K L] [IsGalois F L]
lemma character_artin_galCoind (U:FiniteRep ℂ Gal(L/F)):
  (U.galCoind K).artin.character=(U.artin.coind K).character:=by
 let i:=GalAbs.lift K F
 let a:L →ₐ[F] AlgebraicClosure F:=IsAlgClosed.lift
 let b:=(GalAbs.liftEquiv i).symm.toAlgHom.comp (a.restrictScalars K)
 have h (x:L):i (b x)=a x:=(GalAbs.liftEquiv i).apply_symm_apply _
 funext g
 rw [character_artin _ b]
 change ((U.galCoind K).ρ.pull (GalAbs.quotient b).toMonoidHom).character g=_
 refine congrFun (Representation.char_iso (Representation.coindSquare
  (AlgEquiv.restrictScalarsHom K) U.ρ (GalAbs.quotient a).toMonoidHom _
  (GalAbs.restrict i).toMonoidHom ?_ (GalAbs.quotient_surjective b)
  (AlgEquiv.restrictScalars_injective K) ?_)) g
 · intro τ
   ext x
   apply b.injective
   change b (GalAbs.quotient a τ x)=b (GalAbs.quotient b (GalAbs.restrict i τ) x)
   apply (show Function.Injective i from i.injective)
   rw [h,GalAbs.quotient_apply,GalAbs.quotient_apply,GalAbs.restrict_apply,h]
 · rintro σ ⟨τ,(ht:τ.restrictScalars K=GalAbs.quotient b σ)⟩
   refine (GalAbs.mem_range_restrict i σ).mpr (fun x ↦ ?_)
   rw [show GalAbs.embedding i x=b (algebraMap F L x) by
     apply (show Function.Injective i from i.injective); rw [h,a.commutes,GalAbs.embedding_commutes], ← GalAbs.quotient_apply, ← ht]
   exact congrArg b (τ.commutes x)
lemma dim_galCoind (U:FiniteRep ℂ Gal(L/F)):
  (U.galCoind K).dim=Module.finrank K F*U.dim:=by
 have h:=congrFun (U.character_artin_galCoind K) 1
 rw [ArtinRep.character_one,ArtinRep.character_one,ArtinRep.dim_coind] at h
 exact Nat.cast_injective h
lemma index_gal:
  (AlgEquiv.restrictScalarsHom K:Gal(L/F) →* Gal(L/K)).range.index =
   Module.finrank K F:=by
 let φ:Gal(L/F) →* Gal(L/K):=AlgEquiv.restrictScalarsHom K
 have he:Nat.card φ.range=Module.finrank F L:=
  (Nat.card_congr (MonoidHom.ofInjective (f:=φ)
   (AlgEquiv.restrictScalars_injective K)).symm.toEquiv).trans
   (IsGalois.card_aut_eq_finrank F L)
 change φ.range.index=_
 apply mul_right_cancel₀ (Nat.card_pos (α:=φ.range)).ne'
 rw [Subgroup.index_mul_card,he,Module.finrank_mul_finrank,IsGalois.card_aut_eq_finrank]
end FiniteRep
namespace ArtinRep
private lemma inflate_larger {E M:Type} [Field E] [NumberField E]
  [Field M] [NumberField M] [Algebra F E] [Algebra F M]
  [IsGalois F E] [IsGalois F M]
  (U:FiniteRep ℂ Gal(E/F)) (i:E →ₐ[F] M):
  ∃ V:FiniteRep ℂ Gal(M/F),U.artin=V.artin:=by
 let j:M →ₐ[F] AlgebraicClosure F:=IsAlgClosed.lift
 have h:(GalAbs.quotient j).ker≤U.artin.ρ.ker:=by
  intro g hg
  have he:g∈(GalAbs.quotient (j.comp i)).ker:=
   (GalAbs.mem_quotient_ker ..).mpr (fun x ↦ (GalAbs.mem_quotient_ker ..).mp hg (i x))
  rw [GalAbs.quotient_ker_eq _ IsAlgClosed.lift] at he
  exact (congrArg U.ρ (show GalAbs.quotient _ g=1 from he)).trans (map_one _)
 obtain ⟨ρ,hρ⟩:=exists_factor_of_surjective (GalAbs.quotient j).toMonoidHom
  (GalAbs.quotient_surjective j) U.artin.ρ h
 refine ⟨FiniteRep.of ρ, ?_⟩
 apply ArtinRep.mk.injEq .. |>.mpr
 exact congrArg FiniteRep.of hρ
omit [NumberField F] in
private lemma bigger (M:Type) [Field M] [NumberField M]
  [Algebra K M] [Algebra F M] [IsScalarTower K F M]:
  ∃ (E:Type) (_:Field E) (_:NumberField E)
   (_:Algebra K E) (_:Algebra F E)
   (_:IsScalarTower K F E) (_:IsGalois K E),
   Nonempty (M →ₐ[F] E):=by
 let E:=IntermediateField.normalClosure K M (AlgebraicClosure M)
 let:=NumberField.of_module_finite K E
 let:Algebra F E:=Algebra.compHom E (algebraMap F M)
 have:IsScalarTower F M E := .of_algebraMap_eq fun _ ↦ rfl
 have:IsScalarTower K F E := .of_algebraMap_eq fun x ↦ by
  rw [IsScalarTower.algebraMap_apply F M E, ← IsScalarTower.algebraMap_apply K F M,
   ← IsScalarTower.algebraMap_apply K M E]
 exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,⟨⟩,
  ⟨IsScalarTower.toAlgHom F M E⟩⟩
lemma exists_artin_over (A:ArtinRep F):
  ∃ (E:Type) (_:Field E) (_:NumberField E)
   (_:Algebra K E) (_:Algebra F E)
   (_:IsScalarTower K F E) (_:IsGalois K E) (_:IsGalois F E)
   (U:FiniteRep ℂ Gal(E/F)),A=U.artin:=by
 obtain ⟨M,V,rfl⟩:=A.exists_artin
 let:=NumberField.of_module_finite F M
 obtain ⟨E,_,_,_,_,_,_,⟨i⟩⟩:=bigger K (F:=F) M
 have:IsGalois F E:=IsGalois.tower_top_of_isGalois K F E
 exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
  inferInstance,inferInstance,inflate_larger V i⟩
end ArtinRep
end BSD.Common
end CurveBSD
end
section
open Representation
namespace CurveBSD.BSD.Common.ArtinRep
private def spanMonomial:AddSubgroup (GalAbs ℚ → ℂ) :=
 { carrier:={f | ∃ (I:Type) (_:Fintype I) (B:I → ArtinTerm) (c:I → ℤ),
    (∀ i,(B i).A.dim=1) ∧
    ∀ g,f g = ∑ i,(c i:ℂ)*((B i).A.coind ℚ).character g}
 , zero_mem':=by
    exact ⟨Empty,inferInstance,Empty.elim,0,fun i ↦ i.elim,by simp⟩
 , add_mem':=by
    rintro f f' ⟨I,_,B,c,hd,h⟩ ⟨I',_,B',c',hd',h'⟩
    refine ⟨I⊕I',inferInstance,Sum.elim B B',Sum.elim c c', ?_, ?_⟩
    · rintro (i|i)
      · exact hd i
      · exact hd' i
    · simp [Fintype.sum_sum_type,h,h']
      intro g
      rfl
 , neg_mem':=by
    rintro f ⟨I,_,B,c,hd,h⟩
    exact ⟨I,inferInstance,B,-c,hd,by simp [h]⟩ }
private lemma single_mem (B:ArtinTerm) (h:B.A.dim=1):
  (B.A.coind ℚ).character∈spanMonomial:=
 ⟨Unit,inferInstance,fun _ ↦ B,fun _ ↦ 1,fun _ ↦ h,by simp⟩
open Representation Representation IntermediateField
private lemma one_mem {E:Type} [Field E] [NumberField E] [Places E] [a:Algebra ℚ E]
  (V:ArtinRep E) (h:V.dim=1):
  (V.coind ℚ).character∈spanMonomial:=by
 have he:a=DivisionRing.toRatAlgebra:=Subsingleton.elim ..
 subst a
 exact single_mem { K:=E,A:=V } h
variable {L:Type} [Field L] [NumberField L] [Algebra ℚ L] [IsGalois ℚ L]
private lemma monomial_mem {J:Type} [Group J] [Finite J]
  (ψ:J →* Gal(L/ℚ)) (hψ:Function.Injective ψ)
  (U:FiniteRep ℂ J) (hd:U.dim=1):
  (FiniteRep.of (Representation.coind ψ U.ρ)).artin.character∈spanMonomial:=by
 let E:=fixedField ψ.range
 have h:E.fixingSubgroup=ψ.range:=fixingSubgroup_fixedField _
 have:IsGalois E L := .tower_top_of_isGalois ℚ E L
 let f:E.fixingSubgroup ≃* J:=
  (MulEquiv.subgroupCongr h).trans (MonoidHom.ofInjective hψ).symm
 let e:=E.fixingSubgroupEquiv.symm.trans f
 let φ:=(AlgEquiv.restrictScalarsHom ℚ:Gal(L/E) →* Gal(L/ℚ))
 have he (τ:Gal(L/E)):ψ (e τ)=φ τ:=
  congrArg Subtype.val ((MonoidHom.ofInjective hψ).apply_symm_apply
   (MulEquiv.subgroupCongr h (E.fixingSubgroupEquiv.symm τ)))
 let V:=U.pull e.toMonoidHom
 have hr:ψ.range.comap (MonoidHom.id _)≤φ.range:=by
  rintro σ ⟨j,hj⟩
  obtain ⟨τ,rfl⟩:=e.surjective j
  exact ⟨τ,(he τ).symm.trans hj⟩
 have hc:(Representation.coind ψ U.ρ).character=(V.galCoind ℚ).character:=
  char_iso (coindSquare ψ U.ρ e.toMonoidHom (MonoidHom.id _) φ he
   Function.surjective_id hψ hr)
 have heq:(FiniteRep.of (Representation.coind ψ U.ρ)).artin.character =
   (V.galCoind ℚ).artin.character:=
  funext fun g ↦ congrFun hc _
 rw [heq,FiniteRep.character_artin_galCoind]
 exact one_mem V.artin hd
private lemma mem (V:FiniteRep ℂ Gal(L/ℚ)):V.artin.character∈spanMonomial:=by
 let D:(Gal(L/ℚ) → ℂ) →+ (GalAbs ℚ → ℂ):=
  { toFun:=fun f ↦ f∘GalAbs.quotient IsAlgClosed.lift
    map_zero':=rfl
    map_add':=fun _ _ ↦ rfl }
 exact Brauer.mem (spanMonomial.comap D) (fun _ _ _ ↦ monomial_mem) V
lemma brauer_aux (A:ArtinRep ℚ):
  ∃ (n:ℕ) (B:Fin n → ArtinTerm) (c:Fin n → ℤ),(∀ i,(B i).A.dim=1) ∧
   Combo A (fun i => (B i).A.coind ℚ) c:=by
 have hm:A.character∈spanMonomial:=by
  obtain ⟨L,U,rfl⟩:=A.exists_artin
  let:=NumberField.of_module_finite ℚ L
  exact mem U
 obtain ⟨I,_,B,c,hd,h⟩:=hm
 let e:=(Fintype.equivFin I).symm
 exact ⟨_,B∘e,c∘e,fun _ ↦ hd _,fun g ↦ (h g).trans
  (Fintype.sum_equiv e _ _ (fun _ ↦ rfl)).symm⟩
end CurveBSD.BSD.Common.ArtinRep
end
section
open Filter
namespace CurveBSD.BSD.P1.Zeta
open Common ArtinRep Complex Filter
open scoped Topology
variable {s:ℂ}
private lemma analytic (w:ℂ):
  AnalyticAt ℂ (fun z => z*(z-1)*completedRiemannZeta₀ z+1) w:=
 ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
  (differentiable_completedZeta₀.analyticAt w)).add analyticAt_const
def Z:MFunc:=
 .ofEntire (fun w => w*(w-1)*completedRiemannZeta₀ w+1)
  analytic
  ⟨0,by simp⟩
lemma Z_eq (h0:s≠0) (h1:s≠1):
  Z s=s*(s-1)*completedRiemannZeta s:=by
 change _*completedRiemannZeta₀ _+_=_
 rw [completedRiemannZeta_eq]
 have:=sub_ne_zero.mpr (Ne.symm h1)
 field_simp
 ring
lemma xi_triv:xi (triv ℚ)=Z:=by
 apply MFunc.continuation_eq
 intro w hw
 have hL:(triv ℚ).euler.L w=riemannZeta w:=by
  simp_rw [Euler.L,triv_D]
  exact riemannZeta_eulerProduct_tprod hw
 have h0:=ne_zero_of_one_lt_re hw
 have h1:w≠1:=by rintro rfl; simp at hw
 rw [Z_eq h0 h1]
 simp [raw,Y,arch,hL,riemannZeta_def_of_ne_zero h0]
 have:=Gammaℝ_ne_zero_of_re_pos (zero_lt_one.trans hw)
 field_simp
private def term (n:ℕ) (s:ℂ):=((↑((n:ℝ)+1):ℂ))^(-s)
private def pair (n:ℕ) (s:ℂ):=term (2*n) s-term (2*n+1) s
private def eta (s:ℂ) := ∑' n,pair n s
private lemma pair_bound (n:ℕ) {σ M:ℝ} (hσ:0<σ) (hs:σ<s.re) (hM : ‖s‖ < M):
  ‖pair n s‖ ≤ M*((n:ℝ)+1)^(-σ-1):=by
 let U:=Set.Ici ((n:ℝ)+1)
 let f:=fun x:ℝ => (x:ℂ)^(-s)
 have d (x:ℝ) (hx:(n:ℝ)+1≤x):HasDerivAt f (-s*(x:ℂ)^(-s-1)) x:=by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  simpa using ((hasDerivAt_id' (x:ℂ)).cpow_const (c := -s) (.inl hx0)).comp_ofReal
 have b (x:ℝ) (hx:(n:ℝ)+1≤x) : ‖deriv f x‖ ≤ M*((n:ℝ)+1)^(-σ-1):=by
  have hx0:0<x:=lt_of_lt_of_le (by positivity) hx
  rw [(d x hx).deriv,norm_mul,norm_neg,norm_cpow_eq_rpow_re_of_pos hx0,sub_re,neg_re,one_re]
  refine mul_le_mul hM.le ?_ (by positivity) ((norm_nonneg _).trans hM.le)
  exact (Real.rpow_le_rpow_of_nonpos (by positivity) hx (show -s.re-1≤0 by linarith)).trans
   (Real.rpow_le_rpow_of_exponent_le (by simp) (by linarith))
 have hn:=n.cast_nonneg (α:=ℝ)
 have hx:(((2*n:ℕ)+1:ℕ):ℝ)+1∈U:=by dsimp [U]; simp; linarith
 have hy:((2*n:ℕ):ℝ)+1∈U:=by dsimp [U]; simp; linarith
 have h:=(convex_Ici _).norm_image_sub_le_of_norm_deriv_le
  (fun x hx => (d x hx).differentiableAt) b hx hy
 rwa [show ((2*n:ℕ):ℝ)+1-(((2*n+1:ℕ):ℝ)+1) = -1 by push_cast; ring,norm_neg,norm_one,mul_one] at h
private lemma eta_good (hs:0<s.re):
  HasSum (fun n => pair n s) (eta s)∧AnalyticAt ℂ eta s:=by
 obtain ⟨σ,hσ,hs⟩:=exists_between hs
 obtain ⟨M,hM⟩:=exists_gt ‖s‖
 let U:={w:ℂ | σ<w.re ∧ ‖w‖ < M}
 have hu:IsOpen U:=
  (isOpen_lt continuous_const continuous_re).inter (isOpen_lt continuous_norm continuous_const)
 have hb:Summable (fun n:ℕ => M*((n:ℝ)+1)^(-σ-1)):=by
  have h:Summable (fun n:ℕ => (n:ℝ)^(-σ-1)):=Real.summable_nat_rpow.mpr (by linarith)
  simpa using ((summable_nat_add_iff 1).mpr h).mul_left M
 refine ⟨(hb.of_norm_bounded (fun n => pair_bound n hσ hs hM)).hasSum, ?_⟩
 refine (differentiableOn_tsum_of_summable_norm hb ?_ hu
  (fun n w hw => pair_bound n hσ hw.1 hw.2)).analyticAt (hu.mem_nhds ⟨hs,hM⟩)
 intro n
 have h (m):Differentiable ℂ (term m):=by
  unfold term
  exact (differentiable_const _).cpow differentiable_id.neg fun _ => .inl (by rw [ofReal_re]; positivity)
 exact ((h _).sub (h _)).differentiableOn
private lemma eta_right (hs:1<s.re):eta s=(1-(2:ℂ)^(1-s))*riemannZeta s:=by
 have ht:HasSum (fun n => term n s) (riemannZeta s):=by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  simpa [term,cpow_neg,one_div] using
   ((summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)).hasSum
 have ho:HasSum (fun n => term (2*n+1) s) ((2:ℂ)^(-s)*riemannZeta s):=by
  refine (ht.mul_left _).congr_fun ?_
  intro n
  have h:=mul_cpow_ofReal_nonneg (a:=2) (b:=(n:ℝ)+1) (by norm_num) (by positivity) (-s)
  unfold term
  push_cast at h ⊢
  rw [← h]; ring_nf
 have he:Summable (fun n => term (2*n) s):=
  ht.summable.comp_injective (i:=fun n => 2*n) (by intro i j hij; dsimp at hij; omega)
 have h:=(HasSum.even_add_odd (f:=fun n => term n s) he.hasSum ho).unique ht
 rw [(eta_good (zero_lt_one.trans hs)).1.unique (he.hasSum.sub ho),
  sub_eq_add_neg (1:ℂ) s,cpow_add _ _ (by norm_num),cpow_one]
 linear_combination h
private lemma eta_eq (hs:0<s.re):
  s*(s-1)*eta s=Z s*(Gammaℝ s)⁻¹*(1-(2:ℂ)^(1-s)):=by
 have ha:AnalyticOnNhd ℂ (fun w:ℂ => w*(w-1)*eta w) {w | 0<w.re}:=
  fun w hw => (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul (eta_good hw).2
 have d:Differentiable ℂ (fun w:ℂ => (2:ℂ)^(1-w)):=
  (differentiable_const _).cpow ((differentiable_const _).sub differentiable_id)
   fun _ => .inl (by norm_num)
 have hb:AnalyticOnNhd ℂ
   (fun w:ℂ => Z w*(Gammaℝ w)⁻¹*(1-(2:ℂ)^(1-w))) {w | 0<w.re}:=
  fun w _ => ((analytic w).mul (differentiable_Gammaℝ_inv.analyticAt w)).mul
   (analyticAt_const.sub (d.analyticAt w))
 refine ha.eqOn_of_preconnected_of_eventuallyEq hb
  (convex_halfSpace_re_gt _).isPreconnected (z₀:=2) (by simp) ?_ hs
 filter_upwards [continuous_re.continuousAt.eventually
  (lt_mem_nhds (show 1<(2:ℂ).re by norm_num))] with w hw
 have hn:=ne_zero_of_one_lt_re hw
 rw [eta_right hw,riemannZeta_def_of_ne_zero hn,Z_eq hn (by rintro rfl; simp at hw),
  div_eq_mul_inv]
 ring
private lemma eta_pos {x:ℝ} (hx:0<x):0<(eta x).re:=by
 have h (n:ℕ):0<(pair n x).re:=by
  have ht (m):(term m x).re=((m:ℝ)+1)^(-x):=by
   rw [term, ← ofReal_neg, ← ofReal_cpow (by positivity),ofReal_re]
  rw [pair,sub_re,ht,ht,sub_pos]
  exact Real.rpow_lt_rpow_of_neg (by positivity) (by simp) (neg_neg_of_pos hx)
 have he:=hasSum_re (eta_good (s:=x) hx).1
 rw [← he.tsum_eq]
 exact he.summable.tsum_pos (fun n => (h n).le) 0 (h 0)
lemma Z_ne {x:ℝ} (hx:0<x) (hx':x<1):Z x≠0:=by
 intro hz
 have hn0:(x:ℂ)≠0:=by exact_mod_cast hx.ne'
 have hn1:(x:ℂ)-1≠0:=sub_ne_zero.mpr (by exact_mod_cast hx'.ne)
 have he:=eta_eq (s:=x) hx
 rw [hz,zero_mul,zero_mul] at he
 replace he:=(mul_eq_zero.mp he).resolve_left (mul_ne_zero hn0 hn1)
 simpa [he] using eta_pos hx
end CurveBSD.BSD.P1.Zeta
end
section
open Representation
namespace CurveBSD.BSD.Common.Duty
section Diff
open LocalFld Herbrand
variable {K L:Type} [NontriviallyNormedField K] [LocalFld K]
 [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
 [FiniteDimensional K L] [IsGalois K L]
open IntermediateField WithZero
open scoped Classical LocalNorm
end Diff
section Base
open LocalFld Herbrand
variable {K L:Type} [NontriviallyNormedField K] [LocalFld K]
 [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
 [FiniteDimensional K L] [IsGalois K L]
open IntermediateField
open scoped LocalNorm
variable (H:Subgroup Gal(L/K))
private def gal:Gal(L/fixedField H) ≃* H:=
 (fixedField H).fixingSubgroupEquiv.symm.trans
  (MulEquiv.subgroupCongr (fixingSubgroup_fixedField H))
end Base
section Total
open LocalFld Herbrand
variable {K L:Type} [NontriviallyNormedField K] [LocalFld K]
 [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
 [FiniteDimensional K L] [IsGalois K L]
open MeasureTheory IntermediateField Representation Representation
open scoped Classical LocalNorm
private def fair:AddSubgroup ((Gal(L/K)) → ℂ) :=
 { carrier:={θ | ∃ z:ℤ, ∑ g,(jump (localLower K L)) g*(θ 1-θ g)=(Nat.card (Gal(L/K)):ℂ)*z}
 , zero_mem':=⟨0,by simp⟩
 , add_mem':=by
    rintro a b ⟨z,hz⟩ ⟨w,hw⟩
    refine ⟨z+w, ?_⟩
    simp only [Pi.add_apply,add_sub_add_comm,mul_add,Finset.sum_add_distrib,Int.cast_add,
     hz,hw]
 , neg_mem':=by
    rintro a ⟨z,hz⟩
    refine ⟨-z, ?_⟩
    simp only [Pi.neg_apply, ← neg_sub',mul_neg,Finset.sum_neg_distrib,Int.cast_neg,hz] }
end Total
section Absolute
open LocalFld Herbrand
variable {K L:Type} [NontriviallyNormedField K] [LocalFld K]
 [NontriviallyNormedField L] [LocalFld L] [NormedAlgebra K L]
 [FiniteDimensional K L] [IsGalois K L]
open MeasureTheory IntermediateField
open scoped Classical LocalNorm
structure Whole (f:ℝ → ℝ):Prop where
 integrable:IntegrableOn f (Set.Ioi (-1))
 area : ∃ z:ℤ,(∫ r in Set.Ioi (-1),f r)=z
end Absolute
end CurveBSD.BSD.Common.Duty
end
namespace CurveBSD
section
open scoped Classical
namespace BSD.P2
variable {F:Level}
lemma Sector.pole_nonneg (s : Sector) : 0 ≤ s.pole := by
 cases s
 · exact Pole.atBase_nonneg _
 · exact Cell.pole_nonneg _
@[simp] lemma Sector.isPin_pole (s:Sector):s.pole.IsPin:=by
 cases s <;> simp [Sector.pole]
lemma Route.atLevel_target (a:Route) (h:a.tint.Good F):a.target.pole.AtLevel F:=by
 cases a
 · exact Pole.atLevel_atBase _ _
 · exact (Cell.atLevel _).mono h
namespace FreqBox
variable (B:FreqBox)
lemma strip_eq:B.strip=Pole.band B.x B.y:=by
 apply Pole.ofFun_eq
 rintro (x|z)
 · simp
 · simp [Pole.band_inr,Set.indicator,band]
lemma atLevel_pole {t:Tint} (ht:t.Good F):(B.pole t).AtLevel F:=by
 cases t with
 | all =>
   simp only [pole,strip_eq]
   exact (Pole.atLevel_band ..).smul _
 | single L g => exact ((B.cell L g).atLevel.mono ht).smul _
@[simp] lemma pole_inl (t:Tint) (x):B.pole t (.inl x)=0:=by
 cases t <;> simp [pole,strip_eq]
@[simp] lemma isAnchor_pole (t):(B.pole t).IsAnchor:=B.pole_inl t
lemma pole_inr (t:Tint) (z):
  B.pole t (.inr z)=if z.t∈B.band∧z.g∈t.colors then B.h else 0:=by
 cases t with
 | all => simp [pole,strip_eq,Pole.band_inr,band,Tint.colors]
 | single L g =>
   simp [pole,TimeCell.pole_inr,TimeCell.mem_set,cell,band,Tint.colors]
lemma pole_single_inr (F:Level) (g:F.G) (z):
  B.pole (.single F g) (.inr z)=if z.t∈B.band∧F.res z.g=g then B.h else 0:=by
 by_cases hh:z.t∈B.band∧F.res z.g=g <;> simp [pole_inr,Tint.colors,hh]
lemma pole_nonneg (t:Tint):0≤B.pole t:=by
 rintro (x|z)
 · simp
 · rw [pole_inr]
   split
   · exact B.pos.le
   · exact le_rfl
lemma width_pole_all:(B.pole .all).width=B.μ:=by
 simp only [pole,strip_eq,Pole.width_smul,Pole.width_band,
  posPart_eq_self.mpr (sub_nonneg.mpr B.xy.le)]
 rfl
lemma width_pole_single (F:Level) (g:F.G):
  (B.pole (.single F g)).width=B.μ/F.degree:=by
 simp [pole,TimeCell.mass,TimeCell.dur,cell,μ,len,mul_div_assoc]
lemma width_pole (t:Tint):(B.pole t).width=B.μ/t.deg:=by
 cases t
 · simp [width_pole_all,Tint.deg]
 · exact B.width_pole_single ..
lemma width_pole_pos (t:Tint):0<(B.pole t).width:=by
 rw [width_pole]
 exact div_pos B.μ_pos t.cast_deg_pos
variable {B} {C:FreqBox} {t u:Tint}
lemma pole_le (h:B≤C) (htu:t.colors⊆u.colors):B.pole t≤C.pole u:=by
 rintro (x|z)
 · simp
 rw [pole_inr]
 split
 · rename_i hz
   rw [pole_inr,ite_eq_left ⟨h.1 hz.1,htu hz.2⟩]
   exact h.2
 · exact C.pole_nonneg u _
lemma pole_mono (h:B≤C) (t:Tint):B.pole t≤C.pole t:=pole_le h Set.Subset.rfl
lemma pole_le_all (B:FreqBox) (t:Tint):B.pole t≤B.pole .all:=
 pole_le le_rfl (Set.subset_univ _)
lemma pole_le_iff:B.pole t≤C.pole u ↔ B≤C∧t.colors⊆u.colors:=by
 refine ⟨fun h => ?_,fun h => pole_le h.1 h.2⟩
 have aux {a g} (ha:a∈B.band) (hg:g∈t.colors):
   (a∈C.band∧g∈u.colors)∧B.h≤C.h:=by
  have h':=h (.inr ⟨a,g⟩)
  rw [pole_inr,ite_eq_left ⟨ha,hg⟩,pole_inr] at h'
  split at h'
  · exact ⟨‹_∧_›, h'⟩
  · exact False.elim (B.pos.not_ge h')
 obtain ⟨_,ha⟩:=B.band_nonempty
 obtain ⟨_,hg⟩:=t.colors_nonempty
 exact ⟨⟨fun _ h => (aux h hg).1.1,(aux ha hg).2⟩,fun _ h => (aux ha h).1.2⟩
lemma smul_pole (B:FreqBox) (t:Tint) {a:ℝ} (h:0<a):
  a•B.pole t=(B.resize _ (mul_pos h B.pos)).pole t:=by
 apply Pole.ext; rintro (x|z)
 · simp
 · by_cases hh:z.t∈B.band∧z.g∈t.colors <;> simp [pole_inr,hh]
namespace Tile
variable (i j:Tile F)
lemma pole_nonneg : 0 ≤ i.pole := i.slot.pole_nonneg _
lemma width_pole:i.pole.width=i.slot.μ/F.degree:=i.slot.width_pole_single ..
lemma atLevel_pole:i.pole.AtLevel F:=i.slot.atLevel_pole (le_refl F)
lemma isAnchor_pole:i.pole.IsAnchor:=i.slot.isAnchor_pole _
def cell:Cell := .time (i.slot.cell F i.g)
lemma pole_eq:i.pole=i.slot.h•i.cell.pole:=rfl
lemma pole_le_iff:i.pole≤j.pole ↔ i≤j:=by
 rw [pole,pole,FreqBox.pole_le_iff]
 constructor
 · rintro ⟨h,hg⟩
   refine ⟨?_,h⟩
   obtain ⟨z,hz⟩:=F.surjective_res i.g
   exact hz.symm.trans (hg (a:=z) hz)
 · rintro ⟨he,h⟩
   rw [he]
   exact ⟨h,Set.Subset.rfl⟩
lemma apart_iff:i.Apart j ↔ Disjoint i.cell.set j.cell.set:=by
 constructor
 · intro ha
   refine Set.disjoint_left.mpr ?_
   rintro _ ⟨z,hz,rfl⟩ ⟨w,hw,he⟩
   obtain rfl:=Sum.inr.inj he
   exact Set.disjoint_left.mp (ha (hz.2.symm.trans hw.2)) hz.1 hw.1
 · intro hd he
   refine Set.disjoint_left.mpr ?_
   intro t hit hjt
   obtain ⟨z,hz⟩:=F.surjective_res i.g
   have bad:Sum.inr ⟨t,z⟩∈i.cell.set → Sum.inr ⟨t,z⟩∉j.cell.set:=
    fun hi => Set.disjoint_left.mp hd hi
   apply bad
   · exact ⟨⟨t,z⟩,⟨hit,hz⟩,rfl⟩
   · exact ⟨⟨t,z⟩,⟨hjt,hz.trans he⟩,rfl⟩
lemma pole_zero {x} (hx:x∉i.cell.set):i.pole x=0:=by simp [pole_eq,hx]
end Tile
namespace Tiling
variable {s:Finset (Tile F)} {P:Pole} (h:Tiling s P)
include h
lemma tile_le {i:Tile F} (hi:i∈s):i.pole≤P:=by
 rw [h.eq_sum]
 exact Finset.single_le_sum (fun j _ => j.pole_nonneg) hi
lemma nonempty (hne:P≠0):s.Nonempty:=
 Finset.nonempty_iff_ne_empty.mpr fun hs => hne (by rw [h.eq_sum,hs]; simp)
lemma at_point {x} (hx:P x≠0) : ∃ i∈s,P x=i.pole x:=by
 obtain ⟨i,hi,hix⟩ : ∃ i∈s,x∈i.cell.set:=by
  by_contra! bad
  apply hx
  rw [h.eq_sum,Pole.sum_apply]
  exact Finset.sum_eq_zero fun i hi => i.pole_zero (bad i hi)
 refine ⟨i,hi,?_⟩
 rw [h.eq_sum,Pole.sum_apply]
 apply Finset.sum_eq_single_of_mem i hi
 intro j hj hne
 exact j.pole_zero (Set.disjoint_left.mp ((i.apart_iff j).mp (h.apart hi hj hne.symm)) hix)
lemma le {Q:Pole} (hQ:0≤Q) (hle : ∀ i∈s,i.pole≤Q):P≤Q:=by
 intro x
 by_cases hx:P x=0
 · exact hx.trans_le (hQ x)
 obtain ⟨i,hi,he⟩:=h.at_point hx
 exact he.trans_le (hle i hi x)
lemma eq_sup' (hne:s.Nonempty):P=s.sup' hne Tile.pole:=by
 refine (h.le ?_ (fun _ hi => Finset.le_sup' _ hi)).antisymm ?_
 · obtain ⟨i,hi⟩:=hne
   exact i.pole_nonneg.trans (Finset.le_sup' _ hi)
 · exact Finset.sup'_le _ _ fun _ hi => h.tile_le hi
end Tiling
end FreqBox
namespace Tint
open FreqBox
lemma tiling_tiles {t:Tint} (ht:t.Good F) (B:FreqBox):
  Tiling (t.tiles B F) (B.pole t) where
 apart:=by
  intro i hi j hj hne he
  obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hi
  obtain ⟨_,_,rfl⟩:=Finset.mem_image.mp hj
  exact False.elim (hne (Tile.ext rfl he))
 eq_sum:=by
  rw [tiles,Finset.sum_image]
  swap
  · intro a _ b _ h; exact congrArg Tile.g h
  apply Pole.ext; rintro (x|z)
  · simp [Tile.pole]
  rw [pole_inr, ← res_mem_fiber ht,Pole.sum_apply]
  simp_rw [Tile.pole,pole_single_inr]
  by_cases hz:z.t∈B.band
  · simp [hz]
  · simp [hz]
end Tint
end BSD.P2
end
namespace BSD.P2
lemma Sector.width_pos (s:Sector):0<s.pole.width:=by
 cases s
 · simp [Sector.pole]
 · rw [Sector.pole,Cell.width_pole]
   exact Cell.mass_pos _
namespace Route
open scoped Classical
variable {K:Level}
private def fiber (v:FPlace K) (g:K.G):Finset K.G:=
 (Set.toFinite {b | b•v=g•v}).toFinset
private lemma card_fiber (v:FPlace K) (g:K.G):
  (fiber v g).card=(Place.finite (g•v)).localDegree:=by
 rw [← Place.relDegree_rat,← Place.card_stabilizer,← Nat.card_eq_finsetCard]
 exact Nat.card_congr
  (Equiv.subtypeEquiv (Equiv.mulRight g⁻¹) fun b => by
   simp [fiber,MulAction.mem_stabilizer_iff,mul_smul,Place.smul_finite])
variable (a:Route) (x:ℝ)
private def PoolSpec (P:Pole):Prop:=
 (∀ y,P (.inl y)=0) ∧
 (∀ z,P (.inr z)=if z.t∈Set.Ico x (x+logPeriod a.prime)∧z.g∈a.group then
  (logPeriod a.prime)⁻¹ else 0) ∧
 P.width=a.target.pole.width ∧
 ∀ F,a.tint.Good F → P.AtLevel F
private lemma pool_exists : ∃ P:Pole,PoolSpec a x P:=by
 let l:=logPeriod a.prime
 have hp:0<l:=logPeriod_pos _
 cases a with
 | whole p =>
   refine ⟨l⁻¹•Pole.band x (x+l),by simp, ?_, ?_,fun _ _ => (Pole.atLevel_band ..).smul _⟩
   · simp [Pole.band_inr,group,l]
   · simp [target,Sector.pole,hp.le,hp.ne']
 | single K v g =>
   let c (b:K.G):TimeCell:=⟨K,b,x,x+l,by simpa⟩
   refine ⟨l⁻¹ • ∑ b∈fiber v g,(c b).pole,by simp, ?_, ?_,fun F hf => ?_⟩
   · intro z
     rw [Pole.smul_apply,Pole.sum_apply]
     split
     · rename_i h
       have hz:K.res z.g∈fiber v g:=by simpa [fiber,group] using h.2
       rw [Finset.sum_eq_single_of_mem _ hz]
       · simp [TimeCell.pole_inr,TimeCell.mem_set,c,l,h.1]
       · intro b _ hb
         simp [TimeCell.pole_inr,TimeCell.mem_set,c,hb.symm]
     · rename_i h
       rw [Finset.sum_eq_zero,mul_zero]
       intro b hb
       rw [TimeCell.pole_inr,ite_eq_right]
       intro bad
       rw [TimeCell.mem_set] at bad
       have e:K.res z.g=b:=bad.2
       rw [← e] at hb
       exact h ⟨bad.1,by simpa [fiber,group] using hb⟩
   · simp [c,TimeCell.mass,TimeCell.dur,target,Sector.pole,Cell.mass,Level.mass,card_fiber]
     rw [← mul_div_assoc,← mul_div_assoc,mul_left_comm,inv_mul_cancel₀ hp.ne',mul_one]
   · exact (((Pole.AtLevel.sum fun b _ => (c b).atLevel).mono hf).smul _)
private lemma pool_spec:PoolSpec a x (a.pool x):=by
 obtain ⟨P,h⟩:=pool_exists a x
 have:a.pool x=P:=by
  apply Pole.ofFun_eq
  rintro (y|z)
  · exact h.1 y
  · exact h.2.1 z
 exact this.symm ▸ h
lemma pool_isAnchor:(a.pool x).IsAnchor:=(pool_spec a x).1
lemma pool_inr (z):
  a.pool x (.inr z) =
   if z.t∈Set.Ico x (x+logPeriod a.prime)∧z.g∈a.group then
    (logPeriod a.prime)⁻¹ else 0:=
 (pool_spec a x).2.1 z
lemma pool_width:(a.pool x).width=a.target.pole.width:=
 (pool_spec a x).2.2.1
lemma pool_atLevel (h:a.tint.Good K):(a.pool x).AtLevel K:=
 (pool_spec a x).2.2.2 K h
lemma pool_nonneg:0≤a.pool x:=by
 rintro (y|z)
 · exact (a.pool_isAnchor x y).ge
 · rw [pool_inr]
   exact ite_nonneg (inv_nonneg.mpr (logPeriod_pos _).le) le_rfl
lemma pool_pos:0<a.pool x:=by
 refine lt_of_le_of_ne (pool_nonneg a x) fun e => a.target.width_pos.ne' ?_
 rw [← a.pool_width x,← e,Pole.width_zero]
lemma target_width_le:a.target.pole.width≤1:=by
 let b:=Route.whole a.prime
 suffices (a.pool 0).width≤(b.pool 0).width by
  simpa [pool_width,b,target,Sector.pole]
 apply Pole.width_le_width
 rintro (y|z)
 · rw [pool_isAnchor,pool_isAnchor]
 · rw [pool_inr]
   split
   · rename_i h
     rw [pool_inr,ite_eq_left ⟨h.1,trivial⟩]; exact le_rfl
   · exact b.pool_nonneg 0 _
end Route
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD
open NumberField IsDedekindDomain Filter Module
open BSD.Common.Herbrand
namespace BSD
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace FPlace
lemma eventually_multiplicity {I:Ideal (𝓞 K)} (h:I≠⊥):
  ∀ᶠ v:FPlace K in cofinite,multiplicity v.asIdeal I=0:=by
 have hv : ∀ᶠ v:FPlace K in cofinite, ¬ v.asIdeal∣I:=by
  simp only [eventually_cofinite,not_not]
  change (equivPrime ⁻¹' {v | v.asIdeal∣I}).Finite
  exact (Ideal.finite_factors h).preimage (equivPrime (K:=K)).injective.injOn
 exact hv.mono fun _ => multiplicity_eq_zero_of_not_dvd
lemma hasSum_log_absNorm {I:Ideal (𝓞 K)} (h:I≠⊥):
  HasSum (fun v:FPlace K ↦ Real.log v.q*multiplicity v.asIdeal I)
   (Real.log I.absNorm):=by
 have hf:=eventually_cofinite.mp (eventually_multiplicity h)
 have hh:=Ideal.finprod_heightOneSpectrum_pow_multiplicity h
 rw [← finprod_comp_equiv equivPrime] at hh
 change ∏ᶠ v:FPlace K,v.asIdeal^multiplicity v.asIdeal I=I at hh
 let s:=hf.toFinset
 have h0 (v:FPlace K) (hv:v∉s):multiplicity v.asIdeal I=0:=by
  simpa [s] using hv
 rw [finprod_eq_prod_of_mulSupport_subset _ (s:=s)] at hh
 · conv => arg 2; rw [← hh,map_prod,Nat.cast_prod]
   simp_rw [map_pow, ← q_eq,Nat.cast_pow]
   rw [Real.log_prod]
   · simp_rw [Real.log_pow,mul_comm _ (Real.log _)]
     exact hasSum_sum_of_ne_finset_zero (fun v hv ↦ by simp [h0 v hv])
   · exact fun v _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr
      (zero_lt_one.trans v.one_lt_q).ne')
 · intro v hv
   exact not_not.mp fun h' ↦ hv (by simp [h0 v h'])
end FPlace
namespace Common
variable {L:Type} [Field L] [NumberField L] [Places L] [Algebra K L]
omit [Places K] [NumberField K] in
lemma jump_smul (w:FPlace L) (σ g:Gal(L/K)):
  jump ((σ•w).lower K) (σ*g*σ⁻¹)=jump (w.lower K) g:=by
 apply congrArg sInf
 ext n
 change (MulAut.conj σ).toMonoidHom g∉_ ↔ _
 rw [FPlace.lower_smul,Subgroup.mem_map_iff_mem
  (f:=(MulAut.conj σ).toMonoidHom) (MulAut.conj σ).injective]
 rfl
def jumpWeight (g:Gal(L/K)):ℝ:=
 ∑' w:FPlace L,Real.log w.q*jump (w.lower K) g
omit [Places K] in
lemma jumpWeight_conj (g σ:Gal(L/K)):
  jumpWeight (σ*g*σ⁻¹)=jumpWeight g:=by
 rw [jumpWeight, ← (MulAction.toPerm σ).tsum_eq]
 simp [jump_smul,FPlace.q_smul,jumpWeight]
variable [IsGalois K L]
lemma hasSum_jumpWeight (g:Gal(L/K)):
  HasSum (fun w:FPlace L ↦ Real.log w.q*jump (w.lower K) g) (jumpWeight g):=by
 apply (summable_of_hasFiniteSupport _).hasSum
 have h:differentIdeal (𝓞 K) (𝓞 L)≠⊥:=differentIdeal_ne_bot
 change ∀ᶠ w:FPlace L in cofinite,_=0
 filter_upwards [FPlace.eventually_multiplicity h] with w hw
 rw [FPlace.hilbert,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Nat.zero_le _)] at hw
 simp [hw]
def logDisc (K:Type) [Field K] [NumberField K]:ℝ:=
 Real.log |(discr K:ℝ)|
lemma logDisc_tower:
  logDisc L=(∑ g:Gal(L/K),jumpWeight g)+finrank K L*logDisc K:=by
 have h:differentIdeal (𝓞 K) (𝓞 L)≠⊥:=differentIdeal_ne_bot
 have hh:Real.log (differentIdeal (𝓞 K) (𝓞 L)).absNorm =
   ∑ g:Gal(L/K),jumpWeight g:=by
  apply (FPlace.hasSum_log_absNorm h).unique
  simp_rw [FPlace.hilbert,Nat.cast_sum,Finset.mul_sum]
  exact hasSum_sum (fun g _ ↦ hasSum_jumpWeight g)
 have hx:=natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow K (𝓞 K) L (𝓞 L)
 have hn:((discr L).natAbs:ℝ)≠0:=by simp [discr_ne_zero]
 rw [hx,Nat.cast_mul,Nat.cast_pow,mul_ne_zero_iff] at hn
 rw [logDisc,logDisc, ← Int.cast_abs, ← Int.cast_abs,
  ← Nat.cast_natAbs, ← Nat.cast_natAbs,
  hx,Nat.cast_mul,Nat.cast_pow,Real.log_mul hn.1 hn.2,Real.log_pow,hh]
def ArtinRep.logCompleted (A:ArtinRep K):ℝ:=
 A.logConductor+A.dim*logDisc K
lemma ArtinRep.logCompleted_congr (A B:ArtinRep K) (h:A.character=B.character):
  A.logCompleted=B.logCompleted:=by
 have ha:=ArtinRep.conj_dual A
 have hb:ArtinRep.Conj A.dual B:=by intro g; rw [← h]; exact ha g
 rw [ArtinRep.logCompleted,ArtinRep.logCompleted, ← ha.logConductor,
  hb.logConductor, ← ha.dim,hb.dim]
namespace FiniteRep
variable (U:FiniteRep ℂ Gal(L/K))
lemma logConductor_artin:
  finrank K L*(U.artin.logConductor:ℂ) =
   ∑ g,jumpWeight g*(U.dim-U.character g:ℂ):=by
 have hr:=(hasSum_sum (s:=Finset.univ) fun (g:Gal(L/K)) _ ↦
  (Complex.hasSum_ofReal.mpr (hasSum_jumpWeight g)).mul_right (U.dim-U.character g)).tsum_fiberwise
  (FPlace.below K)
 apply ((Complex.hasSum_ofReal.mpr U.artin.hasSum_logConductor').mul_left (finrank K L:ℂ)).unique
 convert! hr using 1
 funext v
 change _ = ∑' w:{w:FPlace L // w.below K=v},_
 rw [tsum_fintype, ← v.sum_ramification_inertia L,Nat.cast_sum,Finset.sum_mul]
 refine Finset.sum_congr rfl (fun w _ ↦ ?_)
 have hq:Real.log w.val.q=w.val.inertiaDeg K * Real.log v.q:=by
  rw [w.val.q_eq_pow K,w.2,Nat.cast_pow,Real.log_pow]
 simp only [Complex.ofReal_mul,Complex.ofReal_natCast,Nat.cast_mul,mul_assoc,
  ← Finset.mul_sum, ← U.conductorExp_jump w.val w.2,hq]
 ring
lemma logCompleted_artin:
  finrank K L*(U.artin.logCompleted:ℂ) =
   U.dim*(logDisc L:ℂ) - ∑ g,jumpWeight g*U.character g:=by
 rw [logDisc_tower (K:=K),ArtinRep.logCompleted,show U.artin.dim=U.dim from rfl]
 push_cast
 rw [mul_add,logConductor_artin]
 simp_rw [mul_sub,Finset.sum_sub_distrib, ← Finset.sum_mul]
 ring
variable (K) {F:Type} [Field F] [NumberField F] [Places F]
 [Algebra K F] [Algebra F L] [IsScalarTower K F L] [IsGalois F L]
lemma logCompleted_artin_coind (V:FiniteRep ℂ Gal(L/F)):
  (V.artin.coind K).logCompleted=V.artin.logCompleted:=by
 rw [← ArtinRep.logCompleted_congr _ _ (V.character_artin_galCoind K)]
 apply Complex.ofReal_injective
 apply mul_left_cancel₀ (show (finrank K L:ℂ)≠0 from Nat.cast_ne_zero.mpr finrank_pos.ne')
 have hc (g σ:Gal(L/K)):
   (jumpWeight (σ⁻¹*g*σ):ℂ)=jumpWeight g:=
  congrArg _ (by simpa using jumpWeight_conj g σ⁻¹)
 rw [logCompleted_artin, ← finrank_mul_finrank K F L,Nat.cast_mul,
  mul_assoc,logCompleted_artin,dim_galCoind,character_galCoind,
  Representation.sum_mul_induceCharacter _ (AlgEquiv.restrictScalars_injective K) _ _ hc,
  index_gal,mul_sub, ← mul_assoc,Nat.cast_mul]
 rfl
end FiniteRep
namespace ArtinRep
variable (K) {F:Type} [Field F] [NumberField F]
lemma logCompleted_coind [Places F] [Algebra K F] (A:ArtinRep F):
  (A.coind K).logCompleted=A.logCompleted:=by
 obtain ⟨E,_,_,_,_,_,_,_,U,rfl⟩:=A.exists_artin_over K
 let:=Places.canonical E
 exact U.logCompleted_artin_coind K
lemma logConductor_coind' [Places F] (A:ArtinRep F):
  (A.coind ℚ).logConductor =
   A.dim*Real.log |(NumberField.discr F:ℝ)| + A.logConductor:=by
 rw [add_comm, ← logDisc, ← logCompleted, ← logCompleted_coind ℚ A,logCompleted]
 simp [logDisc]
lemma logConductor_coind_triv':
  ((triv F).coind ℚ).logConductor=Real.log |(NumberField.discr F:ℝ)| := by
 let:=Places.canonical F
 simp [logConductor_coind']
end ArtinRep
end Common
end BSD
end CurveBSD
end
end
namespace CurveBSD.BSD.Common.ArtinRep
variable (K F:Type) [Field K] [NumberField K] [Field F] [NumberField F]
section Extension
variable [Algebra K F]
lemma regular [IsGalois K F]:
  Combo ((triv F).coind K)
   (fun r:Irr Gal(F/K) => r.artin) (fun r => (r.d:ℤ)):=by
 exact regular_aux K F
variable {F}
end Extension
lemma character_coind_self (A:ArtinRep K) (g:GalAbs K):
  (A.coind K).character g=A.character g:=by
 exact congrFun (Representation.char_iso (A.coind_self_equiv K).some) g
lemma brauer (A:ArtinRep ℚ):
  ∃ (n:ℕ) (B:Fin n → ArtinTerm) (c:Fin n → ℤ),(∀ i,(B i).A.dim=1) ∧
   Combo A (fun i => (B i).A.coind ℚ) c:=by
 exact brauer_aux A
variable {F}
lemma cyclic (A:ArtinRep F) (h:A.dim=1):
  ∃ (E:Type) (_:Field E) (_:NumberField E) (_:Places E)
   (n:ℕ) (B:Fin n → ArtinRep F),
   (∀ i,(B i).dim=1)∧(∃ i,B i=A) ∧
   Combo ((triv E).coind ℚ) (fun i => (B i).coind ℚ) (fun _ => 1):=by
 exact A.cyclic_aux h
lemma logConductor_coind [Places F] (A:ArtinRep F):
  (A.coind ℚ).logConductor =
   A.dim*Real.log |(NumberField.discr F:ℝ)| + A.logConductor:=by
 exact A.logConductor_coind'
variable (F)
lemma logConductor_coind_triv:
  ((triv F).coind ℚ).logConductor=Real.log |(NumberField.discr F:ℝ)| := by
 exact logConductor_coind_triv'
end Common.ArtinRep
namespace P2.Score
open MeasureTheory SharedCat Set
lemma ext_real_Ici {μ ν:Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (h : ∀ a,μ.real (Ici a)=ν.real (Ici a)):
  μ=ν:=by exact LawBase.ext_real_Ici h
lemma ext_real_rect {μ ν:Measure (ℝ×ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (h : ∀ a b,μ.real (Ici a ×ˢ Ici b)=ν.real (Ici a ×ˢ Ici b)):
  μ=ν:=by exact LawBase.ext_real_rect h
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  (f g:Score L)
@[simp] theorem law_Ici (a):f.law.real (Ici a)=size (f.level a):=by exact LawBase.law_Ici f a
@[simp] theorem law_Ioi (a):f.law.real (Ioi a)=size (f.strict a):=by exact LawBase.law_Ioi f a
@[simp] theorem law_univ:f.law.real univ=size (⊤:L):=by exact LawBase.law_univ f
@[simp] theorem pair_rect (a b):
  (f.pair g).real (Ici a ×ˢ Ici b)=size (f.level a⊓g.level b):=by exact LawBase.pair_rect f g a b
@[simp] theorem pair_fst:(f.pair g).map Prod.fst=f.law:=by exact LawBase.pair_fst f g
@[simp] theorem pair_snd:(f.pair g).map Prod.snd=g.law:=by exact LawBase.pair_snd f g
lemma pair_op:
  f.op.pair g.op=(f.pair g).map (fun z => (-z.1, -z.2)):=by exact LawBase.pair_op f g
lemma law_add:(f+g).law=(f.pair g).map (fun z => z.1+z.2):=by exact LawBase.law_add f g
lemma law_sup:(f⊔g).law=(f.pair g).map (fun z => max z.1 z.2):=by exact LawBase.law_sup f g
lemma law_inf:(f⊓g).law=(f.pair g).map (fun z => min z.1 z.2):=by exact LawBase.law_inf f g
end CurveBSD.BSD.P2.Score
noncomputable section
namespace CurveBSD.BSD.Common.Duty
open LocalFld MeasureTheory WithZero CFT
variable {K:Type} [Field K] [NumberField K] [Places K]
 (A:ArtinRep K) (v:FPlace K)
private lemma pull:
  A.conductorExp v = ∫ r in Set.Ioi (-1:ℝ),
   fee (A.pull v.loc.toMonoidHom) (localUpper v.Completion r):=by
 simp_rw [fee_map]
 rfl
lemma exponent (d:A.dim=1) (m:GChar K) (e:m.χ.ker=A.ρ.ker)
  (r:Ray K) (h : ∀ x,r.atV (.finite v) x=1 ↔ x∈m.N (.finite v)):
  A.conductorExp v=r.exponent v:=by
 let t:=m.atV (.finite v)
 let c:Br.Char v.Completion:=⟨t.χ,t.small⟩
 have hs (x:v.Completionˣ):r.atV (.finite v) x=1 ↔ c.symbol x=0:=
  (h x).trans (c.symbol_zero x).symm
 obtain ⟨n,hn⟩:=cut c
 have hk:(A.pull v.loc.toMonoidHom).ρ.ker=c.hom.ker:=
  congrArg (Subgroup.comap v.loc.toMonoidHom) e.symm
 rw [pull,hn.integral _ d hk,Nat.cast_inj]
 have cmp k:r.exponent v≤k ↔ n≤k:=by
  rw [← r.kills_iff,Ray.Kills,hn.ray]
  refine forall_congr' fun x ↦ imp_congr (U_finite _ _) (imp_congr ?_ (hs x))
  rw [← norm_pow, ← val_le_val, ← Units.val_pow_eq_pow_val,val_eq_exp_neg_ord]
  rw [← DVR.ord,DVR.ord_pow,DVR.ord_pi,mul_one]
 exact le_antisymm ((cmp _).mp le_rfl) ((cmp _).mpr le_rfl)
lemma line_logConductor (d:A.dim=1) (m:GChar K) (e:m.χ.ker=A.ρ.ker)
  (r:Ray K) (h : ∀ v x,r.atV (.finite v) x=1 ↔ x∈m.N (.finite v)):
  r.logConductor=(A.coind ℚ).logConductor:=by
 rw [A.logConductor_coind,d,Nat.cast_one,one_mul,Ray.logConductor,ArtinRep.logConductor]
 simp_rw [fun v ↦ exponent A v d m e r (h v),mul_comm (Real.log _)]
 rw [tsum_eq_finsum]
 exact r.unr_tail.mono fun v hv ↦ show _*_=0 by rw [(r.exp_zero v).mpr hv,Nat.cast_zero,zero_mul]
end CurveBSD.BSD.Common.Duty
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory
noncomputable section
namespace BSD.P2.Score
open SharedCat H
variable {A:Arith} {X Y Z:A.C}
def Hyaline (f:Score (Cut X)):Prop := ∀ a,Clear (f.level a)
lemma isMap_pushCut_iso (e:X ≅ Y):IsMap (pushCut e.hom):=
 IsMap.of_continuous (pushCut_mono _) (continuous_pushCut _)
  (pushCut_bot _) (pushCut_top_of_epi _)
lemma isMap_leftCy (X Y:A.C):IsMap (fun U:Cut X => (BSD.P2.H.tensorCut U (⊤:Cut Y))):=
 IsMap.of_continuous (fun _ _ h => tensorCut_mono h le_rfl)
  (lipschitz_tensorCut_right _ _).continuous (bot_tensorCut ..) (tensorCut_top_top ..)
lemma isMap_rightCy (X Y:A.C):IsMap (fun V:Cut Y => (BSD.P2.H.tensorCut (⊤:Cut X) V)):=
 IsMap.of_continuous (fun _ _ h => tensorCut_mono le_rfl h)
  (lipschitz_tensorCut_left _ _).continuous (tensorCut_bot ..) (tensorCut_top_top ..)
def slideIso (e:X ≅ Y) (f:Score (Cut X)):Score (Cut Y):=
 f.map _ (isMap_pushCut_iso e)
def leftCy (f:Score (Cut X)) (Y:A.C):Score (Cut (X ⊗ Y)):=
 f.map _ (isMap_leftCy ..)
def rightCy (X:A.C) (g:Score (Cut Y)):Score (Cut (X ⊗ Y)):=
 g.map _ (isMap_rightCy ..)
def boxtimes (f:Score (Cut X)) (g:Score (Cut Y)):Score (Cut (X ⊗ Y)):=
 f.leftCy Y+g.rightCy X
section
variable (Y:A.C) (f g:Score (Cut X))
@[simp] theorem level_leftCy (a:ℝ):(leftCy f Y).level a=(BSD.P2.H.tensorCut (f.level a) ⊤):=rfl
@[simp] theorem strict_leftCy (a:ℝ):(leftCy f Y).strict a=(BSD.P2.H.tensorCut (f.strict a) ⊤):=
 strict_map ..
@[simp] theorem leftCy_const (c:ℝ):
  leftCy (const c:Score (Cut X)) Y=const c:=
 map_const ..
@[simp] theorem leftCy_zero:
  leftCy (0:Score (Cut X)) Y=0:=
 map_zero ..
@[simp] theorem leftCy_scale (c:ℝ):
  leftCy (f.scale c) Y=(leftCy f Y).scale c:=
 map_scale ..
@[simp] theorem leftCy_add:
  leftCy (f+g) Y=(leftCy f Y)+(leftCy g Y):=
 map_add_of _ _ _ _ (fun _ _ => inf_tensorCut ..) (fun _ _ => sup_tensorCut ..)
@[simp] theorem leftCy_inf:
  leftCy (f⊓g) Y=(leftCy f Y)⊓(leftCy g Y):=
 map_inf_of _ _ _ _ (fun _ _ => inf_tensorCut ..)
@[simp] theorem leftCy_sup:
  leftCy (f⊔g) Y=(leftCy f Y)⊔(leftCy g Y):=
 map_sup_of _ _ _ _ (fun _ _ => sup_tensorCut ..)
end
section
variable (Y:A.C) (f g:Score (Cut X))
@[simp] theorem level_rightCy (a:ℝ):(rightCy Y f).level a=(BSD.P2.H.tensorCut ⊤ (f.level a)):=rfl
@[simp] theorem strict_rightCy (a:ℝ):(rightCy Y f).strict a=(BSD.P2.H.tensorCut ⊤ (f.strict a)):=
 strict_map ..
@[simp] theorem rightCy_const (c:ℝ):
  rightCy Y (const c:Score (Cut X))=const c:=
 map_const ..
@[simp] theorem rightCy_zero:
  rightCy Y (0:Score (Cut X))=0:=
 map_zero ..
@[simp] theorem rightCy_scale (c:ℝ):
  rightCy Y (f.scale c)=(rightCy Y f).scale c:=
 map_scale ..
@[simp] theorem rightCy_add:
  rightCy Y (f+g)=(rightCy Y f)+(rightCy Y g):=
 map_add_of _ _ _ _ (tensorCut_inf _) (tensorCut_sup _)
@[simp] theorem rightCy_inf:
  rightCy Y (f⊓g)=(rightCy Y f)⊓(rightCy Y g):=
 map_inf_of _ _ _ _ (tensorCut_inf _)
@[simp] theorem rightCy_sup:
  rightCy Y (f⊔g)=(rightCy Y f)⊔(rightCy Y g):=
 map_sup_of _ _ _ _ (tensorCut_sup _)
end
section
variable (e:X ≅ Y) (f g:Score (Cut X))
@[simp] theorem level_slideIso (a:ℝ):((BSD.P2.Score.slideIso e f)).level a=pushCut e.hom (f.level a):=rfl
@[simp] theorem strict_slideIso (a:ℝ):((BSD.P2.Score.slideIso e f)).strict a=pushCut e.hom (f.strict a):=
 strict_map ..
@[simp] theorem slideIso_const (c:ℝ):
  (BSD.P2.Score.slideIso e ((const c:Score (Cut X))))=const c:=
 map_const ..
@[simp] theorem slideIso_zero:
  (BSD.P2.Score.slideIso e ((0:Score (Cut X))))=0:=
 map_zero ..
@[simp] theorem slideIso_scale (c:ℝ):
  (BSD.P2.Score.slideIso e (f.scale c))=((BSD.P2.Score.slideIso e f)).scale c:=
 map_scale ..
@[simp] theorem slideIso_add:
  (BSD.P2.Score.slideIso e (f+g))=((BSD.P2.Score.slideIso e f))+((BSD.P2.Score.slideIso e g)):=
 map_add_of _ _ _ _ (pushCut_inf _) (pushCut_sup _)
@[simp] theorem slideIso_inf:
  (BSD.P2.Score.slideIso e (f⊓g))=((BSD.P2.Score.slideIso e f))⊓((BSD.P2.Score.slideIso e g)):=
 map_inf_of _ _ _ _ (pushCut_inf _)
@[simp] theorem slideIso_sup:
  (BSD.P2.Score.slideIso e (f⊔g))=((BSD.P2.Score.slideIso e f))⊔((BSD.P2.Score.slideIso e g)):=
 map_sup_of _ _ _ _ (pushCut_sup _)
end
@[simp] theorem slideIso_refl (f:Score (Cut X)):(BSD.P2.Score.slideIso (Iso.refl X) f)=f:=
 ext fun _ => pushCut_id _
lemma slideIso_trans (e:X ≅ Y) (d:Y ≅ Z) (f:Score (Cut X)):
  (BSD.P2.Score.slideIso (e ≪≫ d) f)=(BSD.P2.Score.slideIso d (BSD.P2.Score.slideIso e f)):=
 ext fun _ => pushCut_comp ..
@[simp] theorem slideIso_symm_slideIso (e:X ≅ Y) (f:Score (Cut X)):
  (BSD.P2.Score.slideIso e.symm (BSD.P2.Score.slideIso e f))=f:=by rw [← slideIso_trans]; simp
@[simp] theorem slideIso_slideIso_symm (e:X ≅ Y) (g:Score (Cut Y)):
  (BSD.P2.Score.slideIso e (BSD.P2.Score.slideIso e.symm g))=g:=
 slideIso_symm_slideIso e.symm _
lemma slideIso_eq (e:X ≅ Y) (f:Score (Cut X)) (g:Score (Cut Y)):
  (BSD.P2.Score.slideIso e f)=g ↔ f=(BSD.P2.Score.slideIso e.symm g):=by
 constructor <;> rintro rfl <;> simp
@[simp] theorem slideIso_inj (e:X ≅ Y) (f g:Score (Cut X)):
  (BSD.P2.Score.slideIso e f)=(BSD.P2.Score.slideIso e g) ↔ f=g:=by rw [slideIso_eq,slideIso_symm_slideIso]
@[simp] theorem boxtimes_zero (f:Score (Cut X)) (Y:A.C):
  (BSD.P2.Score.boxtimes f ((0:Score (Cut Y))))=f.leftCy Y:=by simp [boxtimes]
@[simp] theorem zero_boxtimes (X:A.C) (g:Score (Cut Y)):
  (BSD.P2.Score.boxtimes ((0:Score (Cut X))) g)=g.rightCy X:=by simp [boxtimes]
end BSD.P2.Score
namespace BSD.P2.H
open SharedCat Obs ProbabilityTheory
open scoped Score
structure BitRack (A:Arith) where
 obj (α:Type) [FinAlphabet α]:A.C
 move {α β:Type} [FinAlphabet α] [FinAlphabet β] (e:α ≃ β):obj α ≅ obj β
 unit:𝟙_ A.C ≅ obj Unit
 pair (α β:Type) [FinAlphabet α] [FinAlphabet β]:obj α ⊗ obj β ≅ obj (α×β)
 move_refl (α:Type) [FinAlphabet α]:move (Equiv.refl α)=Iso.refl _
 move_trans {α β γ:Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ] (e:α ≃ β)
   (d:β ≃ γ):
  move (e.trans d)=move e ≪≫ move d
 pair_nat {α α' β β':Type} [FinAlphabet α] [FinAlphabet β] [FinAlphabet α'] [FinAlphabet β']
   (e:α ≃ α') (d:β ≃ β'):
  pair α β ≪≫ move (e.prodCongr d)=(move e ⊗ᵢ move d) ≪≫ pair α' β'
 pair_assoc (α β γ:Type) [FinAlphabet α] [FinAlphabet β] [FinAlphabet γ]:
  pair α β ▷ᵢ obj γ ≪≫ pair _ _ ≪≫ move (Equiv.prodAssoc α β γ) =
   α_ _ _ _ ≪≫ obj α ◁ᵢ pair β γ ≪≫ pair _ _
 pair_comm (α β:Type) [FinAlphabet α] [FinAlphabet β]:
  pair α β ≪≫ move (Equiv.prodComm α β)=β_ _ _ ≪≫ pair β α
 pair_left (α:Type) [FinAlphabet α]:
  unit ▷ᵢ obj α ≪≫ pair Unit α ≪≫ move (Equiv.punitProd α)=λ_ (obj α)
 pair_right (α:Type) [FinAlphabet α]:
  obj α ◁ᵢ unit ≪≫ pair α Unit ≪≫ move (Equiv.prodPUnit α)=ρ_ (obj α)
 mass_obj (α:Type) [FinAlphabet α]:mass (obj α)=1
 neutral (α:Type) [FinAlphabet α]:Neutral (obj α)
namespace BitRack
variable {A:Arith} (D:BitRack A)
variable {α β:Type} [FinAlphabet α] [FinAlphabet β]
noncomputable instance projection1397L226p1:BsdAux.TypeOf (@neutral) := @neutral
@[simp] theorem rewrite1397L227p1:BsdAux.TypeOf (@mass_obj) := @mass_obj
@[simp] theorem rewrite1397L227p2:BsdAux.TypeOf (@move_refl) := @move_refl
@[simp] theorem move_symm (e:α ≃ β):D.move e.symm=(D.move e).symm:=by
 calc
  _=(D.move e).symm ≪≫ D.move e ≪≫ D.move e.symm:=by simp
  _=_:=by rw [← D.move_trans]; simp
@[simp] theorem len_obj (α:Type) [FinAlphabet α]:
  len (A.η.obj (D.obj α))=1:=D.mass_obj _
end BitRack
structure BitDeck (A:Arith) extends BitRack A where
 read {α:Type} [FinAlphabet α] (o:Obs α):Score (Cut (obj α))
 read_law {α:Type} [FinAlphabet α] (o:Obs α):
  (read o).law=gaussianReal 0 o.entropy.toNNReal
 read_hyaline {α:Type} [FinAlphabet α] (o:Obs α):(read o).Hyaline
 move_read {α β:Type} [FinAlphabet α] [FinAlphabet β] (e:α ≃ β) (o:Obs α):
  (BSD.P2.Score.slideIso (move e) (read o))=read (o.comap e.symm)
 pair_read {α β:Type} [FinAlphabet α] [FinAlphabet β] (o:Obs α) (p:Obs β):
  (BSD.P2.Score.slideIso (pair α β) (((BSD.P2.Score.boxtimes (read o) (read p)))))=read (o.prod p)
 minus (α:Type) [FinAlphabet α]:Score (Cut (obj α))
 minus_law (α:Type) [FinAlphabet α]:
  (minus α).law=gaussianReal 0 (Real.log (Nat.card α)).toNNReal
 minus_hyaline (α:Type) [FinAlphabet α]:(minus α).Hyaline
 move_minus {α β:Type} [FinAlphabet α] [FinAlphabet β] (e:α ≃ β):
  (BSD.P2.Score.slideIso (move e) (minus α))=minus β
 pair_minus (α β:Type) [FinAlphabet α] [FinAlphabet β]:
  (BSD.P2.Score.slideIso (pair α β) (((BSD.P2.Score.boxtimes (minus α) (minus β)))))=minus (α×β)
 full_add_minus (α:Type) [FinAlphabet α]:read full+minus α=0
end BSD.P2.H
end
end CurveBSD
end
