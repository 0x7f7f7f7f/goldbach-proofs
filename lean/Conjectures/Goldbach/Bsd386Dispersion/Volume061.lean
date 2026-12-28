import Conjectures.Goldbach.Bsd386Dispersion.Volume042
import Conjectures.Goldbach.Bsd386Dispersion.Volume048
import Conjectures.Goldbach.Bsd386Dispersion.Volume049
import Conjectures.Goldbach.Bsd386Dispersion.Volume054
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.Independence.InfinitePi
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open Filter
namespace CurveBSD
open MeasureTheory Set Filter Real
open scoped Topology
namespace BSD.P2.Profile
variable (p q r:Profile) {F:Level}
lemma integrable_convolve (z:TimeAxis):
  Integrable (fun x ↦ p x*q (x⁻¹*z)):=by
 obtain ⟨C,h⟩:=q.bounded
 exact p.integrable.mul_bdd
  ((show Measurable (fun x ↦ q (x⁻¹*z)) from q.measurable.comp (show Measurable (fun x:TimeAxis ↦ x⁻¹*z) by fun_prop)).aestronglyMeasurable)
  (ae_of_all _ (fun x ↦ h _))
private lemma bal_convolve' (z:TimeAxis):
  exp (z.t/2)*(∫ x,p x*q (x⁻¹*z)) = ∫ x,p.bal x*q.bal (x⁻¹*z):=by
 rw [← integral_const_mul]
 congr 1
 ext x
 simp only [bal,TimeType.mul_t,TimeType.inv_t]
 rw [show (-x.t+z.t)/2=z.t/2-x.t/2 by ring,exp_sub]
 field_simp
private lemma tail_convolve:
  Tail (fun z:TimeAxis ↦ ∫ x,p x*q (x⁻¹*z)):=by
 obtain ⟨a,ha,C,hC⟩:=p.tail
 obtain ⟨b,hb,D,hD⟩:=q.tail
 obtain ⟨c,hc,h⟩:=exists_between (lt_min ha hb)
 have h0:0≤c:=by linarith
 have hC':=hC.nonneg
 have hD':=hD.nonneg
 have hc':=sub_pos.mpr (lt_min_iff.mp h).1
 refine ⟨c,hc, ∫ x:TimeAxis,C*D*exp (-(a-c)*|x.t|),fun z ↦ ?_⟩
 rw [bal_convolve', ← abs_of_pos (exp_pos (c*_)), ← abs_mul, ← integral_const_mul]
 rw [← norm_eq_abs]
 refine norm_integral_le_of_norm_le ((integrable_time_exp (G:=GQ) hc').const_mul _) ?_
 refine ae_of_all _ fun x ↦ ?_
 rw [norm_eq_abs,abs_mul,abs_mul,abs_of_pos (exp_pos _)]
 calc
  _≤exp _*((C*exp (-a * |x.t|))*(D*exp (-b * |(x⁻¹*z).t|))):=by
   gcongr
   · exact hC.abs_bal_le _
   · exact hD.abs_bal_le _
  _=C*D*exp (c * |z.t| - a * |x.t| - b * |(x⁻¹*z).t|):=by
   rw [sub_eq_add_neg,sub_eq_add_neg,exp_add,exp_add,neg_mul,neg_mul]; ring
  _≤_:=by
   have hz : |z.t| ≤ |x.t| + |(x⁻¹*z).t| := by
    simpa using abs_add_le x.t (x⁻¹*z).t
   gcongr
   linarith [mul_le_mul_of_nonneg_left hz h0,
    mul_le_mul_of_nonneg_right (lt_min_iff.mp h).2.le (abs_nonneg (x⁻¹*z).t)]
private lemma level_convolve (hq:q.AtLevel F):
  Function.FactorsThrough (fun z ↦ ∫ x,p x*q (x⁻¹*z)) F.resTime:=by
 intro z w eqn
 dsimp
 congr 1
 funext x
 exact congrArg _ (hq (by rw [map_mul,map_mul,eqn]))
def convolve:Profile where
 toFun z := ∫ x,p x*q (x⁻¹*z)
 tail:=tail_convolve p q
 level':=let ⟨_,h⟩:=q.level; ⟨_,level_convolve p q h⟩
 meas g:=by
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right
  unfold Function.uncurry
  exact ((p.measurable.comp measurable_snd).mul (q.measurable.comp (measurable_snd.inv.mul (TimeType.continuous_mk (X:=ℝ×TimeAxis) continuous_fst (continuous_const (y:=g))).measurable))).stronglyMeasurable
lemma convolve_apply (z:TimeAxis):
  p.convolve q z = ∫ x,p x*q (x⁻¹*z):=by rfl
lemma bal_convolve (z:TimeAxis):
  (p.convolve q).bal z = ∫ x,p.bal x*q.bal (x⁻¹*z):=
 bal_convolve' p q z
lemma AtLevel.convolve {q} (hq:AtLevel q F):(p.convolve q).AtLevel F:=
 level_convolve p q hq
lemma convolve_nonneg {p q:Profile} (hp:0≤p) (hq:0≤q):0≤p.convolve q:=
 fun _ ↦ integral_nonneg fun _ ↦ mul_nonneg (hp _) (hq _)
lemma convolve_add:
  p.convolve (q+r)=p.convolve q+p.convolve r:=by
 apply Profile.ext; intro z
 simp only [convolve_apply,add_apply,mul_add]
 exact integral_add (integrable_convolve ..) (integrable_convolve ..)
lemma add_convolve:
  (p+q).convolve r=p.convolve r+q.convolve r:=by
 apply Profile.ext; intro z
 simp only [convolve_apply,add_apply,add_mul]
 exact integral_add (integrable_convolve ..) (integrable_convolve ..)
lemma convolve_U (a:TimeAxis):
  p.convolve (q.U a)=(p.convolve q).U a:=by
 apply Profile.ext; intro z
 rw [← bal_eq_bal,bal_convolve,bal_U,bal_convolve]
 simp only [bal_U,mul_assoc]
lemma U_time_convolve (t:ℝ):
  (p.U ⟨t,1⟩).convolve q=(p.convolve q).U ⟨t,1⟩:=by
 let a:TimeAxis:=⟨t,1⟩
 apply Profile.ext; intro z
 rw [← bal_eq_bal,bal_convolve,bal_U,bal_convolve,
  ← integral_mul_right_eq_self (fun x ↦ (p.U a).bal x*q.bal (x⁻¹*z)) a]
 congr 1
 funext x
 rw [bal_U,mul_inv_cancel_right]
 congr 2
 exact TimeType.ext (by simp; ring) (by simp [a])
variable {p q}
def RadialSupp (p:Profile) (R:ℝ):Prop:=
 ∀ z,p z≠0 → |z.t| ≤ R
namespace RadialSupp
variable {R S:ℝ}
lemma mono (hp:p.RadialSupp R) (h:R≤S):p.RadialSupp S:=
 fun _ hx ↦ (hp _ hx).trans h
lemma smul (hp:p.RadialSupp R) (c:ℝ):(c•p).RadialSupp R:=
 fun _ h ↦ hp _ (right_ne_zero_of_mul h)
lemma add (hp:p.RadialSupp R) (hq:q.RadialSupp R):
  (p+q).RadialSupp R:=by
 intro x hx
 by_cases h:p x=0
 · rw [add_apply,h,zero_add] at hx
   exact hq _ hx
 · exact hp _ h
lemma convolve (hp:p.RadialSupp R) (hq:q.RadialSupp S):
  (p.convolve q).RadialSupp (R+S):=by
 intro z
 contrapose!
 intro hz
 have eqn (x):p x*q (x⁻¹*z)=0:=by
  by_contra h
  have ht:=add_le_add (hp x <| left_ne_zero_of_mul h) (hq _ <| right_ne_zero_of_mul h)
  apply not_le_of_gt hz
  refine le_trans ?_ ht
  simpa using abs_add_le x.t (x⁻¹*z).t
 simp_rw [convolve_apply,eqn,integral_zero]
end RadialSupp
lemma Compact.convolve (hp:p.Compact) (hq:q.Compact):(p.convolve q).Compact:=
 ⟨_,RadialSupp.convolve hp.choose_spec hq.choose_spec⟩
private lemma variation_integral {α:Type*} [MeasurableSpace α] {μ:Measure α}
  {f:ℝ → α → ℝ} {g:α → ℝ}
  (hi : ∀ t,Integrable (f t) μ) (hg:Integrable g μ)
  (hv : ∀ x,VariationBound (f · x) univ (g x)):
  VariationBound (fun t ↦ ∫ x,f t x ∂μ) univ (∫ x,g x ∂μ):=by
 refine .of_forall_sum_le (integral_nonneg fun x ↦ (hv x).nonneg) ?_
 intro n u hu hm
 let D i x:=dist (f (u (i+1)) x) (f (u i) x)
 have hD : ∀ i∈Finset.range n,Integrable (D i) μ:=
  fun i _ ↦ ((hi (u (i+1))).sub (hi (u i))).norm
 calc
  _ ≤ ∑ i∈Finset.range n, ∫ x,D i x ∂μ:=by
   apply Finset.sum_le_sum
   intro i _
   rw [dist_eq_norm_sub, ← integral_sub (hi _) (hi _)]
   exact norm_integral_le_integral_norm _
  _≤_:=by
   rw [← integral_finsetSum _ hD]
   exact integral_mono (integrable_finsetSum _ hD) hg fun x ↦ (hv x).sum_dist_le n hu hm
variable (p)
lemma HasVariation.convolve {C} (hq:q.HasVariation C):
  (p.convolve q).HasVariation ((∫ x, |p.bal x|)*C):=by
 intro g
 simp_rw [bal_convolve]
 rw [← integral_mul_const]
 refine variation_integral ?_ (p.integrable_bal.abs.mul_const _) ?_
 · intro t
   apply p.integrable_bal.mul_bdd
   · exact (q.measurable_bal.comp (show Measurable (fun x:TimeAxis ↦ x⁻¹*(⟨t,g⟩:TimeAxis)) by fun_prop)).aestronglyMeasurable
   · exact ae_of_all _ fun _ ↦ hq.abs_bal_le _
 · intro x
   have hmono:Monotone (fun u ↦ -x.t+u):=monotone_const.add monotone_id
   exact ((hq (x.g⁻¹*g)).comp_mono hmono).const_mul _
lemma BV.convolve (hq:q.BV):(p.convolve q).BV:=
 (hq.exists_hasVariation.choose_spec.convolve p).bv
lemma Phase.convolve {p} (hp:Phase F p) (hq:q.Phase F):
  Phase F (p.convolve q):=
 ⟨convolve_nonneg hp.nonneg hq.nonneg,hp.compact.convolve hq.compact,
  hq.level.convolve _,hq.bv.convolve _⟩
def slab (R:ℝ):Set TimeAxis:={z | |z.t| ≤ R}
lemma measurableSet_slab (R:ℝ):MeasurableSet (slab R):=
 measurableSet_le (continuous_abs.measurable.comp TimeType.measurable_t) measurable_const
lemma volume_slab_lt_top (R:ℝ):volume (slab R)<⊤:=by
 have eqn:slab R=TimeType.t ⁻¹' Icc (-R) R:=by ext; simp [slab,abs_le]
 rw [eqn,TimeType.measurePreserving_t.measure_preimage measurableSet_Icc.nullMeasurableSet]
 exact measure_Icc_lt_top
lemma integrable_slab (R C:ℝ):
  Integrable ((slab R).indicator (fun _ ↦ C)):=
 (integrable_indicator_iff (measurableSet_slab R)).mpr
  (integrableOn_const (volume_slab_lt_top R).ne)
end BSD.P2.Profile
end CurveBSD
end
section
open Filter
open CurveBSD
namespace CurveBSD
open CurveBSD
open Filter Topology MeasureTheory Set
namespace BSD.P2.Profile
private lemma lipbv {f:ℝ → ℝ} {K:NNReal} (lip:LipschitzWith K f)
  {B:ℝ} (h : ∀ x,f x≠0 → |x| ≤ B):
  BoundedVariationOn f univ:=by
 have b:BoundedVariationOn f (Icc (-B) B):=
  lip.comp_boundedVariationOn (g:=id) (monotone_id.monotoneOn _ |>.boundedVariationOn
   (fun _ e => abs_le.mpr e))
 rw [← Set.indicator_eq_self.mpr (show Function.support f⊆Icc (-B) B from
  fun x e => abs_le.mp (h x e))]
 exact b.indicator ordConnected_Icc
lemma Phase.majorize {p:Profile} {F} (hp:p.Phase F):
  ∃ q:ℕ → Profile,(∀ n,p.StrictlyInside (q n)∧(q n).Phase F∧(q n).Lsc) ∧
   Tendsto (fun n => (q n).mu) atTop (𝓝 p.mu) ∧
   Tendsto (fun n => (q n).nu) atTop (𝓝 p.nu):=by
 obtain ⟨L,l⟩:=hp.compact
 obtain ⟨M,hm⟩:=p.bounded
 have m z:=(le_abs_self _).trans (hm z)
 have m0:0≤M:=(hp.nonneg 1).trans (m _)
 let j (n:ℕ):=(n:ℝ)+1
 have jb n:1≤j n:=by simp [j]
 have jp n:0<j n:=one_pos.trans_le (jb n)
 let K:=L+M+1
 let bump t:=max 0 (min 1 (L+1-|t|))
 have b t:bump t∈Icc 0 1:=⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩
 have blow (z:TimeAxis) (h:0<p z):bump z.t=1:=by
  unfold bump
  rw [min_eq_left (by linarith only [l z h.ne']),max_eq_right zero_le_one]
 have bs t u:bump t-bump u ≤ |t-u| := by
  unfold bump
  rw [sub_le_iff_le_add',← max_add_add_right,← min_add_add_right]
  have a:=abs_sub_le u t 0
  rw [sub_zero,sub_zero,abs_sub_comm] at a
  exact max_le_max (le_add_of_nonneg_right (abs_nonneg _))
   (min_le_min (le_add_of_nonneg_right (abs_nonneg _)) (by linarith only [a]))
 let cone n (z:TimeAxis) t:=p ⟨t,z.g⟩-j n * |z.t-t|
 let c n z := ⨆ t,cone n z t
 have cone_le n z t:cone n z t≤M:=
  le_trans (sub_le_self _ (mul_nonneg (jp n).le (abs_nonneg _))) (m _)
 have cone_push n z t:cone n z t≤c n z:=
  le_ciSup ⟨M,forall_mem_range.mpr (cone_le n z)⟩ t
 have pc n z:p z≤c n z:=by simpa [cone] using cone_push n z z.t
 let Q n (z:TimeAxis):=c n z+bump z.t/j n
 have qp n z:p z≤Q n z:=
  (pc n z).trans (le_add_of_nonneg_right (div_nonneg (b _).1 (jp n).le))
 have q0 n z:0≤Q n z:=(hp.nonneg z).trans (qp n z)
 have bd n z : |Q n z| ≤ M+1:=
  (abs_of_nonneg (q0 n z)).trans_le (add_le_add (ciSup_le (cone_le n z))
   ((div_le_one (jp n)).mpr ((b _).2.trans (jb n))))
 have supp n z (h:Q n z≠0) : |z.t| ≤ K:=by
  by_contra! k
  have r:bump z.t=0:=
   max_eq_left ((min_le_right ..).trans (by unfold K at k; linarith only [k,m0]))
  apply lt_irrefl (0:ℝ)
  apply lt_of_lt_of_le (lt_of_le_of_ne (q0 n z) (Ne.symm h))
  unfold Q
  rw [r,zero_div,add_zero]
  apply ciSup_le; intro t
  unfold cone
  rw [sub_nonpos]
  by_cases e:p ⟨t,z.g⟩=0
  · exact e.trans_le (mul_nonneg (jp n).le (abs_nonneg _))
  have u : |t| ≤ L:=l _ e
  have d : |z.t| ≤ |z.t-t| + |t| := by simpa using abs_add_le (z.t-t) t
  exact (m _).trans ((show M ≤ |z.t-t| by
   unfold K at k; linarith only [k,u,d]).trans
    (le_mul_of_one_le_left (abs_nonneg _) (jb n)))
 have lip n (z y:TimeAxis) (h:F.res z.g=F.res y.g):
   Q n z≤Q n y+(j n+1)*|z.t-y.t| := by
  have s:c n z≤c n y+j n * |z.t-y.t| := by
   refine ciSup_le fun t => ?_
   have pzy:p ⟨t,z.g⟩=p ⟨t,y.g⟩:=hp.level (TimeType.ext rfl h)
   have d:=abs_sub_le y.t z.t t
   rw [abs_sub_comm y.t z.t] at d
   have u:=cone_push n y t
   unfold cone at u ⊢
   have:=jp n
   linear_combination pzy+u+j n*d
  have d:(bump z.t-bump y.t)/j n ≤ |z.t-y.t| :=
   (div_le_iff₀ (jp n)).mpr ((bs ..).trans (le_mul_of_one_le_right (abs_nonneg _) (jb n)))
  unfold Q; linear_combination s+d
 have same (z:TimeAxis) : ∀ᶠ y:TimeAxis in 𝓝 z,F.res y.g=F.res z.g:=
  (F.continuous_res.comp TimeType.continuous_g).continuousAt.eventually
   ((isOpen_discrete {F.res z.g}).mem_nhds rfl)
 have level n:Function.FactorsThrough (Q n) F.resTime:=by
  intro z y e
  have a:z.t=y.t:=by simpa using congrArg TimeType.t e
  have h:F.res z.g=F.res y.g:=by simpa using congrArg TimeType.g e
  apply le_antisymm
  · simpa [a] using lip n z y h
  · simpa [a] using lip n y z h.symm
 have lips n g:LipschitzWith ⟨j n+1,by linarith only [jp n]⟩ (fun t => Q n ⟨t,g⟩):=
  LipschitzWith.of_le_add_mul _ (fun t u => lip n _ _ rfl)
 have lsc n:LowerSemicontinuous (Q n):=by
  intro z a h
  have t:=((lips n z.g).continuous.tendsto z.t).comp (TimeType.continuous_t.tendsto z)
  filter_upwards [same z,t.eventually (lt_mem_nhds h)] with y e hy
  rw [level n (show F.resTime y=F.resTime ⟨y.t,z.g⟩ from TimeType.ext rfl e)]
  exact hy
 let q n:Profile:=
  { toFun:=Q n
    level':=⟨_,level n⟩
    meas:=fun g => (lips n g).continuous.measurable
    tail:=Tail.of_compact ⟨K,supp n⟩ ⟨_,bd n⟩ }
 refine ⟨q,fun n => ?_, ?_⟩
 · have comp:(q n).Compact:=⟨K,supp n⟩
   refine ⟨?_,⟨q0 n,comp,level n,comp.bv_iff.mpr fun g =>
    lipbv (lips n g) (fun _ e => supp n _ e)⟩,⟨⟨q0 n,comp⟩,lsc n⟩⟩
   have e:=half_pos (one_div_pos.mpr (jp n))
   refine ⟨_,e,?_⟩
   have t:Tendsto (fun u:TimeAxis => (j n+1)*|u.t|) (𝓝 1) (𝓝 0):=by
    simpa using (TimeType.continuous_t.abs.tendsto (1:TimeAxis)).const_mul (j n+1)
   filter_upwards [same 1,t.eventually (ge_mem_nhds e)] with u h t z hz
   have g:=lip n z (z*u) (by simp [h])
   rw [TimeType.mul_t,sub_add_cancel_left,abs_neg] at g
   have v:p z+1/j n≤Q n z:= add_le_add (pc n z) (by rw [blow z hz])

   change _≤Q n (z*u)
   linarith only [v,t,g]
 have ja:Tendsto j atTop atTop:=
  tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
 have hae : ∀ᵐ z,Tendsto (fun n => q n z) atTop (𝓝 (p z)):=by
  filter_upwards [hp.bv.ae_continuousAt] with z hz
  suffices hc:Tendsto (fun n => c n z) atTop (𝓝 (p z)) by
   have h:=hc.add ((tendsto_const_nhds (x:=bump z.t)).div_atTop ja)
   rw [add_zero] at h
   exact h
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n => h.trans_le (pc n z),
   fun a ha => ?_⟩
  obtain ⟨b,hb,d⟩:=exists_between ha
  have t:Tendsto (fun t => p ⟨t,z.g⟩) (𝓝 z.t) (𝓝 (p z)):=
   hz.tendsto.comp ((TimeType.continuous_mk continuous_id' continuous_const).tendsto _)
  obtain ⟨r,hr,g⟩:=Metric.mem_nhds_iff.mp (t.eventually (ge_mem_nhds hb))
  filter_upwards [ja.eventually (eventually_ge_atTop ((M-b)/r))] with n hn
  refine lt_of_le_of_lt (ciSup_le fun t => ?_) d
  rcases lt_or_ge |z.t-t| r with h|h
  · exact (sub_le_self _ (mul_nonneg (jp n).le (abs_nonneg _))).trans
     (@g t (by rwa [Metric.mem_ball,dist_comm,Real.dist_eq]))
  · dsimp [cone]
    exact sub_le_iff_le_add.mpr ((m _).trans (sub_le_iff_le_add'.mp
     (((div_le_iff₀ hr).mp hn).trans (mul_le_mul_of_nonneg_left h (jp n).le))))
 classical
 let K:Set TimeAxis:=TimeType.t ⁻¹' Icc (-K) K
 have hK:IsCompact K:=TimeType.isCompact_preimage_t isCompact_Icc
 let g:=K.indicator (fun _ => M+1)
 have bd (n z) : ‖q n z‖ ≤ g z:=by
  by_cases he:q n z=0
  · rw [he,norm_zero]
    exact indicator_nonneg (fun _ _ => by positivity) _
  have hz:z∈K:=abs_le.mp (supp n z he)
  rw [show g z=M+1 by exact indicator_of_mem hz _]
  exact bd n z
 refine ⟨tendsto_integral_of_dominated_convergence g
  (fun n => (q n).integrable.aestronglyMeasurable) ?_
  (fun n => Eventually.of_forall (bd n)) hae,?_⟩
 · exact (continuousOn_const.integrableOn_compact hK).integrable_indicator hK.measurableSet
 refine tendsto_integral_of_dominated_convergence (fun z => z.R*g z)
  (fun n => (q n).integrable_R.aestronglyMeasurable) ?_ ?_ (hae.mono fun _ h => h.const_mul _)
 · rw [show (fun z:TimeAxis => z.R*g z)=K.indicator (fun z => z.R*(M+1)) by
    ext z; by_cases hz:z∈K <;> simp [g,hz]]
   exact (integrable_indicator_iff hK.measurableSet).mpr
    (ContinuousOn.integrableOn_compact hK (TimeType.continuous_R.mul continuous_const).continuousOn)
 · intro n
   refine Eventually.of_forall fun z => ?_
   rw [norm_mul,Real.norm_of_nonneg z.R_pos.le]
   exact mul_le_mul_of_nonneg_left (bd n z) z.R_pos.le
end BSD.P2.Profile
end CurveBSD
end
noncomputable section
section
open Filter
namespace CurveBSD
namespace BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
namespace Walk
open MeasureTheory Real
abbrev Ω:=ℕ → TimeAxis
structure Game (F:Level) where
 k:Profile
 g:Profile
 hk:Good F k
 hg:Good F g
 hm:0<k.mu
namespace Game
variable (G:Game F)
def roll:Measure TimeAxis:=
 volume.withDensity (fun z ↦ ENNReal.ofReal (G.k z/G.k.mu))
def law:Measure Ω:=Measure.infinitePi (fun _ ↦ G.roll)
lemma k_div_nonneg (z:TimeAxis):0≤G.k z/G.k.mu:=
 div_nonneg (G.hk.nonneg z) G.hm.le
instance:IsProbabilityMeasure G.roll where
 measure_univ:=by
  rw [roll,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
   ← ofReal_integral_eq_lintegral_ofReal (G.k.integrable.div_const _)
    (ae_of_all _ G.k_div_nonneg),integral_div, ← mu,div_self G.hm.ne',
   ENNReal.ofReal_one]
instance:IsProbabilityMeasure G.law:=by
 unfold law; infer_instance
lemma integral_roll (f:TimeAxis → ℝ):
  ∫ z,f z ∂G.roll=(∫ z,G.k z*f z)/G.k.mu:=by
 rw [roll,integral_withDensity_eq_integral_toReal_smul (G.k.measurable.div_const G.k.mu).ennreal_ofReal
  (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
 simp [ENNReal.toReal_ofReal (G.k_div_nonneg _),div_mul_eq_mul_div,integral_div]
lemma integrable_roll {f:TimeAxis → ℝ} (hf:Integrable (fun z ↦ G.k z*f z)):
  Integrable f G.roll:=by
 rw [roll,integrable_withDensity_iff_integrable_smul' (G.k.measurable.div_const G.k.mu).ennreal_ofReal
  (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
 simpa [ENNReal.toReal_ofReal (G.k_div_nonneg _),div_mul_eq_mul_div] using hf.div_const G.k.mu
lemma eval (j:ℕ):MeasurePreserving (fun ω ↦ ω j) G.law G.roll:=
 measurePreserving_eval_infinitePi _ _
lemma ae_supp : ∀ᵐ ω ∂G.law, ∀ j,G.k (ω j)≠0:=by
 refine ae_all_iff.mpr fun j ↦ (G.eval j).quasiMeasurePreserving.ae
  (show ∀ᵐ z ∂G.roll,G.k z≠0 from ?_)
 rw [roll,ae_withDensity_iff (G.k.measurable.div_const G.k.mu).ennreal_ofReal]
 exact ae_of_all _ fun z hz he ↦ hz (by simp [he])
private lemma update (j:ℕ):
  MeasurePreserving (fun v ↦ Function.update v.1 j v.2) (G.law.prod G.roll) G.law:=by
 have hm:Measurable (fun v:Ω×TimeAxis ↦ Function.update v.1 j v.2):=by fun_prop
 refine ⟨hm,Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
 have h:(fun v:Ω×TimeAxis ↦ Function.update v.1 j v.2) ⁻¹' Set.pi s t =
   Set.pi (s.erase j) t ×ˢ {z | j∈s → z∈t j}:=by
  ext v
  simp only [Set.mem_preimage,Set.mem_prod,Set.mem_pi,Function.update_apply,
   Finset.mem_coe,Finset.mem_erase,Set.mem_ofPred]
  constructor
  · intro hv
    exact ⟨fun i hi ↦ by simpa [hi.1] using hv _ hi.2,fun hj ↦ by simpa using hv _ hj⟩
  · rintro ⟨ha,hb⟩ i hi
    split_ifs with he
    · subst i; exact hb hi
    · exact ha i ⟨he,hi⟩
 rw [Measure.map_apply hm (.pi s.countable_toSet fun i _ ↦ ht i),
  h,Measure.prod_prod,law,Measure.infinitePi_pi _ fun i _ ↦ ht i]
 by_cases hj:j∈s
 · simpa [hj] using Finset.prod_erase_mul _ (fun i ↦ G.roll (t i)) hj
 · simp [hj]
def inc (z:TimeAxis):Profile:=z.R•(G.k.mu•G.g).left z⁻¹
lemma good_inc (z:TimeAxis):Good F (G.inc z):=
 ((G.hg.smul G.hm.le).left _).smul z.R_pos.le
def cur (p:Profile) (n j:ℕ) (ω:Ω):Profile:=
 (n:ℝ)•p + ∑ i∈Finset.range j,G.inc (ω i)
lemma good_cur (hp:Good F p) (n j:ℕ) (ω:Ω):
  Good F (G.cur p n j ω):=
 (hp.smul (by positivity)).add (.sum (fun _ _ ↦ G.good_inc _))
lemma cur_update (p:Profile) (n j:ℕ) (ω:Ω) (z:TimeAxis):
  G.cur p n (j+1) (Function.update ω j z)=G.cur p n j ω+G.inc z:=by
 rw [cur,Finset.sum_range_succ,Function.update_self,cur, ← add_assoc]
 congr 2
 exact Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.mem_range.mp hi).ne]
private lemma inc_supp {M R:ℝ} (hM:G.g.RadialSupp M)
  {z:TimeAxis} (hz : |z.t| ≤ R):
  (G.inc z).RadialSupp (R+M):=by
 intro x hx
 have:G.g (z*x)≠0:=by contrapose! hx; simp [inc,hx]
 refine le_trans ?_ (add_le_add hz (hM _ this))
 simpa using abs_add_le (-z.t) (z*x).t
lemma cur_bounds (hp:Good F p) (R:ℝ):
  ∃ S C D:ℝ, ∀ (n j:ℕ) (ω:Ω),(∀ i<j, |(ω i).t| ≤ R) →
   (G.cur p n j ω).RadialSupp S ∧ ∀ x, ‖G.cur p n j ω x‖ ≤ n*C+j*D:=by
 obtain ⟨M,hM⟩:=G.hg.compact
 obtain ⟨N,hN⟩:=hp.compact
 obtain ⟨C,hC⟩:=p.bounded
 obtain ⟨B,hB⟩:=(G.k.mu•G.g).bounded
 refine ⟨max N (R+M),C,exp R*B,fun n j ω hω ↦ ⟨?_,fun x ↦ ?_⟩⟩
 · apply ((RadialSupp.smul hN _).mono (le_max_left ..)).add
   intro x hx
   rw [sum_apply] at hx
   obtain ⟨i,hi,hi'⟩:=Finset.exists_ne_zero_of_sum_ne_zero hx
   exact (G.inc_supp hM (hω _ (Finset.mem_range.mp hi)) x hi').trans (le_max_right ..)
 · rw [cur,add_apply,smul_apply,sum_apply]
   refine (norm_add_le ..).trans (add_le_add ?_ ?_)
   · rw [norm_mul,norm_natCast]
     exact mul_le_mul_of_nonneg_left (hC x) (by positivity)
   · have h i (hi:i∈Finset.range j) : ‖G.inc (ω i) x‖ ≤ exp R*B:=by
      rw [inc,smul_apply,norm_mul,norm_of_nonneg (ω i).R_pos.le]
      exact mul_le_mul (exp_le_exp.mpr ((le_abs_self _).trans
       (hω _ (Finset.mem_range.mp hi)))) (hB _) (norm_nonneg _) (exp_pos _).le
     simpa using norm_sum_le_of_le _ h
lemma mean_tendsto {f:ℕ → Profile} {S C:ℝ}
  (hs : ∀ n,(f n).RadialSupp S) (hb : ∀ n x, ‖f n x‖ ≤ C)
  (ht : ∀ᵐ x,Tendsto (fun n ↦ f n x) atTop (𝓝 (p x))):
  Tendsto (fun n ↦ ∫ x, |f n x-p x|) atTop (𝓝 0):=by
 rw [← integral_zero (α:=TimeAxis) (μ:=volume) (G:=ℝ)]
 refine tendsto_integral_of_dominated_convergence _
  (fun n ↦ (f n-p).measurable.norm.aestronglyMeasurable)
  ((integrable_slab S C).add p.integrable.norm) ?_ ?_
 · refine fun n ↦ ae_of_all _ fun x ↦ ?_
   simpa using (norm_sub_le (f n x) (p x)).trans (add_le_add_left
    (by
     show ‖f n x‖ ≤ (slab S).indicator (fun _ ↦ C) x
     by_cases hx:x∈slab S
     · simpa [hx] using hb n x
     · simp [hx,not_ne_iff.mp (mt (hs n x) hx)]) _)
 · filter_upwards [ht] with x hx
   simpa using (hx.sub_const (p x)).norm
lemma measurable_cur (h:Bounds F P E) (hp:Good F p) (n j:ℕ):
  Measurable (fun ω ↦ E (G.cur p n j ω)):=by
 apply LowerSemicontinuous.measurable
 intro ω b hb
 obtain ⟨c,hbc,hc⟩:=exists_between hb
 refine eventually_iff_seq_eventually.mpr fun u hu ↦ ?_
 have ht:Continuous (fun v:Ω ↦ ∑ i∈Finset.range j, |(v i).t|):=continuous_finsetSum _ (fun i _ => (TimeType.continuous_t.comp (continuous_apply i)).abs)
 obtain ⟨R,hR⟩:=((ht.tendsto _).comp hu).bddAbove_range
 obtain ⟨S,C,D,hbnd⟩:=G.cur_bounds hp R
 have hbnd' m:=hbnd n j (u m) fun i hi ↦ le_trans
  (Finset.single_le_sum (fun i _ ↦ abs_nonneg ((u m) i).t) (Finset.mem_range.mpr hi))
  (hR (Set.mem_range_self m))
 refine (h.lsc (G.good_cur hp n j ω) (fun m ↦ G.good_cur hp n j (u m))
  ⟨S,fun m ↦ (hbnd' m).1⟩ (mean_tendsto (fun m ↦ (hbnd' m).1)
   (fun m ↦ (hbnd' m).2) ?_) _ hc).mono fun _ hm ↦ hbc.trans_le hm
 filter_upwards [ae_all_iff.mpr (fun i ↦
  (measurePreserving_mul_left volume (ω i)).quasiMeasurePreserving.ae
   G.hg.bv.ae_continuousAt)] with x hx
 simp only [cur,add_apply,sum_apply]
 refine tendsto_const_nhds.add (tendsto_finsetSum _ fun i _ ↦ ?_)
 simp only [inc,smul_apply,left_apply,inv_inv]
 have hR:Continuous TimeType.R (X:=TimeAxis):=TimeType.continuous_R
 have hi:=tendsto_pi_nhds.mp hu i
 exact ((hR.tendsto _).comp hi).mul
  (tendsto_const_nhds.mul ((hx i).tendsto.comp (hi.mul_const x)))
def M (E:Profile → ℝ) (p:Profile) (n j:ℕ):ℝ:=
 ∫ ω,E (G.cur p n j ω) ∂G.law
def d (E:Profile → ℝ):ℝ:=G.k.mu*G.k.nu*E G.g
def b (E:Profile → ℝ):ℝ := √(E G.g*E G.k)
private lemma cauchy {f:Ω → ℝ}
  (hi:Integrable f G.law) (hf : ∀ ω,0≤f ω):
  Integrable (fun ω ↦ √(f ω)) G.law ∧
  (∫ ω, √(f ω) ∂G.law) ≤ √(∫ ω,f ω ∂G.law):=by
 have hs:Integrable (fun ω ↦ √(f ω)) G.law:=by
  refine (hi.add (integrable_const 1)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact continuous_sqrt.comp_aestronglyMeasurable hi.1
  · rw [norm_of_nonneg (sqrt_nonneg _),Pi.add_apply]
    nlinarith [sq_sqrt (hf ω)]
 let s := ∫ ω, √(f ω) ∂G.law
 have hv:=integral_mono (hs.const_mul (2*s)) (hi.add (integrable_const (s^2)))
  (fun ω ↦ show 2*s*√(f ω)≤f ω+s^2 by
   nlinarith [sq_sqrt (hf ω),sq_nonneg (s - √(f ω))])
 rw [integral_const_mul,integral_add' hi (integrable_const _),integral_const,
  probReal_univ,one_smul] at hv
 exact ⟨hs,le_sqrt_of_sq_le (by unfold s at hv; linarith)⟩
lemma b_nonneg:0≤G.b E:=sqrt_nonneg _
variable (h:Bounds F P E)
include h
lemma M_nonneg (hp:Good F p) (n j:ℕ):0≤G.M E p n j:=
 integral_nonneg fun ω ↦ h.nonneg (G.good_cur hp n j ω)
lemma d_nonneg:0≤G.d E:=
 mul_nonneg (mul_nonneg G.hm.le G.hk.nu_nonneg) (h.nonneg G.hg)
lemma step (hp:Good F p):
  Integrable (fun z ↦ E (p+G.inc z)) G.roll ∧
  (∫ z,E (p+G.inc z) ∂G.roll)≤E p+G.d E+2*G.b E * √(E p):=by
 obtain ⟨hi,hj⟩:=h.restrict hp (G.hg.smul G.hm.le) G.hk
 refine ⟨G.integrable_roll hi, ?_⟩
 rw [h.scale G.hg G.hm.le,mul_assoc (E p),sqrt_mul (h.nonneg hp),
  mul_assoc (G.k.mu^2),sqrt_mul (sq_nonneg _),sqrt_sq G.hm.le] at hj
 rw [integral_roll,div_le_iff₀ G.hm]
 exact hj.trans_eq (by unfold d b; ring)
lemma recursion (hp:Good F p) (n j:ℕ)
  (hi:Integrable (fun ω ↦ E (G.cur p n j ω)) G.law):
  Integrable (fun ω ↦ E (G.cur p n (j+1) ω)) G.law ∧
  G.M E p n (j+1)≤G.M E p n j+G.d E+2*G.b E * √(G.M E p n j):=by
 obtain ⟨hs,hc⟩:=G.cauchy hi (fun ω ↦ h.nonneg (G.good_cur hp n j ω))
 let resample (v:Ω×TimeAxis):=Function.update v.1 j v.2
 let f:=fun ω ↦ E (G.cur p n j ω)
 let cost:=fun ω ↦ E (G.cur p n (j+1) ω)
 let sample:=cost∘resample
 have hm:Measurable cost:=G.measurable_cur h hp n _
 have hsmpl:StronglyMeasurable sample:=
  (hm.comp (G.update j).measurable).stronglyMeasurable
 let bound ω:=f ω+G.d E+2*G.b E * √(f ω)
 have hbound:Integrable bound G.law:=
  (hi.add (integrable_const _)).add (hs.const_mul _)
 have hstep ω:
   Integrable (fun z ↦ sample (ω,z)) G.roll ∧
   (∫ z,sample (ω,z) ∂G.roll)≤bound ω:=by
  simp only [sample,cost,resample,Function.comp_apply,cur_update]
  exact G.step h (G.good_cur hp n j ω)
 have hj:Integrable sample (G.law.prod G.roll):=by
  rw [integrable_prod_iff hsmpl.aestronglyMeasurable]
  refine ⟨ae_of_all _ fun ω ↦ (hstep ω).1, ?_⟩
  have h0 v : 0 ≤ sample v := h.nonneg (G.good_cur hp ..)
  simp_rw [norm_of_nonneg (h0 _)]
  refine hbound.mono' ?_ (ae_of_all _ fun ω ↦ ?_)
  · exact (StronglyMeasurable.integral_prod_right' hsmpl).aestronglyMeasurable
  · rw [norm_of_nonneg (integral_nonneg (fun _ ↦ h0 _))]
    exact (hstep ω).2
 refine ⟨((G.update j).integrable_comp hm.aestronglyMeasurable).mp hj, ?_⟩
 calc
  _ = ∫ v,sample v ∂G.law.prod G.roll:=by
   exact (congrArg (fun μ ↦ ∫ ω,cost ω ∂μ) (G.update j).map_eq).symm.trans
    (integral_map (G.update j).measurable.aemeasurable hm.aestronglyMeasurable)
  _=_:=integral_prod sample hj
  _ ≤ ∫ ω,bound ω ∂G.law:=integral_mono hj.integral_prod_left hbound fun ω ↦ (hstep ω).2
  _≤_:=by
   unfold bound f
   have ha:Integrable (fun ω ↦ E (G.cur p n j ω)+G.d E) G.law:=hi.add (integrable_const _)
   rw [integral_add ha (hs.const_mul _),integral_const_mul,
    integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul]
   exact add_le_add_right (mul_le_mul_of_nonneg_left hc
    (mul_nonneg (by norm_num) G.b_nonneg)) _
lemma integrable_cur (hp:Good F p) (n j:ℕ):
  Integrable (fun ω ↦ E (G.cur p n j ω)) G.law:=by
 induction j with
 | zero => simp only [cur,Finset.range_zero,Finset.sum_empty]; exact integrable_const _
 | succ j ih => exact (G.recursion h hp n j ih).1
private lemma iterate_aux (hp:Good F p) (n j:ℕ) (hj:j≤n):
  √(G.M E p n j+(n-j:ℝ)*G.d E) ≤ √(n^2*E p+n*G.d E)+j*G.b E:=by
 induction j with
 | zero =>
   simp [M,cur,h.scale hp (Nat.cast_nonneg n)]
 | succ j ih =>
   have hj':j≤n:=by omega
   let V:=G.M E p n j+(n-j:ℝ)*G.d E
   have hv:G.M E p n j≤V:=le_add_of_nonneg_right
    (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hj')) (G.d_nonneg h))
   have hv':0≤V:=(G.M_nonneg h hp n j).trans hv
   rw [Nat.cast_succ,add_mul,one_mul, ← add_assoc]
   have hb:=G.b_nonneg (E:=E)
   refine le_trans ?_ (add_le_add_left (ih hj') _)
   rw [sqrt_le_iff]
   refine ⟨by positivity, ?_⟩
   calc
    _≤V+2*G.b E * √(G.M E p n j):=by
     unfold V
     linarith [(G.recursion h hp n j (G.integrable_cur h hp ..)).2]
    _≤V+2*G.b E * √V:=by gcongr
    _≤(√V+G.b E)^2:=by nlinarith [sq_sqrt hv']
lemma iterate (hp:Good F p) {n:ℕ} (hn:0<n):
  √(G.M E p n n)/n ≤ √(E p+G.d E/n)+G.b E:=by
 rw [div_le_iff₀' (by positivity)]
 have eqn:n^2*E p+n*G.d E=n^2*(E p+G.d E/n):=by field_simp
 have hv:=G.iterate_aux h hp n n le_rfl
 rwa [sub_self,zero_mul,add_zero,eqn,sqrt_mul (sq_nonneg _),
  sqrt_sq (by positivity), ← mul_add] at hv
end Game
end Walk
end BSD.P2.Amplification
namespace BSD.P2.Amplification
open Profile Filter
open scoped Topology
variable {F:Level} {P:Set Nat.Primes} {E:Profile → ℝ}
variable {p q r:Profile}
open MeasureTheory Real
namespace Walk.Game
open ProbabilityTheory
variable (G:Game F)
def harvest (p:Profile) (n:ℕ) (ω:Ω):Profile:=
 (n:ℝ)⁻¹•G.cur p n n ω
def target (p:Profile):Profile:=
 p+G.k.transpose.convolve G.g
lemma good_harvest (hp:Good F p) (n:ℕ) (ω:Ω):
  Good F (G.harvest p n ω):=
 (G.good_cur hp ..).smul (by positivity)
lemma good_target (hp:Good F p):Good F (G.target p):=
 hp.add (G.hk.transpose.convolve G.hg)
private lemma inc_integral (x:TimeAxis):
  ∫ z,G.inc z x ∂G.roll=G.k.transpose.convolve G.g x:=by
 rw [integral_roll,div_eq_iff G.hm.ne',convolve_apply, ← integral_mul_const,
  ← integral_inv_eq_self]
 congr 1
 ext z
 simp [inc]
 ring
private lemma inc_integrable (x:TimeAxis):
  Integrable (fun z ↦ G.inc z x) G.roll:=by
 apply G.integrable_roll
 obtain ⟨C,hC⟩:=(G.k.mu•G.g).bounded
 have eqn z:G.k z*G.inc z x=z.R*G.k z*(G.k.mu•G.g) (z*x):=by
  simp [inc]; ring
 simp_rw [eqn]
 exact G.k.integrable_R.mul_bdd
  ((G.k.mu•G.g).measurable.comp (by fun_prop)).aestronglyMeasurable (ae_of_all _ fun _ ↦ hC _)
private lemma iid {α:Type*} [MeasurableSpace α] {μ:Measure α} [IsProbabilityMeasure μ]
  {f:α → ℝ} (hm:Measurable f) (hi:Integrable f μ):
  let ν:=Measure.infinitePi (fun _:ℕ ↦ μ)
  ∀ᵐ ω ∂ν,Tendsto (fun n ↦ (∑ i∈Finset.range n,f (ω i))/n)
   atTop (𝓝 (∫ z,f z ∂μ)):=by
 intro ν
 have he i:MeasurePreserving (fun ω ↦ ω i) ν μ:=measurePreserving_eval_infinitePi _ _
 have hind:iIndepFun (fun i ω ↦ ω i) ν:=by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (fun i ↦ (he i).measurable)]
  simp [ν,Measure.infinitePi_map_eval]
 have hident i:IdentDistrib (fun ω ↦ f (ω i)) f ν μ:=by
  refine ⟨(hm.comp (he i).measurable).aemeasurable,hm.aemeasurable, ?_⟩
  exact (Measure.map_map hm (he i).measurable).symm.trans (congrArg (Measure.map f) (he i).map_eq)
 rw [← (hident 0).integral_eq]
 refine strong_law_ae_real (μ:=ν) (fun i ω ↦ f (ω i)) ?_ ?_ ?_
 · exact (hident 0).symm.integrable_snd hi
 · exact (fun _ _ h ↦ (hind.indepFun h).comp hm hm)
 · exact (fun i ↦ (hident i).trans (hident 0).symm)
lemma pointwise (p:Profile) (x:TimeAxis):
  ∀ᵐ ω ∂G.law,Tendsto (fun n ↦ G.harvest p n ω x) atTop (𝓝 (G.target p x)):=by
 have hm:Measurable (fun z ↦ G.inc z x):=by
  simp only [inc,smul_apply,left_apply,inv_inv]
  exact TimeType.measurable_R.mul (measurable_const.mul (G.g.measurable.comp (measurable_id.mul_const x)))
 filter_upwards [iid hm (G.inc_integrable x)] with ω hω
 rw [target,add_apply, ← inc_integral]
 refine (tendsto_const_nhds.add hω).congr' ?_
 filter_upwards [eventually_gt_atTop 0] with n hn
 simp only [harvest,cur,smul_apply,add_apply,sum_apply]
 field_simp
lemma ae_pointwise (p:Profile):
  ∀ᵐ ω ∂G.law, ∀ᵐ x,Tendsto (fun n ↦ G.harvest p n ω x) atTop (𝓝 (G.target p x)):=by
 rw [Measure.ae_ae_comm]
 · exact ae_of_all _ (G.pointwise p)
 · refine measurableSet_tendsto_fun (fun n ↦ ?_) ((G.target p).measurable.comp measurable_snd)
   simp only [harvest,cur,smul_apply,add_apply,sum_apply,inc,left_apply]
   have := @Profile.measurable; have := @TimeType.measurable_R.{0}; fun_prop
lemma ae_tendsto (hp:Good F p):
  ∃ S, ∀ᵐ ω ∂G.law,(∀ n,(G.harvest p n ω).RadialSupp S) ∧
   Tendsto (fun n ↦ ∫ x, |G.harvest p n ω x-G.target p x|) atTop (𝓝 0):=by
 obtain ⟨R,hR⟩:=G.hk.compact
 obtain ⟨S,C,D,hb⟩:=G.cur_bounds hp R
 refine ⟨S, ?_⟩
 filter_upwards [G.ae_supp,G.ae_pointwise p] with ω hω ht
 have hb' n:=hb n n ω (fun i _ ↦ hR _ (hω i))
 have hs n:(G.harvest p n ω).RadialSupp S:=(hb' n).1.smul _
 refine ⟨hs,mean_tendsto (C := |C+D|) hs (fun n x ↦ ?_) ht⟩
 rcases n.eq_zero_or_pos with rfl|hn
 · simp [harvest]
 · rw [harvest,smul_apply,norm_mul,norm_inv,norm_natCast]
   refine le_trans ?_ (le_abs_self _)
   rw [inv_mul_le_iff₀ (by positivity),mul_add]
   exact (hb' n).2 x
lemma inequality (h:Bounds F P E) (hp:Good F p):
  √(E (G.target p)) ≤ √(E p)+G.b E:=by
 let f n ω:=E (G.harvest p n ω)
 let a:=E (G.target p)
 have hscale n ω:f n ω=(n:ℝ)⁻¹^2*E (G.cur p n n ω):=
  h.scale (G.good_cur hp ..) (by positivity)
 have hi n:Integrable (f n) G.law:=by
  rw [funext (hscale n)]
  exact (G.integrable_cur h hp n n).const_mul _
 have hj n:Integrable (fun ω ↦ min (f n ω) a) G.law:=(hi n).inf (integrable_const _)
 have ht:Tendsto (fun n ↦ ∫ ω,min (f n ω) a ∂G.law) atTop (𝓝 a):=by
  have:a = ∫ _ω,a ∂G.law:=by simp
  refine (tendsto_integral_of_dominated_convergence _ (fun n ↦ (hj n).1)
   (integrable_const a) ?_ ?_).mono_right (le_of_eq (congrArg nhds this.symm))
  · intro n
    refine ae_of_all _ fun ω ↦ ?_
    have h0 : 0 ≤ min (f n ω) a :=
     le_min (h.nonneg (G.good_harvest hp ..)) (h.nonneg (G.good_target hp))
    rw [norm_of_nonneg h0]
    exact min_le_right ..
  · obtain ⟨S,hS⟩:=G.ae_tendsto hp
    filter_upwards [hS] with ω hω
    refine tendsto_order.2 ⟨fun b hb ↦ ?_,fun b hb ↦ Eventually.of_forall
     fun _ ↦ (min_le_right ..).trans_lt hb⟩
    obtain ⟨c,hbc,hc⟩:=exists_between hb
    filter_upwards [h.lsc (G.good_target hp) (fun n ↦ G.good_harvest hp n ω)
     ⟨S,hω.1⟩ hω.2 _ hc] with n hn
    exact lt_min (hbc.trans_le hn) hb
 have hu:Tendsto (fun n:ℕ ↦ E p+G.d E/n) atTop (𝓝 (E p)):=by
  simpa using (tendsto_const_nhds (x:=E p)).add (tendsto_const_div_atTop_nhds_zero_nat (G.d E))
 refine le_of_tendsto_of_tendsto ht.sqrt (hu.sqrt.add_const _) ?_
 filter_upwards [eventually_gt_atTop 0] with n hn
 refine (sqrt_le_sqrt (integral_mono (hj n) (hi n) fun _ ↦ min_le_left ..)).trans ?_
 simp_rw [hscale]
 rw [integral_const_mul,sqrt_mul (sq_nonneg _),sqrt_sq (by positivity),
  ← div_eq_inv_mul]
 exact G.iterate h hp hn
end Walk.Game
variable (h:Bounds F P E)
variable {g:Profile}
include h
lemma Bounds.zero:E 0=0:=by
 simpa using h.scale (p:=0) Phase.zero (le_refl 0)
lemma Bounds.sqrt_convolve {f:Profile} (hp:Good F p) (hf:Good F f)
  (hg:Good F g):
  √(E (p+f.convolve g)) ≤ √(E p) + √(E f*E g):=by
 rcases hf.transpose.mu_nonneg.eq_or_lt with hz | hm
 · have hzero:f.toFun =ᵐ[volume] 0:=
    (nu_eq_zero_iff hf.nonneg).mp (by simpa using hz.symm)
   have:f.convolve g=0:=by
    apply Profile.ext; intro z
    rw [convolve_apply,zero_apply]
    apply integral_eq_zero_of_ae
    filter_upwards [hzero] with x hx using mul_eq_zero_of_left hx _
   rw [this,add_zero]
   exact le_add_of_nonneg_right (sqrt_nonneg _)
 let G:Walk.Game F:=⟨_,_,hf.transpose,hg,hm⟩
 simpa only [Walk.Game.target,Walk.Game.b,G,transpose_transpose,
  h.transpose hf,mul_comm (E g)] using G.inequality h hp
lemma Bounds.convolve_le {f:Profile} (hf:Good F f) (hg:Good F g):
  E (f.convolve g)≤E f*E g:=by
 have:=h.sqrt_convolve Phase.zero hf hg
 rwa [zero_add,h.zero,sqrt_zero,zero_add,
  sqrt_le_sqrt_iff (mul_nonneg (h.nonneg hf) (h.nonneg hg))] at this
end BSD.P2.Amplification
end CurveBSD
end
namespace CurveBSD
open Finset
open scoped Classical BigOperators
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
def cap (c t:ℝ):=max (c-t) 0
lemma cap_nonneg (c t):0≤cap c t:=le_max_right ..
lemma cap_le {c t} (hc:c≤1) (ht:0≤t):cap c t≤1:=
 max_le ((sub_le_self _ ht).trans hc) zero_le_one
lemma cap_anti (c):Antitone (cap c):=fun _ _ h ↦ max_le_max (sub_le_sub_left h _) le_rfl
lemma cap_add (c) {u v} (h:u≤v):cap c u≤cap c v+(v-u):=
 max_le (by linarith [show c-v≤cap c v from le_max_left ..])
  (by linarith [cap_nonneg c v])
lemma cap_sq_step (c t) {e:ℝ} (he:0≤e):
  (cap c t)^2-(cap c (t+e))^2-2*e*cap c (t+e)∈Set.Icc (0:ℝ) (e^2):=by
 unfold cap
 rcases le_total 0 (c-(t+e)) with h|h
 · rw [max_eq_left h,max_eq_left (by linarith)]
   constructor
   · nlinarith
   · apply le_of_eq; ring
 · rw [max_eq_right h]
   simpa [cap] using (show (cap c t)^2∈Set.Icc (0:ℝ) (e^2) from
    ⟨sq_nonneg _,pow_le_pow_left₀ (cap_nonneg c t) (max_le (by linarith) he) 2⟩)
lemma e_icc {α:Type} [Fintype α] [Nonempty α] {a b} {f:α → ℝ}
  (h : ∀ x,f x∈Set.Icc a b):(𝔼 x,f x)∈Set.Icc a b:=by
 constructor
 · rw [← Fintype.expect_const (ι:=α) a]
   exact expect_le_expect (fun x _ ↦ (h x).1)
 · rw [← Fintype.expect_const (ι:=α) b]
   exact expect_le_expect (fun x _ ↦ (h x).2)
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r)
lemma e_diff (f:ℝ → ℝ):
  𝔼 a,(f (M.lower a)-f (M.upper a))=M.step*(f 0-f 1):=by
 rw [expect_eq_sum_div_card,card_univ,M.card_age]
 let g (n:ℕ):=f (n*M.step)
 have ge (a:M.Age):f (M.upper a)=g (a.val+1):=by simp [g,upper,lower,add_mul]
 simp_rw [ge]
 rw [show (∑ a:M.Age,(f (M.lower a)-g (a.val+1)))=g 0-g M.n
  from (Fin.sum_univ_eq_sum_range (fun n ↦ g n-g (n+1)) M.n).trans (sum_range_sub' g M.n)]
 simp only [g,Nat.cast_zero,zero_mul]
 rw [mul_comm _ M.step,M.step_mul,step]
 ring
lemma e_face {c} (hc:c≤1):
  (cap c 0)^2-2*(𝔼 a,cap c (M.upper a))∈Set.Icc (0:ℝ) M.step:=by
 have h (a:M.Age):
   (cap c (M.lower a))^2-(cap c (M.upper a))^2-2*M.step*cap c (M.upper a)
    ∈ Set.Icc (0:ℝ) (M.step^2):=cap_sq_step _ _ M.step_pos.le
 have e:=e_icc h
 rw [expect_sub_distrib,M.e_diff (fun t ↦ (cap c t)^2), ← mul_expect,
   show cap c 1=0 from max_eq_right (by linarith)] at e
 constructor
 · apply le_of_mul_le_mul_left _ M.step_pos
   linarith [e.1]
 · apply le_of_mul_le_mul_left _ M.step_pos
   linarith [e.2]
def room (x:M.Ages) (i:WithBot ι):=
 1 - ∑ l∈univ.erase i,M.upper (x l)
lemma room_le (x i):M.room x i≤1:=
 sub_le_self _ (sum_nonneg fun _ _ ↦ (M.upper_pos _).le)
lemma ξ_update (x i a):
  M.ξ (Function.update x i a)=cap (M.room x i) (M.upper a):=by
 have : ∑ l∈univ.erase i,M.upper (Function.update x i a l) =
   ∑ l∈univ.erase i,M.upper (x l):=
  sum_congr rfl fun l hl ↦ by rw [Function.update_of_ne (mem_erase.mp hl).1]
 rw [ξ,cap,room, ← sum_erase_add _ _ (mem_univ i),this,Function.update_self,sub_add_eq_sub_sub]
def face (x:M.Ages) (i):=(cap (M.room x i) 0)^2
lemma face_le (x i):M.face x i≤1:=
 pow_le_one₀ (cap_nonneg _ _) (cap_le (M.room_le ..) le_rfl)
lemma ξ_sq_face (x i a):
  M.ξ (Function.update x i a)^2≤M.face x i:=by
 rw [M.ξ_update]
 exact pow_le_pow_left₀ (cap_nonneg _ _) (cap_anti _ (M.upper_pos _).le) _
lemma ξ_sq_lower (x i a):
  M.face x i≤M.ξ (Function.update x i a)^2+2*M.upper a:=by
 rw [face,M.ξ_update]
 have h:=(M.upper_pos a).le
 set c:=M.room x i
 set t:=M.upper a
 have hc:c≤1:=M.room_le ..
 have d:cap c 0-cap c t≤t:=by linarith [cap_add c h]
 have s:cap c 0+cap c t≤2:=by linarith [cap_le hc h,cap_le hc (le_refl 0)]
 linarith [mul_le_mul d s (add_nonneg (cap_nonneg _ _) (cap_nonneg _ _)) h]
lemma e_face_all (i):
  (𝔼 x,M.face x i)-2*M.μ∈Set.Icc (0:ℝ) M.step:=by
 rw [μ, ← e_update M.ξ i]
 simp only [M.ξ_update]
 rw [mul_expect, ← expect_sub_distrib]
 exact e_icc (fun x ↦ M.e_face (M.room_le x i))
lemma old_update (i x a) (h:M.Old (Set.Iio i) x):
  M.Old (Set.Iio i) (Function.update x i a):=by
 intro l hl
 rw [Function.update_of_ne (Set.mem_Iio.mp hl).ne]
 exact h l hl
def slice (x:M.Ages) (i) (y):=
 (𝔼 a,ind (M.Old (Set.Iio i) (Function.update x i a)∧a∈M.young y) *
  M.ξ (Function.update x i a)^2)/y
def floor (x:M.Ages) (i):=
 max (M.face x i-2*r.ε-ind (¬ M.Old (Set.Iio i) x)) 0
lemma floor_nonneg (x i):0≤M.floor x i:=le_max_right ..
lemma slice_bounds (x i) {y} (hy:M.Point y) (he:y≤r.ε) (yp:0<y):
  M.slice x i y∈Set.Icc (M.floor x i) (M.face x i):=by
 rw [Set.mem_Icc,slice,floor,max_le_iff]
 refine ⟨⟨(le_div_iff₀' yp).mpr ?_,div_nonneg (expect_nonneg
  (fun _ _ ↦ mul_nonneg (ind_nonneg _) (sq_nonneg _))) yp.le⟩,(div_le_iff₀' yp).mpr ?_⟩
 · rw [← M.e_young hy,expect_mul,M.e_young hy]
   apply expect_le_expect; intro a _
   by_cases ha:a∈M.young y
   · rw [ind_yes ha,one_mul]
     by_cases h:M.Old (Set.Iio i) x
     · rw [ind_no (not_not.mpr h),ind_yes ⟨M.old_update i x a h,ha⟩]
       linarith [M.ξ_sq_lower x i a,M.mem_young.mp ha]
     · rw [ind_yes h]
       exact le_trans (by linarith [M.face_le x i,r.ε_pos])
        (mul_nonneg (ind_nonneg _) (sq_nonneg _))
   · rw [ind_no ha,zero_mul]
     exact mul_nonneg (ind_nonneg _) (sq_nonneg _)
 · conv_rhs => lhs; rw [← M.e_young hy]
   rw [expect_mul]
   exact expect_le_expect fun a _ ↦
    mul_le_mul (ind_mono And.right) (M.ξ_sq_face ..) (sq_nonneg _) (ind_nonneg _)
lemma glow_slice:M.glow/r.ε=𝔼 x,M.slice x ⊥ r.ε:=by
 rw [M.glow_eq,energy, ← e_update _ ⊥]
 simp only [Function.update_self,slice,div_eq_mul_inv,expect_mul]
lemma floor_mean (i):
  2*M.μ-(r.D+2)*r.ε≤𝔼 x,M.floor x i:=by
 refine le_trans ?_ (expect_le_expect (fun x _ ↦
  show M.face x i-2*r.ε-ind (¬ M.Old (Set.Iio i) x)≤M.floor x i from le_max_left ..))
 simp only [expect_sub_distrib,Fintype.expect_const]
 linarith [(M.e_face_all i).1,M.young_loss (Set.Iio i)]
variable [M.Sharp]
lemma energy_rate (i) {a:ℝ}
  (ha:(1-3*r.ε)*(𝔼 x,M.floor x i)≤a)
  (hb:a≤𝔼 x,M.face x i):
  ((r.D+1).factorial:ℝ)*a∈Set.Icc (2-r.slack/100) (2+r.slack/100):=by
 have lo:=mul_le_mul_of_nonneg_left
  ((mul_le_mul_of_nonneg_left (M.floor_mean i) (by linarith [r.ε_le])).trans ha)
  (Nat.cast_nonneg (α:=ℝ) (r.D+1).factorial)
 have hi:=mul_le_mul_of_nonneg_left
  (show a≤2*M.μ+r.ε by linarith [(M.e_face_all i).2,M.step_le])
  (Nat.cast_nonneg (α:=ℝ) (r.D+1).factorial)
 have e:FACT r*r.ε≤r.slack/10000:=by
  rw [slack_eq]
  have:=mul_le_mul_of_nonneg_right (show FACT r≤FACT r^2 by nlinarith [one_fact r]) r.ε_pos.le
  linarith
 constructor
 · rw [FACT_eq] at e
   have q:0≤((r.D+1).factorial:ℝ)*(r.D+2)*r.ε^2:=by positivity
   have:=mul_le_mul_of_nonneg_left M.μ_scaled.2 r.ε_pos.le
   linarith [M.μ_scaled.1,big_slack r,r.ε_pos]
 · linarith [M.μ_scaled.2,mul_le_mul_of_nonneg_right (fac_le r) r.ε_pos.le,r.slack_pos]
private lemma ratios {e t a b c:ℝ}
  (ep:0≤e) (et:10000*e≤t) (ht:t≤1)
  (ha:a∈Set.Icc (1-e) 1) (hb:b∈Set.Icc (2-t/100) (2+t/100))
  (hc:c∈Set.Icc (2*(1-e)) 2):
  a*b/c∈Set.Icc (1-t/4) (1+t/4):=by
 rw [Set.mem_Icc] at *
 have cp:0<c:=by linarith
 rw [le_div_iff₀ cp,div_le_iff₀ cp]
 constructor
 · have:a*b≥(1-e)*(2-t/100):=mul_le_mul ha.1 hb.1 (by linarith) (by linarith)
   have:=mul_le_mul_of_nonneg_left hc.2 (show 0≤1-t/4 by linarith)
   nlinarith
 · have:a*b≤1*(2+t/100):=mul_le_mul ha.2 hb.2 (by linarith) zero_le_one
   have:=mul_le_mul_of_nonneg_left hc.1 (show 0≤1+t/4 by linarith)
   nlinarith
omit [M.Sharp] in
lemma k_le_N (M:Mesh r):(r.k:ℝ)≤r.N:=
 M.ok.k_L.trans ((le_self_pow₀ M.ok.one_le_L (by decide:100≠0)).trans M.ok.L_N)
omit [M.Sharp] in
lemma N_large (M:Mesh r):(3:ℝ)≤r.N:=
 le_trans (by exact_mod_cast r.three) M.k_le_N
lemma gain_ge (s:Stage r):(r.N:ℝ)^2≤M.gain s:=by
 have hs x:=M.slice_bounds x ⊥ M.ε_point le_rfl r.ε_pos
 have lo:=mul_le_of_le_one_left
  (expect_nonneg (s:=univ) (fun x _ ↦ M.floor_nonneg x ⊥))
  (show 1-3*r.ε≤1 by linarith [r.ε_pos])
 have ex:=(M.energy_rate ⊥ (lo.trans (expect_le_expect (fun x _ ↦ (hs x).1)))
  (expect_le_expect (fun x _ ↦ (hs x).2))).1
 rw [← M.glow_slice, ← mul_div_assoc] at ex
 have e:=(le_div_iff₀ r.ε_pos).mp
  ((show (1:ℝ)≤2-r.slack/100 by linarith [M.slack]).trans ex)
 have hf:(0:ℝ)<(r.D+1).factorial:=by exact_mod_cast Nat.factorial_pos _
 rw [one_mul] at e
 have hg:0<M.glow:=pos_of_mul_pos_right (r.ε_pos.trans_le e) hf.le
 calc
  _ ≤ s.Λ * r.ε := by
   rw [Round.ε,mul_one_div]
   apply (le_div_iff₀ (by exact_mod_cast r.k_pos)).mpr
   apply le_trans (mul_le_mul_of_nonneg_left M.k_le_N (sq_nonneg _))
   rw [← pow_succ]
   exact (pow_le_pow_right₀ M.ok.one_le_N (by decide:2+1≤10)).trans (M.ok.Λ_ten s)
  _≤_:=by
   rw [gain]
   apply le_trans (mul_le_mul_of_nonneg_left e (M.ok.Λ_pos s).le)
   rw [← mul_assoc]
   apply mul_le_mul_of_nonneg_right _ hg.le
   apply (le_div_iff₀ (M.σ_pos s)).mpr
   apply le_trans (mul_le_mul_of_nonneg_left (M.σ_le s)
    (mul_nonneg (M.ok.Λ_pos s).le hf.le))
   apply le_of_eq
   rw [Stage.T,Stage.m]
   field_simp [(M.ok.V_pos s).ne']
variable (s:Stage r) (P:M.Scheme s) (i:WithBot ι)
omit [M.Sharp] in
lemma power_eq (c:Chair r):
  M.power s P 0 i c =
   (if i=⊥ then 1 else 1-r.ε)/(2*s.v i) *
    𝔼 x,(P.pick i x c.1).p i c.2 *
     M.slice x i (probeDepth s i (P.pick i x c.1) c.2):=by
 rw [← M.e_power,e_prod,← e_update _ i,mul_expect]
 refine expect_congr rfl (fun x _ ↦ ?_)
 have up (a):P.pick i (Function.update x i a)=P.pick i x:=
  P.predict i (fun l hl ↦ Function.update_of_ne hl.ne ..)
 simp only [M.probe_iff,Function.update_self,up,ind_and,mul_assoc,← expect_mul,← mul_expect,
  slice]
 generalize expect (univ:Finset M.Age) (_:M.Age → ℝ)=B
 have:=((P.pick i x c.1).depth_pos M.ok i c.2)
 have:=s.depth_pos i
 cases i with
 | bot =>
   obtain ⟨hBxL,hBxN,hBxW,hBxtint,hBxε,hBxh,hBxℓ,hBxV,hBxm,hBxσ,hBxT,hBxΛ,hBxΔ⟩:=M.ok.positiveStage s
   rw [ite_eq_left rfl,ite_eq_left rfl,M.e_cols (M.mini_valid s (P.small ..).le),
    mini_len,p_bot,s.v_bot,probeDepth,← Stage.h]
   field_simp
 | coe i =>
   rw [ite_eq_right WithBot.coe_ne_bot,ite_eq_right WithBot.coe_ne_bot,M.e_cols (M.window_valid _),
    window_len,p_coe,s.v_coe,probeDepth]
   field_simp
def coeff (i:WithBot ι):=
 (if i=⊥ then 1 else 1-r.ε)/((r.D+2)*M.ν)
lemma coeff_pos:0<M.coeff i:=by
 have:=M.ν_pos
 have:=r.one_sub_pos
 unfold coeff
 split <;> positivity
def portionCost (c:Chair r) (x:M.Ages):=
 (P.pick i x c.1).p i c.2*M.slice x i (probeDepth s i (P.pick i x c.1) c.2)
omit [M.Sharp] in
lemma price (c:Chair r):
  (M.game s P i).price c=s.K i*(M.coeff i*𝔼 x,M.portionCost s P i c x):=by
 rw [M.price_eq s P i c 0,M.power_eq,M.ok.K_eq s i,coeff]
 unfold portionCost
 field_simp
omit [M.Sharp] in
lemma portionCost_bounds (c:Chair r) (x:M.Ages):
  M.portionCost s P i c x∈Set.Icc
   ((P.pick i x c.1).p i c.2*M.floor x i)
   ((P.pick i x c.1).p i c.2*M.face x i):=
 let h:=P.small i x c.1
 let b:=M.slice_bounds x i (M.probe_point s h.le c.2) (M.probe_small s h c.2)
  (M.probeDepth_pos ..)
 let hp:=((P.pick i x c.1).p_pos M.ok i c.2).le
 ⟨mul_le_mul_of_nonneg_left b.1 hp,mul_le_mul_of_nonneg_left b.2 hp⟩
lemma ratio {a:ℝ} (ha:(1-3*r.ε)*(𝔼 x,M.floor x i)≤a)
  (hb:a≤𝔼 x,M.face x i):
  M.coeff i*a∈Set.Icc (1-r.slack/4) (1+r.slack/4):=by
 have h:(if i=⊥ then 1 else 1-r.ε)∈Set.Icc (1-r.ε) 1:=by
  split <;> constructor <;> linarith [r.ε_pos]
 apply Set.mem_of_eq_of_mem _
  (ratios r.ε_pos.le (big_slack r) M.slack h (M.energy_rate i ha hb) M.ν_scaled)
 rw [coeff,FACT_eq]
 have hf:(0:ℝ)<(r.D+1).factorial:=by exact_mod_cast Nat.factorial_pos _
 field_simp
lemma price_lower (c:Chair r):s.T≤(M.game s P i).price c:=by
 rw [M.price]
 have h (x):=M.slice_bounds x i M.ε_point le_rfl r.ε_pos
 have hr:=(M.ratio i (mul_le_of_le_one_left
  (expect_nonneg fun x _ ↦ M.floor_nonneg x i)
  (show 1-3*r.ε≤1 by linarith [r.ε_pos]))
  (expect_le_expect fun x _ ↦ (h x).1.trans (h x).2)).1
 have:=M.ok.N_pos
 have:=M.coeff_pos i
 have:=M.ok.K_pos s i
 calc
  _ ≤ s.T^2 * (1 / (r.N:ℝ)^16 * (1/2)) := by
   have ht:=M.ok.T_pos s
   field_simp
   calc
    _≤(r.N:ℝ)^17:=by rw [pow_succ _ 16]; gcongr; linarith [M.N_large]
    _≤_:=by
     rw [M.ok.T_eq s]
     exact pow_le_pow_right₀ M.ok.one_le_N (by have:=M.ok.D_lo; omega)
  _ ≤ s.K i * (1 / (r.N:ℝ)^16 * (M.coeff i * 𝔼 x, M.floor x i)) := by
   gcongr 2
   · exact M.ok.K_ge_sq s i
   · linarith [M.slack]
  _≤_:=by
   rw [mul_left_comm (1/_),mul_expect]
   gcongr 2
   exact expect_le_expect fun x _ ↦ (mul_le_mul_of_nonneg_right
    ((P.pick i x c.1).p_lo M.ok i c.2) (M.floor_nonneg x i)).trans
    (M.portionCost_bounds s P i c x).1
omit [M.Sharp] in
lemma sum_portion (j:r.Bin) (x:M.Ages):
  (∑ t,M.portionCost s P i ⟨j,t⟩ x)∈Set.Icc
   (r.ε*((1-3*r.ε)*M.floor x i)) (r.ε*M.face x i):=by
 have h:=(P.pick i x j).p_budget M.ok i
 constructor
 · rw [← mul_assoc]
   refine (mul_le_mul_of_nonneg_right h.1 (M.floor_nonneg ..)).trans ?_
   rw [sum_mul]
   exact sum_le_sum fun t _ ↦ (M.portionCost_bounds s P i ⟨j,t⟩ x).1
 · refine le_trans (sum_le_sum fun t _ ↦ (M.portionCost_bounds s P i ⟨j,t⟩ x).2) ?_
   rw [← sum_mul]
   exact mul_le_mul_of_nonneg_right
    (h.2.trans (mul_le_of_le_one_right r.ε_pos.le r.one_sub_le)) (sq_nonneg _)
lemma price_rate (j:r.Bin):
  (∑ t,(M.game s P i).price ⟨j,t⟩)/(s.K i*r.ε) ∈
   Set.Icc (1-r.slack/4) (1+r.slack/4):=by
 have eq:(∑ t,(M.game s P i).price ⟨j,t⟩) =
   ∑ t:Fin ((M.game s P i).seats j),s.K i*(M.coeff i*𝔼 x,M.portionCost s P i ⟨j,t⟩ x):=
  sum_congr rfl fun t _ => M.price s P i ⟨j,t⟩
 rw [eq]
 simp only [← mul_sum,← expect_sum_comm]
 rw [mul_div_mul_left _ _ (M.ok.K_pos s i).ne',mul_div_assoc]
 apply M.ratio i
 · rw [le_div_iff₀' r.ε_pos,mul_expect,mul_expect]
   exact expect_le_expect fun x _ ↦ (M.sum_portion s P i j x).1
 · rw [div_le_iff₀' r.ε_pos,mul_expect]
   exact expect_le_expect fun x _ ↦ (M.sum_portion s P i j x).2
end Mesh
end BSD.H.Restrict.Geo
namespace BSD.H.Restrict.Geo
variable {ι:Type} {r:Round ι}
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (s:Stage r)
include M in
lemma budget (i) (A:r.Bin → Entry r):
  (∑ j, ∑ t:Fin (seats r),(A j).p i t.val)+areaAll s i≤1:=by
 have h:=sum_le_sum (s:=univ) (fun j _ ↦ ((A j).p_budget M.ok i).2)
 rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
  ← mul_assoc,mul_comm _ r.ε,r.ε_mul] at h
 nlinarith [M.areaAll_upper s i,M.ok.v_le s i,r.ε_pos,r.ε_le]
variable (P:M.Scheme s)
lemma seats_pos (i j):0<(M.game s P i).seats j:=pow_pos (by exact_mod_cast M.ok.N_pos) _
lemma total_seats (i):Fintype.card (M.game s P i).Seat≤r.N^8:=by
 simp only [Game.Seat,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin]
 change (∑ _j:r.Bin,r.N^6)≤_
 rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul]
 have hk:r.k≤r.N:=by exact_mod_cast M.k_le_N
 refine le_trans (Nat.mul_le_mul_right _ hk) ?_
 rw [← pow_succ']
 exact Nat.pow_le_pow_right (r.k_pos.trans_le hk) (by decide)
lemma seat_sum {k:ℕ} {g:Game k} {A:Type} [AddCommMonoid A] (f:g.Seat → A):
  (∑ p,f p) = ∑ j, ∑ t,f ⟨j,t⟩:=by
 trans ∑ p:(Σ j,Fin (g.seats j)),f (toLex p)
 · exact (Fintype.sum_equiv toLex _ _ (fun _ ↦ rfl)).symm
 · exact Fintype.sum_sigma _
variable [M.Sharp]
lemma price_upper (i j) : (M.game s P i).price j ≤ s.T^2 := by
 rw [M.price_eq s P i j 0]
 exact (div_le_iff₀ M.ν_pos).mpr (mul_le_mul_of_nonneg_left (M.power_le ..) (sq_nonneg _))
lemma price_one (i j):1≤(M.game s P i).price j:=
 (M.ok.T_one s).trans (M.price_lower ..)
lemma price_pos (i j):0<(M.game s P i).price j:=
 zero_lt_one.trans_le (M.price_one ..)
lemma count_pos (i j):0<(M.game s P i).count j:=by
 have hk:(3:ℝ)≤r.k:=by exact_mod_cast r.three
 exact Nat.floor_pos.mpr (one_le_mul_of_one_le_of_one_le (by linarith) (M.price_one ..))
lemma count_ratio (i j):
  r.ε*(M.game s P i).count j/(M.game s P i).price j∈Set.Icc (1-2*r.ε) 1:=by
 have hk:(3:ℝ)≤r.k:=by exact_mod_cast r.three
 rw [Set.mem_Icc,le_div_iff₀ (M.price_pos ..),div_le_iff₀ (M.price_pos ..),Game.count]
 have p:=M.price_one s P i j
 set a:=(M.game s P i).price j
 have one:=congrArg (· * a) r.ε_mul
 constructor
 · have h:=mul_le_mul_of_nonneg_left (Nat.lt_floor_add_one (((r.k:ℝ)-1)*a)).le r.ε_pos.le
   linarith [mul_le_mul_of_nonneg_left p r.ε_pos.le]
 · have h:=mul_le_mul_of_nonneg_left
    (Nat.floor_le (mul_nonneg (show 0≤(r.k:ℝ)-1 by linarith)
     (show 0≤a by linarith))) r.ε_pos.le
   linarith [mul_nonneg r.ε_pos.le (show 0≤a by linarith)]
lemma block_rate (i j):
  |(∑ t,((M.game s P i).count ⟨j,t⟩:ℝ))-s.K i| ≤ r.slack*s.K i:=by
 have hp:=M.price_rate s P i j
 have pos:=mul_pos (M.ok.K_pos s i) r.ε_pos
 rw [Set.mem_Icc,le_div_iff₀ pos,div_le_iff₀ pos] at hp
 have hc (t:Fin ((M.game s P i).seats j)):=by
  have ht:=M.count_ratio s P i ⟨j,t⟩
  have pt:=M.price_pos s P i ⟨j,t⟩
  rw [Set.mem_Icc,le_div_iff₀ pt,div_le_iff₀ pt,one_mul] at ht
  exact ht
 have lo:=sum_le_sum (s:=univ) (fun t _ ↦ (hc t).1)
 have hi:=sum_le_sum (s:=univ) (fun t _ ↦ (hc t).2)
 rw [← mul_sum,← mul_sum] at lo
 rw [← mul_sum] at hi
 rw [abs_le]
 constructor
 · apply le_of_mul_le_mul_left _ r.ε_pos
   have w:1-r.slack≤(1-2*r.ε)*(1-r.slack/4):=by
    nlinarith [r.slack_pos,r.ε_pos,big_slack r]
   have h:=mul_le_mul_of_nonneg_left hp.1 (show 0≤1-2*r.ε by linarith [r.ε_le])
   linarith [mul_le_mul_of_nonneg_right w pos.le]
 · apply le_of_mul_le_mul_left _ r.ε_pos
   linarith [mul_nonneg r.slack_pos.le pos.le,hp.2]
lemma ready (i):Ready s.race i (M.game s P i) r.slack where
 seats_pos:=M.seats_pos s P i
 count_pos:=M.count_pos s P i
 price_lower:=M.price_lower s P i
 price_upper:=M.price_upper s P i
 total_seats:=M.total_seats s P i
 block_rate:=M.block_rate s P i
end Mesh
abbrev Game.Ticket {k:ℕ} (g:Game k):=
 Σ p:g.Seat,Option (g.Bid p)
namespace Mesh
variable [LinearOrder ι] [Fintype ι] (M:Mesh r) (s:Stage r) (P:M.Scheme s)
lemma ticket_room [M.Sharp] (i):
  Fintype.card (M.game s P i).Ticket≤Fintype.card (Label r i):=by
 unfold Game.Ticket Label
 rw [Fintype.card_sigma,seat_sum,Fintype.card_fin]
 simp only [Fintype.card_option,Game.Bid,Fintype.card_fin]
 rw [← Nat.cast_le (α:=ℝ)]
 push_cast
 calc
  _ ≤ ∑ _j:Fin r.k,4*s.K i:=by
   apply sum_le_sum; intro j _
   have q:=(abs_le.mp (M.block_rate s P i j)).2
   have:=mul_le_of_le_one_left (M.ok.K_pos s i).le M.slack
   calc
    _ ≤ ∑ t,(2*((M.game s P i).count ⟨j,t⟩:ℝ)):=by
     apply sum_le_sum; intro t _
     have:(1:ℝ)≤(M.game s P i).count ⟨j,t⟩:=by
      exact_mod_cast M.count_pos s P i ⟨j,t⟩
     linarith
    _≤_:=by rw [← mul_sum]; linarith
  _≤_:=by
   rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,mul_comm _ 4]
   exact M.ok.K_room ..
def ticket [M.Sharp] (i):(M.game s P i).Ticket ↪ Label r i:=
 Classical.choice (Function.Embedding.nonempty_of_card_le (M.ticket_room s P i))
include M in
lemma stock_room (i):Fintype.card (Option (Chair r))≤Fintype.card (Label r i):=by
 simp only [Chair,Fintype.card_option,Fintype.card_lex,Fintype.card_sigma,
  sum_const,card_univ,smul_eq_mul,Round.Bin,Label,Fintype.card_fin]
 have hn:r.k≤r.N:=by exact_mod_cast M.k_le_N
 calc
  _≤r.N^7+1:=by
   rw [pow_succ' _ 6]
   exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hn) _
  _≤r.N^8:=by
   exact Nat.pow_lt_pow_right (by have:=r.three;omega) (by decide)
  _≤r.A i:=Nat.pow_le_pow_right (r.k_pos.trans_le hn) (by have:=M.ok.D_lo; omega)
def stock (i):Option (Chair r) ↪ Label r i:=
 Classical.choice (Function.Embedding.nonempty_of_card_le (M.stock_room i))
end Mesh
end BSD.H.Restrict.Geo
end CurveBSD
section
universe v v' u u'
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Len
open CurveBSD
open CategoryTheory Limits
variable {C:Type u} [Category.{v} C] [Abelian C]
variable {D:Type u'} [Category.{v'} D] [Abelian D]
variable {M:Type*} [AddCommMonoid M] [PartialOrder M]
variable (L:Len C M)
section
variable (F:C ⥤ D) [PreservesFiniteLimits F] [PreservesFiniteColimits F]
variable (hs:F.SubobjectSurjective)
variable (h : ∀ X:C,IsZero (F.obj X) → L X=0)
variable {X Y:C}
include h in
lemma len_of_isIso_map (f:X ⟶ Y) [IsIso (F.map f)]:L X=L Y:=by
 have hk:L (kernel f)=0:=h _ <|
  ((Preadditive.mono_iff_isZero_kernel _).mp (inferInstance:Mono (F.map f))).of_iso
   (PreservesKernel.iso F f)
 have hc:L (cokernel f)=0:=h _ <|
  ((Preadditive.epi_iff_isZero_cokernel _).mp (inferInstance:Epi (F.map f))).of_iso
   (PreservesCokernel.iso F f)
 rw [← L.len_kernel_add_rk f, ← L.rk_add_len_cokernel f,hk,hc,zero_add,add_zero]
include hs h in
lemma len_of_iso_obj (e:F.obj X ≅ F.obj Y):L X=L Y:=by
 obtain ⟨_,s,g,hs,hg⟩:=hs.exists_roof e.hom
 have:IsIso (F.map g):=by rw [← hg]; infer_instance
 exact (L.len_of_isIso_map F h s).symm.trans (L.len_of_isIso_map F h g)
def descendWith (i:D → C) (e : ∀ X,F.obj (i X) ≅ X):Len D M where
 toFun X:=L (i X)
 zero' hz:=h _ (hz.of_iso (e _))
 nonneg' _:=L.len_nonneg _
 iso' p:=L.len_of_iso_obj F hs h (e _ ≪≫ p ≪≫ (e _).symm)
 exact' {S} hS:=by
  obtain ⟨T,a,c,_⟩:=hs.exists_subobject_shortExact hS (e S.X₂)
  exact (L.len_add_len_cokernel T.arrow).symm.trans
   (congrArg₂ (· + ·) (L.len_of_iso_obj F hs h (a ≪≫ (e _).symm))
    (L.len_of_iso_obj F hs h (c ≪≫ (e _).symm)))
lemma descendWith_obj (i:D → C) (e : ∀ X,F.obj (i X) ≅ X) (X:C):
  L.descendWith F hs h i e (F.obj X)=L X:=
 L.len_of_iso_obj F hs h (e _)
lemma descendWith_faithful (i:D → C) (e : ∀ X,F.obj (i X) ≅ X)
  (hf : ∀ X,L X=0 → IsZero (F.obj X)):(L.descendWith F hs h i e).Faithful:=
 fun X hX => (hf (i X) hX).of_iso (e X).symm
variable [F.EssSurj]
def descend:Len D M:=L.descendWith F hs h _ F.objObjPreimageIso
@[simp] lemma descend_obj (X:C):L.descend F hs h (F.obj X)=L X:=
 L.descendWith_obj ..
lemma descend_faithful (hf : ∀ X,L X=0 → IsZero (F.obj X)):
  (L.descend F hs h).Faithful:=
 L.descendWith_faithful _ _ _ _ _ hf
@[simp] lemma precomp_descend:(L.descend F hs h).precomp F=L:=
 Len.ext (L.descend_obj F hs h)
@[simp] lemma descend_rk (f:X ⟶ Y):(L.descend F hs h).rk (F.map f)=L.rk f:=by
 rw [rk_map_eq_precomp,precomp_descend]
@[simp] lemma descend_size (S:Subobject X):
  (L.descend F hs h).size (S.fmap F)=L.size S:=by
 rw [size_fmap_eq_precomp,precomp_descend]
@[simp] lemma descend_defect (S T:Subobject X):
  (L.descend F hs h).defect (S.fmap F) (T.fmap F)=L.defect S T:=by
 rw [defect_fmap_eq_precomp,precomp_descend]
end
section
variable (P:ObjectProperty C) [P.IsSerreClass]
variable (h : ∀ X:C,P X → L X=0)
open ObjectProperty.SerreClassLocalization
def quotient:Len P.isoModSerre.Localization M:=
 L.descendWith (P.isoModSerre.Q) (Serre.subobjectSurjective P)
  (fun X hx => h X ((isZero_obj_iff (P.isoModSerre.Q) P X).mp hx))
  (Localization.Construction.objEquiv P.isoModSerre).symm
  (fun _ => Iso.refl _)
@[simp] lemma quotient_obj (X:C):L.quotient P h ((P.isoModSerre.Q).obj X)=L X:=rfl
@[simp] lemma precomp_quotient:(L.quotient P h).precomp (P.isoModSerre.Q)=L:=
 Len.ext fun _ => rfl
variable {X Y:C}
@[simp] lemma quotient_rk (f:X ⟶ Y):(L.quotient P h).rk ((P.isoModSerre.Q).map f)=L.rk f:=by
 rw [rk_map_eq_precomp,precomp_quotient]
@[simp] lemma quotient_size (S:Subobject X):
  (L.quotient P h).size (S.fmap (P.isoModSerre.Q))=L.size S:=by
 rw [size_fmap_eq_precomp,precomp_quotient]
@[simp] lemma quotient_defect (S T:Subobject X):
  (L.quotient P h).defect (S.fmap (P.isoModSerre.Q)) (T.fmap (P.isoModSerre.Q))=L.defect S T:=by
 rw [defect_fmap_eq_precomp,precomp_quotient]
lemma quotient_faithful (hf : ∀ X,L X=0 → P X):(L.quotient P h).Faithful:=
 L.descendWith_faithful _ _ _ _ _ fun X hx => (isZero_obj_iff (P.isoModSerre.Q) P X).mpr (hf X hx)
end
def null:ObjectProperty C:=fun X => L X=0
lemma null_iff (X:C):L.null X ↔ L X=0:=Iff.rfl
variable [IsOrderedAddMonoid M]
open scoped ZeroObject in
instance:L.null.IsSerreClass where
 exists_zero:=⟨0,isZero_zero C,L.len_zero⟩
 prop_of_mono f _ h:=((L.len_le_of_mono f).trans_eq h).antisymm (L.len_nonneg _)
 prop_of_epi f _ h:=((L.len_le_of_epi f).trans_eq h).antisymm (L.len_nonneg _)
 prop_X₂_of_shortExact h h₁ h₂:=by
  rw [null_iff] at h₁ h₂ ⊢
  rw [L.len_shortExact h,h₁,h₂,zero_add]
lemma quotient_null_faithful:(L.quotient L.null (fun _ => id)).Faithful:=
 L.quotient_faithful _ _ fun _ => id
variable {X Y:C}
end CurveBSD.BSD.SharedCat.Len
end
section
universe w v u
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory Limits
open Filter
open scoped ENNReal Topology
variable {I:Type w} (C:I → Type u)
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
structure Ultra where
 u:Ultrafilter I
 L : ∀ i:I,Len (C i) ℝ≥0∞
variable {C}
namespace Ultra
variable (U:Ultra C)
lemma exists_piLen : ∃ L':Len (∀ i,C i) ℝ≥0∞,
  ∀ X,Tendsto (fun i => U.L i (X i)) U.u (𝓝 (L' X)):=by
 let g (X : ∀ i,C i):=(U.u.map (fun i => U.L i (X i))).lim
 have h (X):Tendsto (fun i => U.L i (X i)) U.u (𝓝 (g X)):=
  (U.u.map _).le_nhds_lim
 refine ⟨⟨g, ?_,fun _ => bot_le, ?_, ?_⟩,h⟩
 · intro X hX
   exact tendsto_nhds_unique (h X) (tendsto_const_nhds.congr fun i =>
    ((U.L i).len_of_isZero (Pi.isZero_iff.mp hX i)).symm)
 · intro X Y e
   exact tendsto_nhds_unique (h X) ((h Y).congr fun i =>
    ((U.L i).len_iso (Pi.isoApp e i)).symm)
 · intro S hS
   exact tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i =>
    ((U.L i).len_shortExact ((Pi.shortExact_iff _).mp hS i)).symm)
def piLen:Len (∀ i,C i) ℝ≥0∞ := (exists_piLen U).choose
lemma tendsto_piLen (X : ∀ i,C i):Tendsto (fun i => U.L i (X i)) U.u (𝓝 (U.piLen X)):=
 (exists_piLen U).choose_spec X
def Bounded:ObjectProperty (∀ i,C i):=U.piLen.finite
instance:U.Bounded.IsSerreClass:=inferInstanceAs (U.piLen.finite.IsSerreClass)
lemma bounded_iff (X):U.Bounded X ↔ U.piLen X ≠ ∞ := Iff.rfl
abbrev Bdd:=U.Bounded.FullSubcategory
def bddLen:Len U.Bdd ℝ:=U.piLen.finLen
lemma ofReal_bddLen (X:U.Bdd):ENNReal.ofReal (U.bddLen X)=U.piLen X.obj:=
 U.piLen.ofReal_finLen _
structure Raw (U:Ultra C) where
 rep : ∀ i,C i
structure UL (U:Ultra C) where
 rep : ∀ i,C i
 bounded:U.Bounded rep
abbrev UL.family {U:Ultra C} (X:U.UL):U.Bdd:=
 ⟨X.rep,X.bounded⟩
@[simp] lemma UL.family_obj {U:Ultra C} (X:U.UL):X.family.obj=X.rep:=rfl
def rawObjEquiv:(∀ i,C i) ≃ U.Raw where
 toFun:=Raw.mk
 invFun:=Raw.rep
def objEquiv:U.Bdd ≃ U.UL where
 toFun X:=⟨X.obj,X.property⟩
 invFun:=UL.family
open ObjectProperty.SerreClassLocalization
section Raw
instance:Category.{max u v w} U.Raw:=
 (Serre.model U.piLen.null U.rawObjEquiv).cat
instance:Abelian U.Raw:=
 (Serre.model U.piLen.null U.rawObjEquiv).ab
abbrev rawQ:(∀ i,C i) ⥤ U.Raw where
 obj:=Raw.mk
 map:=(Serre.model U.piLen.null U.rawObjEquiv).maps.map
 map_id:=(Serre.model U.piLen.null U.rawObjEquiv).maps.map_id
 map_comp:=(Serre.model U.piLen.null U.rawObjEquiv).maps.map_comp
instance:U.rawQ.IsLocalization U.piLen.null.isoModSerre:=
 (Serre.model U.piLen.null U.rawObjEquiv).isLocalization
instance:U.rawQ.Additive:=
 (Serre.model U.piLen.null U.rawObjEquiv).additive
instance:PreservesFiniteLimits U.rawQ:=preservesFiniteLimits _ U.piLen.null
instance:PreservesFiniteColimits U.rawQ:=preservesFiniteColimits _ U.piLen.null
lemma rawQ_obj_bijective:Function.Bijective U.rawQ.obj:=U.rawObjEquiv.bijective
@[simp] lemma rawQ_obj_rep (X):(U.rawQ.obj X).rep=X:=rfl
instance:U.rawQ.EssSurj:=Localization.essSurj _ U.piLen.null.isoModSerre
lemma rawQ_subobjectSurjective:U.rawQ.SubobjectSurjective:=
 .of_isLocalization U.piLen.null.isoModSerre
lemma exists_length_raw:
  ∃ l:LengthInf U.Raw, ∀ X,l.chosen (U.rawQ.obj X)=U.piLen X:=by
 have h (X):IsZero (U.rawQ.obj X) ↔ U.piLen X=0:=isZero_obj_iff _ U.piLen.null X
 exact ⟨⟨U.piLen.descend U.rawQ U.rawQ_subobjectSurjective (fun X => (h X).mp),
  U.piLen.descend_faithful _ _ _ fun X => (h X).mpr⟩,U.piLen.descend_obj _ _ _⟩
instance:LengthInf U.Raw:=U.exists_length_raw.choose
lemma elen_rawQ (X):elen (U.rawQ.obj X)=U.piLen X:=
 U.exists_length_raw.choose_spec X
lemma tendsto_raw (X:U.Raw):Tendsto (fun i => U.L i (X.rep i)) U.u (𝓝 (elen X)):=
 (U.elen_rawQ X.rep).symm ▸ U.tendsto_piLen _
end Raw
section UL
instance:Category.{max u v w} U.UL:=
 (Serre.model U.bddLen.null U.objEquiv).cat
instance:Abelian U.UL:=
 (Serre.model U.bddLen.null U.objEquiv).ab
abbrev Q:U.Bdd ⥤ U.UL where
 obj X:=⟨X.obj,X.property⟩
 map:=(Serre.model U.bddLen.null U.objEquiv).maps.map
 map_id:=(Serre.model U.bddLen.null U.objEquiv).maps.map_id
 map_comp:=(Serre.model U.bddLen.null U.objEquiv).maps.map_comp
instance:U.Q.IsLocalization U.bddLen.null.isoModSerre:=
 (Serre.model U.bddLen.null U.objEquiv).isLocalization
instance:U.Q.Additive:=
 (Serre.model U.bddLen.null U.objEquiv).additive
instance:PreservesFiniteLimits U.Q:=preservesFiniteLimits _ U.bddLen.null
instance:PreservesFiniteColimits U.Q:=preservesFiniteColimits _ U.bddLen.null
lemma Q_obj_bijective:Function.Bijective U.Q.obj:=U.objEquiv.bijective
@[simp] lemma Q_obj_rep (X):(U.Q.obj X).rep=X.obj:=rfl
instance:U.Q.EssSurj:=Localization.essSurj _ U.bddLen.null.isoModSerre
lemma Q_subobjectSurjective:U.Q.SubobjectSurjective:=
 .of_isLocalization U.bddLen.null.isoModSerre
lemma exists_length:
  ∃ l:Length U.UL, ∀ X,l.chosen (U.Q.obj X)=U.bddLen X:=by
 have h (X):IsZero (U.Q.obj X) ↔ U.bddLen X=0:=isZero_obj_iff _ U.bddLen.null X
 exact ⟨.ofLen (U.bddLen.descend U.Q U.Q_subobjectSurjective (fun X => (h X).mp))
  (U.bddLen.descend_faithful _ _ _ fun X => (h X).mpr),U.bddLen.descend_obj _ _ _⟩
instance:Length U.UL:=U.exists_length.choose
lemma len_Q (X):len (U.Q.obj X)=U.bddLen X:=
 U.exists_length.choose_spec X
@[simp] lemma Q_obj_family (X):(U.Q.obj X).family=X:=rfl
lemma ofReal_len (X:U.UL):ENNReal.ofReal (len X)=U.piLen X.rep:=
 (congrArg ENNReal.ofReal (U.len_Q X.family)).trans (U.ofReal_bddLen _)
lemma tendsto_len (X:U.UL):Tendsto (fun i => U.L i (X.rep i)) U.u
  (𝓝 (ENNReal.ofReal (len X))):=by
 rw [U.ofReal_len]
 exact U.tendsto_piLen _
end UL
def rawArrow (X Y:U.Raw) (f : ∀ i,X.rep i ⟶ Y.rep i):X ⟶ Y:=
 U.rawQ.map f
def arrow (X Y:U.UL) (f : ∀ i,X.rep i ⟶ Y.rep i):X ⟶ Y:=
 U.Q.map (show X.family ⟶ Y.family from ⟨f⟩)
noncomputable def rawCutPacket:
  { c:(X:U.Raw) → (∀ i,Subobject (X.rep i)) → Subobject X //
    ∀ X S,c X S=(Subobject.pi S).fmap U.rawQ }:=
 ⟨fun _ S => (Subobject.pi S).fmap U.rawQ,fun _ _ => rfl⟩
def rawCut (X:U.Raw) (S : ∀ i,Subobject (X.rep i)):Subobject X:=
 U.rawCutPacket.1 X S
lemma rawCut_def (X:U.Raw) (S : ∀ i,Subobject (X.rep i)):
  U.rawCut X S=(Subobject.pi S).fmap U.rawQ:=
 U.rawCutPacket.2 X S
noncomputable def cutPacket:
  { c:(X:U.UL) → (∀ i,Subobject (X.rep i)) → Subobject X //
    ∀ X S,c X S =
     ((Subobject.ambientOrderIso X.family).symm (Subobject.pi S)).fmap U.Q }:=
 ⟨fun X S => ((Subobject.ambientOrderIso X.family).symm (Subobject.pi S)).fmap U.Q,
  fun _ _ => rfl⟩
def cut (X:U.UL) (S : ∀ i,Subobject (X.rep i)):Subobject X:=
 U.cutPacket.1 X S
lemma cut_def (X:U.UL) (S : ∀ i,Subobject (X.rep i)):
  U.cut X S=((Subobject.ambientOrderIso X.family).symm (Subobject.pi S)).fmap U.Q:=
 U.cutPacket.2 X S
def scaleLen {D:Type*} [Category* D] [Abelian D]
  (L:Len D ℝ≥0∞) (x:ℝ≥0∞):Len D ℝ≥0∞ :=
 L.map (x * ·) (mul_zero _) (fun _ => bot_le) (fun _ _ => mul_add ..)
abbrev scale (w:I → ℝ≥0∞):Ultra C:=
 ⟨U.u,fun i => scaleLen (U.L i) (w i)⟩
@[simp] lemma scale_u (w:I → ℝ≥0∞):(U.scale w).u=U.u:=rfl
variable (C)
abbrev stdInf [∀ i,LengthInf (C i)] (u:Ultrafilter I):Ultra C:=
 ⟨u,fun i => LengthInf.std (C i)⟩
@[simp] lemma stdInf_u [∀ i,LengthInf (C i)] (u:Ultrafilter I):
  (stdInf C u).u=u:=rfl
variable [∀ i,Length (C i)] (u:Ultrafilter I)
abbrev std:Ultra C:=
 ⟨u,fun i => (Length.std (C i)).ofReal⟩
lemma std_L (i:I) (X:C i):(std C u).L i X=ENNReal.ofReal (len X):=rfl
@[simp] lemma std_u:(std C u).u=u:=rfl
abbrev scaled (w:I → ℝ):Ultra C:=
 (std C u).scale (fun i => ENNReal.ofReal (w i))
lemma scaled_L (w:I → ℝ) (i:I) (X:C i):
  (scaled C u w).L i X=ENNReal.ofReal (w i*len X):=by
 rw [ENNReal.ofReal_mul' (len_nonneg _)]
 rfl
@[simp] lemma scaled_u (w:I → ℝ):(scaled C u w).u=u:=rfl
end Ultra
class CountablyIncomplete (u:Ultrafilter I):Prop where
 exists_tendsto : ∃ n:I → ℕ,Tendsto n u atTop
instance (U:Ultra C) [CountablyIncomplete U.u] (w:I → ℝ≥0∞):
  CountablyIncomplete (U.scale w).u:=
 inferInstanceAs (CountablyIncomplete U.u)
variable (u:Ultrafilter I) [CountablyIncomplete u]
instance [∀ i,LengthInf (C i)]:CountablyIncomplete (Ultra.stdInf C u).u:=
 inferInstanceAs (CountablyIncomplete u)
instance [∀ i,Length (C i)]:CountablyIncomplete (Ultra.std C u).u:=
 inferInstanceAs (CountablyIncomplete u)
instance [∀ i,Length (C i)] (w:I → ℝ):CountablyIncomplete (Ultra.scaled C u w).u:=
 inferInstanceAs (CountablyIncomplete u)
end CurveBSD.BSD.SharedCat
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable (X Y Z:U.Raw)
lemma rawArrow_def (f : ∀ i,X.rep i ⟶ Y.rep i):
  U.rawArrow X Y f=U.rawQ.map f:=rfl
@[simp] lemma rawArrow_id:U.rawArrow X X (fun i => 𝟙 (X.rep i))=𝟙 X:=
 U.rawQ.map_id X.rep
lemma rawArrow_comp_rawArrow (f : ∀ i,X.rep i ⟶ Y.rep i)
  (g : ∀ i,Y.rep i ⟶ Z.rep i):
  U.rawArrow X Y f ≫ U.rawArrow Y Z g=U.rawArrow X Z (fun i => f i ≫ g i):=
 (U.rawQ.map_comp f g).symm
lemma rawArrow_comp_rawArrow_assoc (f : ∀ i,X.rep i ⟶ Y.rep i) (g : ∀ i,Y.rep i ⟶ Z.rep i)
  {BXZ} (BXw:_ ⟶ BXZ):
  U.rawArrow X Y f ≫ U.rawArrow Y Z g ≫ BXw=U.rawArrow X Z (fun i => f i ≫ g i) ≫ BXw:=by
 apply BX.Follow.one
 apply rawArrow_comp_rawArrow <;> assumption
@[simp] lemma rawArrow_zero:U.rawArrow X Y (fun _ => 0)=0:=
 U.rawQ.map_zero X.rep Y.rep
lemma rawArrow_add (f g : ∀ i,X.rep i ⟶ Y.rep i):
  U.rawArrow X Y (fun i => f i+g i)=U.rawArrow X Y f+U.rawArrow X Y g:=
 U.rawQ.map_add
def rawArrowAdd:(∀ i,X.rep i ⟶ Y.rep i) →+ (X ⟶ Y) where
 toFun:=U.rawArrow X Y
 map_zero':=U.rawArrow_zero X Y
 map_add':=U.rawArrow_add X Y
lemma rawArrow_sub (f g : ∀ i,X.rep i ⟶ Y.rep i):
  U.rawArrow X Y (fun i => f i-g i)=U.rawArrow X Y f-U.rawArrow X Y g:=
 map_sub (U.rawArrowAdd X Y) f g
open Subobject
lemma rawCut_evalPi (S:Subobject X.rep):
  U.rawCut X S.evalPi=S.fmap U.rawQ:=by
 rw [rawCut_def,pi_evalPi]
lemma rawCut_surjective:Function.Surjective (U.rawCut X):=by
 intro S
 obtain ⟨T,h⟩:=U.rawQ_subobjectSurjective X.rep S
 exact ⟨T.evalPi,(U.rawCut_evalPi X T).trans h⟩
private lemma rawCut_eq {S : ∀ i,Subobject (X.rep i)} {T:Subobject X.rep}
  (h : ∀ i,T.evalPi i=S i):U.rawCut X S=T.fmap U.rawQ:=by
 rw [← funext h,rawCut_evalPi]
@[simp] lemma rawCut_top:U.rawCut X (fun _ => ⊤)=⊤:=
 (rawCut_eq U X evalPi_top).trans (fmap_top _)
@[simp] lemma rawCut_bot:U.rawCut X (fun _ => ⊥)=⊥:=
 (rawCut_eq U X evalPi_bot).trans (fmap_bot _)
lemma rawCut_sup (S T : ∀ i,Subobject (X.rep i)):
  U.rawCut X (fun i => S i⊔T i)=U.rawCut X S⊔U.rawCut X T:=by
 rw [rawCut_def U X S,rawCut_def U X T, ← fmap_sup]
 exact rawCut_eq U X (by simp)
lemma rawCut_inf (S T : ∀ i,Subobject (X.rep i)):
  U.rawCut X (fun i => S i⊓T i)=U.rawCut X S⊓U.rawCut X T:=by
 rw [rawCut_def U X S,rawCut_def U X T, ← fmap_inf]
 exact rawCut_eq U X (by simp)
lemma rawCut_image (f : ∀ i,X.rep i ⟶ Y.rep i):
  U.rawCut Y (fun i => imageSubobject (f i))=imageSubobject (U.rawArrow X Y f):=by
 rw [rawArrow_def, ← fmap_image]
 exact rawCut_eq U Y (evalPi_image f)
lemma rawCut_kernel (f : ∀ i,X.rep i ⟶ Y.rep i):
  U.rawCut X (fun i => kernelSubobject (f i))=kernelSubobject (U.rawArrow X Y f):=by
 rw [rawArrow_def, ← fmap_kernel]
 exact rawCut_eq U X (evalPi_kernel f)
lemma rawCut_push (f : ∀ i,X.rep i ⟶ Y.rep i) (S : ∀ i,Subobject (X.rep i)):
  U.rawCut Y (fun i => (S i).push (f i)) =
   (U.rawCut X S).push (U.rawArrow X Y f):=by
 rw [rawCut_def U X,rawArrow_def, ← fmap_push]
 exact rawCut_eq U Y (by simp)
lemma rawCut_pull (f : ∀ i,X.rep i ⟶ Y.rep i) (S : ∀ i,Subobject (Y.rep i)):
  U.rawCut X (fun i => (S i).pull (f i)) =
   (U.rawCut Y S).pull (U.rawArrow X Y f):=by
 rw [rawCut_def U Y,rawArrow_def, ← fmap_pull]
 exact rawCut_eq U X (by simp)
lemma tendsto_esize (S : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => (U.L i).size (S i)) U.u (𝓝 (esize (U.rawCut X S))):=by
 haveI:=preserves_mono_of_preservesLimit U.rawQ (piArrow S)
 rw [rawCut_def,Subobject.pi,fmap_mk,imageSubobject_mono,esize_mk]
 exact U.tendsto_raw (U.rawQ.obj (fun i => S i))
lemma tendsto_erk (f : ∀ i,X.rep i ⟶ Y.rep i):
  Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 (erk (U.rawArrow X Y f))):=by
 rw [← esize_imageSubobject, ← rawCut_image]
 exact U.tendsto_esize Y _
lemma tendsto_edefect (S T : ∀ i,Subobject (X.rep i)):
  Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u
   (𝓝 (edefect (U.rawCut X S) (U.rawCut X T))):=by
 let Y:U.Raw:=⟨fun i => (T i).quot⟩
 let f : ∀ i,X.rep i ⟶ Y.rep i:=fun i => (T i).proj
 have e:U.rawCut X T=kernelSubobject (U.rawArrow X Y f):=by
  rw [← rawCut_kernel]
  apply congrArg
  funext i
  rw [← pull_bot]
  exact (pull_proj_bot (T i)).symm
 rw [e, ← esize_push_eq_edefect, ← rawCut_push]
 exact (U.tendsto_esize Y (fun i => (S i).push (f i))).congr fun i => ((U.L i).defect_eq_size_push (S i) (T i)).symm
lemma rawCut_le_iff (S T : ∀ i,Subobject (X.rep i)):
  U.rawCut X S≤U.rawCut X T ↔
   Tendsto (fun i => (U.L i).defect (S i) (T i)) U.u (𝓝 0):=by
 rw [← edefect_eq_zero]
 exact ⟨fun h => h ▸ U.tendsto_edefect X S T,tendsto_nhds_unique (U.tendsto_edefect X S T)⟩
lemma rawArrow_eq_zero_iff (f : ∀ i,X.rep i ⟶ Y.rep i):
  U.rawArrow X Y f=0 ↔ Tendsto (fun i => (U.L i).rk (f i)) U.u (𝓝 0):=by
 rw [← erk_eq_zero]
 exact ⟨fun h => h ▸ U.tendsto_erk X Y f,tendsto_nhds_unique (U.tendsto_erk X Y f)⟩
end Ultra
section
open CurveBSD.BSD.SharedCat.Ultra
open CurveBSD
open CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable (X Y Z:U.Raw)
open Subobject
lemma Len.defect_top_image {D:Type*} [Category* D] [Abelian D]
  {M:Type*} [AddCommMonoid M] [PartialOrder M] (L:Len D M) {A B:D} (f:A ⟶ B):
  L.defect ⊤ (imageSubobject f)=L (cokernel f):=by
 have e:imageSubobject f=kernelSubobject (cokernel.π f):=
  (ShortComplex.exact_iff_image_eq_kernel _).mp (ShortComplex.cokernelSequence_exact f)
 rw [e, ← L.size_push_eq_defect,push_top,(image_eq_top_iff.mpr inferInstance),Len.size_top]
end
namespace Ultra
open CurveBSD
open CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
variable (X Y Z:U.Raw)
open Subobject
lemma rawArrow_eq_iff (f g : ∀ i,X.rep i ⟶ Y.rep i):
  U.rawArrow X Y f=U.rawArrow X Y g ↔
   Tendsto (fun i => (U.L i).rk (f i-g i)) U.u (𝓝 0):=by
 rw [← sub_eq_zero, ← rawArrow_sub,rawArrow_eq_zero_iff]
lemma rawCut_le {S T : ∀ i,Subobject (X.rep i)}
  (h : ∀ᶠ i in U.u,S i≤T i):U.rawCut X S≤U.rawCut X T:=
 (U.rawCut_le_iff X S T).mpr <|
  tendsto_const_nhds.congr' (h.mono fun i hi => ((U.L i).defect_of_le hi).symm)
lemma rawCut_congr {S T : ∀ i,Subobject (X.rep i)}
  (h : ∀ᶠ i in U.u,S i=T i):U.rawCut X S=U.rawCut X T:=
 le_antisymm (U.rawCut_le X (h.mono fun _ hi => hi.le))
  (U.rawCut_le X (h.mono fun _ hi => hi.ge))
lemma rawArrow_congr {f g : ∀ i,X.rep i ⟶ Y.rep i}
  (h : ∀ᶠ i in U.u,f i=g i):U.rawArrow X Y f=U.rawArrow X Y g:=by
 rw [rawArrow_eq_iff]
 refine tendsto_const_nhds.congr' ?_
 filter_upwards [h] with i hi
 rw [hi,sub_self,Len.rk_zero]
lemma mono_rawArrow {f : ∀ i,X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u,Mono (f i)):
  Mono (U.rawArrow X Y f):=by
 rw [← kernel_eq_bot_iff, ← rawCut_kernel, ← U.rawCut_bot X]
 exact U.rawCut_congr X (h.mono fun _ hi => kernel_eq_bot_iff.mpr hi)
lemma epi_rawArrow {f : ∀ i,X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u,Epi (f i)):
  Epi (U.rawArrow X Y f):=by
 rw [← image_eq_top_iff, ← rawCut_image, ← U.rawCut_top Y]
 exact U.rawCut_congr Y (h.mono fun _ hi => image_eq_top_iff.mpr hi)
lemma isIso_rawArrow {f : ∀ i,X.rep i ⟶ Y.rep i} (h : ∀ᶠ i in U.u,IsIso (f i)):
  IsIso (U.rawArrow X Y f):=
 (isIso_iff_mono_and_epi _).mpr
  ⟨U.mono_rawArrow X Y (by filter_upwards [h]; intros; infer_instance),
   U.epi_rawArrow X Y (by filter_upwards [h]; intros; infer_instance)⟩
instance (f : ∀ i,X.rep i ⟶ Y.rep i) [h : ∀ i,Mono (f i)]:
  Mono (U.rawArrow X Y f):=
 U.mono_rawArrow X Y (Eventually.of_forall h)
instance (f : ∀ i,X.rep i ⟶ Y.rep i) [h : ∀ i,Epi (f i)]:
  Epi (U.rawArrow X Y f):=
 U.epi_rawArrow X Y (Eventually.of_forall h)
instance (f : ∀ i,X.rep i ⟶ Y.rep i) [h : ∀ i,IsIso (f i)]:
  IsIso (U.rawArrow X Y f):=
 U.isIso_rawArrow X Y (Eventually.of_forall h)
def rawIso (e : ∀ i,X.rep i ≅ Y.rep i):X ≅ Y where
 hom:=U.rawArrow X Y fun i => (e i).hom
 inv:=U.rawArrow Y X fun i => (e i).inv
 hom_inv_id:=by rw [rawArrow_comp_rawArrow]; simp
 inv_hom_id:=by rw [rawArrow_comp_rawArrow]; simp
def rawArrowOn {p:I → Prop} (_h : ∀ᶠ i in U.u,p i)
  (f : ∀ i,p i → (X.rep i ⟶ Y.rep i)):X ⟶ Y:=by
 classical
 exact U.rawArrow X Y fun i => if hi:p i then f i hi else 0
section
variable {p:I → Prop} (h : ∀ᶠ i in U.u,p i)
lemma rawArrowOn_exists (f : ∀ i,p i → (X.rep i ⟶ Y.rep i)):
  ∃ g : ∀ i,X.rep i ⟶ Y.rep i,
   U.rawArrowOn X Y h f=U.rawArrow X Y g ∧ ∀ i hi,f i hi=g i:=by
 unfold rawArrowOn
 exact ⟨_,rfl,fun i hi => (dite_eq_left hi).symm⟩
lemma rawArrowOn_eq {f : ∀ i,p i → (X.rep i ⟶ Y.rep i)} {g : ∀ i,X.rep i ⟶ Y.rep i}
  (hg : ∀ᶠ i in U.u, ∀ hi,f i hi=g i):
  U.rawArrowOn X Y h f=U.rawArrow X Y g:=by
 obtain ⟨_,e,k⟩:=U.rawArrowOn_exists X Y h f
 exact e.trans (U.rawArrow_congr X Y
  ((h.and hg).mono fun i hi => (k i hi.1).symm.trans (hi.2 hi.1)))
lemma rawArrowOn_comp_rawArrowOn
  (f : ∀ i,p i → (X.rep i ⟶ Y.rep i)) (g : ∀ i,p i → (Y.rep i ⟶ Z.rep i)):
  U.rawArrowOn X Y h f ≫ U.rawArrowOn Y Z h g =
   U.rawArrowOn X Z h (fun i hi => f i hi ≫ g i hi):=by
 obtain ⟨_,e,k⟩:=U.rawArrowOn_exists X Y h f
 obtain ⟨_,d,l⟩:=U.rawArrowOn_exists Y Z h g
 rw [e,d,rawArrow_comp_rawArrow]
 exact (U.rawArrowOn_eq X Z h (Eventually.of_forall fun i hi => by rw [k,l])).symm
@[simp] lemma rawArrowOn_id:
  U.rawArrowOn X X h (fun _ _ => 𝟙 _)=𝟙 X:=by
 rw [← U.rawArrow_id X]
 exact U.rawArrowOn_eq X X h (Eventually.of_forall fun _ _ => rfl)
def rawIsoOn (e : ∀ i,p i → (X.rep i ≅ Y.rep i)):X ≅ Y where
 hom:=U.rawArrowOn X Y h fun i hi => (e i hi).hom
 inv:=U.rawArrowOn Y X h fun i hi => (e i hi).inv
 hom_inv_id:=by rw [rawArrowOn_comp_rawArrowOn]; simp
 inv_hom_id:=by rw [rawArrowOn_comp_rawArrowOn]; simp
end
end CurveBSD.BSD.SharedCat.Ultra
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory
namespace GS
variable {R S:Type} [CommRing R] [CommRing S]
variable {X Y:Sch R} {G H G' H':GS R} {f:R →+* S}
namespace Var
variable (a:G.Var X) (b:H.Var X)
def pair:X ⟶ G.space.prod H.space:=Sch.prodLift a.mor b.mor
@[simp] lemma pair_app (x:X.pt f):
  (pair a b).app f x=(a.app f x,b.app f x):=rfl
@[simp] lemma precomp_pair_fst:
  precomp (pair a b) (fst G H.space)=a:=rfl
@[simp] lemma precomp_pair_snd:
  precomp (pair a b) (snd G.space H)=b:=rfl
@[simp] lemma pair_fst_snd:
  pair (fst G H.space) (snd G.space H)=𝟙 _:=rfl
def pairCls:(G.space.prod H.space).Pics →+ X.Pics:=(pair a b).pullCls
variable (p:(G.space.prod H.space).Pics)
@[simp] lemma pairCls_fst_snd:pairCls (fst G H.space) (snd G.space H) p=p:=
 Sch.id_pullCls p
@[simp] lemma pull_pairCls (u:Y ⟶ X):
  u.pullCls (pairCls a b p)=pairCls (precomp u a) (precomp u b) p:=
 Sch.pullCls_pullCls u (pair a b) p
@[simp] lemma pairCls_pairCls (a':G'.Var (G.space.prod H.space))
  (b':H'.Var (G.space.prod H.space)) (p':(G'.space.prod H'.space).Pics):
  pairCls a b (pairCls a' b' p') =
   pairCls (precomp (pair a b) a') (precomp (pair a b) b') p':=
 pull_pairCls a' b' p' (pair a b)
@[simp] lemma pairCls_pullCls (c:G'.Var (G.space.prod H.space)) (p':G'.space.Pics):
  pairCls a b (c.pullCls p')=(precomp (pair a b) c).pullCls p':=
 pull_pullCls c (pair a b) p'
@[simp] lemma pullCls_pairCls (a:G.Var G'.space) (b:H.Var G'.space) (c:G'.Var X):
  c.pullCls (pairCls a b p)=pairCls (precomp c.mor a) (precomp c.mor b) p:=
 pull_pairCls a b p c.mor
variable (f)
@[simp] lemma bcCls_pair (f:R →+* S):
  X.bcCls f (pairCls a b p) =
   pairCls (baseChange f a) (baseChange f b) ((G.space.prod H.space).bcCls f p):=
 Sch.bcCls_pullCls (pair a b) f p
end Var
open Var
def HPrimitive (G H:GS R) (p:(G.space.prod H.space).Pics):Prop:=
 ∀ ⦃X:Sch R⦄ (a a':G.Var X) (b:H.Var X),
  pairCls (a+a') b p=pairCls a b p+pairCls a' b p
def swapCls (G H:GS R):=
 pairCls (Var.snd H.space G) (Var.fst H G.space)
@[simp] lemma pairCls_swap (a:G.Var X) (b:H.Var X) (p):
  pairCls b a (swapCls G H p)=pairCls a b p:=by simp [swapCls]
@[simp] lemma swapCls_swap (p):swapCls H G (swapCls G H p)=p:=by simp [swapCls]
lemma bcCls_swap (f:R →+* S) (p):
  (H.space.prod G.space).bcCls f (swapCls G H p) =
   swapCls (G.bc f) (H.bc f) ((G.space.prod H.space).bcCls f p):=
 bcCls_pair _ _ _ _
structure BiPrimitive (G H:GS R) (p:(G.space.prod H.space).Pics):Prop where
 left:G.HPrimitive H p
 right:H.HPrimitive G (swapCls G H p)
abbrev rows (G H:GS R):=G.space.prod (G.space.prod H.space)
namespace Rows
def x (G H:GS R):G.Var (rows G H):=Var.fst G _
def y (G H:GS R):G.Var (rows G H):=
 precomp (Sch.prodSnd ..) (Var.fst G _)
def b (G H:GS R):H.Var (rows G H):=
 precomp (Sch.prodSnd ..) (Var.snd _ H)
@[simp] lemma x_app (p:(rows G H).pt f):(x G H).app f p=p.1:=rfl
@[simp] lemma y_app (p:(rows G H).pt f):(y G H).app f p=p.2.1:=rfl
@[simp] lemma b_app (p:(rows G H).pt f):(b G H).app f p=p.2.2:=rfl
def lift (a a':G.Var X) (c:H.Var X):X ⟶ rows G H:=
 Sch.prodLift a.mor (pair a' c)
variable (a a':G.Var X) (c:H.Var X)
@[simp] lemma lift_app (p:X.pt f):
  (lift a a' c).app f p=(a.app f p,a'.app f p,c.app f p):=rfl
@[simp] lemma lift_x:precomp (lift a a' c) (x G H)=a:=rfl
@[simp] lemma lift_y:precomp (lift a a' c) (y G H)=a':=rfl
@[simp] lemma lift_b:precomp (lift a a' c) (b G H)=c:=rfl
end Rows
namespace HPrimitive
variable {p q:(G.space.prod H.space).Pics}
open Rows in
lemma of_rows
  (h:pairCls (x G H+y G H) (b G H) p =
   pairCls (x G H) (b G H) p+pairCls (y G H) (b G H) p):
  G.HPrimitive H p:=by
 intro X a a' c
 simpa using congrArg (Rows.lift a a' c).pullCls h
open Rows in
lemma bc (hp:G.HPrimitive H p) (f:R →+* S):
  (G.bc f).HPrimitive (H.bc f) ((G.space.prod H.space).bcCls f p):=by
 apply of_rows
 have h:=congrArg ((rows G H).bcCls f) (hp (x G H) (y G H) (b G H))
 simp only [bcCls_pair,map_add] at h
 exact h
def eval (hp:G.HPrimitive H p) (b:H.Var X):G.Var X →+ X.Pics:=
 AddMonoidHom.mk' (fun a => pairCls a b p) (fun _ _ => hp _ _ _)
variable (hp:G.HPrimitive H p) (a:G.Var X) (b:H.Var X)
include hp
lemma zero_pull:pairCls (0:G.Var X) b p=0:=map_zero (hp.eval b)
lemma neg_pull:pairCls (-a) b p = -pairCls a b p:=map_neg (hp.eval b) a
end HPrimitive
namespace BiPrimitive
variable {p q:(G.space.prod H.space).Pics}
lemma right_add (hp:G.BiPrimitive H p) (a:G.Var X) (b b':H.Var X):
  pairCls a (b+b') p=pairCls a b p+pairCls a b' p:=by
 simpa only [pairCls_swap] using hp.right b b' a
end BiPrimitive
def prodPull (u:G' ⟶ G) (v:H' ⟶ H):=
 pairCls (push u (Var.fst G' H'.space)) (push v (Var.snd G'.space H'))
@[simp] lemma pairCls_prodPull (u:G' ⟶ G) (v:H' ⟶ H)
  (a:G'.Var X) (b:H'.Var X) (p):
  pairCls a b (prodPull u v p)=pairCls (push u a) (push v b) p:=by
 simp [prodPull]
def crossCls (G:GS R):G.space.Pics →+ (G.space.prod G.space).Pics:=
 ((Var.fst G _)+Var.snd _ G).pullCls -
  (Var.fst G _).pullCls-(Var.snd _ G).pullCls+(0:G.Var _).pullCls
lemma pair_cross (p) (a b:G.Var X):
  pairCls a b (G.crossCls p)=(a+b).pullCls p-a.pullCls p-b.pullCls p +
   (0:G.Var X).pullCls p:=by
 simp [crossCls]
lemma pair_cross_symm (p) (a b:G.Var X):
  pairCls a b (G.crossCls p)=pairCls b a (G.crossCls p):=by
 rw [pair_cross,pair_cross,add_comm a]
 abel
@[simp] lemma swap_cross (p):swapCls G G (G.crossCls p)=G.crossCls p:=by
 rw [swapCls,pair_cross_symm,pairCls_fst_snd]
lemma pair_cross_zero (p) (a:G.Var X):pairCls a 0 (G.crossCls p)=0:=by
 rw [pair_cross,add_zero]
 abel
lemma bc_cross (p) (f:R →+* S):
  (G.space.prod G.space).bcCls f (G.crossCls p) =
   (G.bc f).crossCls (G.space.bcCls f p):=by
 simp only [crossCls,AddMonoidHom.add_apply,AddMonoidHom.sub_apply,map_add,map_sub,bcCls_pull,
  map_zero]
 rfl
def Cubical (G:GS R) (p:G.space.Pics):=G.HPrimitive G (G.crossCls p)
namespace Cubical
variable {p:G.space.Pics} (h:G.Cubical p)
include h
lemma biPrimitive:G.BiPrimitive G (G.crossCls p):=⟨h,by rw [swap_cross]; exact h⟩
lemma bc (f:R →+* S):(G.bc f).Cubical (G.space.bcCls f p):=by
 unfold Cubical
 rw [← bc_cross]
 exact HPrimitive.bc h f
lemma diagonal (a:G.Var X):
  pairCls a a (G.crossCls p) =
   a.pullCls p+(-a).pullCls p-2•(0:G.Var X).pullCls p:=by
 rw [← neg_neg (pairCls a a _), ← HPrimitive.neg_pull h,pair_cross,neg_add_cancel]
 abel
end Cubical
end GS
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.P2
open Common Module
open scoped PowerSeries
structure GPencilProto (X:Curve (AlgebraicClosure ℚ)) (L:LineBundle X.toSch) (x y:L.Section) where
 P:Pencil
 coded:P.Coded
 radical:P.Radical
 deg_eq:(P.deg:ℤ)=L.degree
 generate (p:X.pts (AlgebraicClosure ℚ)):x.app p≠0∨y.app p≠0
 points:X.pts (AlgebraicClosure ℚ) ≃ P.Point
 split (g:P.Gen):(L^P.start g).Section
 basis (d:ℕ):Basis (P.HMon d) (AlgebraicClosure ℚ) (L^d).Section
 split_unit:
  (split P.unit).regrade ((P.good.start_eq_zero _).mpr rfl)=LineBundle.Section.one
 basis_eq (d:ℕ) (m:P.HMon d):
  basis d m =
   ((split m.1.gen).gmul (x.pow m.1.x)).gmul' (y.pow m.1.y) m.2
 param (p:X.pts (AlgebraicClosure ℚ)):X.Param p
 frame (p:X.pts (AlgebraicClosure ℚ)):(L.fiber (param p).arc).Frame
 tX (p):P.tX (points p)=L.taylor (param p).arc (frame p) x
 tY (p):P.tY (points p)=L.taylor (param p).arc (frame p) y
 tGen (p g):P.tGen (points p) g =
  (L^P.start g).taylor (param p).arc ((frame p).pow _) (split g)
namespace GPencilProto
variable {X:Curve (AlgebraicClosure ℚ)} {L:LineBundle X.toSch}
 {x y:L.Section} (G:GPencilProto X L x y)
def support:Set (Σ n:ℕ,(L^n).Section):=
 Set.range fun g => ⟨_,G.split g⟩
variable (X L x y) in
def available (s:Set (Σ n:ℕ,(L^n).Section)) (P:PencilData):Prop:=
 ∃ H:GPencilProto X L x y,H.support=s∧H.P.toPencilData=P
open Classical PencilData in
def select (p:PencilData → Prop):PencilData:=
 if p projectiveLine then projectiveLine else @epsilon _ ⟨projectiveLine⟩ p
def Canonical:Prop:=
 G.P.toPencilData=select (available X L x y G.support)
lemma canonical_line (h:G.P.toPencilData=PencilData.projectiveLine):G.Canonical:=by
 rw [Canonical,select,ite_eq_left ⟨G,rfl,h⟩]
 exact h
end GPencilProto
structure GPencilData (X:Curve (AlgebraicClosure ℚ)) (L:LineBundle X.toSch) (x y:L.Section)
  extends GPencilProto X L x y where
 canonical:toGPencilProto.Canonical
structure PencilCore where
 X:Curve (AlgebraicClosure ℚ)
 L:LineBundle X.toSch
 x:L.Section
 y:L.Section
structure GPencil extends PencilCore,GPencilData X L x y
def Pencil.IsGeom (P:Pencil):Prop := ∃ G:GPencil,G.P=P
lemma Pencil.IsGeom.radical {P:Pencil} (h:P.IsGeom):P.Radical:=by
 obtain ⟨G,rfl⟩:=h
 exact G.radical
namespace GPencilData
variable {X:Curve (AlgebraicClosure ℚ)} {L:LineBundle X.toSch}
 {x y:L.Section} (G:GPencilData X L x y)
def bundle:GPencil:=⟨⟨X,L,x,y⟩,G⟩
lemma read_basis {S:Type} [CommRing S] {f:(AlgebraicClosure ℚ) →+* S}
  (u:L.Total f) (d:ℕ) (m:G.P.HMon d):
  u.read (G.basis d m) =
   u.read (G.split m.1.gen)*u.coord x^m.1.x*u.coord y^m.1.y:=by
 rw [G.basis_eq]
 erw [u.read_gmul',u.read_gmul,u.read_pow,u.read_pow]
def taylor (p:X.pts (AlgebraicClosure ℚ)) (d:ℕ):(L^d).Section →ₗ[(AlgebraicClosure ℚ)] (AlgebraicClosure ℚ)⟦X⟧:=
 (L^d).taylor (G.param p).arc ((G.frame p).pow d)
lemma taylor_basis (p:X.pts (AlgebraicClosure ℚ)) (d:ℕ) (m:G.P.HMon d):
  G.taylor p d (G.basis d m)=G.P.term (G.points p) m.1:=by
 rw [PencilData.term,G.tGen,G.tX,G.tY]
 exact G.read_basis ⟨(G.param p).arc,G.frame p⟩ d m
def sections (d:ℕ):(G.P.HMon d → (AlgebraicClosure ℚ)) ≃ₗ[(AlgebraicClosure ℚ)] (L^d).Section:=
 (G.basis d).equivFun.symm
lemma sections_apply (d:ℕ) (a:G.P.HMon d → (AlgebraicClosure ℚ)):
  G.sections d a = ∑ m,a m•G.basis d m:=
 (G.basis d).equivFun_symm_apply _
lemma taylor_sections (p:X.pts (AlgebraicClosure ℚ)) (d:ℕ) (a:G.P.HMon d → (AlgebraicClosure ℚ)):
  G.taylor p d (G.sections d a)=G.P.expansion (G.points p) (G.P.inflate d a):=by
 simp [sections_apply,taylor_basis,Pencil.expansion_inflate]
lemma taylor_injective (p:X.pts (AlgebraicClosure ℚ)) (d:ℕ):Function.Injective (G.taylor p d):=by
 rw [injective_iff_map_eq_zero]
 intro s h
 obtain ⟨a,rfl⟩:=(G.sections d).surjective s
 by_cases ha:a=0
 · rw [ha,map_zero]
 have hne:G.P.inflate d a≠0:=
  fun h0 => ha (G.P.inflate_injective d (by rw [h0,map_zero]))
 obtain ⟨D,hD,_⟩:=G.P.good.divisor _ _ (G.P.pure_inflate _ _) hne
 specialize hD (G.points p)
 rw [← taylor_sections,h,PowerSeries.order_zero] at hD
 exact (ENat.natCast_ne_top _ hD.symm).elim
end GPencilData
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P2.Pencil
noncomputable def Fit (P:Pencil):Prop:=by
 exact P.IsGeom
end CurveBSD.BSD.P2.Pencil
noncomputable section
namespace CurveBSD.BSD.P2.Gauss
open Flat
open scoped Classical
variable {P Q I J d:Type}
def Format.asH (F:Format P I):H.Format P I where
 agrees:=F.agrees
 equivalence:=F.equivalence
 sep:=F.sep
 exists_mix s i j:=by
  obtain ⟨k,h⟩:=F.splice (fun p => if p∈s then i else j) ⟨i⟩
  exact ⟨k,fun p hp => by simpa [hp] using h p,fun p hp => by simpa [hp] using h p⟩
 finite i j:=F.finite_support.subset fun _ hp h => hp (h i j)
def Format.ofH [Finite I] (F:H.Format P I):Format P I where
 finite:=inferInstance
 agrees:=F.agrees
 equivalence:=F.equivalence
 sep:=F.sep
 splice f _:=by
  obtain ⟨i,hi⟩:=F.surject F.finite_support (fun x => F.coord _ (f x))
  refine ⟨i,fun x => ?_⟩
  by_cases hx:x∈F.support
  · exact F.coord_eq.mp (congrFun hi ⟨x,hx⟩)
  · exact F.on_support x hx _ _
 finite_support:=F.finite_support
namespace Format
variable (F:Format P I)
@[simp] theorem asH_agrees:F.asH.agrees=F.agrees:=rfl
@[simp] theorem asH_on {s}:F.asH.On s ↔ F.On s:=F.asH.on_iff
@[simp] theorem asH_prod (G:Format P J):(F.prod G).asH=F.asH.prod G.asH:=rfl
@[simp] theorem asH_map (f:P → Q):(F.map f).asH=F.asH.map f:=rfl
@[simp] theorem asH_leg [Finite I] (x:P):(leg x I).asH=H.Format.leg x I:=rfl
@[simp] theorem asH_pi {L:Type} [Finite L] (x:L → P)
  {ι:L → Type} [∀ l,Finite (ι l)]:
  (pi (ι:=ι) x).asH=H.Format.legs x:=rfl
@[simp] theorem ofH_asH [Finite I]:ofH F.asH=F:=rfl
@[simp] theorem asH_ofH [Finite I] (F:H.Format P I):(ofH F).asH=F:=rfl
end Format
def Tripod.asH:Tripod → H.Tripod
 | none => 0
 | some (i,r) => ⟨i,r,r.2.le,fun e => (r.2.ne' e).elim⟩
@[simp] theorem Tripod.asH_rad (x:Tripod):x.asH.rad=x.rad:=by cases x <;> rfl
@[simp] theorem Tripod.asH_zero:Tripod.asH 0=0:=rfl
@[simp] theorem Tripod.asH_ray (i r):(ray i r).asH=H.Tripod.ray i r:=by
 by_cases hr:0<r <;> simp [ray,H.Tripod.ray,hr,asH] <;> rfl
open WithLp
def axisPlace (e:H.Axis) (x:Point d):H.Space H.Base d:=
 toLp 2 (x.1•(e:H.Base),toLp 2 fun i => (x.2 i).asH)
section
variable (v:H.Axis)
@[simp] theorem axisPlace_fst (x:Point d):(axisPlace v x).fst=x.1•(v:H.Base):=rfl
@[simp] theorem axisPlace_snd (x:Point d) (i:d):(axisPlace v x).snd i=(x.2 i).asH:=rfl
@[simp] theorem axisPlace_zero:axisPlace (d:=d) v 0=0:=by refine H.Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp
@[simp] theorem axisPlace_e:axisPlace (d:=d) v e=H.Space.ofBase d v.val:=by
 refine H.Space.ext ?_ (PiLp.ext fun i => ?_) <;> simp [e]
lemma axisPlace_mirror (x:Point d):
  axisPlace v (mirror x)=H.Space.map (v.val - ·) (axisPlace v x):=by
 refine H.Space.ext ?_ rfl
 simp [mirror,sub_smul]
end
variable {K:Type} [Field K]
def axisVal (v:H.Axis) (p:TF (H.Space H.Base d) K):SVal d:=
 fun _ F a =>
  have:=F.finite
  wbExp (p.on (F.asH.map (axisPlace v)) (fun i => ↑(a i)))
lemma axisVal_eq (v:H.Axis) (p:TF (H.Space H.Base d) K)
  [Finite I] (F:Format (Point d) I) (a:I → ℚ):
  axisVal v p F a =
   wbExp (p.on (F.asH.map (axisPlace v)) (fun i => ↑(a i))):=rfl
lemma axisVal_reversed (v:H.Axis) (p:TF (H.Space H.Base d) K)
  (h : ∀ g:H.Base → H.Base,Isometry g → p.Invariant (H.Space.map g)):
  @reversed d (axisVal v p)=axisVal v p:=by
 funext I F a
 have:=F.finite
 let g:=(v.val - ·)
 have he:(F.map mirror).asH.map (axisPlace v) =
   (F.asH.map (axisPlace v)).map (H.Space.map g):=by
  simp [H.Format.map_map,axisPlace_mirror,g]
 rw [reversed,axisVal_eq,axisVal_eq,he]
 have hg:Isometry g:=Isometry.of_dist_eq fun x y => dist_sub_left ..
 exact congrArg (fun z => (wbExp z:ℝ)) (h g hg (Ten.of _ _))
end CurveBSD.BSD.P2.Gauss
section
namespace CurveBSD.BSD.P2.Gauss
namespace Adapter
open Flat
open scoped Classical
variable {P Q d I J:Type}
lemma exp_scale {u:ℝ} (hu:0<u) (x):
  (wbExp (wbScale u x):ℝ)=(wbExp x:ℝ)^u:=by
 induction x with
 | bot => simp [← WithBot.coe_mul, ← WithBot.coe_add,Real.zero_rpow hu.ne']
 | coe x => simp [← WithBot.coe_mul, ← WithBot.coe_add, ← Real.exp_mul,mul_comm]
lemma exp_lse [Fintype J] [Nonempty J] (u:ℝ) (f:J → WithBot ℝ):
  (wbExp (lse u f):ℝ)=combine u (fun j => wbExp (f j)):=by
 unfold combine
 split
 next hu =>
  rw [lse,ite_eq_left hu,exp_scale hu,OrderIso.apply_symm_apply]
  simp [← WithBot.coe_mul, ← WithBot.coe_add,finsum_eq_sum_of_fintype,exp_scale (inv_pos.mpr hu)]
 next hu =>
  obtain ⟨i,hi⟩:=exists_lse_nonpos (not_lt.mp hu) f
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ =>
   wbExp.monotone (le_lse u f j))
  rw [hi]; exact Finset.le_sup' (fun j => (wbExp (f j):ℝ)) (Finset.mem_univ i)
lemma sep_iff [Nonempty P] (F:Format P I) (v:I → ℚ):
  F.Sep v ↔ F.asH.Sep v:=by
 constructor
 · intro h
   induction h with
   | one => exact .const 1
   | mono h => exact H.Format.Local.sep @h
   | mul _ _ h g => exact h.mul g
 intro h
 by_cases hz:v=0
 · subst v; exact .const 0
 obtain ⟨b,hb⟩:=Function.ne_iff.mp hz
 let s:=F.finite_support.toFinset
 rw [funext (fun i => h.factor b hb s i (fun p hp =>
  Format.off (F:=F) (mt F.finite_support.mem_toFinset.mpr hp) i b))]
 apply Format.Sep.mul (.const _)
 apply Format.Sep.finset_prod
 intro p _
 apply Format.Sep.mono (x:=p)
 intro i j he
 have:F.asH.mix {p} i b=F.asH.mix {p} j b:=
  F.asH.eq_mix (fun q hq => F.asH.trans (F.asH.mix_in hq)
   (by rw [Set.mem_singleton_iff.mp hq]; exact he))
   (fun _ hq => F.asH.mix_out hq)
 dsimp only; rw [this]
section
variable (p:TF (Point d) ℚ)
def val:SVal d:=
 fun _ F a =>
  have:=F.finite
  wbExp (p.on F.asH a)
lemma val_eq [Finite I] (F:Format (Point d) I) (a:I → ℚ):
  val p F a=wbExp (p.on F.asH a):=rfl
lemma val_zero (F:Format (Point d) I):val p F 0=0:=by
 have:=F.finite
 simp [← WithBot.coe_mul, ← WithBot.coe_add,val_eq,TF.on,Ten.of]
lemma scalar (ht:p.Triv) (he:p.dist e 0=1):
  Scalar (val p) where
 zero:=val_zero p
 one_le F a h:=by
  have:=F.finite
  rw [val_eq]
  change (1:NNReal)≤_
  rw [← wbExp_zero,wbExp.le_iff_le]
  exact ht.nonneg h
 mul F G a b:=by
  have:=F.finite
  have:=G.finite
  rw [val_eq,val_eq,val_eq]
  change (wbExp (p (Ten.of F.asH a*Ten.of G.asH b)):ℝ)=_
  rw [p.mul,wbExp_add]; rfl
 restrict {I J} _ F G a K h:=by
  have:=G.finite
  rw [val_eq,val_eq]
  apply wbExp.monotone
  let k:Ker (Box.of F.asH) (Box.of G.asH) ℚ:=
   ⟨fun i j => K (j,i),((sep_iff _ _).mp h).comp Prod.swap (fun _ _ _ e => ⟨e.2,e.1⟩)⟩
  have e:k.act a=fun j => ∑ i,K (j,i)*a i:=by
   funext j; rw [Ker.act_apply]
   change (∑ᶠ i:I,a i*K (j,i))=_
   simp [← WithBot.coe_mul, ← WithBot.coe_add,finsum_eq_sum_of_fintype,mul_comm]
  rw [← e]
  refine p.act_le k ?_ a
  intros; rw [ht]; simp only [LogVal.trivial]; split <;> simp [← WithBot.coe_mul, ← WithBot.coe_add]
 diag n _ _:=by
  cases isEmpty_or_nonempty n
  · rw [show (fun i:n×n => _)=(0:n×n → ℚ) from Subsingleton.elim ..,val_zero]
    simp [← WithBot.coe_mul, ← WithBot.coe_add]
  erw [val_eq, ← funext (Ten.wire_val (K:=ℚ) e (0:Point d) n)]
  change (wbExp (p (Ten.wire _ e 0 n)):ℝ)=_
  rw [p.wire,he,one_mul,Nat.card_eq_fintype_card,wbExp_log (show (0:ℝ)<Fintype.card n from Nat.cast_pos.mpr Fintype.card_pos)]
lemma val_add [Fintype d] (s:Finset (Point d))
  (hw : p.width s ≤ max 1 (∑ x ∈ s, pointNorm x))
  (F:Format (Point d) I) (h:F.On s) (u v:I → ℚ):
  val p F (u+v)≤tagCost s*max (val p F u) (val p F v):=by
 have:=F.finite
 rw [val_eq,val_eq,val_eq]
 have:=wbExp.monotone (p.add_le (b:=Box.of F.asH) (F.asH_on.mpr h) u v)
 rw [wbExp_add,wbExp.monotone.map_max] at this
 refine (NNReal.coe_le_coe.mpr this).trans ?_
 rw [NNReal.coe_mul,NNReal.coe_max,wbExp_coe,mul_comm]
 gcongr
 rwa [tagCost,Real.rpow_def_of_pos (by norm_num),mul_comm (p.width _),
  Real.exp_le_exp,mul_le_mul_iff_right₀ (Real.log_pos (by norm_num))]
end
section
variable [Fintype d] {p:SVal d} (h:Climate p)
def cost (a:Ten (Point d) ℚ):WithBot ℝ:=
 wbExp.symm ⟨p (Format.ofH a.fmt) a.val,h.nonneg _ _⟩
lemma cost_eq (a):
  (wbExp (cost h a):ℝ)=p (Format.ofH a.fmt) a.val:=by
 exact congrArg (fun x:NNReal => (x:ℝ)) (wbExp.apply_symm_apply ⟨p (Format.ofH a.fmt) a.val,h.nonneg _ _⟩)
def ofVal:TF (Point d) ℚ where
 toFun:=cost h
 logVal:=LogVal.trivial ℚ
 ne_bot_iff a:=by
  rw [Ne, ← wbExp_eq_zero, ← NNReal.coe_eq_zero,cost_eq,Ten.NZ]
  exact ⟨fun g e => g (by rw [e,h.zero]),fun g => (h.pos _ g).ne'⟩
 scalar x:=by
  apply wbExp.injective
  apply NNReal.eq; rw [cost_eq]
  by_cases hz:x=0
  · subst x; simp [← WithBot.coe_mul, ← WithBot.coe_add]; exact h.zero _
  rw [LogVal.trivial_of_ne hz,wbExp_zero]
  exact h.sep_eq (.const x) fun e => hz (congrFun e ())
 mul a b:=by
  apply wbExp.injective
  apply NNReal.eq; rw [wbExp_add,NNReal.coe_mul,cost_eq,cost_eq,cost_eq]
  exact h.mul (Format.ofH a.fmt) (Format.ofH b.fmt) a.val b.val
 act_le {b c} k _ u:=by
  let:=Fintype.ofFinite b.I
  rw [← wbExp.le_iff_le, ← NNReal.coe_le_coe,cost_eq,cost_eq]
  rw [show k.act u=fun j => ∑ i,k.val i j*u i from funext fun j => by
   simp [← WithBot.coe_mul, ← WithBot.coe_add,Ker.act_apply,finsum_eq_sum_of_fintype,mul_comm]]
  exact h.restrict (Format.ofH b.fmt) (Format.ofH c.fmt) u (fun z => k.val z.2 z.1)
   ((sep_iff _ _).mpr <| k.sep.comp Prod.swap (fun _ _ _ e => ⟨e.2,e.1⟩))
 sumControl s:=by
  obtain ⟨k,pos,m⟩:=h.add s
  refine ⟨Real.log k,fun b hb u v => ?_⟩
  rw [← wbExp.le_iff_le,wbExp_add,wbExp.monotone.map_max, ← NNReal.coe_le_coe,NNReal.coe_mul,
   NNReal.coe_max,cost_eq,cost_eq,cost_eq,wbExp_log pos,mul_comm]
  exact m (Format.ofH b.fmt) (b.fmt.on_iff.mp hb) u v
@[simp] theorem val_ofVal : @val d (ofVal h)=p:=by
 funext I F a
 have:=F.finite
 exact cost_eq h (Ten.of F.asH a)
end
section
variable (s:Finset P) (hs:s.Nonempty)
  [Fintype J] {ι:J → s → Type} [∀ j x,Finite (ι j x)]
  (A:(j:J) → (∀ x,ι j x) → ℚ)
include hs in
lemma stack:
  Ten.IsStack s (fun j => Ten.of (H.Format.legs (↑)) (A j))
   (Ten.of (H.Format.legs (↑)) (blockSum A)):=by
 let B:Box.Blocks s (fun j => Box.legs (↑) (ι j)) (Box.legs (↑) (fun x => Σ j,ι j x)):=
  { ne:=hs
    on:=H.Format.legs_on (fun p => p.property)
    emb:=fun j =>
     { toFun:=fun i x => ⟨j,i x⟩
       agrees_iff:=by
        intro p i k
        constructor
        · intro h x e
          have:=sigma_mk_injective (h x e)
          exact this
        · intro h x e
          exact congrArg (Sigma.mk j) (h x e) }
    disjoint:=by
     intro i j u v x hx e
     exact congrArg Sigma.fst (e ⟨x,hx⟩ rfl) }
 refine ⟨B,B.eq_stack (v:=blockSum A) (u:=A) ?_ ?_⟩
 · intro j i
   change blockSum A (fun x => ⟨j,i x⟩)=_
   unfold blockSum
   rw [Finset.sum_eq_single j]
   · rw [dite_eq_left (fun _ => rfl)]
   · intro k _ hk
     exact dite_eq_right (fun h => hk (h ⟨_,hs.choose_spec⟩).symm)
   · simp [← WithBot.coe_mul, ← WithBot.coe_add]
 · intro i hi
   unfold blockSum; apply Finset.sum_eq_zero
   intro j _
   apply dite_eq_right
   intro e
   refine hi ⟨⟨j,fun x => e x ▸ (i x).2⟩, ?_⟩
   change (fun x => (⟨j,e x ▸ (i x).2⟩:Σ j,ι j x))=_
   funext x
   clear hi
   cases (e x)
   rfl
end
lemma val_legs (p:TF (Point d) ℚ) (f:P → Point d)
  [Finite J] (x:J → P) {ι:J → Type} [∀ j,Finite (ι j)]
  (a:(∀ j,ι j) → ℚ):
  val p (Format.pi (fun j => f (x j))) a =
   wbExp ((p.pull f).on (H.Format.legs x) a):=by
 rw [val_eq,Format.asH_pi, ← H.Format.map_legs]; rfl
lemma val_page (p:TF (Point d) ℚ) (P:Page d) (s:Finset (Plane d)) (hs:s.Nonempty)
  [Fintype J] [Nonempty J] {ι:J → s → Type} [∀ j x,Finite (ι j x)]
  (A:(j:J) → (∀ x,ι j x) → ℚ):
  val p (Format.pi (fun x:s => P.place x)) (blockSum A) =
   combine ((p.pull P.place).width s)
    (fun j => val p (Format.pi (fun x:s => P.place x)) (A j)):=by
 simp only [val_legs p P.place ((↑):s → _),TF.on]
 rw [TF.stack _ (stack s hs A),exp_lse]
end CurveBSD.BSD.P2.Gauss.Adapter
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device
variable {G:Rig} {X:Raw G} {A B C Z W T Z' W':G}
def slots (A:G) (e:Z ⊗ W ≅ Z' ⊗ W'):
  (A ⊗ Z) ⊗ W ≅ (A ⊗ Z') ⊗ W':=
 α_ A Z W ≪≫ (A ◁ᵢ e) ≪≫ (α_ _ _ _).symm
@[simp] theorem slots_cyl (e:Z ⊗ W ≅ Z' ⊗ W') (x:X.pt A):
  (Device.act _ (slots A e) (((Device.ten _ (((Device.ten _ x 0))) 0))))=(Device.ten _ (((Device.ten _ x 0))) 0):=by
 rw [slots,act_trans,act_trans,act_assoc,act_whiskerLeft,act_eq_iff]
 simp
def Agree (x:X.pt (A ⊗ Z)) (y:X.pt (A ⊗ W)):Prop:=
 (Device.act _ (slots A (β_ Z W)) (((Device.ten _ x 0))))=(Device.ten _ y 0)
def pad (W:G) (x:X.pt (A ⊗ Z)):X.pt (A ⊗ Z ⊗ W):=
 (Device.act _ (α_ A Z W) (((Device.ten _ x 0))))
@[simp] lemma gem_zero_tensor (a:Token A) (b:Token B):
  gem (a.tensor b) (0:X.pt _)=gem a 0*gem b 0:=by
 rw [← gem_tensor]
 simp
@[simp] lemma gem_zero_ap (e:A ≅ B) (a:Token A):
  gem (Token.ap e.hom a) (0:X.pt _)=gem a 0:=
 ((gem_eq_iff ..).mpr ⟨e,rfl,by simp⟩).symm
@[simp] lemma gem_zero_ap_inv (e:A ≅ B) (b:Token B):
  gem (Token.ap e.inv b) (0:X.pt _)=gem b 0:=
 gem_zero_ap e.symm b
namespace Agree
variable {x:X.pt (A ⊗ Z)} {y:X.pt (A ⊗ W)} {z:X.pt (A ⊗ T)}
lemma beads (h:Agree x y) (a:Token A) (i:Token Z) (j:Token W):
  gem (a.tensor i) x*gem j 0=gem (a.tensor j) y*gem i 0:=by
 simpa [slots] using congrArg (gem ((a.tensor j).tensor i)) h
lemma of_beads (h : ∀ (a:Token A) (i:Token Z) (j:Token W),
  gem (a.tensor i) x*gem j 0=gem (a.tensor j) y*gem i 0):
  Agree x y:=by
 unfold Agree
 refine gem_test (.tensor (.tensor .atom .atom) .atom) ?_
 rintro ⟨⟨bxA,bxB⟩,bxC⟩
 simp [slots,h]
lemma of_padded (T:G) (h : ∀ (a:Token A) (i:Token Z) (j:Token W) (k:Token T),
  gem (a.tensor i) x*gem j 0*gem k 0=gem (a.tensor j) y*gem i 0*gem k 0):
  Agree x y:=by
 unfold Agree
 apply (ten_right_inj _ _ (0:X.pt T)).mp
 refine gem_test (.tensor (.tensor (.tensor .atom .atom) .atom) .atom) ?_
 rintro ⟨⟨⟨bxA,bxB⟩,bxC⟩,bxD⟩
 simp [slots,h]
lemma symm (h:Agree x y):Agree y x:=
 of_beads fun _ _ _ => (h.beads ..).symm
lemma trans (h:Agree x y) (e:Agree y z):Agree x z:=by
 apply of_padded W
 intro a i k j
 rw [mul_right_comm,h.beads,mul_right_comm,e.beads,mul_right_comm]
lemma self (h:Agree x y):Agree x x:=h.trans h.symm
lemma eq {x':X.pt (A ⊗ Z)} (h:Agree x x'):x=x':=by
 have k:=h.self
 unfold Agree at k h
 exact (ten_right_inj ..).mp (k.symm.trans h)
lemma change (h:Agree x y) (e:W ≅ T):
  Agree x ((Device.act _ (A ◁ᵢ e) y)):=by
 apply of_beads
 intro a i k
 simpa using h.beads a i (Token.ap e.inv k)
lemma enlarge (h:Agree x y) (T:G):Agree x (pad T y):=by
 unfold Agree
 refine gem_test (.tensor (.tensor .atom (.tensor .atom .atom)) .atom) ?_
 rintro ⟨⟨a,⟨j,k⟩⟩,i⟩
 simp [slots,pad]
 rw [← mul_assoc,h.beads,mul_right_comm]
lemma shrink (h:Agree x (pad T y)):Agree x y:=by
 apply of_padded T
 intro a i j k
 have e:=h.beads a i (j.tensor k)
 simp [pad] at e
 rw [mul_assoc,e,mul_right_comm]
lemma cyl (x:X.pt A) (Z W:G):
  Agree ((Device.ten _ x (0:X.pt Z))) ((Device.ten _ x (0:X.pt W))):=
 slots_cyl ..
end Agree
structure Allows (G:Rig) where
 ok:G → Prop
 unit:ok (𝟙_ G)
 ten {Z W:G}:ok Z → ok W → ok (Z ⊗ W)
structure Bud (S:Allows G) (X:Raw G) (A:G) where
 Rep {Z:G}:X.pt (A ⊗ Z) → Prop
 occupied : ∃ Z,S.ok Z ∧ ∃ x:X.pt (A ⊗ Z),Rep x
 iff_agree {Z W:G} {x:X.pt (A ⊗ Z)} {y:X.pt (A ⊗ W)}:
  Rep x → (Rep y ↔ Agree x y)
lemma Bud.ext {S:Allows G} {X:Raw G} {A:G} {a₁ a₂:Bud S X A}
  (h1 : @a₁.Rep = @a₂.Rep):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Bud.mk.injEq]
 exact h1
structure Seen (S:Allows G) (p:G → Prop):Prop where
 here : ∃ Z,S.ok Z∧p Z
 left {Z:G}:p Z → ∀ W,p (W ⊗ Z)
 right {Z:G}:p Z → ∀ W,p (Z ⊗ W)
variable {S:Allows G}
lemma Seen.and {p q:G → Prop} (h:Seen S p) (k:Seen S q):Seen S (fun z => p z∧q z) where
 here:=by
  obtain ⟨_,a,b⟩:=h.here
  obtain ⟨_,c,d⟩:=k.here
  exact ⟨_,S.ten a c,h.right b _,k.left d _⟩
 left m _:=⟨h.left m.1 _,k.left m.2 _⟩
 right m _:=⟨h.right m.1 _,k.right m.2 _⟩
namespace Bud
def of (ok:S.ok Z) (x:X.pt (A ⊗ Z)) (h:Agree x x):Bud S X A where
 Rep y:=Agree x y
 occupied:=⟨_,ok,x,h⟩
 iff_agree e:=⟨e.symm.trans,e.trans⟩
lemma of_rep (ok:S.ok Z) (x:X.pt (A ⊗ Z)) (h:Agree x x):
  (of ok x h).Rep x:=h
def plant (S:Allows G) (x:X.pt A):Bud S X A:=
 of S.unit ((Device.ten _ x 0)) (Agree.cyl ..)
lemma plant_rep (S:Allows G) (x:X.pt A) (Z:G):
  (plant S x).Rep ((Device.ten _ x (0:X.pt Z))):=Agree.cyl ..
namespace Rep
variable {u v:Bud S X A} {x x':X.pt (A ⊗ Z)} {y:X.pt (A ⊗ W)}
lemma agree (h:u.Rep x) (k:u.Rep y):Agree x y:=
 (u.iff_agree h).mp k
lemma self (h:u.Rep x):Agree x x:=h.agree h
lemma more (h:u.Rep x) (a:Agree x y):u.Rep y:=
 (u.iff_agree h).mpr a
lemma unique (h:u.Rep x) (k:u.Rep x'):x=x':=(h.agree k).eq
lemma ext (h:u.Rep x) (k:v.Rep x):u=v:=by
 apply Bud.ext; funext W y; apply propext
 rw [u.iff_agree h,v.iff_agree k]
lemma eq (h:u.Rep x) (k:v.Rep x') (e:x=x'):u=v:=h.ext (e ▸ k)
lemma eq_iff (h:u.Rep x) (k:v.Rep x'):u=v ↔ x=x':=
 ⟨by rintro rfl; exact h.unique k,h.eq k⟩
lemma change (h:u.Rep x) (e:Z ≅ W):u.Rep ((Device.act _ (A ◁ᵢ e) x)):=
 h.more (h.self.change e)
lemma enlarge (h:u.Rep x) (W:G):u.Rep (pad W x):=
 h.more (h.self.enlarge W)
lemma shrink (h:u.Rep (pad W x)):u.Rep x:=
 h.more h.self.shrink
end Rep
lemma seen (u:Bud S X A):Seen S (fun Z => ∃ x:X.pt (A ⊗ Z),u.Rep x) where
 here:=u.occupied
 left:=by
  rintro Z ⟨_,h⟩ W
  exact ⟨_,(h.enlarge W).change (β_ _ _)⟩
 right:=by
  rintro _ ⟨_,h⟩ W
  exact ⟨_,h.enlarge W⟩
lemma one (u:Bud S X A) : ∃ (Z:G) (x:X.pt (A ⊗ Z)),u.Rep x:=by
 obtain ⟨_,_,h⟩:=u.occupied
 exact ⟨_,h⟩
lemma two (u:Bud S X A) (v:Bud S X B):
  ∃ (Z:G) (x:X.pt (A ⊗ Z)) (y:X.pt (B ⊗ Z)),u.Rep x∧v.Rep y:=by
 obtain ⟨_,_,⟨_,a⟩,_,b⟩:=(u.seen.and v.seen).here
 exact ⟨_,_,_,a,b⟩
lemma three (u:Bud S X A) (v:Bud S X B) (w:Bud S X C):
  ∃ (Z:G) (x:X.pt (A ⊗ Z)) (y:X.pt (B ⊗ Z)) (z:X.pt (C ⊗ Z)),
   u.Rep x∧v.Rep y∧w.Rep z:=by
 obtain ⟨_,_,⟨⟨_,a⟩,_,b⟩,_,c⟩:=((u.seen.and v.seen).and w.seen).here
 exact ⟨_,_,_,_,a,b,c⟩
lemma four {D:G} (u:Bud S X A) (v:Bud S X B) (w:Bud S X C) (r:Bud S X D):
  ∃ (Z:G) (x:X.pt (A ⊗ Z)) (y:X.pt (B ⊗ Z)) (z:X.pt (C ⊗ Z)) (t:X.pt (D ⊗ Z)),
   u.Rep x∧v.Rep y∧w.Rep z∧r.Rep t:=by
 obtain ⟨_,_,⟨⟨_,a⟩,_,b⟩,⟨_,c⟩,_,d⟩:=((u.seen.and v.seen).and (w.seen.and r.seen)).here
 exact ⟨_,_,_,_,_,a,b,c,d⟩
variable {Y:Raw G} {α:Type*}
def unary (f : ∀ Z:G,X.pt (A ⊗ Z) → Y.pt (C ⊗ Z))
  (hf : ∀ {Z W:G} {x y},Agree x y → Agree (f Z x) (f W y))
  (u:Bud S X A):
  {w:Bud S Y C // ∀ {Z:G} {x},u.Rep x → w.Rep (f Z x)}:=
 Classical.choice (by
  obtain ⟨Z,ok,x,h⟩:=u.occupied
  exact ⟨⟨of ok _ (hf h.self),fun k => hf (h.agree k)⟩⟩)
def binary (f : ∀ Z:G,X.pt (A ⊗ Z) → X.pt (B ⊗ Z) → Y.pt (C ⊗ Z))
  (hf : ∀ {Z W:G} {x y x' y'},Agree x x' → Agree y y' → Agree (f Z x y) (f W x' y'))
  (u:Bud S X A) (v:Bud S X B):
  {w:Bud S Y C // ∀ {Z:G} {x y},u.Rep x → v.Rep y → w.Rep (f Z x y)}:=
 Classical.choice (by
  obtain ⟨Z,ok,⟨x,h⟩,y,k⟩:=(u.seen.and v.seen).here
  exact ⟨⟨of ok _ (hf h.self k.self),fun a b => hf (h.agree a) (k.agree b)⟩⟩)
def test (f : ∀ Z:G,X.pt (A ⊗ Z) → X.pt (B ⊗ Z) → α)
  (hf : ∀ {Z W:G} {x y x' y'},Agree x x' → Agree y y' → f Z x y=f W x' y')
  (u:Bud S X A) (v:Bud S X B):
  {r:α // ∀ {Z:G} {x y},u.Rep x → v.Rep y → r=f Z x y}:=
 Classical.choice (by
  obtain ⟨_,_,_,h,k⟩:=u.two v
  exact ⟨⟨_,fun a b => hf (h.agree a) (k.agree b)⟩⟩)
end Bud
def Parks (X:Raw G) (Z W:G):Prop:=
 ∃ e:Z ⊗ W ≅ W ⊗ Z, ∀ (A:G) (x:X.pt (A ⊗ Z)),
  ∃ y:X.pt (A ⊗ W),(Device.act _ (slots A e) (((Device.ten _ x 0))))=(Device.ten _ y 0)
def Ample (S:Allows G) (X:Raw G):Prop:=
 ∀ Z:ℕ → G,(∀ n,S.ok (Z n)) → ∃ W,S.ok W ∧ ∀ n,Parks X (Z n) W
lemma Parks.can_rep (p:Parks X Z W) {u:Bud S X A} {x:X.pt (A ⊗ Z)}
  (h:u.Rep x) : ∃ y:X.pt (A ⊗ W),u.Rep y:=by
 obtain ⟨e,r⟩:=p
 obtain ⟨y,k⟩:=r A x
 rw [slots,act_trans,act_trans,act_eq_iff] at k
 change (Device.act _ _ (pad W x))=pad Z y at k
 refine ⟨y,Bud.Rep.shrink (W:=Z) ?_⟩
 rw [← k]
 exact (h.enlarge W).change e
lemma Ample.joint (ample:Ample S X) (u:ℕ → Bud S X A):
  ∃ (Z:G) (x:ℕ → X.pt (A ⊗ Z)),S.ok Z ∧ ∀ n,(u n).Rep (x n):=by
 choose Z ok r using fun n => (u n).occupied
 choose y hy using r
 obtain ⟨W,w,p⟩:=ample Z ok
 choose x hx using fun n => (p n).can_rep (hy n)
 exact ⟨_,x,w,hx⟩
end Stab
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD.BSD.H2
namespace Stab
open CategoryTheory MonoidalCategory SharedCat Device
variable {G:Rig} {X:Raw G} {S:Allows G}
variable {A B C Z W T Z' W':G}
namespace Bud
section Metric
variable {u v:Bud S X A} {x y:X.pt (A ⊗ Z)}
def dKit (u v:Bud S X A):=
 test (fun _ => dist) (by
  intro Z W x y x' y' h k
  unfold Agree at h k
  rw [← dist_ten_right _ x' y' (0:X.pt Z), ← h, ← k]
  simp) u v
instance:Dist (Bud S X A):=⟨fun u v => (dKit u v).val⟩
lemma Rep.dist (h:u.Rep x) (k:v.Rep y):dist u v=dist x y:=
 (dKit u v).2 h k
instance:MetricSpace (Bud S X A) where
 dist_self u:=by
  obtain ⟨_,_,a⟩:=u.one
  rw [a.dist a,dist_self]
 dist_comm u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  rw [a.dist b,b.dist a,dist_comm]
 dist_triangle u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
  rw [a.dist b,a.dist c,b.dist c]
  apply dist_triangle
 eq_of_dist_eq_zero:=by
  intro u v h
  obtain ⟨_,_,_,a,b⟩:=u.two v
  rw [a.dist b] at h
  exact a.eq b (dist_eq_zero.mp h)
end Metric
section Loose
variable {u v:Bud S X A} {x y:X.pt (A ⊗ Z)}
instance:Zero (Bud S X A):=⟨plant S 0⟩
lemma zero_rep (Z:G):(0:Bud S X A).Rep (0:X.pt (A ⊗ Z)):=by
 simpa using! plant_rep S (0:X.pt A) Z
def leKit (u v:Bud S X A):=
 test (fun _ => (· ≤ ·)) (by
  intro Z W x y x' y' h k
  unfold Agree at h k
  rw [← Raw.ten_le_right x' y' (0:X.pt Z), ← h, ← k]
  simp) u v
instance:LE (Bud S X A):=⟨fun u v => (leKit u v).val⟩
lemma Rep.le (h:u.Rep x) (k:v.Rep y):u≤v ↔ x≤y:=
 Iff.of_eq ((leKit u v).2 h k)
instance:PartialOrder (Bud S X A) where
 le_refl u:=by
  obtain ⟨_,_,a⟩:=u.one
  exact (a.le a).mpr le_rfl
 le_trans u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
  rw [a.le b,a.le c,b.le c]
  exact le_trans
 le_antisymm u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  rw [a.le b,b.le a,a.eq_iff b]
  exact le_antisymm
def infKit (u v:Bud S X A):=
 binary (fun _ => (· ⊓ ·)) (by
  intro _ _ _ _ _ _ h k
  unfold Agree at *
  simp only [Raw.inf_ten,Raw.act_inf,h,k]) u v
instance:Min (Bud S X A):=⟨fun u v => (infKit u v).val⟩
lemma Rep.inf (h:u.Rep x) (k:v.Rep y):(u⊓v).Rep (x⊓y):=
 (infKit u v).2 h k
def supKit (u v:Bud S X A):=
 binary (fun _ => (· ⊔ ·)) (by
  intro _ _ _ _ _ _ h k
  unfold Agree at *
  simp only [Raw.sup_ten,Raw.act_sup,h,k]) u v
instance:Max (Bud S X A):=⟨fun u v => (supKit u v).val⟩
lemma Rep.sup (h:u.Rep x) (k:v.Rep y):(u⊔v).Rep (x⊔y):=
 (supKit u v).2 h k
instance:Lattice (Bud S X A) where
 sup:=(· ⊔ ·)
 inf:=(· ⊓ ·)
 inf_le_left u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  exact ((a.inf b).le a).mpr inf_le_left
 inf_le_right u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  exact ((a.inf b).le b).mpr inf_le_right
 le_sup_left u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  exact (a.le (a.sup b)).mpr le_sup_left
 le_sup_right u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  exact (b.le (a.sup b)).mpr le_sup_right
 le_inf u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
  rw [a.le b,a.le c,a.le (b.inf c)]
  exact le_inf
 sup_le u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
  rw [a.le c,b.le c,(a.sup b).le c]
  exact sup_le
def volKit (u:Bud S X A):=
 test (fun _ x _ => vol x) (by
  intro _ _ _ _ _ _ h _
  have:=congrArg vol h
  simpa using this) u u
def shiftKit (t:ℝ) (u:Bud S X A):=
 unary (fun _ => shift t) (by
  intro _ _ _ _ h
  unfold Agree at *
  simp only [Raw.shift_ten,Raw.act_shift,h]) u
def sv (u:Bud S X A):=(volKit u).val
def sh (t:ℝ) (u:Bud S X A):=(shiftKit t u).val
lemma Rep.sv (h:u.Rep x):sv u=vol x:=(volKit u).2 h h
lemma Rep.sh (h:u.Rep x) (t:ℝ):(sh t u).Rep (shift t x):=
 (shiftKit t u).2 h
instance:Shifted (Bud S X A) where
 mass:=1
 vol:=sv
 shift:=sh
 mass_nonneg:=zero_le_one
 vol_mono:=by
  intro u v
  obtain ⟨_,_,_,a,b⟩:=u.two v
  rw [a.le b,a.sv,b.sv]
  exact fun h => vol_mono h
 vol_modular u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  rw [(a.inf b).sv,(a.sup b).sv,a.sv,b.sv,vol_modular]
 shift_zero u:=by
  obtain ⟨_,_,a⟩:=u.one
  exact (a.sh 0).eq a (shift_zero _)
 shift_shift s t u:=by
  obtain ⟨_,_,a⟩:=u.one
  exact ((a.sh t).sh s).eq (a.sh _) (shift_shift ..)
 vol_shift t u:=by
  obtain ⟨_,_,a⟩:=u.one
  rw [(a.sh t).sv,a.sv,vol_shift,Raw.mass_eq]
 shift_mono:=by
  intro s t u v
  obtain ⟨_,_,_,a,b⟩:=u.two v
  rw [a.le b,(a.sh s).le (b.sh t)]
  exact shift_mono
lemma Rep.vol (h:u.Rep x):vol u=vol x:=h.sv
lemma Rep.shift (h:u.Rep x) (t:ℝ):(shift t u).Rep (shift t x):=h.sh t
instance:Based (Bud S X A) where
 vol_zero:=(zero_rep A).vol.trans vol_zero
instance:Loose (Bud S X A) where
 dist_sq_sort u v w t:=by
  obtain ⟨_,_,_,_,_,a,b,c,d⟩:=u.four v w t
  rw [(a.inf b).dist (c.inf d),(a.sup b).dist (c.sup d),a.dist c,b.dist d]
  exact dist_sq_sort ..
 dist_sq_shift t u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  rw [(a.shift t).dist b,a.dist b,a.vol,b.vol,dist_sq_shift,Raw.mass_eq]
  rfl
end Loose
def actKit (e:A ≅ B) (u:Bud S X A):=
 unary (fun Z x => (Device.act _ (e ▷ᵢ Z) x)) (by
  intro _ _ _ _ h
  apply Agree.of_beads
  intro _ _ _
  simpa using h.beads (Token.ap e.inv ‹Token B›) _ _) u
def act (e:A ≅ B) (u:Bud S X A):=(actKit e u).val
lemma Rep.act {u:Bud S X A} {x:X.pt (A ⊗ Z)} (h:u.Rep x) (e:A ≅ B):
  (u.act e).Rep ((Device.act _ (e ▷ᵢ Z) x)):=
 (actKit e u).2 h
def shard (x:X.pt (A ⊗ Z)) (y:X.pt (B ⊗ W)):X.pt ((A ⊗ B) ⊗ Z ⊗ W):=
 (Device.act _ (shuffle4 A Z B W) (((Device.ten _ x y))))
lemma agree_shard {x:X.pt (A ⊗ Z)} {x':X.pt (A ⊗ Z')}
  {y:X.pt (B ⊗ W)} {y':X.pt (B ⊗ W')} (h:Agree x x') (k:Agree y y'):
  Agree (shard x y) (shard x' y'):=by
 unfold Agree
 refine gem_test (.tensor (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) (.tensor .atom .atom)) ?_
 rintro ⟨⟨⟨a,b⟩,⟨i',j'⟩⟩,⟨i,j⟩⟩
 simp [slots,shard]
 rw [mul_mul_mul_comm,h.beads,k.beads,mul_mul_mul_comm]
def tenKit (u:Bud S X A) (v:Bud S X B):
  {w:Bud S X (A ⊗ B) //
   ∀ {Z W:G} {x:X.pt (A ⊗ Z)} {y:X.pt (B ⊗ W)},
    u.Rep x → v.Rep y → w.Rep (shard x y)}:=
 Classical.choice (by
  obtain ⟨_,a,_,h⟩:=u.occupied
  obtain ⟨_,b,_,k⟩:=v.occupied
  exact ⟨⟨of (S.ten a b) _ (agree_shard h.self k.self),
   fun c d => agree_shard (h.agree c) (k.agree d)⟩⟩)
def join (u:Bud S X A) (v:Bud S X B):=(tenKit u v).val
lemma Rep.join {u:Bud S X A} {v:Bud S X B}
  {x:X.pt (A ⊗ Z)} {y:X.pt (B ⊗ W)} (h:u.Rep x) (k:v.Rep y):
  (u.join v).Rep (shard x y):=(tenKit ..).2 h k
def device (S:Allows G) (X:Raw G):Device G where
 pt:=Bud S X
 act:=act
 ten:=join
 act_refl u:=by
  obtain ⟨_,_,a⟩:=u.one
  exact (a.act _).eq a (by simp)
 act_trans e f u:=by
  obtain ⟨_,_,a⟩:=u.one
  apply (a.act _).eq ((a.act e).act f)
  rw [← act_trans]
  apply act_congr
  simp
 dist_act e u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  rw [(a.act e).dist (b.act e),a.dist b,dist_act]
 dist_ten_left u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
  rw [(a.join b).dist (a.join c),b.dist c]
  simp [shard]
 dist_ten_right u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
  rw [(a.join c).dist (b.join c),a.dist b]
  simp [shard]
 act_tensor e f u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  apply ((a.join b).act _).eq ((a.act e).join (b.act f))
  refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
  rintro ⟨⟨bxA,bxB⟩,⟨bxC,bxD⟩⟩
  simp [shard]
 act_assoc u v w:=by
  obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
  apply ((((a.join b).join c).act _).change (α_ _ _ _)).eq (a.join (b.join c))
  refine gem_test (.tensor (.tensor .atom (.tensor .atom .atom)) (.tensor .atom (.tensor .atom .atom))) ?_
  rintro ⟨⟨bxA,⟨bxB,bxC⟩⟩,⟨bxD,⟨bxE,bxF⟩⟩⟩
  simp [shard,mul_assoc]
 act_braid u v:=by
  obtain ⟨_,_,_,a,b⟩:=u.two v
  apply (((a.join b).act _).change (β_ _ _)).eq (b.join a)
  refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
  rintro ⟨⟨bxA,bxB⟩,⟨bxC,bxD⟩⟩
  simp [shard]
  ac_rfl
lemma act_zero (e:A ≅ B):act e (0:Bud S X A)=0:=
 ((zero_rep B).act e).eq (zero_rep _) (by simp)
lemma act_sup (e:A ≅ B) (u v:Bud S X A):
  (u⊔v).act e=u.act e⊔v.act e:=by
 obtain ⟨_,_,_,a,b⟩:=u.two v
 exact ((a.sup b).act e).eq ((a.act e).sup (b.act e)) (Raw.act_sup ..)
lemma act_shift (e:A ≅ B) (t:ℝ) (u:Bud S X A):
  (shift t u).act e=shift t (u.act e):=by
 obtain ⟨_,_,a⟩:=u.one
 exact ((a.shift t).act e).eq ((a.act e).shift t) (Raw.act_shift ..)
lemma join_zero (A B:G):(0:Bud S X A).join (0:Bud S X B)=0:=
 ((zero_rep A).join (zero_rep B)).eq (zero_rep _) (by simp [shard])
lemma sup_join (u v:Bud S X A) (w:Bud S X B):
  (u⊔v).join w=u.join w⊔v.join w:=by
 obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
 exact ((a.sup b).join c).eq ((a.join c).sup (b.join c))
  (by simp [shard,Raw.sup_ten,Raw.act_sup])
lemma inf_join (u v:Bud S X A) (w:Bud S X B):
  (u⊓v).join w=u.join w⊓v.join w:=by
 obtain ⟨_,_,_,_,a,b,c⟩:=u.three v w
 exact ((a.inf b).join c).eq ((a.join c).inf (b.join c))
  (by simp [shard,Raw.inf_ten,Raw.act_inf])
lemma shift_join (t:ℝ) (u:Bud S X A) (v:Bud S X B):
  (shift t u).join v=shift t (u.join v):=by
 obtain ⟨_,_,_,a,b⟩:=u.two v
 exact ((a.shift t).join b).eq ((a.join b).shift t)
  (by simp [shard,Raw.shift_ten,Raw.act_shift])
lemma Rep.absorb {u:Bud S X A} {x:X.pt (A ⊗ Z)} (h:u.Rep x):
  u.join (0:Bud S X Z)=plant S x:=by
 apply (h.join (zero_rep Z)).eq (plant_rep ..)
 refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
 rintro ⟨⟨bxA,bxB⟩,⟨bxC,bxD⟩⟩
 simp [shard]
 rw [← mul_assoc,h.self.beads,mul_assoc]
lemma plant_join (S:Allows G) (x:X.pt A) (y:X.pt B):
  plant S ((Device.ten _ x y))=(plant S x).join (plant S y):=by
 apply (plant_rep ..).eq ((plant_rep S x A).join (plant_rep S y B))
 refine gem_test (.tensor (.tensor .atom .atom) (.tensor .atom .atom)) ?_
 rintro ⟨⟨bxA,bxB⟩,⟨bxC,bxD⟩⟩
 simp [shard]
end Bud
end Stab
end CurveBSD.BSD.H2
end
section
open CategoryTheory
namespace CurveBSD
open Module CategoryTheory
namespace BSD.Common.GS
variable {R S T:Type} [CommRing R] [CommRing S] [CommRing T]
structure Bichar (G H:GS R) where
 app : ∀ {S} [CommRing S] (a:R →+* S),G.pt a →+ H.pt a →+ (Gm R).pt a
 naturality : ∀ {S T} [CommRing S] [CommRing T] {a:R →+* S} {b:R →+* T}
  (i:S →+* T) (w:i.comp a=b) (x y),
  app b (G.map i w x) (H.map i w y)=(Gm R).map i w (app a x y)
namespace Bichar
variable {G H:GS R}
def flip (P:Bichar G H):Bichar H G where
 app a:=(P.app a).flip
 naturality i w x y:=P.naturality i w y x
def bc (P:Bichar G H) (a:R →+* S):Bichar (G.bc a) (H.bc a) where
 app b:=P.app (b.comp a)
 naturality i w x y:=P.naturality i (right_whisker a w) x y
def char (P:Bichar G H) (a:R →+* S):
  G.pt a →+ (H.bc a ⟶ (Gm R).bc a) where
 toFun x:=
  { app:=fun b => P.app _ (G.map b rfl x)
    naturality:=by
     intro T U _ _ b c i w y
     subst c
     have h:G.map (i.comp b) (g:=(i.comp b).comp a) rfl x =
       G.map i rfl (G.map b (g:=b.comp a) rfl x):=(G.map_map ..).symm
     rw [h]
     exact P.naturality i rfl _ y }
 map_zero':=by
  apply GS.hom_ext; intro T _ b y
  change P.app _ (G.map b rfl 0) y=0
  simp
 map_add' x y:=by
  apply GS.hom_ext; intro T _ b z
  change P.app _ (G.map b rfl (x+y)) z=P.app _ _ z+P.app _ _ z
  rw [map_add,map_add]
  rfl
lemma char_onBase (P:Bichar G H) (a:R →+* S) (x y):
  (P.char a x).onBase y=P.app a x y:=
 congrArg (fun z => P.app a z y) (G.map_id x)
lemma char_map (P:Bichar G H) {a:R →+* S} {b:R →+* T}
  (i:S →+* T) (w:i.comp a=b) (x):
  P.char b (G.map i w x)=(P.char a x).bcMap i w:=by
 subst b
 apply GS.hom_ext; intro U _ j y
 change P.app _ (G.map j rfl (G.map i (g:=i.comp a) rfl x)) y=_
 rw [G.map_map]
 rfl
variable {ι κ:Type} [Fintype ι] [Fintype κ]
def Match (P:Bichar G H) (b:Basis ι R G.Func) (c:Basis ι R H.Func):Prop:=
 ∀ {S} [CommRing S] (a:R →+* S) (x y),
  (P.app a x y).toMul.val = ∑ i,G.eval x (b i)*H.eval y (c i)
def Perfect (P:Bichar G H):Prop:=
 ∃ (ι:Type) (_:Fintype ι) (b:Basis ι R G.Func) (c:Basis ι R H.Func),
  P.Match b c
lemma Match.flip {P:Bichar G H} {b:Basis ι R G.Func} {c:Basis ι R H.Func}
  (h:P.Match b c):P.flip.Match c b:=by
 intro S _ a y x
 exact (h a x y).trans (Finset.sum_congr rfl fun i _ => mul_comm _ _)
lemma Perfect.flip {P:Bichar G H} (h:P.Perfect):P.flip.Perfect:=by
 obtain ⟨ι,_,_,_,h⟩:=h
 exact ⟨ι,inferInstance,_,_,h.flip⟩
variable {G' H':GS R}
def Related (P:Bichar G H) (Q:Bichar G' H') (f:G ⟶ G') (g:H' ⟶ H):Prop:=
 ∀ ⦃S⦄ [CommRing S] (a:R →+* S) (x y),
  P.app a x (g.app a y)=Q.app a (f.app a x) y
section
variable [G.Aff] [H'.Aff]
variable {P:Bichar G H} {Q:Bichar G' H'} {f:G ⟶ G'} {g:H' ⟶ H}
open scoped TensorProduct
private lemma tensor_rel
  {b:Basis ι R G.Func} {c:Basis ι R H.Func}
  {b':Basis κ R G'.Func} {c':Basis κ R H'.Func}
  (hp:P.Match b c) (hq:Q.Match b' c') (hr:P.Related Q f g):
  ∑ i,b i ⊗ₜ[R] g.pullFun (c i) =
  ∑ j,f.pullFun (b' j) ⊗ₜ[R] c' j:=by
 let i:G.Func →ₐ[R] (G.Func ⊗[R] H'.Func):=Algebra.TensorProduct.includeLeft
 let j:H'.Func →ₐ[R] (G.Func ⊗[R] H'.Func):=Algebra.TensorProduct.includeRight
 have h:=congrArg (fun z => z.toMul.val) (hr (algebraMap R _)
  (G.map _ i.comp_algebraMap G.gpt) (H'.map _ j.comp_algebraMap H'.gpt))
 unfold Match at hp hq
 simp only [hp,hq, ← eval_pullFun,eval_map_apply,eval_gpt,RingHom.id_apply] at h
 simpa [i,j] using h
lemma Related.transpose (hr:P.Related Q f g) (hp:P.Perfect) (hq:Q.Perfect):
  ∃ (e:Dual R G.Func ≃ₗ[R] H.Func) (e':Dual R G'.Func ≃ₗ[R] H'.Func),
   ∀ u,g.pullFun (e u)=e' (f.pullFun.toLinearMap.dualMap u):=by
 classical
 obtain ⟨ι,_,b,c,hp⟩:=hp
 obtain ⟨κ,_,b',c',hq⟩:=hq
 refine ⟨b.dualBasis.equivFun.trans c.equivFun.symm,
  b'.dualBasis.equivFun.trans c'.equivFun.symm,fun u => ?_⟩
 let t:=(TensorProduct.lid R H'.Func).toLinearMap ∘ₗ u.rTensor H'.Func
 have h:=congrArg t (tensor_rel hp hq hr)
 simpa [t,Basis.equivFun_symm_apply,Basis.dualBasis_repr] using h
end
def Represents (P:Bichar G H):Prop:=
 ∀ ⦃S⦄ [CommRing S] (a:R →+* S),Function.Bijective (P.char a)
section
variable (e : ∀ {S} [CommRing S] (a:R →+* S),
  G.pt a ≃+ (H.bc a ⟶ (Gm R).bc a))
variable (he : ∀ {S T} [CommRing S] [CommRing T] (a:R →+* S) (i:S →+* T) (x),
  e (i.comp a) (G.map i rfl x)=(e a x).bc i)
include he
private lemma exists_ofRep:
  ∃ P:Bichar G H,P.Represents ∧
   ∀ {S} [CommRing S] (a:R →+* S) (x y),
    P.app a x y=(e a x).onBase y:=by
 let p:Bichar G H:={
  app:=fun a => (onBaseAddHom H (Gm R) a).comp (e a).toAddMonoidHom
  naturality:=by
   intro S T _ _ a b i w x y
   subst b
   change (e (i.comp a) (G.map i rfl x)).onBase _=_
   rw [he]
   exact (e a x).bcMap_naturality i rfl y }
 refine ⟨p, ?_,fun _ _ _ => rfl⟩
 intro S _ a
 have h : ⇑(p.char a) = ⇑(e a):=by
  funext x
  apply GS.hom_ext; intro T _ i y
  change (e (i.comp a) (G.map i rfl x)).onBase y=_
  rw [he]
  rfl
 rw [h]
 exact (e a).bijective
end
lemma exists_perfect (G:GS R) [G.Aff] (b:Basis ι R G.Func):
  ∃ (H:GS R) (P:Bichar H G),H.Aff∧P.Represents∧P.Perfect:=by
 obtain ⟨A,_,_,d,tb⟩:=exists_dualTable G b
 let X:=Sch.spec (algebraMap R A)
 let e {S} [CommRing S] (a:R →+* S):
   X.pt a ≃ (G.bc a ⟶ (Gm R).bc a):=(tb.equiv a).symm
 let {S} [CommRing S] (a:R →+* S):AddCommGroup (X.pt a):=
  (e a).addCommGroup
 let e' {S} [CommRing S] (a:R →+* S):
   X.pt a ≃+ (G.bc a ⟶ (Gm R).bc a):=(e a).addEquiv
 have he {S T} [CommRing S] [CommRing T] (a:R →+* S) (i:S →+* T) (x):
   e' (i.comp a) (X.map i rfl x)=(e' a x).bc i:=by
  apply (tb.equiv (i.comp a)).injective
  change tb.equiv _ ((tb.equiv _).symm _) =
   tb.equiv (i.comp a) (((tb.equiv a).symm x).bc i)
  rw [tb.naturality]
  simp [X]
 let H:GS R:={
  pt := @X.pt
  group:=fun _ => inferInstance
  map:=fun {S T} _ _ {a z} i w => {
   toFun:=X.map i w
   map_zero':=by
    subst z
    apply (e' _).injective
    rw [he,map_zero,map_zero]
    rfl
   map_add':=by
    subst z
    intro x y
    apply (e' _).injective
    rw [map_add,he,he,he,map_add]
    rfl }
  representable:=X.representable }
 obtain ⟨P,hr,hP⟩:=exists_ofRep (G:=H) e' he
 let y:H.pts A:=Sch.specId _
 have hy:H.space.Univ y:=Sch.univ_specId _
 let E:H.Func ≃ₐ[R] A:=hy.algEquiv
 refine ⟨H,P,hy.aff,hr,ι,inferInstance,d.map E.symm.toLinearEquiv,b,?_⟩
 intro S _ a x z
 let x':X.pt a:=x
 have hev (u:H.Func):H.eval x u=x'.val (E u):=by
  have hx:H.map x'.val x'.property y=x:=by rfl
  exact hx ▸ eval_map_apply _ x'.property y u
 rw [hP]
 change ((((tb.equiv a).symm x).app (.id S)) z).toMul.val=_
 rw [tb.char_val,Equiv.apply_symm_apply]
 simp only [hev,Basis.map_apply,AlgEquiv.toLinearEquiv_apply,
  AlgEquiv.apply_symm_apply,RingHom.id_apply]
 refine Finset.sum_congr rfl fun i _ => ?_
 rw [mul_comm]
section
variable {P:Bichar G H} {Q:Bichar G' H'}
variable {f:G ⟶ G'} {g:H' ⟶ H}
lemma Related.flip (hr:P.Related Q f g):Q.flip.Related P.flip g f:=
 fun {_} _ _ _ _ => (hr _ _ _).symm
lemma related_iff_char:
  P.Related Q f g ↔ ∀ {S} [CommRing S] (a:R →+* S) (x),
   g.bc a ≫ P.char a x=Q.char a (f.app a x):=by
 constructor
 · intro h S _ a x
   apply GS.hom_ext; intro T _ i y
   change P.app (i.comp a) _ (g.app _ y)=Q.app _ _ _
   rw [h,f.naturality]
 · intro h S _ a x y
   rw [← char_onBase, ← char_onBase, ← h]
   rfl
def Represents.equiv (hq:Q.Represents) (a:R →+* S):
  G'.pt a ≃+ (H'.bc a ⟶ (Gm R).bc a):=
 AddEquiv.ofBijective _ (hq a)
lemma Represents.existsUnique_related (hq:Q.Represents) (P:Bichar G H)
  (g:H' ⟶ H) : ∃! f:G ⟶ G',P.Related Q f g:=by
 let t {S} [CommRing S] (a:R →+* S) (x):=
  (hq.equiv a).symm (g.bc a ≫ P.char a x)
 have ht {S} [CommRing S] (a:R →+* S) (x):
   Q.char a (t a x)=g.bc a ≫ P.char a x:=
  (hq.equiv a).apply_symm_apply _
 let f:G ⟶ G':={
  app:=fun a => {
   toFun:=t a
   map_zero':=by apply (hq a).injective; simp [ht]
   map_add':=by intro _ _; apply (hq a).injective; simp [ht,Preadditive.comp_add] }
  naturality:=by
   intro S T _ _ a b i w x
   apply (hq b).injective
   change Q.char b (t b _)=Q.char b (G'.map _ _ (t a _))
   rw [ht,char_map,char_map,ht,NatHom.comp_bcMap,NatHom.bc_bcMap] }
 refine ⟨f,related_iff_char.mpr (fun _ _ => (ht _ _).symm), ?_⟩
 intro f' h'
 apply GS.hom_ext; intro S _ a x
 exact (hq a).injective (((related_iff_char.mp h') a x).symm.trans (ht _ _).symm)
lemma Related.id_char {Q:Bichar G' H} (h:P.Related Q f (𝟙 H))
  (a:R →+* S):
  ⇑(P.char a)=Q.char a∘f.app a:=
 funext fun x => related_iff_char.mp h a x
lemma Perfect.represents [G.Aff] [H.Aff] (hp:P.Perfect):P.Represents:=by
 obtain ⟨ι,_,_,c,_⟩:=id hp
 obtain ⟨G',Q,_,hq,hqp⟩:=exists_perfect H c
 obtain ⟨f,hr,_⟩:=hq.existsUnique_related P (𝟙 H)
 change P.Related Q f (𝟙 H) at hr
 obtain ⟨e,e',he⟩:=Related.transpose (P:=Q.flip) (Q:=P.flip) hr.flip hqp.flip hp.flip
 have hf:Function.Bijective f.pullFun:=by
  have h (u:Dual R H.Func):
    (𝟙 H:H ⟶ H).pullFun.toLinearMap.dualMap u=u:=
   LinearMap.ext fun x => congrArg u (Sch.pullFun_id H.space x)
  have h':f.pullFun∘e=(e':_ → _):=
   funext fun x => (he x).trans (congrArg e' (h x))
  rw [← e.bijective.of_comp_iff,h']
  exact e'.bijective
 intro S _ a
 rw [hr.id_char]
 apply (hq a).comp
 let:=a.toAlgebra
 let E:=(AlgEquiv.ofBijective _ hf).symm.arrowCongr (.refl (R:=R) (A₁:=S))
 have h:G'.ptsEquiv S∘f.app a=E∘G.ptsEquiv S:=
  funext fun x => AlgHom.ext fun z => (eval_pullFun f x z).symm
 rw [← (G'.ptsEquiv S).bijective.of_comp_iff',h]
 exact E.bijective.comp (G.ptsEquiv S).bijective
end
end Bichar
end BSD.Common.GS
end CurveBSD
end
end
