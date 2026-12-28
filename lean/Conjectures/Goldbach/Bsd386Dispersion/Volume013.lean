import Conjectures.Goldbach.Bsd386Dispersion.Volume010
import Conjectures.Goldbach.Bsd386Dispersion.Volume011
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.Convex.StrictConvexBetween
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.NumberTheory.DirichletCharacter.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H.Depot
open Filter Filter Topology
open scoped Classical
open Flat
section
open MeasureTheory
variable {G:Type} [Group G] [MetricSpace G] [CompactSpace G] [IsTopologicalGroup G]
def RI (m:Mean G):Prop:=
 ∀ f:G → ℝ,Continuous f → ∀ g,m (fun x => f (x*g))=m f
lemma exists_RI : ∃ m:Mean G,RI m:=by
 borelize G
 let K:TopologicalSpace.PositiveCompacts G:=
  ⟨⟨_,isCompact_univ⟩,by simp⟩
 let μ:=(Measure.haarMeasure K).inv
 have:IsProbabilityMeasure μ:=⟨by
  rw [show μ Set.univ=Measure.haarMeasure K K by
   simp [μ,Measure.inv_apply,K],Measure.haarMeasure_self]⟩
 let Z (f:G → ℝ):=Continuous f ∧ ∫ x,f x ∂μ=0
 have ig {f:G → ℝ} (c:Continuous f):Integrable f μ:=
  c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 obtain ⟨m,hm⟩:=positive (fun f:Subtype Z => f.val) (fun f => continuous_dom f.2.1)
  (by
   rintro ⟨f,c,h⟩ ⟨g,d,j⟩
   exact ⟨⟨f+g,c.add d,by rw [integral_add' (ig c) (ig d),h,j,add_zero]⟩,le_rfl⟩)
  (by
   rintro ⟨f,c,h⟩ ε he
   by_contra! hn
   have:=integral_mono (ig c) (integrable_const (-ε)) (fun x => (hn x).le)
   simp [h,he.not_ge] at this)
 have null {f} (c:Continuous f) (h : ∫ x,f x ∂μ=0):m f=0:=
  le_antisymm (by simpa using hm ⟨-f,c.neg,by simp [integral_neg,h]⟩) (hm ⟨f,c,h⟩)
 refine ⟨m,fun f c g => sub_eq_zero.mp ?_⟩
 have d:Continuous (fun x => f (x*g)):=by fun_prop
 rw [← map_sub]
 apply null (d.sub c)
 rw [integral_sub' (ig d) (ig c),integral_mul_right_eq_self,sub_self]
omit [IsTopologicalGroup G] in
lemma spins_invariant {m:Mean G} (hm:RI m) (g:G) {k} (f:(Fin k → G) → ℝ)
  (hf:Continuous f):
  spins m k (fun x => f (fun i => x i*g))=spins m k f:=by
 induction k with
 | zero => exact congrArg f (Subsingleton.elim ..)
 | succ k ih =>
   let h x (y:Fin k → G):=f (Fin.cons x y)
   have c:Continuous (Function.uncurry h):=by
    unfold h Function.uncurry
    apply hf.comp
    exact continuous_pi fun i => by
     cases i using Fin.cases <;> simp <;> fun_prop
   have avg:Continuous (fun x => spins m k (h x)):=by
    refine Metric.continuous_iff.mpr fun x ε he => ?_
    obtain ⟨δ,hd,j⟩:=Metric.uniformContinuous_iff.mp (CompactSpace.uniformContinuous_of_continuous c)
     _ (half_pos he)
    refine ⟨δ,hd,fun {a} ha => ?_⟩
    rw [Real.dist_eq]
    refine lt_of_le_of_lt (abs_diff _ (fun y => ?_)) (half_lt_self he)
    exact (j (show dist (a,y) (x,y)<δ by simpa [Prod.dist_eq,hd] using ha)).le
   rw [spins_succ,spins_succ]
   refine Eq.trans ?_ (hm _ avg g)
   congr 1
   ext x
   rw [← ih (h (x*g)) (c.comp (by fun_prop:Continuous ((x*g),·)))]
   congr 1
   ext y
   exact congrArg f (funext fun i => by cases i using Fin.cases <;> simp)
end
abbrev Rot:Type:=unitary (Base →L[ℝ] Base)
def act:Rot ≃* (Base ≃ₗᵢ[ℝ] Base):=Unitary.linearIsometryEquiv
local instance rotStar:ContinuousStar (Base →L[ℝ] Base):=⟨ContinuousLinearMap.adjoint.continuous⟩
lemma compactRot:CompactSpace Rot:=by
 apply isCompact_iff_compactSpace.mp
 refine (isCompact_closedBall (0:Base →L[ℝ] Base) 1).of_isClosed_subset
  isClosed_unitary (fun g hg => ?_)
 rw [Metric.mem_closedBall,dist_zero_right]
 refine g.opNorm_le_bound zero_le_one (fun x => ?_)
 rw [one_mul]
 exact ((act ⟨g,hg⟩).norm_map _).le
noncomputable local instance projection764L108p1:BsdAux.TypeOf (@compactRot) := @compactRot
def haar:Mean Rot:=exists_RI.choose
abbrev Frame (n:ℕ):=Fin (n+1) → Rot
def average (n:ℕ):Mean (Frame n):=spins haar (n+1)
lemma rotate {n} {f:Frame n → ℝ} (c:Continuous f) (g:Rot):
  average n (fun x => f (fun i => x i*g))=average n f:=
 spins_invariant (m:=haar) exists_RI.choose_spec g f c
open WithLp
abbrev Big (n:ℕ):=Space (ProtoBase n) (ProtoD n)
abbrev Here (d:Type):=Space Base d
variable {d:Type} [Fintype d] {n:ℕ}
def block (x:Frame n) (a:Base):ProtoBase n:=
 toLp 2 (fun i => (√↑(n+1:ℕ))⁻¹•act (x i) a)
lemma block_dist_sq (x y:Frame n) (a b:Base):
  dist (block x a) (block y b)^2 =
   (∑ i,dist (act (x i) a) (act (y i) b)^2) / ↑(n+1:ℕ):=by
 rw [PiLp.dist_sq_eq_of_L2,Finset.sum_div]
 refine Finset.sum_congr rfl (fun i _ => ?_)
 unfold block
 rw [ofLp_toLp,ofLp_toLp,dist_smul₀,mul_pow,Real.norm_eq_abs,sq_abs,inv_pow,
  Real.sq_sqrt (Nat.cast_nonneg _)]
 ring
lemma block_dist (x:Frame n) (a b:Base):
  dist (block x a) (block x b)=dist a b:=by
 apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
 rw [block_dist_sq]
 simp
 field_simp
lemma block_changes (x y:Frame n) (a:Base):
  dist (block x a) (block y a)≤(2*‖a‖) * √(changes x y / ↑(n+1:ℕ)):=by
 apply le_of_sq_le_sq _ (by positivity)
 rw [block_dist_sq,mul_pow,Real.sq_sqrt (div_nonneg (changes_nonneg ..) (Nat.cast_nonneg _)),
  ← mul_div_assoc,changes,Finset.mul_sum]
 gcongr with i
 split
 · simp [‹x i=y i›]
 rw [mul_one]
 gcongr
 simpa [two_mul] using dist_le_norm_add_norm (act (x i) a) (act (y i) a)
lemma cont_block (a:Base):Continuous (fun x:Frame n => block x a):=by
 have h (i:Fin (n+1)):Continuous (fun x:Frame n => act (x i) a):=
  show Continuous (fun x:Frame n => (x i).val a) from
   (continuous_subtype_val.comp (continuous_apply i)).clm_apply continuous_const
 unfold block
 fun_prop
def tri (n:ℕ) (a:d → Tripod):ProtoD n → Tripod:=
 if h:Nonempty (d ↪ ProtoD n) then Function.extend h.some a (fun _ => 0) else fun _ => 0
omit [Fintype d] in
lemma tri_map (a:d → Tripod) (g:Tripod → Tripod) (hg:g 0=0) (i:ProtoD n):
  tri n (g∘a) i=g (tri n a i):=by
 unfold tri
 split
 · unfold Function.extend
   split
   · rfl
   · exact hg.symm
 · exact hg.symm
def place (x:Frame n) (a:Here d):Big n:=
 toLp 2 (block x a.fst,toLp 2 (tri n a.snd))
lemma iso_place (d:Type) [Fintype d]:
  ∀ᶠ n in atTop, ∀ x:Frame n,Isometry (place (d:=d) x):=by
 filter_upwards [eventually_ge_atTop (Fintype.card d)] with n hn x
 have h:Nonempty (d ↪ ProtoD n):=
  Function.Embedding.nonempty_of_card_le (by simp [ProtoD]; omega)
 refine Isometry.of_dist_eq fun a b => ?_
 have snd:dist (place x a).snd (place x b).snd=dist a.snd b.snd:=by
  simp only [PiLp.dist_eq_sum (p:=2) (by norm_num)]
  congr 1
  symm
  unfold place tri
  simp only [dite_eq_left h]
  refine Fintype.sum_of_injective h.some h.some.injective _ _ ?_ ?_
  · intro i hi
    simp [Function.extend,show ¬∃ j,h.some j=i from hi]
  intro i
  simp [h.some.injective.extend_apply]
 simp only [prod_dist_eq_add (p:=2) (by norm_num),snd,
  show dist (place x a).fst (place x b).fst=_ from block_dist x a.fst b.fst]
omit [Fintype d] in
lemma base_place (x:Frame n):
  place x∘Space.ofBase d=Space.ofBase (ProtoD n)∘block x:=by
 funext a
 refine Space.ext rfl ?_
 refine PiLp.ext (fun i => ?_)
 exact tri_map (fun _:d => 0) (fun _ => 0) rfl i
omit [Fintype d] in
lemma dil_place (x:Frame n) (t:ℝ):
  place (d:=d) x∘Space.dilate t=Space.dilate t∘place x:=by
 funext a
 apply Space.ext
 · apply PiLp.ext
   intro i
   simp [place,block,smul_comm _ t]
 · apply PiLp.ext
   intro i
   exact tri_map _ _ (Tripod.dilate_zero t) i
omit [Fintype d] in
lemma rot_place (x:Frame n) (g:Rot):
  place (d:=d) x∘Space.map (act g)=place (fun i => x i*g):=by
 funext a
 refine Space.ext ?_ rfl
 apply PiLp.ext; intro i
 simp [place,block]
lemma fst_dist {E W:Type} [MetricSpace E] [MetricSpace W]
  (x y:WithLp 2 (E×W)) (h:x.snd=y.snd):dist x y=dist x.fst y.fst:=by
 rw [prod_dist_eq_add (p:=2) (by norm_num),h]
 norm_num [←Real.sqrt_eq_rpow]
variable {K:Type} [Field K]
def charge (q:TF (Big n) K) (a:Ten (Here d) K) (x:Frame n):=
 q.real (a.push (place x))
section
omit [Fintype d]
lemma charge_lip {q:TF (Big n) K} (h:q.Realizes) (a:Ten (Here d) K)
  (x y:Frame n):
  |charge q a x-charge q a y| ≤
   ∑ b∈a.support,dist (block x b.fst) (block y b.fst)*a.rate b:=by
 refine (q.abs_real_push_sub a a.on_support (place x) (place y)).trans (le_of_eq ?_)
 exact Finset.sum_congr rfl (fun b _ => by rw [h,fst_dist (place x b) (place y b) rfl]; rfl)
lemma charge_equi (a:Ten (Here d) K) (x:Frame n) {ε:ℝ} (he:0<ε):
  ∀ᶠ y in 𝓝 x, ∀ q:TF (Big n) K,q.Realizes → |charge q a y-charge q a x| < ε:=by
 have t:Tendsto (fun y => ∑ b∈a.support,dist (block y b.fst) (block x b.fst)*a.rate b)
   (𝓝 x) (𝓝 0):=by
  simpa using tendsto_finsetSum a.support (fun b _ =>
   (((cont_block b.fst).tendsto x).dist (tendsto_const_nhds (x:=block x b.fst))).mul_const
    (a.rate b))
 filter_upwards [t.eventually (gt_mem_nhds he)] with y hy q hq
 exact (charge_lip hq a y x).trans_lt hy
lemma charge_cont {q:TF (Big n) K} (h:q.Realizes) (a:Ten (Here d) K):
  Continuous (charge q a):=
 continuous_iff_continuousAt.mpr fun x => Metric.tendsto_nhds.mpr fun _ he =>
  (charge_equi a x he).mono fun _ hy => hy q h
lemma charge_vanish {q : ∀ n,TF (Big n) K} (h : ∀ n,(q n).Realizes)
  (a:Ten (Here d) K):
  Tendsto (fun n => variance (average n) (charge (q n) a)) atTop (𝓝 0):=by
 refine vanish haar (fun n => continuous_dom (charge_cont (h n) a))
  (C := ∑ b∈a.support,2*‖b.fst‖ * a.rate b) (fun n x y => ?_)
 rw [Finset.sum_mul]
 refine (charge_lip (h n) a x y).trans (Finset.sum_le_sum fun b _ => ?_)
 rw [mul_right_comm (2*_)]
 exact mul_le_mul_of_nonneg_right (block_changes ..) (a.rate_nonneg _)
end
section
variable {P:Type} [MetricSpace P] {τ:K → WithBot ℝ}
def Sound (τ:K → WithBot ℝ) (p:TF P K):Prop:=
 p.Realizes ∧ ∀ x,p.logVal x=τ x
lemma Sound.pull {p:TF P K} (hp:Sound τ p) {Q:Type} [MetricSpace Q]
  {g:Q → P} (h:Isometry g):
  Sound τ (p.pull g):=
 ⟨fun x y => by rw [TF.pull_dist,hp.1,h.dist_eq],by rw [TF.pull_logVal]; exact hp.2⟩
lemma compact (τ:K → WithBot ℝ):IsCompact {p:TF P K | Sound τ p}:=by
 rcases Set.eq_empty_or_nonempty {p:TF P K | Sound τ p} with h|⟨p,-,h⟩
 · rw [h]; exact isCompact_empty
 convert TF.isCompact_fiber p.logVal (dist (α:=P)) using 1
 ext q
 simp only [Set.mem_ofPred_eq,Sound]
 exact ⟨fun ⟨r,t⟩ => ⟨LogVal.ext (fun x => (t x).trans (h x).symm),
  funext fun x => funext (r x)⟩,fun ⟨a,b⟩ => ⟨fun x y => by rw [b],by rw [a]; exact h⟩⟩
lemma cap (τ:K → WithBot ℝ) (a:Ten P K):
  ∃ C, ∀ p,Sound τ p → |p.real a| ≤ C:=
 compact_abs (compact τ) (TF.continuous_real a)
lemma dom_sound {X:Type*} {p:X → TF P K} (h : ∀ x,Sound τ (p x)) (a:Ten P K):
  Dom (fun x => (p x).real a):=by
 obtain ⟨_,hc⟩:=cap τ a
 exact ⟨_,fun x => hc _ (h x)⟩
end
lemma translate {τ:K → WithBot ℝ} {p:TF (Here d) K} (hp:Sound τ p)
  (a:Ten (Here d) K) (z:Base):
  p.real (a.push (Space.map (·+z)))=p.real a:=by
 let t x:Here d → Here d:=Space.map (·+x)
 let f x:=p.real (a.push (t x))
 have bdd:BddAbove (Set.range f):=by
  obtain ⟨_,hc⟩:=cap τ a
  exact ⟨_,Set.forall_mem_range.mpr fun x => (le_abs_self _).trans
   (hc _ (hp.pull (Space.isometry_map (isometry_add_right x))))⟩
 have D b x y:p.dist (t x b) (t y b) = ‖y-x‖ := by
  rw [hp.1,fst_dist (t x b) (t y b) rfl]
  exact (dist_add_left _ x y).trans (dist_eq_norm_sub' _ _)
 have eq x:f x = ⨆ y,f y:=by
  have h:(⨆ y,f y)≤(1-1/2)*f x+1/2 * ⨆ y,f y:=by
   refine ciSup_le fun y => ?_
   let w:=y+(y-x)
   refine le_trans (b:=(1-1/2)*f x+1/2*f w)
    (p.convex_of_between a (by constructor <;> norm_num) (fun b => ?_))
    (by gcongr; exact le_ciSup bdd w)
   unfold TF.Between
   rw [D,D,D,show w-y=y-x by unfold w; abel,
    show w-x=(2:ℝ)•(y-x) by unfold w; rw [two_smul]; abel,
    norm_smul,Real.norm_of_nonneg (by norm_num)]
   constructor <;> linarith
  linarith [le_ciSup bdd x]
 change f z=_
 rw [eq, ← eq 0]
 unfold f
 rw [show t 0=id by funext b; exact Space.ext (add_zero _) rfl,Ten.push_id]
lemma isometry_rot {g:Base → Base} (h:Isometry g):
  ∃ r:Rot, ∀ x,g x=act r x+g 0:=by
 let f:=h.affineIsometryOfStrictConvexSpace
 let L:=f.linearIsometry
 refine ⟨act.symm (LinearIsometryEquiv.ofSurjective L
  (LinearMap.surjective_of_injective (f:=L.toLinearMap) L.injective)),fun x => ?_⟩
 rw [act.apply_symm_apply]
 change f x=f.linear x+f 0
 simpa using f.map_vadd (0:Base) x
def u:Ultrafilter ℕ:=Ultrafilter.of atTop
lemma eventual_iso (d:Type) [Fintype d]:
  ∀ᶠ n in u, ∀ x:Frame n,Isometry (place (d:=d) x):=
 Ultrafilter.of_le _ (iso_place d)
structure Focus (d:Type) [Fintype d] (τ:K → WithBot ℝ) (q : ∀ n,TF (Big n) K) where
 p:TF (Here d) K
 src : ∀ n,Sound τ (q n)
 dst:Sound τ p
 lim : ∀ a,Tendsto (fun n => average n (charge (q n) a)) u (𝓝 (p.real a))
namespace Focus
variable {τ:K → WithBot ℝ} {q : ∀ n,TF (Big n) K}
lemma exists_focus (d:Type) [Fintype d] (h : ∀ n,Sound τ (q n)):
  Nonempty (Focus d τ q):=by
 obtain ⟨p,hp,t⟩:=concentrate (compact (P:=Here d) τ) TF.continuous_real average
  (fun n x => (q n).pull (place x)) u
  ((eventual_iso d).mono (fun n hn x => (h n).pull (hn x)))
  (fun a => (charge_vanish (fun n => (h n).1) a).mono_left (Ultrafilter.of_le _))
 exact ⟨⟨p,h,hp,t⟩⟩
variable (f:Focus d τ q)
omit [Fintype d] in
lemma charge_seq {P:Type} (a:Ten P K) (g:P → Here d) (n) (x:Frame n):
  charge (q n) (a.push g) x=(q n).real (a.push (place x∘g)):=by
 rw [charge,Ten.push_push]; rfl
lemma inv (g:Base → Base) (hg:Isometry g):f.p.Invariant (Space.map g):=by
 obtain ⟨r,e⟩:=isometry_rot hg
 intro a
 suffices f.p.real (a.push (Space.map g))=f.p.real a by
  by_cases h:a.NZ
  · rw [← f.p.coe_real h,← f.p.coe_real ((Ten.push_nz ..).mpr h),this]
  · rw [(f.p.eq_bot_iff a).mpr h,f.p.eq_bot_iff,Ten.push_nz]; exact h
 have form:a.push (Space.map g) =
   (a.push (Space.map (act r))).push (Space.map (·+g 0)):=by
  rw [Ten.push_push]
  exact congrArg a.push (funext fun x => Space.ext (e x.fst) rfl)
 rw [form,translate f.dst]
 refine tendsto_nhds_unique (f.lim _) ((f.lim a).congr' (Eventually.of_forall fun n => ?_))
 rw [← rotate (charge_cont (f.src n).1 a) r]
 congr 1
 funext x
 rw [charge_seq,rot_place,charge]
lemma agree {d':Type} [Fintype d'] (f':Focus d' τ q) (a:Ten Base K):
  f.p (a.push (Space.ofBase d))=f'.p (a.push (Space.ofBase d')):=by
 by_cases h:a.NZ
 · rw [← f.p.coe_real ((Ten.push_nz ..).mpr h),← f'.p.coe_real ((Ten.push_nz ..).mpr h)]
   congr 1
   refine tendsto_nhds_unique (f.lim _) ((f'.lim _).congr' (Eventually.of_forall fun n => ?_))
   congr 1
   funext x
   rw [charge_seq,charge_seq,base_place,base_place]
 · apply Eq.trans (b:=⊥)
   · simpa using h
   · symm; simpa using h
lemma homogeneous (h : ∀ n,(q n).Homogeneous Space.dilate):
  f.p.Homogeneous Space.dilate:=by
 intro t ht a
 refine tendsto_nhds_unique (f.lim _) (((f.lim a).const_mul t).congr'
  (Eventually.of_forall fun n => ?_))
 rw [← m_mul]
 congr 1
 funext x
 rw [charge_seq,dil_place,charge,← h n ht,Ten.push_push]
 rfl
end Focus
end CurveBSD.BSD.H.Depot
end
section
open Filter
namespace CurveBSD.BSD.H.Depot
open Filter Filter Topology
open scoped Classical
open Flat
variable {P K:Type} [Field K] {F:Type} [Field F] [NumberField F] [Places F]
 {v:FPlace F} {t:Temp}
lemma smallTF:Small.{0} (TF P K):=by
 let code (q:TF P K) (n:ℕ) (f:Format P (Fin n)) (a:Fin n → K):=q.on f a
 refine small_of_injective (f:=code) fun q r h => TF.ext fun x => ?_
 obtain ⟨n,⟨e⟩⟩:=Finite.exists_equiv_fin x.I
 let f:Format P (Fin n):=
  ⟨fun p i j => x.fmt.agrees p (e.symm i) (e.symm j),
   fun p => ⟨fun _ => x.fmt.refl p _,x.fmt.symm,x.fmt.trans⟩,
   fun h => e.symm.injective (x.fmt.sep h),fun s i j => by
    obtain ⟨k,hk⟩:=x.fmt.exists_mix s (e.symm i) (e.symm j)
    exact ⟨e k,by rwa [e.symm_apply_apply]⟩,fun _ _ => x.fmt.finite _ _⟩
 let iso:(Ten.of f (x.val∘e.symm)).Iso x:=⟨⟨e.symm,Iff.rfl⟩,fun _ => rfl⟩
 rw [← q.iso iso, ← r.iso iso]
 exact congrFun (congrFun (congrFun h n) f) _
lemma liftable (p:Nat.Primes):Nonempty (WeakLift (CAlg.incl (p:=p))):=by
 obtain ⟨u,r,b,h,d,m,g⟩:=(CPlus.model p).realize
 refine ⟨⟨u,fun x a => ∀ᶠ n in u,CAlg.incl (a n)=r n x, ?_, ?_, ?_, ?_, ?_⟩⟩
 · intro x
   choose a ha using (fun n => CAlg.range_incl.mpr (h n x))
   exact ⟨a,Eventually.of_forall ha⟩
 · exact fun x => Eventually.of_forall fun n => (b _ (CAlg.range_incl.mp ⟨x,rfl⟩) n).symm
 · intro x y a c ha hc
   filter_upwards [ha,hc,d x y] with _ i j k using by rw [map_add,k,i,j]
 · intro x y a c ha hc
   filter_upwards [ha,hc,m x y] with _ i j k using by rw [map_mul,k,i,j]
 · exact fun {x a} ha => (g x).congr' (ha.mono fun n e => congrArg norm e.symm)
open Polynomial in
lemma temp_large {L:Type} [NormedField L] [IsAlgClosed L] [IsUltrametricDist L]
  {p:TF P L} {s:ℝ} (hs:0<s) (h:p.AtTemp s):p.Large:=by
 obtain ⟨f,d,e⟩:=exists_seq_of_forall_finset_exists (fun x:L => ‖x‖ ≤ 1)
  (fun x y => dist y x=1) (by
   intro t ht
   rcases t.eq_empty_or_nonempty with rfl|ne
   · exact ⟨0,by simp⟩
   obtain ⟨y,hy⟩:=IsAlgClosed.exists_aeval_eq_zero L
    ((∏ x∈t,(X-C x))-C 1) (by
     apply ne_of_gt
     rw [← natDegree_pos_iff_degree_pos,natDegree_sub_C,
      natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]
     simpa using ne.card_pos)
   have prod : ∏ x∈t,dist y x=1:=by
    simp only [map_sub,map_prod,aeval_X,aeval_C,Algebra.algebraMap_self_apply,
     sub_eq_zero] at hy
    simpa [dist_eq_norm_sub,←norm_prod] using congrArg norm hy
   have b : ‖y‖ ≤ 1:=by
    by_contra! hn
    have hh x (hx:x∈t):1<dist y x:=by
     rw [←dist_zero_right] at hn
     exact (lt_max_iff.mp (hn.trans_le (dist_triangle_max y x 0))).resolve_right
      (by simpa using ht x hx)
    exact prod.not_gt ((Finset.prod_const_one).symm.trans_lt
     (Finset.prod_lt_prod_of_nonempty₀ (by simp) hh ne))
   have le x (hx:x∈t):dist y x≤1:=
    (dist_triangle_max y 0 x).trans (by simpa using And.intro b (ht x hx))
   refine ⟨y,b,fun x hx => (le x hx).antisymm ?_⟩
   rw [← prod, ← Finset.mul_prod_erase _ _ hx]
   exact mul_le_of_le_one_right dist_nonneg (Finset.prod_le_one₀
    (fun _ _ => dist_nonneg) (fun _ hi => le _ (Finset.mem_of_mem_erase hi))))
 refine ⟨f,fun i => (h.nonpos_iff hs).mpr (d i),fun i j hij => ?_⟩
 have one : ‖f i-f j‖ = 1:=by
  rw [← dist_eq_norm_sub]
  rcases lt_or_gt_of_ne hij with l|l
  · rw [dist_comm,e _ _ l]
  exact e _ _ l
 rw [h _ (norm_ne_zero_iff.mp (by rw [one]; exact one_ne_zero)),one]
 simp
variable [MetricSpace P]
def τ (v:FPlace F) (t:Temp) (x:CPlus v.p):WithBot ℝ:=
 if x=0 then ⊥ else ↑(Real.log ‖x‖ / t)
lemma Sound.temp {q:TF P (CPlus v.p)} (h:Sound (τ v t) q):
  q.AtTemp (t:ℝ):=
 fun x hx => (h.2 x).trans (ite_eq_right hx)
def Good (g:TF P F) (v:FPlace F) (t:Temp) (q:TF P (CPlus v.p)):Prop:=
 Sound (τ v t) q ∧ ∀ a:Ten P F,a.BasicAt v →
  q.real (a.mapCoeff (CPlus.embed v))≤g.real a
lemma upgrade {g:TF P F} {p:TF P (CAlg v.p)} (h:Admissible g v t p):
  ∃ q,Good g v t q ∧ ∀ a:Ten P F,
   q.real (a.mapCoeff (CPlus.embed v))=p.real (a.mapCoeff (CAlg.embed v)):=by
 obtain ⟨l⟩:=liftable v.p
 obtain ⟨q,eqn,hq⟩:=l.temp p t (by positivity)
  (fun x hx => by rw [CAlg.incl_norm]; exact h.temp x hx)
 have eq (a:Ten P F):
   q.real (a.mapCoeff (CPlus.embed v))=p.real (a.mapCoeff (CAlg.embed v)):=by
  rw [← eqn]; rfl
 refine ⟨q,⟨⟨fun x y => ?_,fun x => ?_⟩,fun a ha => ?_⟩,eq⟩
 · rw [← h.realizes, ← eqn,TF.pullCoeff_dist]
 · by_cases hx:x=0
   · simp [τ,hx]
   · simp [τ,hq x hx,hx]
 · rw [eq]
   by_cases hz:a.NZ
   · rw [← WithBot.coe_le_coe,g.coe_real hz,p.coe_real (by simpa using hz)]
     exact h.le a ha
   rw [g.real_eq_zero hz,p.real_eq_zero (by simpa using hz)]
structure Pool (g:TF P F) (t:Temp) where
 X:Type
 mean:Mean X
 loc : ∀ v:FPlace F,X → TF P (CPlus v.p)
 good : ∀ v i,Good g v t (loc v i)
 pf : ∀ a:Ten P F,a.NZ → ∀ S,a.GoodOutside S →
  ∑ v∈S,wf v*(g.real a-mean (fun i => (loc v i).real (a.mapCoeff (CPlus.embed v)))) ≤
   a.logHeight/t
noncomputable local instance projection766L134p1:BsdAux.TypeOf (@smallTF) := @smallTF
abbrev Pack (g:TF P F) (t:Temp) := ∀ v:FPlace F,{q // Good g v t q}
variable {g:TF P F}
def loss (a:Ten P F) (v:FPlace F) (x:Pack g t):=
 wf v*(g.real a-(x v).val.real (a.mapCoeff (CPlus.embed v)))
def slack (a:Ten P F) (S:Finset (FPlace F)) (x:Pack g t):=
 a.logHeight/t - ∑ v∈S,loss a v x
lemma slack_mul {a b:Ten P F} (ha:a.NZ) (hb:b.NZ) (S) (x:Pack g t):
  slack (a*b) S x=slack a S x+slack b S x:=by
 have h v:loss (a*b) v x=loss a v x+loss b v x:=by
  unfold loss
  rw [Ten.mapCoeff_mul,g.real_mul ha hb,
   (x v).val.real_mul (by simpa using ha) (by simpa using hb)]
  ring
 simp only [slack,Ten.logHeight_mul ha hb,h,Finset.sum_add_distrib]
 ring
lemma slack_anti {a:Ten P F} {S T} (hs:a.GoodOutside S) (h:S⊆T) (x:Pack g t):
  slack a T x ≤ slack a S x := by
 unfold slack
 gcongr ?_ - ?_
 refine Finset.sum_le_sum_of_subset_of_nonneg h fun v _ hn => ?_
 exact mul_nonneg (wf_pos _).le (sub_nonneg.mpr ((x _).property.2 _ (hs _ hn)))
variable {dil:ℝ → P → P}
lemma slack_ok (h:Proto dil g) (t:Temp) {a:Ten P F} {S}
  (ha:a.NZ) (hs:a.GoodOutside S) (ε:ℝ) (he:0<ε):
  ∃ x : Pack g t, -ε ≤ slack a S x := by
 obtain ⟨p,hp,ineq⟩:=h.productFormula t a ha S hs ε he
 choose q hq eqn using (fun v => upgrade (hp v))
 refine ⟨fun v => ⟨q v,hq v⟩, ?_⟩
 rw [slack,le_sub_comm,sub_neg_eq_add]
 simpa [loss,eqn] using ineq
lemma pool (h:Proto dil g) (t:Temp):Nonempty (Pool g t):=by
 have:Nonempty (Pack g t):=by
  obtain ⟨_,hs⟩:=(1:Ten P F).exists_goodOutside
  exact (slack_ok h t (by simp) hs _ zero_lt_one).nonempty
 let I:={x:Ten P F×Finset (FPlace F) // x.1.NZ∧x.1.GoodOutside x.2}
 obtain ⟨m,hm⟩:=positive (fun i:I => (slack i.val.1 i.val.2:Pack g t → ℝ))
  (fun _ => (Dom.const _).sub (dom_sum _ (fun v => ((Dom.const _).sub
   (dom_sound (fun x:Pack g t => (x v).property.1) _)).smul _)))
  (by
   rintro ⟨⟨a,S⟩,ha,hs⟩ ⟨⟨b,T⟩,hb,ht⟩
   refine ⟨⟨(a*b,S∪T),(Ten.mul_nz ..).mpr ⟨ha,hb⟩,
    (hs.mono Finset.subset_union_left).mul (ht.mono Finset.subset_union_right)⟩,fun x => ?_⟩
   rw [slack_mul ha hb]
   exact add_le_add (slack_anti hs Finset.subset_union_left _)
    (slack_anti ht Finset.subset_union_right _))
  (fun i => slack_ok h t i.property.1 i.property.2)
 let e:=equivShrink.{0} (Pack g t)
 refine ⟨⟨_,m.map e,fun v i => (e.symm i v).val,fun v i => (e.symm i v).property,
  fun a ha S hs => ?_⟩⟩
 have eq (f):m.map e f=m (fun x => f (e x)):=rfl
 have h0:=hm ⟨(a,S),ha,hs⟩
 unfold slack loss at h0
 simpa only [m_sub,m_sum,m_mul,Mean.const,sub_nonneg,eq,e.symm_apply_apply] using h0
variable {d:Type} [Fintype d]
noncomputable local instance projection766L202p1:BsdAux.TypeOf (@compactRot) := @compactRot
lemma average_pf {n:ℕ} (hn : ∀ x:Frame n,Isometry (place (d:=d) x))
  {g:TF (Big n) F} (hg:g.Realizes) (p:Pool g t)
  (a:Ten (Here d) F) (ha:a.NZ) (S) (hs:a.GoodOutside S):
  ∑ v∈S,wf v*(average n (charge g a)-p.mean (fun i => average n
   (charge (p.loc v i) (a.mapCoeff (CPlus.embed v)))))≤a.logHeight/t:=by
 let b v:=a.mapCoeff (CPlus.embed v)
 let f v x i:=charge (p.loc v i) (b v) x
 let F' x := ∑ v∈S,wf v*(charge g a x-p.mean (f v x))
 have dom v:Dom (fun x => p.mean (f v x)):=
  dom_avg _ (dom_sound
   (fun z:Frame n×p.X => (p.good v z.2).1.pull (hn z.1)) (b v))
 have bound:average n F'≤a.logHeight/t:=
  (average n).le (dom_sum _ (fun v => ((continuous_dom (charge_cont hg a)).sub
   (dom v)).smul _)) fun x =>
    p.pf (a.push (place x)) ha S hs
 have eq v:=m_comm (average n) p.mean (f v) fun x _ he =>
  (charge_equi (b v) x he).mono fun _ h i => (h _ (p.good v i).1.1).le
 unfold F' at bound
 simp only [m_sum,m_mul,m_sub,eq] at bound
 exact bound
structure Family (F:Type) [Field F] [NumberField F] [Places F] where
 g : ∀ n,TF (Big n) F
 proto : ∀ n,Proto Space.dilate (g n)
 p : ∀ n t,Pool (g n) t
namespace Family
variable (R:Family F)
def sampling:Sampling F where
 Ω _ t := ∀ n,(R.p n t).X
 mean _ t:=(ultra_mean u (fun n => (R.p n t).mean)).choose
def globalF (d:Type) [Fintype d]:Focus d (LogVal.trivial F) R.g:=
 (Focus.exists_focus d (fun n => ⟨(R.proto n).realizes,
  fun _ => congrArg (fun v:LogVal F => v _) (R.proto n).triv⟩)).some
def localF (d:Type) [Fintype d] (v:FPlace F) (t) (i : ∀ n,(R.p n t).X):
  Focus d (τ v t) (fun n => (R.p n t).loc v (i n)):=
 (Focus.exists_focus d (fun n => ((R.p n t).good v (i n)).1)).some
lemma limLoc (v:FPlace F) (t:Temp) (a:Ten (Here d) (CPlus v.p)):
  Tendsto (fun n => (R.p n t).mean (fun i => average n (charge ((R.p n t).loc v i) a)))
   u (𝓝 (R.sampling.mean v t (fun i => (R.localF d v t i).p.real a))):=by
 obtain ⟨C,hc⟩:=cap (τ v t) a
 exact (ultra_mean u (fun n => (R.p n t).mean)).choose_spec _ _
  (fun i => (R.localF d v t i).lim a)
  ⟨C,(eventual_iso d).mono fun n hn i => (average n).abs_le_of fun x =>
   hc _ (((R.p n t).good v i).1.pull (hn x))⟩
lemma real_le (v:FPlace F) (t) (i : ∀ n,(R.p n t).X)
  (a:Ten (Here d) F) (ha:a.BasicAt v):
  (R.localF d v t i).p.real (a.mapCoeff (CPlus.embed v))≤(R.globalF d).p.real a:=by
 refine le_of_tendsto_of_tendsto' ((R.localF d v t i).lim _) ((R.globalF d).lim a)
  fun n => ?_
 have h:=(R.p n t).good v (i n)
 exact (average n).mono (continuous_dom (charge_cont h.1.1 _))
  (continuous_dom (charge_cont (R.proto n).realizes a))
  (fun x => h.2 (a.push (place x)) ha)
def atlas (d:Type) [Fintype d]:AdelicAtlas R.sampling d where
 geo:=(R.globalF d).p
 loc v t i:=(R.localF d v t i).p
 geo_realizes:=(R.globalF d).dst.1
 geo_triv:=LogVal.ext (R.globalF d).dst.2
 geo_large:=TF.large_of_triv (LogVal.ext (R.globalF d).dst.2)
 geo_homogeneous:=(R.globalF d).homogeneous (fun n => (R.proto n).homog)
 geo_invariant:=(R.globalF d).inv
 loc_realizes v t i:=(R.localF d v t i).dst.1
 loc_temp v t i:=(R.localF d v t i).dst.temp
 loc_large v t i:=temp_large (by positivity) (R.localF d v t i).dst.temp
 loc_invariant v t i:=(R.localF d v t i).inv
 loc_dom v t:=dom_sound (fun i => (R.localF d v t i).dst)
 loc_le v t i a ha:=by
  by_cases h:a.NZ
  · rw [← (R.globalF d).p.coe_real h, ← (R.localF d v t i).p.coe_real (by simpa using h),
     WithBot.coe_le_coe]
    exact R.real_le v t i a ha
  · simp [((R.localF d v t i).p.eq_bot_iff _).mpr (show ¬(a.mapCoeff (CPlus.embed v)).NZ by
     simpa using h)]
 formula t a ha S hS:=by
  exact le_of_tendsto (tendsto_finsetSum S (fun v _ =>
   (((R.globalF d).lim a).sub (R.limLoc v t (a.mapCoeff (CPlus.embed v)))).const_mul (wf v)))
   ((eventual_iso d).mono fun n hn => average_pf hn (R.proto n).realizes (R.p n t) a ha S hS)
def supply:Supply F where
 toSampling:=R.sampling
 toAdelicAtlas:=R.atlas _
 extensions d _:=⟨R.atlas d,
  (R.globalF d).agree (R.globalF _),
  fun v t i => (R.localF d v t i).agree (R.localF _ v t i)⟩
end Family
lemma result (h:ProtoExists F):Nonempty (Supply F):=by
 choose g hg using h
 exact ⟨Family.supply ⟨g,hg,fun n t => (pool (hg n) t).some⟩⟩
end CurveBSD.BSD.H.Depot
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
open BSD.Flat
variable {ι κ K L M N D:Type}
structure LocalTF [NormedField K] (t:Temp) (p:TF Point K):Prop where
 realizes:p.Realizes
 temp:p.AtTemp (t:ℝ)
 large:p.Large
 invariant (g:Base → Base) (hg:Isometry g):p.Invariant (Space.map g)
structure Ensemble (K:Type) [NormedField K] (t:Temp) where
 Ω:Type
 mean:Mean Ω
 p:Ω → TF Point K
 tf (i):LocalTF t (p i)
structure Lens (ι K:Type) [NormedField K] extends Zoom ι where
 atStep (i:ι):Ensemble K (t i)
variable [NormedField K]
namespace Zoom
def Live (z:Zoom ι) [Finite L] (F:Reel ι K L):Prop:=
 ∀ᶠ i in z.ul, ∃ p,LocalTF (z.t i) p∧(F i).Bdd p
end Zoom
namespace Ensemble
variable {t:Temp} [Finite L] [Finite M] [Finite N]
instance (E:Ensemble K t):Nonempty E.Ω:=E.mean.nonempty
structure OK (E:Ensemble K t) (A:Factor Point K L):Prop where
 bdd (i):A.Bdd (E.p i)
 dom:Dom (fun i ↦ A.cost (E.p i))
def avg (E:Ensemble K t) (A:Factor Point K L):ℝ:=
 E.mean fun i ↦ A.cost (E.p i)
variable {E:Ensemble K t} {A:Factor Point K L} {B:Factor Point K M}
 {C:Factor Point K N}
lemma OK.congr (h:E.OK A) (e : ∀ i,B.price (E.p i)=A.price (E.p i)):
  E.OK B∧E.avg B=E.avg A:=by
 have a i:=(e i).trans (h.bdd i).price_eq
 have b:(fun i ↦ B.cost (E.p i))=(fun i ↦ A.cost (E.p i)):=
  funext fun i ↦ Factor.cost_of_eq (a i)
 exact ⟨⟨fun i ↦ Factor.bdd_of_eq (a i),b.symm ▸ h.dom⟩,congrArg _ b⟩
lemma OK.mono (h:E.OK A) (g:E.OK B) (le : ∀ i,A.price (E.p i)≤B.price (E.p i)):
  E.avg A≤E.avg B:=
 E.mean.mono h.dom g.dom fun i ↦
  (h.bdd i).le_iff.mp ((le i).trans_eq (g.bdd i).price_eq)
lemma OK.sandwich (h:E.OK A) (g:E.OK B)
  (lo : ∀ i,A.price (E.p i)≤C.price (E.p i))
  (hi : ∀ i,C.price (E.p i)≤B.price (E.p i)):
  E.OK C:=by
 have b i:C.Bdd (E.p i):=
  ⟨ne_bot_of_le_ne_bot (h.bdd i).ne_bot (lo i),
   ne_top_of_le_ne_top (g.bdd i).ne_top (hi i)⟩
 refine ⟨b,h.dom.sandwich g.dom ?_ ?_⟩
 all_goals intro i
 · exact (h.bdd i).le_iff.mp ((lo i).trans_eq (b i).price_eq)
 · exact (b i).le_iff.mp ((hi i).trans_eq (g.bdd i).price_eq)
lemma OK.transfer {B:Factor Point K L} (h:E.OK A) {a b:ℝ}
  (e : ∀ i,B.price (E.p i)∈Set.Icc (A.price (E.p i)+a) (A.price (E.p i)+b)):
  E.OK B∧E.avg B-E.avg A∈Set.Icc a b:=by
 have t i:=(h.bdd i).transfer (e i).1 (e i).2
 let f:=(fun i ↦ B.cost (E.p i))-(fun i ↦ A.cost (E.p i))
 have d:Dom f:=(Dom.const a).sandwich (Dom.const b)
  (fun i ↦ (t i).2.1) (fun i ↦ (t i).2.2)
 refine ⟨⟨fun i ↦ (t i).1, ?_⟩, ?_⟩
 · simpa [f] using d.add h.dom
 · rw [avg,avg, ← map_sub]
   exact ⟨E.mean.ge d fun i ↦ (t i).2.1,E.mean.le d fun i ↦ (t i).2.2⟩
end Ensemble
namespace Lens
variable [Finite L] [Finite M] [Finite N]
def avg (l:Lens ι K) (F:Reel ι K L) (i:ι):ℝ:=(l.atStep i).avg (F i)
def press (l:Lens ι K) (F:Reel ι K L):ℝ:=
 limUnder l.ul (l.avg F)
def inc (l:Lens ι K) (F G:Reel ι K L):ℝ:=l.press (F*G)-l.press F
structure Good (l:Lens ι K) (F:Reel ι K L):Prop where
 ok : ∀ᶠ i in l.ul,(l.atStep i).OK (F i)
 limit:Tendsto (l.avg F) l.ul (𝓝 (l.press F))
structure Range (l:Lens ι K) (F G:Reel ι K L) (a b:ℝ):Prop where
 good:l.Good (F*G)
 lo:a≤l.inc F G
 hi:l.inc F G≤b
variable {l:Lens ι K} {F G H:Reel ι K L} {P:Reel ι K M} {Q:Reel ι K N} {a b:ℝ}
lemma Good.live (h:l.Good F):l.Live F:=by
 filter_upwards [h.ok] with i ok
 inhabit (l.atStep i).Ω
 exact ⟨_,(l.atStep i).tf default,ok.bdd _⟩
lemma good_of_tendsto (ok : ∀ᶠ i in l.ul,(l.atStep i).OK (F i))
  (lim:Tendsto (l.avg F) l.ul (𝓝 a)):l.Good F∧l.press F=a:=
 have eq:l.press F=a:=lim.limUnder_eq
 ⟨⟨ok,eq.symm ▸ lim⟩,eq⟩
lemma exists_limit {u:Ultrafilter ι} {f:ι → ℝ}
  (bdd : ∀ᶠ i in (u:Filter ι),f i∈Set.Icc a b):
  ∃ c∈Set.Icc a b,Tendsto f u (𝓝 c):=
 isCompact_Icc.ultrafilter_le_nhds' (u.map f) bdd
lemma good_of_bdd (ok : ∀ᶠ i in l.ul,(l.atStep i).OK (F i))
  (bdd : ∀ᶠ i in l.ul,l.avg F i∈Set.Icc a b):
  l.Good F∧l.press F∈Set.Icc a b:=by
 obtain ⟨_,h,lim⟩:=exists_limit bdd
 obtain ⟨g,rfl⟩:=good_of_tendsto ok lim
 exact ⟨g,h⟩
lemma good_of_between (ok : ∀ᶠ i in l.ul,(l.atStep i).OK (F i))
  {f g:ι → ℝ} (hf:Tendsto f l.ul (𝓝 a)) (hg:Tendsto g l.ul (𝓝 b))
  (bdd : ∀ᶠ i in l.ul,l.avg F i∈Set.Icc (f i) (g i)):
  l.Good F∧l.press F∈Set.Icc a b:=by
 obtain ⟨_,a'⟩:=exists_lt a
 obtain ⟨_,b'⟩:=exists_gt b
 have h:=(good_of_bdd ok <| by
  filter_upwards [bdd,hf.eventually (le_mem_nhds a'),hg.eventually (ge_mem_nhds b')]
   with i p x y
  exact ⟨le_trans x p.1,le_trans p.2 y⟩).1
 exact ⟨h,le_of_tendsto_of_tendsto hf h.limit (bdd.mono fun _ ↦ And.left),
  le_of_tendsto_of_tendsto h.limit hg (bdd.mono fun _ ↦ And.right)⟩
def Each (l:Lens ι K) (R:ι → TF Point K → Prop):Prop:=
 ∀ᶠ i in l.ul, ∀ j,R i ((l.atStep i).p j)
lemma each_tf (l:Lens ι K):l.Each (fun i p ↦ LocalTF (l.t i) p):=
 .of_forall fun i ↦ (l.atStep i).tf
lemma each_of {R} (h : ∀ᶠ i in l.ul, ∀ p,LocalTF (l.t i) p → R i p):
  l.Each R:=
 h.mono fun i g j ↦ g _ ((l.atStep i).tf j)
lemma Good.bdd (h:l.Good F):l.Each fun i p ↦ (F i).Bdd p:=
 h.ok.mono fun _ ↦ Ensemble.OK.bdd
lemma press_eq (e:l.Each fun i p ↦ (F i).price p=(P i).price p):
  l.press F=l.press P:=by
 unfold press limUnder
 congr 1
 apply Filter.map_congr
 filter_upwards [e] with i eq
 simp only [avg,Ensemble.avg,Factor.cost,eq]
lemma press_congr (e:F =ᶠ[l.ul] G):l.press F=l.press G:=by
 apply press_eq
 filter_upwards [e] with i eq
 rw [eq]
 intro; rfl
lemma Good.of_eq (h:l.Good F) (e:l.Each fun i p ↦ (P i).price p=(F i).price p):
  l.Good P∧l.press P=l.press F:=by
 have a:=h.ok.mp (e.mono fun _ g s ↦ Ensemble.OK.congr s g)
 refine good_of_tendsto (a.mono fun _ ↦ And.left) ?_
 exact h.limit.congr' (a.mono fun _ p ↦ p.2.symm)
lemma Good.congr (h:l.Good F) (e:F =ᶠ[l.ul] G):l.Good G:=
 (h.of_eq (e.mono fun _ eq _ ↦ by simp [eq])).1
lemma Good.mono (h:l.Good F) (g:l.Good P)
  (e:l.Each fun i p ↦ (F i).price p≤(P i).price p):
  l.press F≤l.press P:=by
 refine le_of_tendsto_of_tendsto h.limit g.limit ?_
 filter_upwards [h.ok,g.ok,e] with i f p le
 exact f.mono p le
lemma Good.sandwich (h:l.Good F) (g:l.Good P)
  (lo:l.Each fun i p ↦ (F i).price p≤(Q i).price p)
  (hi:l.Each fun i p ↦ (Q i).price p≤(P i).price p):
  l.Good Q:=by
 have ok : ∀ᶠ i in l.ul,(l.atStep i).OK (Q i):=by
  filter_upwards [h.ok,g.ok,lo,hi] with i f p lo hi
  exact f.sandwich p lo hi
 refine (good_of_between ok h.limit g.limit ?_).1
 filter_upwards [ok,h.ok,g.ok,lo,hi] with i q f p lo hi
 exact ⟨f.mono q lo,q.mono p hi⟩
lemma Good.transfer (h:l.Good F) {x y:ι → ℝ}
  (hx:Tendsto x l.ul (𝓝 a)) (hy:Tendsto y l.ul (𝓝 b))
  (e:l.Each fun i p ↦ (G i).price p ∈
   Set.Icc ((F i).price p+x i) ((F i).price p+y i)):
  l.Good G∧l.press G-l.press F∈Set.Icc a b:=by
 have ev:=(h.ok.and e).mono fun _ p ↦ p.1.transfer p.2
 have t:=good_of_between (ev.mono fun _ ↦ And.left) (hx.add h.limit)
  (hy.add h.limit) (ev.mono fun _ p ↦
   ⟨le_sub_iff_add_le.mp p.2.1,sub_le_iff_le_add.mp p.2.2⟩)
 exact ⟨t.1,le_sub_iff_add_le.mpr t.2.1,sub_le_iff_le_add.mpr t.2.2⟩
lemma Good.range (h:l.Good F) {x y:ι → ℝ}
  (hx:Tendsto x l.ul (𝓝 a)) (hy:Tendsto y l.ul (𝓝 b))
  (e:l.Each fun i p ↦ (F i*G i).price p ∈
   Set.Icc ((F i).price p+x i) ((F i).price p+y i)):
  l.Range F G a b:=
 let t:=h.transfer (G:=F*G) hx hy e
 ⟨t.1,t.2.1,t.2.2⟩
lemma inc_mul (l:Lens ι K) (F G H:Reel ι K L):
  l.inc F (G*H)=l.inc F G+l.inc (F*G) H:=by
 simp only [inc,mul_assoc]; ring
@[simp] lemma inc_one (l:Lens ι K) (F:Reel ι K L):l.inc F 1=0:=by simp [inc]
lemma inc_congr {F' G'} (f:F =ᶠ[l.ul] F') (g:G =ᶠ[l.ul] G'):
  l.inc F G=l.inc F' G':=
 congrArg₂ (· - ·) (press_congr (f.mul g)) (press_congr f)
lemma Good.one (h:l.Good F):l.Range F 1 0 0:=⟨by simpa,by simp,by simp⟩
lemma Range.eq (h:l.Range F G a a):l.inc F G=a:=h.hi.antisymm h.lo
lemma Range.mul (h:l.Range F G a b) {c d} (g:l.Range (F*G) H c d):
  l.Range F (G*H) (a+c) (b+d):=
 ⟨by rw [←mul_assoc]; exact g.good,
  by rw [inc_mul]; exact add_le_add h.lo g.lo,
  by rw [inc_mul]; exact add_le_add h.hi g.hi⟩
end Lens
namespace Zoom
def reindex (z:Zoom ι) (u:Ultrafilter κ) (r:κ → ι) (hr:Tendsto r u z.ul):
  Zoom κ where
 u:=u
 t j:=z.t (r j)
 grow:=z.grow.comp hr
def prodU (z:Zoom ι) (v:Ultrafilter κ):Ultrafilter (κ×ι):=
 v.bind fun j ↦ z.u.map (Prod.mk j)
lemma tendsto_prodU (z:Zoom ι) (v:Ultrafilter κ):
  Tendsto Prod.snd (z.prodU v:Filter (κ×ι)) z.ul:=by
 intro s h
 change ∀ᶠ _ in (v:Filter κ),s∈z.ul
 exact .of_forall fun _ ↦ h
def product (z:Zoom ι) (v:Ultrafilter κ):Zoom (κ×ι):=
 z.reindex _ _ (z.tendsto_prodU v)
lemma eventually_product {z:Zoom ι} {v:Ultrafilter κ} {p:κ×ι → Prop}:
  (∀ᶠ x in (z.product v).ul,p x) ↔
  ∀ᶠ j in (v:Filter κ), ∀ᶠ i in z.ul,p (j,i):=
 Iff.rfl
end Zoom
namespace Lens
def reindex (l:Lens ι K) (u:Ultrafilter κ) (r:κ → ι) (hr:Tendsto r u l.ul):
  Lens κ K where
 toZoom:=l.toZoom.reindex u r hr
 atStep j:=l.atStep (r j)
variable [Finite L] {l:Lens ι K} {a b:ℝ} {u:Ultrafilter κ}
section
variable {r:κ → ι}
@[simp] lemma press_reindex (hr:Tendsto r u l.ul) (F:Reel ι K L):
  (l.reindex u r hr).press (Reel.reindex r F)=l.press F:=by
 have h:map r u=l.ul:=(Ultrafilter.coe_inj (f:=u.map r)).mpr <|
  Ultrafilter.coe_le_coe.mp hr
 unfold press limUnder
 rw [← h,map_map]
 rfl
@[simp] lemma inc_reindex (hr:Tendsto r u l.ul) (F G:Reel ι K L):
  (l.reindex u r hr).inc (Reel.reindex r F) (Reel.reindex r G)=l.inc F G:=by
 rw [inc, ← map_mul,press_reindex,press_reindex]; rfl
end
def product (l:Lens ι K) (u:Ultrafilter κ):Lens (κ×ι) K:=
 l.reindex _ _ (l.tendsto_prodU u)
variable {F G:κ → Reel ι K L}
lemma good_product_of_limit (h : ∀ᶠ j in (u:Filter κ),l.Good (F j))
  (lim:Tendsto (fun j ↦ l.press (F j)) u (𝓝 a)):
  (l.product u).Good (fun x ↦ F x.1 x.2) ∧
  (l.product u).press (fun x ↦ F x.1 x.2)=a:=by
 refine good_of_tendsto ?_ ?_
 · exact Zoom.eventually_product.mpr (h.mono fun _ p ↦ p.ok)
 · rw [tendsto_nhds]
   intro s ho ha
   apply (Zoom.eventually_product (z:=l.toZoom)).mpr
   filter_upwards [h,lim.eventually (ho.mem_nhds ha)] with j g m
   exact g.limit.eventually (ho.mem_nhds m)
lemma good_product (h : ∀ᶠ j in (u:Filter κ),l.Good (F j))
  (bdd : ∀ᶠ j in (u:Filter κ),l.press (F j)∈Set.Icc a b):
  (l.product u).Good (fun x ↦ F x.1 x.2) ∧
  Tendsto (fun j ↦ l.press (F j)) u (𝓝 ((l.product u).press (fun x ↦ F x.1 x.2))):=by
 obtain ⟨c, -, lim⟩:=exists_limit bdd
 obtain ⟨g,rfl⟩:=good_product_of_limit h lim
 exact ⟨g,lim⟩
lemma limit_of_product (h : ∀ᶠ j in (u:Filter κ),l.Good (F j))
  (g:(l.product u).Good (fun x ↦ F x.1 x.2)):
  Tendsto (fun j ↦ l.press (F j)) u (𝓝 ((l.product u).press (fun x ↦ F x.1 x.2))):=by
 apply tendsto_order.2
 constructor
 · intro x hx
   obtain ⟨y,xy,hy⟩:=exists_between hx
   have e:=(Zoom.eventually_product (z:=l.toZoom) (v:=u)).mp
    (g.limit.eventually (le_mem_nhds hy))
   exact (h.and e).mono fun _ p ↦ xy.trans_le (ge_of_tendsto p.1.limit p.2)
 · intro x hx
   obtain ⟨y,hy,yx⟩:=exists_between hx
   have e:=(Zoom.eventually_product (z:=l.toZoom) (v:=u)).mp
    (g.limit.eventually (ge_mem_nhds hy))
   exact (h.and e).mono fun _ p ↦ lt_of_le_of_lt (le_of_tendsto p.1.limit p.2) yx
end Lens
end BSD.H
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Topology
namespace BSD.H
open MeasureTheory
open scoped RealInnerProductSpace
structure Standard (K D:Type) [CommMonoidWithZero K] where
 accepts:Temp → ∀ {L:Type},Factor Point K L → Base → (L → D) → Prop
 dvd {t L} {F G:Factor Point K L} {c s}:
  accepts t F c s → F∣G → accepts t G c s
 pull {t L} {F:Factor Point K L} {c s}:
  accepts t F c s → ∀ {M} (r:M → L),accepts t (Factor.pull r F) c (s∘r)
 shift {t L} {F:Factor Point K L} {c s}:
  accepts t F c s → ∀ d,accepts t (Factor.map (Space.map (· + d)) F) (c+d) s
variable {K:Type} [NontriviallyNormedField K]
structure Bands (K:Type) [NontriviallyNormedField K] where
 alg : ∀ {ι L:Type} [Finite L] [Nonempty L]
  (_:Zoom ι) (_:Reel ι K L) (_:ι → Base),BandAlg K
 eval : ∀ {ι L:Type} [Finite L] [Nonempty L]
  (z:Zoom ι) (F:Reel ι K L) (c),Listener L (alg z F c)
 probe : ∀ {D:Type},TestWord K D → ℝ → Temp → Factor Point K D
namespace Bands
variable (A:Bands K) {ι L D:Type}
def mic [Finite L] [Nonempty L] (z:Zoom ι) (F:Reel ι K L) (c) (s:L → D):
  Listener D (A.alg z F c):=
 (A.eval z F c).comp s
def probeReel (z:Zoom ι) (w:TestWord K D) (b:ℝ):Reel ι K D:=
 fun i ↦ A.probe w b (z.t i)
def ByStandards (T:MicTest K D):Prop:=
 ∃ S:Set (Standard K D),
  ∀ {ι L:Type} [Finite L] [Nonempty L]
   {z:Zoom ι} {F:Reel ι K L} {c} {s:L → D},
   z.Live F → z.Holds F (locs c) s →
   (T (A.mic z F c s) ↔ ∀ p∈S, ∀ᶠ i in z.ul,p.accepts (z.t i) (F i) (c i) s)
lemma closed_by_standards
  (atom : ∀ (w:TestWord K D) b,A.ByStandards (fun l ↦ Deep b (l.hear w)))
  {T:MicTest K D} (h:ClosedTest T):
  A.ByStandards T:=by
 let S:={p:Standard K D |
  ∀ {ι L:Type} [Finite L] [Nonempty L] {z:Zoom ι} {F:Reel ι K L}
   {c} {s:L → D},z.Live F → z.Holds F (locs c) s → T (A.mic z F c s) →
   ∀ᶠ i in z.ul,p.accepts (z.t i) (F i) (c i) s}
 use S
 intro _ _ _ _ z F c s live holds
 refine ⟨fun h _ p ↦ p live holds h,fun e ↦ h _ ?_⟩
 intro w b d
 obtain ⟨s,g⟩:=atom w b
 refine (g live holds).mpr (fun p hp ↦ e p ?_)
 intro _ _ _ _ _ _ _ _ v t r
 exact (g v t).mp (d _ r) p hp
structure Laws:Prop where
 interp {D:Type} (w:TestWord K D) (t:Temp) {r b₁ b₂ b:ℝ}
   (hr:r∈Set.Icc (0:ℝ) 1) (e:b=(1-r)*b₁+r*b₂):
  Factor.Interp r (A.probe w b₁ t) (A.probe w b₂ t) (A.probe w b t)
 atom {D:Type} (w:TestWord K D) (b:ℝ):
  A.ByStandards (fun l ↦ Deep b (l.hear w))
 displaced {ι L:Type} [Finite L] [Nonempty L]
   {z:Zoom ι} {F:Reel ι K L} {c} {x:L → K} {P:Page}
   {d:ι → Plane} {b b':ℝ} {U:Cell}
   (v:z.Live F)
   (h:z.Holds F (locs c) x)
   (k:z.Holds F (fun i ↦ P.place (d i+(c i).plane)) x)
   (deep : ∀ l,Deep b (x l))
   (bound : ∀ᶠ i in z.ul, ∀ q∈U,b'≤b+⟪d i,q⟫):
  Deep b' ((A.alg z F c).pr.proj P U (A.eval z F c x))
 transport {ι L:Type} [Finite L] [Nonempty L]
   {z:Zoom ι} {F:Reel ι K L} {c c':ι → Base} {d:Base}
   (v:z.Live F) (e : ∀ᶠ i in z.ul,c' i=c i+d):
  ∃ s:Shuttle (A.alg z F c) (A.alg z F c'),
   ∀ {x:L → K} (_:z.Holds F (locs c) x) (_:z.Holds F (locs c') x)
    (P:Page) {U:Cell} {h:ℝ} (_ : ∀ q∈U,⟪Base.plane d,q⟫≤h),
    s.Rel h
     ((A.alg z F c).pr.proj P U (A.eval z F c x))
     ((A.alg z F c').pr.proj P U (A.eval z F c' x))
 force {ι L D:Type} [Finite L] [Nonempty L]
   {z:Zoom ι} {F:Reel ι K L} {c} {s:L → D} {w:TestWord K D} {b:ℝ}
   (v:z.Live F)
   (h:z.Holds F (locs c) s)
   (dvd : ∀ᶠ i in z.ul,Reel.attach c s (A.probeReel z w b) i∣F i):
  Deep b ((A.mic z F c s).hear w)
 fee {ι L D:Type} [Finite L] [Nonempty L]
   {l:Lens ι K} {F:Reel ι K L} {c} {s:L → D}
   {w:TestWord K D} {b:ℝ} {P:Page} {V:Cell} {g:Plane → ℝ}
   (hF:l.Good F)
   (h:l.Holds F (locs c) s)
   (hv:0∉V)
   (hg:Integrable g Lam)
   (bound : ∀ᵐ q ∂Lam,0≤g q ∧
    (q∈V → (A.alg l.toZoom F c).DeepAt P q (b-g q) ((A.mic l.toZoom F c s).hear w))):
  l.Range F (Reel.attach c s (A.probeReel l.toZoom (.proj P V w) b)) 0
   (∫ q,g q ∂Lam)
end Bands
abbrev BandKit (K:Type) [NontriviallyNormedField K]:={A:Bands K // A.Laws}
end BSD.H
end CurveBSD
end
namespace CurveBSD.BSD.H
section
open NumberField
open scoped TensorProduct
abbrev Twist (R K:Type*) [CommRing R] [Field K]:=
 R ⊗[ℤ] 𝓞 K
namespace Twist
variable {R S T K:Type*} [CommRing R] [CommRing S] [CommRing T] [Field K]
def inc (R:Type*) [CommRing R]:𝓞 K →+* Twist R K:=
 Algebra.TensorProduct.includeRight.toRingHom
lemma inc_eq (x:𝓞 K):inc R x=1 ⊗ₜ[ℤ] x:=rfl
lemma smul_inc (r:R) (x:𝓞 K):r•inc R x=r ⊗ₜ[ℤ] x:=by
 simp [inc_eq,TensorProduct.smul_tmul']
lemma induction {motive:Twist R K → Prop} (zero:motive 0)
  (add : ∀ x y,motive x → motive y → motive (x+y))
  (simple : ∀ (r:R) (x:𝓞 K),motive (r•inc R x)) (z:Twist R K):motive z:=by
 obtain ⟨k,r,x,rfl⟩:=TensorProduct.exists_sum_tmul_eq z
 refine Finset.sum_induction _ _ add zero ?_
 intro i _
 rw [← smul_inc]
 exact simple (r i) (x i)
variable {ι:Type*}
def coeff (b:Module.Basis ι ℤ (𝓞 K)) (i:ι):
  Twist R K →ₗ[R] R:=
 (b.baseChange R).coord i
section
variable (b:Module.Basis ι ℤ (𝓞 K))
lemma coeff_inc (i:ι) (x:𝓞 K):
  coeff b i (inc R x)=b.repr x i:=by
 simp [inc_eq,coeff,Module.Basis.baseChange_repr_tmul]
lemma coeff_ext {x y:Twist R K}
  (h : ∀ i,coeff b i x=coeff b i y):x=y:=
 (b.baseChange R).repr.injective (Finsupp.ext h)
lemma sum_coeff [Fintype ι] (x:Twist R K):
  ∑ i,coeff b i x•inc R (b i)=x:=
 by simpa [coeff,inc_eq] using (b.baseChange R).sum_repr x
end
section
variable (K) [NumberField K]
abbrev Ix:=Module.Free.ChooseBasisIndex ℤ (𝓞 K)
abbrev basis (R:Type*) [CommRing R] (K:Type*) [Field K] [NumberField K]:
  Module.Basis (Ix K) R (Twist R K):=
 (RingOfIntegers.basis K).baseChange R
end
section Lift
variable (f:R →+* S) (g:𝓞 K →+* S)
def lift:Twist R K →+* S:=
 (Algebra.TensorProduct.lift f.toIntAlgHom g.toIntAlgHom (fun _ _ => .all _ _)).toRingHom
lemma lift_tmul (r:R) (x:𝓞 K):
  lift f g (r ⊗ₜ[ℤ] x)=f r*g x:=
 Algebra.TensorProduct.lift_tmul _ _ _ _ _
lemma lift_left (r:R):
  lift f g (algebraMap _ _ r)=f r:=by
 simp [lift_tmul]
lemma lift_inc (x:𝓞 K):lift f g (inc R x)=g x:=by
 simp [inc_eq,lift_tmul]
lemma lift_smul (r:R) (x:Twist R K):
  lift f g (r•x)=f r*lift f g x:=by rw [Algebra.smul_def r x,map_mul,lift_left]
def map:Twist R K →+* Twist S K:=
 lift ((algebraMap S _).comp f) (inc S)
lemma map_left (r:R):
  map f (algebraMap _ (Twist R K) r)=algebraMap _ _ (f r):=
 lift_left ..
lemma map_inc (x:𝓞 K):map f (inc R x)=inc S x:=
 lift_inc ..
lemma map_smul' (r:R) (x:Twist R K):
  map f (r•x)=f r•map f x:=by
 rw [Algebra.smul_def r x,map_mul,map_left,Algebra.smul_def (f r) (map f x)]
lemma coeff_map (b:Module.Basis ι ℤ (𝓞 K)) (i:ι) (x:Twist R K):
  coeff b i (map f x)=f (coeff b i x):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => simp [map_smul',map_inc,coeff_inc]
variable (S) [Algebra R S]
def base:Twist R K →+* Twist S K:=
 map (algebraMap R S)
lemma base_left (r:R):
  base S (algebraMap _ (Twist R K) r)=algebraMap _ _ r:=by
 rw [base,map_left,IsScalarTower.algebraMap_apply R S (Twist S K)]
lemma base_inc (x:𝓞 K):base S (inc R x)=inc S x:=map_inc ..
lemma base_smul (r:R) (x:Twist R K):
  base S (r•x)=r•base S x:=by
 rw [Algebra.smul_def r x,map_mul,base_left,Algebra.smul_def r (base S x)]
lemma coeff_base (b:Module.Basis ι ℤ (𝓞 K)) (i:ι) (x:Twist R K):
  coeff b i (base S x)=algebraMap _ _ (coeff b i x):=coeff_map ..
@[simp] lemma base_self (x:Twist R K):base R x=x:=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => rw [base_smul,base_inc]
variable {S}
lemma smul_eq (r:R) (x:Twist S K):r•x=algebraMap _ _ r*x:=
 Algebra.smul_def r x
end Lift
section Linear
variable [Algebra R S] [Algebra R T] (f:S →ₗ[R] T)
def mapLinear:Twist S K →ₗ[R] Twist T K:=
 TensorProduct.AlgebraTensorModule.map f .id
lemma mapLinear_simple (s:S) (x:𝓞 K):
  mapLinear f (s•inc S x)=f s•inc T x:=by
 simp [smul_inc,mapLinear]
lemma coeff_mapLinear (b:Module.Basis ι ℤ (𝓞 K)) (i:ι) (x:Twist S K):
  coeff b i (mapLinear f x)=f (coeff b i x):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple s x =>
   rw [mapLinear_simple,map_smul,coeff_inc,map_smul,coeff_inc,smul_eq_mul,
    smul_eq_mul,mul_comm,mul_comm s, ← zsmul_eq_mul, ← zsmul_eq_mul,map_zsmul]
lemma mapLinear_inc_mul (x:𝓞 K) (y:Twist S K):
  mapLinear f (inc S x*y)=inc T x*mapLinear f y:=by
 induction y using induction with
 | zero => simp
 | add _ _ ih jh => simp [mul_add,ih,jh]
 | simple s y =>
   rw [mapLinear_simple,mul_smul_comm,mul_smul_comm, ← map_mul, ← map_mul,mapLinear_simple]
lemma mapLinear_base_mul (x:Twist R K) (y:Twist S K):
  mapLinear f (base S x*y)=base T x*mapLinear f y:=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [add_mul,ih,jh]
 | simple r x =>
   rw [base_smul,base_smul,base_inc,base_inc,smul_mul_assoc,smul_mul_assoc,
    map_smul,mapLinear_inc_mul]
end Linear
section Font
variable {p:Nat.Primes} {A:Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
variable (j i:ℤ) (σ:K →+* CPlus p)
def eval:Twist (Font p A) K →+* A:=
 lift (Font.ghost j) ((algebraMap (CPlus p) A).comp (σ.comp (algebraMap _ _)))
lemma eval_left (x:Font p A):
  eval j σ (algebraMap _ (Twist (Font p A) K) x)=Font.ghost j x:=lift_left ..
lemma eval_inc (x:𝓞 K):
  eval j σ (inc (Font p A) x)=algebraMap _ _ (σ x):=lift_inc ..
lemma eval_smul (x:Font p A) (y:Twist (Font p A) K):
  eval j σ (x•y)=Font.ghost j x*eval j σ y:=lift_smul ..
lemma eval_base [FontFrame p A] (x:Twist (Ink p) K):
  eval j σ (base (Font p A) x)=algebraMap _ _ (eval j σ x):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x =>
   rw [base,map_smul',map_inc,eval_smul,eval_inc,Font.ghost_algebraMap,eval_smul,
    eval_inc,Algebra.algebraMap_self_apply,map_mul]
def ph (j:ℤ):Twist (Font p A) K →+* Twist (Font p A) K:=
 map (Font.phi j).toRingHom
lemma ph_add (x:Twist (Font p A) K):
  ph (j+i) x=ph j (ph i x):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => simp [ph,map_smul',map_inc,Font.phi_add]
lemma ph_zero (x:Twist (Font p A) K):ph 0 x=x:=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => simp [ph,map_smul',map_inc]
def phi (j:ℤ):Twist (Font p A) K ≃+* Twist (Font p A) K where
 __:=ph (K:=K) (p:=p) (A:=A) j
 toFun:=ph j
 invFun:=ph (-j)
 left_inv x:=by rw [← ph_add,neg_add_cancel,ph_zero]
 right_inv x:=by rw [← ph_add,add_neg_cancel,ph_zero]
variable (x:Twist (Font p A) K)
lemma phi_add:phi (j+i) x=phi j (phi i x):=ph_add ..
@[simp] lemma phi_zero:phi 0 x=x:=ph_zero _
lemma phi_inc (x:𝓞 K):phi j (inc (Font p A) x)=inc _ x:=map_inc ..
lemma phi_left (r:Font p A):
  phi j (algebraMap _ (Twist (Font p A) K) r)=algebraMap _ _ (Font.phi j r):=
 map_left ..
lemma phi_smul (r:Font p A):phi j (r•x)=Font.phi j r•phi j x:=map_smul' ..
lemma eval_phi:eval j σ (phi i x)=eval (j+i) σ x:=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => simp [phi_smul,phi_inc,eval_smul,eval_inc,Font.ghost_phi]
lemma coeff_phi (b:Module.Basis ι ℤ (𝓞 K)) (t:ι):
  coeff b t (phi j x)=Font.phi j (coeff b t x):=coeff_map ..
variable [FontFrame p A]
lemma phi_base (x:Twist (Ink p) K):
  phi j (base (Font p A) x)=base _ (phi j x):=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => simp only [base,map_smul',map_inc,phi_smul,phi_inc,Font.phi_algebraMap]
lemma eval_ink_smul (r:Ink p):
  eval j σ (r•x)=Font.ghost j r•eval j σ x:=by
 rw [← algebraMap_smul (Font p A),eval_smul,Font.ghost_algebraMap, ← Algebra.smul_def]
end Font
section Trace
variable {p:Nat.Primes} {A:Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
variable [NumberField K]
lemma ghost_coeff (i:Ix K) (j:ℤ) (x:Twist (Font p A) K):
  Font.ghost j (coeff (RingOfIntegers.basis K) i x) =
   ∑ σ:K →ₐ[ℚ] CPlus p,σ ((integralBasis K).traceDual i)•eval j σ.toRingHom x:=by
 induction x using induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh,smul_add,Finset.sum_add_distrib]
 | simple r x =>
   simp only [map_smul,coeff_inc,smul_eq_mul,map_mul,map_intCast,eval_smul,
    eval_inc, ← mul_smul_comm, ← Finset.mul_sum]
   congr 1
   have h:=(integralBasis K).traceDual.traceDual_repr_apply (algebraMap (𝓞 K) K x) i
   rw [Module.Basis.traceDual_traceDual,integralBasis_repr_apply,Algebra.traceForm_apply,
    mul_comm] at h
   replace h:=congrArg (algebraMap ℚ (CPlus p)) h
   rw [trace_eq_sum_embeddings] at h
   simpa [Algebra.smul_def] using congrArg (algebraMap (CPlus p) A) h
lemma ext_eval {x y:Twist (Font p A) K}
  (h : ∀ j σ,eval j σ x=eval j σ y):x=y:=by
 apply coeff_ext (RingOfIntegers.basis K)
 intro i; apply Font.ext_ghost; intro j; simp [ghost_coeff,h]
end Trace
end Twist
end
section
open NumberField
variable {p:Nat.Primes} {A:BandAlg (CPlus p)} {D E:Type}
instance BandAlg.wNice:WNice A where
 power_norm:=A.norm_pow
instance BandAlg.fontFrame:FontFrame p A:=Classical.choice (FontFrame.nonempty ..)
namespace Listener
open Font
variable (l:Listener D A)
lemma deep_zero (x:D → CPlus p) (hx : ∀ i, ‖x i‖ ≤ 1):
  ‖l.toRingHom x‖ ≤ 1:=
 Deep.zero_iff.mp (l.deep (fun i => Deep.zero_iff.mpr (hx i)))
def font (l:Listener D A):(D → Ink p) →ₐ[Ink p] Font p A where
 __:=familyMap l.toRingHom l.deep_zero
 commutes' x:=by
  apply ext_ghost; intro j
  change ghost j (familyMap _ _ _)=_
  refine (ghost_familyMap l.toRingHom l.deep_zero (fun _ => x) j).trans ?_
  rw [ghost_algebraMap]
  exact l.commutes (ghost j x)
def readZ:(D → ℤ) →+* Font p A:=
 l.font.toRingHom.comp (RingHom.pi (fun d => (Int.castRingHom _).comp (Pi.evalRingHom _ d)))
lemma readZ_eq (x:D → ℤ):l.readZ x=l.font (fun d => x d):=rfl
lemma font_const (x:Ink p):l.font (fun _ => x)=algebraMap _ _ x:=l.font.commutes x
lemma ghost_font (j:ℤ) (x:D → Ink p):
  ghost j (l.font x)=l (fun i => ghost j (x i)):=ghost_familyMap l.toRingHom l.deep_zero x j
lemma sharp_digit_font (j:ℤ) (n:ℕ) (x:D → Ink p):
  Tilt.sharp (Tilt.phi j ((l.font x).digit n)) =
   l (fun i => Tilt.sharp (Tilt.phi j ((x i).digit n))):=sharp_digit_familyMap l.toRingHom l.deep_zero x n j
lemma ghost_readZ (j:ℤ) (x:D → ℤ):
  ghost j (l.readZ x)=l (fun i => x i):=by simp [readZ_eq,ghost_font]
lemma phi_font (j:ℤ) (x:D → Ink p):
  phi j (l.font x)=l.font (fun i => phi j (x i)):=(familyMap_phi l.toRingHom l.deep_zero x j).symm
lemma phi_readZ (j:ℤ) (x:D → ℤ):phi j (l.readZ x)=l.readZ x:=by
 simp [readZ_eq,phi_font]
@[simp] lemma comp_font (f:D → E) (x:E → Ink p):
  (l.comp f).font x=l.font (fun d => x (f d)):=by
 apply ext_ghost; intro j
 rw [ghost_font,comp_apply,ghost_font]
@[simp] lemma comp_readZ (f:D → E) (x:E → ℤ):
  (l.comp f).readZ x=l.readZ (fun d => x (f d)):=by rw [readZ_eq,readZ_eq,comp_font]
end Listener
variable {K:Type} [Field K] [NumberField K] {ι:Type*}
namespace Twist
variable {R:Type} [CommRing R]
lemma family_induction {motive:(D → Twist R K) → Prop} (zero:motive 0)
  (add : ∀ x y,motive x → motive y → motive (x+y))
  (simple : ∀ r:D → R, ∀ x:𝓞 K,motive (fun d => r d•inc R x)) (x:D → Twist R K):
  motive x:=by
 classical
 let b:=RingOfIntegers.basis K
 have:x = ∑ i,fun d => coeff b i (x d)•inc R (b i):=
  funext fun d => by rw [Finset.sum_apply,sum_coeff]
 rw [this]; clear this
 induction Finset.univ (α:=Ix K) using Finset.induction with
 | empty => simpa
 | insert i _ h ih =>
   rw [Finset.sum_insert h]
   exact add _ _ (simple (fun d => coeff b i (x d)) _) ih
def familyHom (R:Type) [CommRing R]:Twist (D → R) K →+* (D → Twist R K):=
 RingHom.pi (fun d => map (Pi.evalRingHom _ d))
omit [NumberField K] in
lemma familyHom_simple (r:D → R) (x:𝓞 K):
  familyHom R (r•inc (D → R) x)=fun d => r d•inc _ x:=by
 funext d; simp [familyHom,map_smul',map_inc]
omit [NumberField K] in
lemma coeff_familyHom (b:Module.Basis ι ℤ (𝓞 K)) (i:ι) (x:Twist (D → R) K) (d:D):
  coeff b i (familyHom R x d)=coeff b i x d:=by simp [familyHom,coeff_map]
lemma bijective_familyHom:Function.Bijective (familyHom (D:=D) (K:=K) R):=by
 constructor
 · intro x y h
   apply coeff_ext (RingOfIntegers.basis K)
   intro i; funext d; rw [← coeff_familyHom, ← coeff_familyHom,h]
 · intro x
   induction x using family_induction with
   | zero => exact ⟨_,map_zero _⟩
   | add x y ih jh =>
     obtain ⟨x,rfl⟩:=ih
     obtain ⟨y,rfl⟩:=jh
     exact ⟨_,map_add _ x y⟩
   | simple r x => exact ⟨_,familyHom_simple r x⟩
def familyInv (R:Type) [CommRing R]:
  (D → Twist R K) →+* Twist (D → R) K:=
 (RingEquiv.ofBijective _ bijective_familyHom).symm.toRingHom
lemma familyHom_inv (x:D → Twist R K):
  familyHom R (familyInv R x)=x:=
 (RingEquiv.ofBijective _ bijective_familyHom).apply_symm_apply x
lemma coeff_familyInv (b:Module.Basis ι ℤ (𝓞 K)) (i:ι) (x:D → Twist R K):
  coeff b i (familyInv R x)=fun d => coeff b i (x d):=by
 funext d; rw [← coeff_familyHom,familyHom_inv]
lemma familyInv_simple (r:D → R) (x:𝓞 K):
  familyInv R (fun d => r d•inc R x)=r•inc _ x:=by
 apply bijective_familyHom.injective
 rw [familyHom_inv,familyHom_simple]
end Twist
namespace Listener
open Twist
variable (l:Listener D A)
def twist:(D → Twist (Ink p) K) →+* Twist (Font p A) K:=
 (Twist.map l.font.toRingHom).comp (familyInv (Ink p))
def readK:(D → 𝓞 K) →+* Twist (Font p A) K:=
 l.twist.comp (RingHom.pi (fun d => (inc _).comp (Pi.evalRingHom _ d)))
lemma readK_eq (x:D → 𝓞 K):l.readK x=l.twist (fun d => inc _ (x d)):=rfl
lemma coeff_twist (b:Module.Basis ι ℤ (𝓞 K)) (i:ι) (x:D → Twist (Ink p) K):
  coeff b i (l.twist x)=l.font (fun d => coeff b i (x d)):=by
 rw [twist,RingHom.comp_apply,coeff_map,coeff_familyInv,AlgHom.toRingHom_eq_coe]; rfl
lemma coeff_readK (b:Module.Basis ι ℤ (𝓞 K)) (i:ι) (x:D → 𝓞 K):
  coeff b i (l.readK x)=l.readZ (fun d => b.repr (x d) i):=by
 simp only [readK_eq,coeff_twist,coeff_inc,readZ_eq]
lemma twist_simple (x:D → Ink p) (y:𝓞 K):
  l.twist (fun d => x d•inc _ y)=l.font x•inc _ y:=by
 rw [twist,RingHom.comp_apply,familyInv_simple,Twist.map_smul',Twist.map_inc]; rfl
lemma twist_const (x:Twist (Ink p) K):
  l.twist (fun _ => x)=Twist.base (Font p A) x:=by
 apply coeff_ext (RingOfIntegers.basis K)
 intro i; rw [coeff_twist,font_const,coeff_base]
lemma twist_mul_const (x:Twist (Ink p) K) (y:D → Twist (Ink p) K):
  l.twist (fun d => x*y d)=Twist.base (Font p A) x*l.twist y:=by
 rw [← twist_const, ← map_mul]; rfl
lemma readK_const (x:𝓞 K):l.readK (fun _ => x)=inc _ x:=by
 rw [readK_eq,twist_const,base_inc]
lemma phi_twist (j:ℤ) (x:D → Twist (Ink p) K):
  phi j (l.twist x)=l.twist (fun d => phi j (x d)):=by
 apply coeff_ext (RingOfIntegers.basis K)
 intro i; simp [coeff_phi,coeff_twist,phi_font]
lemma phi_readK (j:ℤ) (x:D → 𝓞 K):phi j (l.readK x)=l.readK x:=by
 simp [readK_eq,phi_twist,phi_inc]
@[simp] lemma comp_twist (f:D → E) (x:E → Twist (Ink p) K):
  (l.comp f).twist x=l.twist (fun d => x (f d)):=by
 apply coeff_ext (RingOfIntegers.basis K)
 intro i; rw [coeff_twist,comp_font,coeff_twist]
@[simp] lemma comp_readK (f:D → E) (x:E → 𝓞 K):
  (l.comp f).readK x=l.readK (fun d => x (f d)):=by simp [readK_eq]
lemma eval_twist (j:ℤ) (σ:K →+* CPlus p) (x:D → Twist (Ink p) K):
  Twist.eval j σ (l.twist x)=l (fun d => Twist.eval j σ (x d)):=by
 induction x using family_induction with
 | zero =>
   simp only [map_zero,Pi.zero_apply]
   exact (map_zero l).symm
 | add _ _ ih jh =>
   rw [map_add,map_add,ih,jh, ← map_add]
   congr 1; funext d; rw [Pi.add_apply,Pi.add_apply,map_add]
 | simple r y =>
   simp only [twist_simple,eval_smul,eval_inc,Algebra.algebraMap_self_apply,ghost_font]
   rw [← AlgHomClass.commutes l, ← map_mul]; rfl
lemma eval_readK (j:ℤ) (σ:K →+* CPlus p) (x:D → 𝓞 K):
  Twist.eval j σ (l.readK x)=l (fun d => σ (x d)):=by
 simp [readK_eq,eval_twist,eval_inc]
lemma depth_font {k:ℕ} {b:ℝ} (x:D → Ink p) (h : ∀ d,Font.Depth k b (x d)):
  Font.Depth k b (l.font x):=by
 intro i hi
 rw [Deep, ← Tilt.norm_sharp, ← Tilt.phi_zero ((l.font x).digit i),l.sharp_digit_font]
 apply l.deep
 intro d
 rw [Deep,Tilt.norm_sharp,Tilt.phi_zero]
 exact h d i hi
end Listener
end
namespace Ink
section
open Twist NumberField
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K] (σ:K →+* CPlus p)
lemma exists_place [Places K] : ∃ v:FPlace K, ∀ x,v.abs x = ‖σ x‖ := by
 let a:=(NormedField.toAbsoluteValue _).comp σ.injective
 have hn:IsNonarchimedean a:=fun x y => by
  change ‖σ (x+y)‖ ≤ max ‖σ x‖ ‖σ y‖
  rw [map_add]
  exact IsUltrametricDist.norm_add_le_max ..
 obtain ⟨v,hv⟩:=FPlace.exists_abs a hn p (by
  change ‖σ _‖ = _
  rw [map_natCast,CPlus.norm_p])
 exact ⟨v,fun _ => by rw [hv]; rfl⟩
lemma bound_sigma (x:𝓞 K) : ‖σ x‖ ≤ 1:=by
 let:=(Places.nonempty K).some
 obtain ⟨v,hv⟩:=exists_place σ
 exact (hv x).symm.trans_le (v.abs_le_one _)
lemma div_sigma (x y:𝓞 K) (h : ‖σ x‖ ≤ ‖σ y‖):
  ∃ u:𝓞 K, ‖σ u‖ = 1∧y∣x*u:=by
 by_cases hy:(y:K)=0
 · rw [hy,map_zero,norm_zero,norm_le_zero_iff,map_eq_zero] at h
   have hx:x=0:=Subtype.ext h
   exact ⟨1,by simp,by simp [hx]⟩
 let:=(Places.nonempty K).some
 obtain ⟨v,hv⟩:=exists_place σ
 obtain ⟨z,⟨u,hu⟩,he⟩:=v.toPrime.exists_primeCompl_mul_eq_of_integer ((x:K)/y) (by
  rw [← v.val_algebraMap,LocalFld.val_le_one,← v.abs_apply,hv,map_div₀,norm_div]
  exact (div_le_one (norm_pos_iff.mpr ((map_ne_zero _).mpr hy))).mpr h)
 refine ⟨u,le_antisymm (bound_sigma σ u) ?_,z,Subtype.ext ?_⟩
 · rw [← hv, ← not_lt,v.abs_lt_one_iff_mem]; exact hu
 · change (x:K)*u=(y:K)*algebraMap _ _ z
   rw [← he, ← mul_assoc,mul_div_cancel₀ _ hy]
open WithZero in
lemma exists_maximal:
  ∃ (π:𝓞 K) (k:ℕ), ‖σ π‖^k=(p:ℝ)⁻¹ ∧
   ∀ x:𝓞 K, ‖σ x‖ < 1 → ‖σ x‖ ≤ ‖σ π‖ := by
 let:=(Places.nonempty K).some
 obtain ⟨v,hv⟩:=exists_place σ
 obtain ⟨π,hπ⟩:=v.toPrime.intValuation_exists_uniformizer
 let val:=v.toPrime.intValuation
 have hlt (x:𝓞 K):val x<1 ↔ ‖σ x‖ < 1:=by
  rw [← v.val_intMap,LocalFld.val_lt_one, ← hv]; rfl
 have hle (x y:𝓞 K):val x≤val y ↔ ‖σ x‖ ≤ ‖σ y‖ := by
  rw [← v.val_intMap,← v.val_intMap,LocalFld.val_le_val, ← hv, ← hv]; rfl
 have hp : ‖σ ((p:𝓞 K):K)‖ = (p:ℝ)⁻¹:=by simp [CPlus.norm_p]
 have hp0:val p≠0:=by
  rw [← pos_iff_ne_zero, ← map_zero val, ← not_le,hle,hp]
  simp [p.2.ne_zero]
 have hp1:val p<1:=by rw [hlt,hp]; exact inv_lt_one_of_one_lt₀ (p_one_lt p)
 rw [← exp_log hp0, ← exp_zero,exp_lt_exp] at hp1
 let k:=(-log (val p)).toNat
 have hv:val (π^k)=val p:=by
  rw [map_pow,hπ,← exp_nsmul,show k•(-1:ℤ)=log (val p) by
   rw [nsmul_eq_mul]; simp [k,hp1.le],exp_log hp0]
 refine ⟨π,k,?_,fun x hx => ?_⟩
 · rw [← hp, ← norm_pow, ← map_pow,show (π:K)^k=((π^k:𝓞 K):K) by simp,
    le_antisymm_iff, ← hle, ← hle,hv]; simp
 · rw [← hlt] at hx
   rw [← hle,hπ]
   by_cases hx0:val x=0
   · rw [hx0]; exact zero_le
   rw [← exp_log hx0, ← exp_zero,exp_lt_exp] at hx
   rw [← exp_log hx0,exp_le_exp]; omega
private lemma mapS {R M N:Type*} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {I:Ideal R} (f:M →ₗ[R] N) {x y:M} (h:x ≡ y [SMOD I•(⊤:Submodule R M)]):
  f x ≡ f y [SMOD I•(⊤:Submodule R N)]:=by
 apply (h.map f).mono
 rw [Submodule.map_smul'']
 exact Submodule.smul_mono le_rfl le_top
lemma twist_adic:IsAdicComplete (Ideal.span {(p:Ink p)}) (Twist (Ink p) K) where
 haus' x hx:=coeff_ext (RingOfIntegers.basis K) fun i => by
  rw [map_zero]
  exact IsHausdorff.haus (I:=Ideal.span {(p:Ink p)}) inferInstance _ fun n =>
   by simpa only [map_zero] using mapS (coeff (RingOfIntegers.basis K) i) (hx n)
 prec':=by
  intro f hf
  let b:=basis (Ink p) K
  choose y hy using fun i => IsPrecomplete.prec (I:=Ideal.span {(p:Ink p)}) inferInstance
   (f:=fun n => b.coord i (f n)) (fun h => mapS _ (hf h))
  refine ⟨∑ i,y i•b i,fun n => ?_⟩
  rw [← b.sum_repr (f n)]
  exact SModEq.sum fun i _ => mapS (LinearMap.toSpanSingleton _ _ (b i)) (hy i n)
lemma twist_complete:IsAdicComplete (Ideal.span {(p:Twist (Ink p) K)}) (Twist (Ink p) K):=by
 rw [← map_natCast (algebraMap (Ink p) (Twist (Ink p) K)), ← Set.image_singleton, ← Ideal.map_span,
  IsAdicComplete.map_algebraMap_iff]
 exact twist_adic
abbrev cut (p:Nat.Primes) {R:Type*} [CommRing R]:R →+* ModP R p:=Ideal.Quotient.mk _
section
variable {R S:Type*} [CommRing R] [CommRing S]
lemma cut_zero (x:R):cut p x=0 ↔ (p:R)∣x:=
 Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton
def cutMap (p:Nat.Primes) (f:R →+* S):ModP R p →+* ModP S p:=
 Ideal.quotientMap _ f (by
  rw [Ideal.span_singleton_le_iff_mem,Ideal.mem_comap,map_natCast,Ideal.mem_span_singleton])
lemma cutMap_cut (f:R →+* S) (x:R):
  cutMap p f (cut p x)=cut p (f x):=rfl
lemma nonunit_of_map (f:R →+* BallRing (CPlus p)):
  Fact (¬ IsUnit (p:R)):=
 ⟨fun h => BallRing.p_not_unit p (A:=CPlus p) |>.out (by simpa using h.map f)⟩
lemma lift_idem [IsAdicComplete (Ideal.span {(p:R)}) R] [Fact (¬ IsUnit (p:R))]
  (x:ModP R p) (hx:IsIdempotentElem x):
  ∃ y,IsIdempotentElem y∧cut p y=x:=by
 let X:Perfection (ModP R p) p:=⟨fun _ => x,fun _ => hx.pow_eq p.2.ne_zero⟩
 have hX:IsIdempotentElem X:=Subtype.ext (funext fun _ => hx)
 exact ⟨_,hX.map _,Perfection.mk_teichmuller X⟩
end
lemma cut_finite:Finite (ModP (𝓞 K) p):=
 Ideal.finiteQuotientOfFreeOfNeBot _ (by simp [p.2.ne_zero])
lemma period {R:Type*} [Monoid R] [Finite R] (p:ℕ):
  ∃ k:ℕ,0<k ∧ ∀ x:R,(x^(p^k))^(p^k)=x^(p^k):=by
 obtain ⟨i,j,hij,h⟩:=Finite.exists_ne_map_eq_of_infinite
  (fun i:ℕ => fun x:R => x^(p^(2^i)))
 wlog hij':i<j generalizing i j
 · exact this j i hij.symm h.symm (by omega)
 have hh:2^i*2≤(2:ℕ)^j:=by rw [← pow_succ]; gcongr; omega
 have:0<(2:ℕ)^i:=by positivity
 let k:=2^j-2^i
 let l:=k-2^i
 refine ⟨k,by omega,fun x => ?_⟩
 rw [← pow_mul,← pow_add,show k+k=2^j+l by omega,show k=2^i+l by omega]
 rw [pow_add,pow_mul,pow_add,pow_mul,show x^(p^(2^i))=_ from congrFun h x]
lemma lift_fixed {k:ℕ} (hk:0<k) (x:ModP (BallRing (CPlus p)) p)
  (hx:x^((p:ℕ)^k)=x):
  ∃ y:Ink p,y^((p:ℕ)^k)=y∧cut p (Font.ghostPlus 0 y)=x:=by
 let m:=(p:ℕ)^(k-1)
 let f (n:ℕ):=x^(m^n)
 have hm:m*p=(p:ℕ)^k:=by rw [← pow_succ,Nat.sub_add_cancel hk]
 obtain ⟨t,ht⟩:=Tilt.stage_surj f (fun n => by
  unfold f; rw [← pow_mul,pow_succ,mul_assoc,hm,pow_mul',hx])
 have ht':t^((p:ℕ)^k)=t:=
  Tilt.ext fun n => by rw [map_pow,ht]; unfold f; rw [← pow_mul,pow_mul',hx]
 refine ⟨Font.teich t,by rw [← map_pow,ht'], ?_⟩
 have hh:Font.ghostPlus 0 (Font.teich t)=Tilt.sharpPlus t:=
  Subtype.ext (by change Font.ghost 0 _=Tilt.sharp t; rw [Font.ghost_teich,Tilt.phi_zero])
 rw [hh,cut,Tilt.mk_sharpPlus,ht]; simp [f]
lemma eval_bound (j:ℤ) (x:Twist (Ink p) K) : ‖eval j σ x‖ ≤ 1:=by
 induction x using induction with
 | zero => simp
 | add _ _ h h' =>
   rw [map_add]
   exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le h h')
 | simple y x =>
   rw [eval_smul,eval_inc,Algebra.algebraMap_self_apply,norm_mul]
   exact le_trans (mul_le_of_le_one_left (norm_nonneg _) (Font.norm_ghost_le ..)) (bound_sigma σ _)
def evalBall:Twist (Ink p) K →+* BallRing (CPlus p):=
 (eval 0 σ).codRestrict _ (eval_bound σ 0)
lemma evalBall_left (x:Ink p):evalBall σ (algebraMap _ _ x)=Font.ghostPlus 0 x:=
 Subtype.ext (eval_left ..)
lemma projector {R S ι:Type*} [CommRing R] [CommRing S] [Finite ι]
  (q:ℕ) (hq:1<q) (f:R →+* S) (x:ι → R) (hx : ∀ i,x i^q=x i)
  (hf : ∀ i,f (x i)=0):
  ∃ e,IsIdempotentElem e∧f e=1 ∧ ∀ i,e*x i=0:=by
 let:=Fintype.ofFinite ι
 obtain ⟨q,rfl⟩:=Nat.exists_eq_add_of_le' hq
 let r i:=1-x i^(q+1)
 have hr (i):r i*x i=0:=by rw [sub_mul,one_mul, ← pow_succ,hx,sub_self]
 refine ⟨∏ i,r i, ?_,by simp [r,hf],fun i => ?_⟩
 · rw [IsIdempotentElem, ← Finset.prod_mul_distrib]
   refine Finset.prod_congr rfl fun i _ => ?_
   change r i*(1-_)=r i
   rw [mul_sub,pow_succ', ← mul_assoc,hr,zero_mul,sub_zero,mul_one]
 · obtain ⟨y,hy⟩:=Finset.dvd_prod_of_mem r (Finset.mem_univ i)
   rw [hy,mul_right_comm,hr,zero_mul]
structure Light (e:Twist (Ink p) K):Prop where
 idem:IsIdempotentElem e
 lit:eval 0 σ e=1
 res (x:𝓞 K) : ∃ (q:ℕ) (y:Ink p),
  0<q ∧ ‖σ ((x-x^q:𝓞 K):K)‖ < 1 ∧
  (p:Twist (Ink p) K)∣e*(inc _ (x^q)-algebraMap _ _ y)
lemma eval_small {x:Twist (Ink p) K} (h:(p:Twist (Ink p) K)∣x):
  ‖eval 0 σ x‖ < 1:=by
 obtain ⟨y,rfl⟩:=h
 rw [map_mul,map_natCast,norm_mul,CPlus.norm_p]
 exact (mul_le_of_le_one_right (inv_nonneg.mpr (p_pos p).le) (eval_bound σ 0 y)).trans_lt
  (inv_lt_one_of_one_lt₀ (p_one_lt p))
lemma exists_light : ∃ e,Light σ e:=by
 have:=cut_finite (p:=p) (K:=K)
 have:=nonunit_of_map (evalBall σ)
 have:=twist_complete (p:=p) (K:=K)
 obtain ⟨k,hk,h⟩:=period (R:=ModP (𝓞 K) p) p
 let q:=(p:ℕ)^k
 have hq:1<q:=one_lt_pow₀ p.2.one_lt hk.ne'
 let z (i:ModP (𝓞 K) p):=cutMap p (inc (Ink p)) (i^q)
 have hz (i):z i^q=z i:=by rw [← map_pow,h]
 let f:=cutMap p (evalBall σ)
 choose y hy heval using fun i => lift_fixed hk (f (z i)) (by rw [← map_pow,hz])
 let d i:=z i-cut p (algebraMap _ _ (y i))
 have hd (i):d i^q=d i:=by
  rw [sub_pow_char_pow,hz,← map_pow,← map_pow,hy]
 have hf (i):f (d i)=0:=by
  rw [map_sub,cutMap_cut,evalBall_left,heval,sub_self]
 obtain ⟨u,hu,hfu,hd⟩:=projector q hq f d hd hf
 obtain ⟨e,he,rfl⟩:=lift_idem u hu
 refine ⟨e,he,?_,fun x => ⟨q,y (cut p x),by omega, ?_, ?_⟩⟩
 · apply (IsIdempotentElem.iff_eq_zero_or_one.mp (he.map _)).resolve_left
   intro h0
   have h0':evalBall σ e=0:=Subtype.ext h0
   rw [cutMap_cut,h0',map_zero] at hfu
   exact zero_ne_one hfu
 · have hh:cut p (inc (Ink p) x)^q=z (cut p x):=by unfold z; rw [map_pow,cutMap_cut]
   have ht:=eval_small σ (x:=inc _ (x-x^q)^q) (by
    rw [← cut_zero,map_pow,map_sub,map_pow,map_sub,map_pow,sub_pow_char_pow,hh,hz,sub_self])
   rw [map_pow,eval_inc,Algebra.algebraMap_self_apply,norm_pow] at ht
   exact lt_of_not_ge fun h' => ht.not_ge (one_le_pow₀ h')
 · rw [← cut_zero,map_mul,map_sub,← cutMap_cut,map_pow]; exact hd _
def lamp:Twist (Ink p) K:=(exists_light σ).choose
lemma light:Light σ (lamp σ):=(exists_light σ).choose_spec
lemma norm_one_of_close {x y:CPlus p} (hx : ‖x‖ = 1) (h : ‖x-y‖ < 1) : ‖y‖ = 1:=by
 rw [norm_sub_rev, ← hx] at h
 rw [← sub_add_cancel y x,IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne,
  max_eq_right h.le,hx]
variable {R:Type*} [CommRing R]
structure Lit (f:Twist (Ink p) K →+* R):Prop where
 lamp:f (lamp σ)=1
 p:f p=0
 surj:Function.Surjective f
namespace Lit
variable {σ} {f:Twist (Ink p) K →+* R} (h:Lit σ f)
include h
lemma eq_zero {x:Twist (Ink p) K} (hx:(p:Twist (Ink p) K)∣Ink.lamp σ*x):
  f x=0:=by
 have:=map_dvd f hx
 rw [h.p,map_mul,h.lamp,one_mul,zero_dvd_iff] at this; exact this
lemma unit (x:𝓞 K) (hx : ‖σ x‖ = 1):IsUnit (f (inc _ x)):=by
 obtain ⟨q,y,hq,_,hy⟩:=(light σ).res x
 have he:=eval_small σ hy
 rw [map_mul,(light σ).lit,one_mul,map_sub,map_pow,map_pow,eval_inc,eval_left,
  Algebra.algebraMap_self_apply] at he
 have hu:IsUnit y:=(unit_iff_ghost _ 0).mpr
  (norm_one_of_close (by rw [norm_pow,hx,one_pow]) he)
 have hh:=h.eq_zero hy
 rw [map_sub,sub_eq_zero,map_pow,map_pow] at hh
 rw [← isUnit_pow_iff hq.ne',hh]
 exact (hu.map _).map _
lemma dvd (x y:𝓞 K) (hy : ‖σ y‖ ≤ ‖σ x‖):
  f (inc _ x)∣f (inc _ y):=by
 obtain ⟨u,hu,h⟩:=div_sigma σ y x hy
 rename_i hl
 rw [← (hl.unit u hu).dvd_mul_right,← map_mul,← map_mul]
 exact map_dvd _ (map_dvd _ h)
lemma zero (x:𝓞 K) (hx : ‖σ x‖ ≤ (p:ℝ)⁻¹):
  f (inc _ x)=0:=by
 have:=h.dvd p x (by simpa [CPlus.norm_p])
 rw [map_natCast,h.p,zero_dvd_iff] at this; exact this
variable {π:𝓞 K} (hπ : ∀ x:𝓞 K, ‖σ x‖ < 1 → ‖σ x‖ ≤ ‖σ π‖)
include hπ
lemma step (x:R) : ∃ y:Ink p,f (inc _ π)∣x-f (algebraMap _ _ y):=by
 obtain ⟨x,rfl⟩:=h.surj x
 induction x using induction with
 | zero => exact ⟨0,by simp⟩
 | add _ _ ih jh =>
   obtain ⟨y,hy⟩:=ih
   obtain ⟨z,hz⟩:=jh
   exact ⟨y+z,by rw [map_add,map_add,map_add,add_sub_add_comm]; exact dvd_add hy hz⟩
 | simple a x =>
   obtain ⟨q,y,_,hq,hy⟩:=(light σ).res x
   have hh:=h.eq_zero hy
   rw [map_sub,sub_eq_zero] at hh
   refine ⟨a*y, ?_⟩
   rw [smul_eq,map_mul,map_mul,map_mul, ← mul_sub,← hh,← map_sub,← map_sub]
   exact dvd_mul_of_dvd_right (h.dvd _ _ (hπ _ hq)) _
lemma iter {t:Ink p} (ht:f (inc _ π)=f (algebraMap _ _ t)) (n:ℕ) (x:R):
  ∃ y:Ink p,f (inc _ π)^n∣x-f (algebraMap _ _ y):=by
 induction n generalizing x with
 | zero => exact ⟨0,by simp⟩
 | succ n ih =>
   obtain ⟨y,z,hy⟩:=h.step hπ x
   obtain ⟨u,hu⟩:=ih z
   exact ⟨y+t*u,by
    rw [pow_succ',map_add,map_add,sub_add_eq_sub_sub,hy,map_mul,map_mul,← ht,← mul_sub]
    exact mul_dvd_mul_left _ hu⟩
end Lit
end
section
open Twist NumberField
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K] (σ:K →+* CPlus p)
private lemma scalar_mem (t:Ink p) (ht : ‖Font.lead t‖ = (p:ℝ)⁻¹) (y:Ink p)
  (hy : ‖Font.ghost 0 y‖ ≤ (p:ℝ)⁻¹):
  ∃ z w,y-t*z=p*w:=by
 have hd:Font.lead t∣Font.lead y:=by
  refine (Tilt.algebraMap_dvd (Font.lead t) _).mpr ?_
  rw [ht, ← exp_neg_logp]
  apply (Font.deep_ghost y 0 (by simp)).mp
  rwa [zpow_zero,one_mul,Deep,exp_neg_logp]
 obtain ⟨z,hz⟩:=hd
 obtain ⟨z,rfl⟩:=Font.lead_surjective z
 exact ⟨z,(Font.lead_zero _).mp (by rw [map_sub,map_mul,hz,sub_self])⟩
private lemma quotient {R:Type*} [CommRing R] (f:Twist (Ink p) K →+* R) (hf:Lit σ f)
  {π:𝓞 K} {k:ℕ}
  (hπ : ∀ x:𝓞 K, ‖σ x‖ < 1 → ‖σ x‖ ≤ ‖σ π‖)
  (hk : ‖σ π‖^k=(p:ℝ)⁻¹)
  {t:Ink p} (ht : ‖Font.lead t‖ = ‖σ π‖)
  (hrel:f (inc _ π)=f (algebraMap _ _ t))
  (hclose : ∀ x,f x=0 → ‖eval 0 σ x‖ ≤ (p:ℝ)⁻¹)
  (x:Twist (Ink p) K) (hx:eval 0 σ x=0):
  f x=0:=by
 have hn:f (inc _ π)^k=0:=by
  rw [← map_pow,← map_pow]; apply hf.zero; simpa using hk.le
 obtain ⟨y,hy⟩:=hf.iter hπ hrel k (f x)
 rw [hn,zero_dvd_iff,sub_eq_zero] at hy
 have hh:=hclose (algebraMap _ _ y-x) (by rw [map_sub,hy,sub_self])
 rw [map_sub,hx,sub_zero,eval_left] at hh
 obtain ⟨z,w,h⟩:=scalar_mem (t^k) (by rw [map_pow,Tilt.norm_pow,ht,hk]) y hh
 rw [sub_eq_iff_eq_add] at h
 rw [hy,h,map_add,map_add,map_mul,map_natCast,map_mul,hf.p,zero_mul,zero_add,
  map_mul,map_pow,map_mul,map_pow,← hrel,hn,zero_mul]
private lemma quotient_exists (p:Nat.Primes) {T:Type} [CommRing T] [Algebra (Ink p) T]
  (a b:T):
  ∃ (R:Type) (_:CommRing R) (f:T →+* R),
   Function.Surjective f ∧ ∀ x,f x=0 ↔ x∈pair p a b:=
 ⟨_,_,Ideal.Quotient.mk (Ideal.span {a}⊔Ideal.span {b}),Ideal.Quotient.mk_surjective,
  fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
lemma exists_generator : ∃ b:Twist (Ink p) K, ∀ x,b∣x ↔ eval 0 σ x=0:=by
 have:=twist_complete (p:=p) (K:=K)
 obtain ⟨π,k,hk,hπ⟩:=exists_maximal σ
 obtain ⟨a,ha⟩:=sharp_surj _ (bound_sigma σ π)
 let t:=Font.teich a
 have ht : ‖Font.lead t‖ = ‖σ π‖ := by rw [Font.lead_teich,← Tilt.norm_sharp,ha]
 let b:=lamp σ*(inc _ π-algebraMap _ _ t)+(1-lamp σ)
 have hb:eval 0 σ b=0:=by
  rw [map_add,map_mul,(light σ).lit,map_sub,eval_inc,eval_left,Algebra.algebraMap_self_apply,
   Font.ghost_teich,Tilt.phi_zero,ha,sub_self,map_sub,map_one,(light σ).lit]
  simp
 refine ⟨b,ker_dvd_of_adic (p:Twist (Ink p) K) _ ?_ b hb ?_⟩
 · rw [map_natCast]
   exact (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).1
 obtain ⟨R,_,f,hs,hz⟩:=quotient_exists p b p
 have hb':f b=0:=(hz _).mpr (left_mem_pair dvd_rfl)
 have hl:f (lamp σ)=1:=by
  have h:(1-lamp σ)*b=1-lamp σ:=by
   have hz':(1-lamp σ)*lamp σ=0:=by rw [sub_mul,one_mul,(light σ).idem.eq,sub_self]
   rw [mul_add, ← mul_assoc,hz',zero_mul,zero_add,mul_sub,mul_one,hz',sub_zero]
  replace h:=congrArg f h
  rw [map_mul,hb',mul_zero,map_sub,map_one] at h
  exact (sub_eq_zero.mp h.symm).symm
 have hf:Lit σ f:=⟨hl,(hz _).mpr (right_mem_pair dvd_rfl),hs⟩
 rw [map_add,map_mul,hl,map_sub,map_sub,map_one,hl,sub_self,add_zero,one_mul,
  sub_eq_zero] at hb'
 intro x hx
 refine mem_pair.mp ((hz x).mp (quotient σ f hf hπ hk ht hb' ?_ x hx))
 intro y hy
 obtain ⟨u,v,h⟩:=mem_pair.mp ((hz y).mp hy)
 rw [sub_eq_iff_eq_add] at h
 rw [h,map_add,map_mul,map_natCast,map_mul,hb,zero_mul,add_zero,norm_mul,CPlus.norm_p]
 exact mul_le_of_le_one_right (inv_nonneg.mpr (p_pos p).le) (eval_bound σ 0 v)
variable {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
private lemma reduction {b:Twist (Ink p) K} (hb : ∀ x,b∣x ↔ eval 0 σ x=0)
  (x:Twist (Font p A) K):
  ∃ y:Font p A,base _ b∣x-algebraMap _ _ y:=by
 induction x using induction with
 | zero => exact ⟨0,by simp⟩
 | add _ _ ih jh =>
   obtain ⟨u,hu⟩:=ih
   obtain ⟨v,hv⟩:=jh
   exact ⟨u+v,by rw [map_add,add_sub_add_comm]; exact dvd_add hu hv⟩
 | simple a x =>
   obtain ⟨y,hy⟩:=ghost_surj 0 _ (bound_sigma σ x)
   have hh:b∣inc _ x-algebraMap _ _ y:=(hb _).mpr (by
    rw [map_sub,eval_inc,Algebra.algebraMap_self_apply,eval_left,hy,sub_self])
   have:=map_dvd (base (Font p A)) hh
   rw [map_sub,base_inc,base_left,IsScalarTower.algebraMap_apply (Ink p) (Font p A)
    (Twist (Font p A) K)] at this
   exact ⟨a*algebraMap _ _ y,by
    rw [smul_eq,map_mul,← mul_sub]
    exact dvd_mul_of_dvd_right this _⟩
lemma exists_beta_impl:
  ∃ b:Twist (Ink p) K, ∀ {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A],
   ∀ x:Twist (Font p A) K,base _ b∣x ↔ eval 0 σ x=0:=by
 obtain ⟨b,hb⟩:=exists_generator σ
 refine ⟨b,?_⟩
 intro A _ _ _ _ x
 have he:eval 0 σ (base (Font p A) b)=0:=by
  rw [eval_base,(hb _).mp dvd_rfl,map_zero]
 have hzero (x:Twist (Font p A) K) (hx:base _ b∣x):eval 0 σ x=0:=by
  obtain ⟨y,rfl⟩:=hx; rw [map_mul,he,zero_mul]
 refine ⟨hzero x,fun hx => ?_⟩
 obtain ⟨y,hy⟩:=reduction σ hb x
 have hh:=hzero _ hy
 rw [map_sub,hx,eval_left,zero_sub,neg_eq_zero,← algebraMap_xi_dvd] at hh
 suffices base _ b∣algebraMap _ (Twist (Font p A) K) y by simpa using dvd_add hy this
 refine dvd_trans ?_ (map_dvd _ hh)
 rw [← IsScalarTower.algebraMap_apply, ← base_left]
 exact map_dvd _ ((hb _).mpr (by rw [eval_left,ghost_xi]))
end
end Ink
section
open WittVector
variable {p:Nat.Primes}
section
variable {R S:Type*} [CommRing R] [CommRing S]
 {x y:WittVector p R} {k:ℕ}
lemma ghost_map (f:R →+* S) (x:WittVector p R) (n:ℕ):
  ghostComponent n (map f x)=f (ghostComponent n x):=by
 simp [ghostComponent_apply,aeval_wittPolynomial]
lemma wcoeff_succ (a:R) (x:WittVector p R) (n:ℕ):
  (teichmuller p a+verschiebung x).coeff (n+1)=x.coeff n:=by
 rw [coeff_add_of_disjoint,teichmuller_coeff_pos _ _ _ (by omega),zero_add,
  verschiebung_coeff_succ]
 rintro (_|i)
 · exact .inr (verschiebung_coeff_zero x)
 · exact .inl (teichmuller_coeff_pos _ _ _ (by omega))
lemma wcons (x:WittVector p R):
  ∃ y,x=teichmuller p (x.coeff 0)+verschiebung y:=by
 refine ⟨WittVector.mk p (fun i => x.coeff (i+1)),WittVector.ext ?_⟩
 rintro (_|i)
 · rw [add_coeff_zero,teichmuller_coeff_zero,verschiebung_coeff_zero,add_zero]
 · rw [wcoeff_succ]
lemma exists_verschiebung (h:x.coeff 0=0) : ∃ y,verschiebung y=x:=by
 obtain ⟨y,e⟩:=wcons x
 exact ⟨y,by simpa [h] using e.symm⟩
def WQuiet (k:ℕ) (x:WittVector p R):Prop:=
 ∀ i<k,x.coeff i=0
lemma wQuiet_sub:WQuiet k (x-y) ↔ ∀ i<k,x.coeff i=y.coeff i:=
 le_coeff_eq_iff_le_sub_coeff_eq_zero.symm
lemma wQuiet_truncate:WQuiet k x ↔ truncate k x=0:=by
 constructor
 · exact fun h => TruncatedWittVector.ext (fun i => by simpa using h i i.isLt)
 · intro h i hi
   simpa using congrArg (TruncatedWittVector.coeff ⟨i,hi⟩) h
lemma wQuiet_verschiebung:WQuiet (k+1) (verschiebung x) ↔ WQuiet k x:=by
 constructor
 · exact fun h i hi => by rw [← verschiebung_coeff_succ]; exact h _ (by omega)
 · rintro h (_|i) hi
   · exact verschiebung_coeff_zero x
   · rw [verschiebung_coeff_succ]; exact h i (by omega)
namespace WQuiet
lemma mono (h:WQuiet k x) {i:ℕ} (le:i≤k):WQuiet i x:=
 fun j hj => h j (hj.trans_le le)
@[simp] lemma zero:WQuiet k (0:WittVector p R):=by simp [wQuiet_truncate]
@[simp] lemma zero_left:WQuiet 0 x:=by simp [WQuiet]
lemma add (h:WQuiet k x) (g:WQuiet k y):WQuiet k (x+y):=by
 rw [wQuiet_truncate,map_add,wQuiet_truncate.mp h,wQuiet_truncate.mp g,zero_add]
lemma neg (h:WQuiet k x):WQuiet k (-x):=by
 rw [wQuiet_truncate,map_neg,wQuiet_truncate.mp h,neg_zero]
lemma sub (h:WQuiet k x) (g:WQuiet k y):WQuiet k (x-y):=by
 rw [sub_eq_add_neg]; exact h.add g.neg
lemma sum {ι:Type*} {s:Finset ι} {f:ι → WittVector p R} (h : ∀ i∈s,WQuiet k (f i)):
  WQuiet k (∑ i∈s,f i):=by
 rw [wQuiet_truncate,map_sum]
 exact Finset.sum_eq_zero fun i hi => wQuiet_truncate.mp (h i hi)
lemma coeff_add (h:WQuiet k y) (x:WittVector p R):
  (x+y).coeff k=x.coeff k+y.coeff k:=by
 induction k generalizing x y with
 | zero => exact add_coeff_zero ..
 | succ k ih =>
   obtain ⟨y,rfl⟩:=exists_verschiebung (h 0 (by omega))
   obtain ⟨x',hx⟩:=wcons x
   conv_lhs => rw [hx,add_assoc, ← map_add,wcoeff_succ]
   conv_rhs => rw [hx,wcoeff_succ,verschiebung_coeff_succ]
   exact ih (wQuiet_verschiebung.mp h) x'
lemma coeff_of_sub (h:WQuiet k (x-y)):
  (x-y).coeff k=x.coeff k-y.coeff k:=
 (eq_sub_iff_add_eq').mpr (by simpa using (h.coeff_add y).symm)
end WQuiet
end
namespace BandAlg
variable (A:BandAlg (CPlus p)) (P:Page) (U V:Cell)
lemma bijective_ghost:
  Function.Bijective (ghostMap:WittVector p A → ℕ → A):=
 letI:Invertible (p:A):=WPrime.isUnit_p.invertible
 ghostMap.bijective_of_invertible ..
lemma wext {x y:WittVector p A} (h : ∀ i,ghostComponent i x=ghostComponent i y):
  x=y:=
 A.bijective_ghost.injective (funext h)
lemma proj_ghost_exists (x:WittVector p A):
  ∃ y:WittVector p A, ∀ i,ghostComponent i y =
   A.pr.proj P (U.dilate ((p:ℝ)^i)) (ghostComponent i x):=by
 obtain ⟨y,hy⟩:=A.bijective_ghost.surjective
  (fun i => A.pr.proj P (U.dilate ((p:ℝ)^i)) (ghostComponent i x))
 exact ⟨y,congrFun hy⟩
def wPrism:Prism (WittVector p A):=
 A.pr.induce ghostComponent (fun _ _ => A.wext) (fun i => (p:ℝ)^i)
  (fun i => pow_pos (Ink.p_pos _) i)
  (fun P U x => (A.proj_ghost_exists P U x).choose)
  (fun i P U x => (A.proj_ghost_exists P U x).choose_spec i)
def wProj:WittVector p A →+ WittVector p A:=A.wPrism.proj P U
lemma ghost_wProj (x:WittVector p A) (i:ℕ):
  ghostComponent i (A.wProj P U x) =
   A.pr.proj P (U.dilate ((p:ℝ)^i)) (ghostComponent i x):=
 (A.proj_ghost_exists P U x).choose_spec i
lemma wProj_proj (x:WittVector p A):
  A.wProj P U (A.wProj P V x)=A.wProj P (U⊓V) x:=
 A.wPrism.proj_proj P U V x
lemma wProj_mono {U V:Cell} (h:U≤V) (x:WittVector p A):
  A.wProj P U (A.wProj P V x)=A.wProj P U x:=by
 rw [wProj_proj,inf_eq_left.mpr h]
lemma wProj_verschiebung (x:WittVector p A):
  A.wProj P U (verschiebung x) =
   verschiebung (A.wProj P (U.dilate p) x):=by
 apply A.wext
 rintro (_|i)
 · rw [ghost_wProj,ghostComponent_zero_verschiebung,ghostComponent_zero_verschiebung,map_zero]
 · rw [ghost_wProj,ghostComponent_verschiebung,ghostComponent_verschiebung,ghost_wProj,
    pow_succ,Cell.dilate_mul, ← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]
lemma frobenius_wProj (x:WittVector p A):
  WittVector.frobenius (A.wProj P U x) =
   A.wProj P (U.dilate p) (WittVector.frobenius x):=by
 apply A.wext; intro i
 rw [ghostComponent_frobenius,ghost_wProj,ghost_wProj,ghostComponent_frobenius,
  pow_succ,Cell.dilate_mul]
lemma wProj_teich {a:A} (h:A.pr.proj P U a=a):
  A.wProj P U (teichmuller p a)=teichmuller p a:=by
 apply A.wext; intro i
 rw [ghost_wProj,ghostComponent_teichmuller]
 simpa using A.pr.proj_dilate_pow h (pow_pos p.2.pos i)
lemma wProj_coeff_zero (x:WittVector p A):
  (A.wProj P U x).coeff 0=A.pr.proj P U (x.coeff 0):=by
 simpa [ghostComponent_apply,aeval_wittPolynomial] using A.ghost_wProj P U x 0
lemma support_coeff {x:WittVector p A} (h:A.wProj P U x=x) (i:ℕ):
  A.pr.proj P (U.dilate ((p:ℝ)^i)) (x.coeff i)=x.coeff i:=by
 induction i generalizing U x with
 | zero => rw [pow_zero,Cell.dilate_one, ← wProj_coeff_zero,h]
 | succ i ih =>
   obtain ⟨y,hy⟩:=wcons x
   have h0:A.pr.proj P U (x.coeff 0)=_:=(A.wProj_coeff_zero P U x).symm.trans
    (congrArg (fun z => z.coeff 0) h)
   rw [hy,map_add,A.wProj_teich P U h0,wProj_verschiebung,add_right_inj] at h
   rw [hy,wcoeff_succ,pow_succ,Cell.dilate_mul]
   exact ih _ (verschiebung_injective _ _ h)
lemma wProj_support (x:WittVector p A) (i:ℕ):
  A.pr.proj P (U.dilate ((p:ℝ)^i)) ((A.wProj P U x).coeff i) =
   (A.wProj P U x).coeff i:=
 A.support_coeff P U (A.wProj_mono P le_rfl x) i
end BandAlg
variable {A:BandAlg (CPlus p)}
namespace WQuiet
variable {k:ℕ} {x:WittVector p A}
lemma coeff_proj (h:WQuiet k x) (P:Page) (U:Cell):
  (A.wProj P U x).coeff k=A.pr.proj P (U.dilate ((p:ℝ)^k)) (x.coeff k):=by
 induction k generalizing x U with
 | zero => simp [A.wProj_coeff_zero]
 | succ k ih =>
   obtain ⟨y,rfl⟩:=exists_verschiebung (h 0 (by omega))
   rw [A.wProj_verschiebung,verschiebung_coeff_succ,verschiebung_coeff_succ,pow_succ,
    Cell.dilate_mul]
   exact ih (wQuiet_verschiebung.mp h) _
lemma proj (h:WQuiet k x) (P:Page) (U:Cell):WQuiet k (A.wProj P U x):=by
 intro i hi
 rw [(h.mono hi.le).coeff_proj,h i hi,map_zero]
end WQuiet
namespace BandAlg
variable (A) (P:Page) (U:Cell)
lemma norm_wProj_coeff {x:WittVector p (BallRing A)} {k:ℕ}
  (h:map (Ideal.Quotient.mk (Ideal.span {(p:BallRing A)^k})) x=0) (i:ℕ):
  ‖(A.wProj P U (map (ballRing A).subtype x)).coeff i‖ ≤ (p:ℝ)⁻¹^k:=by
 let Q:=Ideal.Quotient.mk (Ideal.span {(p:BallRing A)^k})
 have zero (a):Q a=0 ↔ ‖(a:A)‖ ≤ (p:ℝ)⁻¹^k:=by
  unfold Q; rw [Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,BallRing.p_pow_dvd]; rfl
 have base (z) (hz:map Q (z:WittVector p _)=0) : ‖(z.coeff 0:A)‖ ≤ (p:ℝ)⁻¹^k:=by
  rw [← zero, ← map_coeff,hz,zero_coeff]
 induction i generalizing x U with
 | zero =>
   rw [wProj_coeff_zero,map_coeff]
   exact (A.proj_norm_le ..).trans (base x h)
 | succ i ih =>
   obtain ⟨s,hs,hu⟩:=U.exists_tiles_mem
   let a (V:Cell):BallRing A:=
    ⟨A.pr.proj P V (x.coeff 0),(A.proj_norm_le ..).trans (x.coeff 0).prop⟩
   let f V:=teichmuller (p:ℕ) (a V)
   have h0:(x - ∑ V∈s,f V).coeff 0=0:=by
    change constantCoeff (x-_)=_
    rw [map_sub,map_sum,sub_eq_zero]
    apply (ballRing A).subtype_injective
    rw [map_sum]
    simpa only [A.pr.proj_top] using! (A.pr.proj_tiling P hs ↑(x.coeff 0)).symm
   obtain ⟨y,hy⟩:=exists_verschiebung h0
   have gy:map Q y=0:=by
    have gz (V):Q (a V)=0:=(zero _).mpr ((A.proj_norm_le ..).trans (base x h))
    apply verschiebung_injective
    rw [← map_verschiebung,hy,map_sub,map_sum]
    change map Q x=0 at h
    simp [h,f,gz]
   have fixed (V):A.wProj P V (map (ballRing A).subtype (f V))=map (ballRing A).subtype (f V):=by
    rw [show f V=teichmuller _ _ from rfl,map_teichmuller]
    exact A.wProj_teich P V (A.pr.proj_idem ..)
   rw [(eq_sub_iff_add_eq'.mp hy).symm,map_add,map_add,map_sum,map_sum,
    Finset.sum_eq_single_of_mem U hu]
   · rw [fixed,map_verschiebung,wProj_verschiebung,show f U=teichmuller _ _ from rfl,
      map_teichmuller,wcoeff_succ]
     exact ih _ gy
   · intro V hv ne
     rw [← fixed V]
     exact A.wPrism.proj_disjoint (hs.disjoint hu hv ne.symm) P _
lemma exists_wProj_ball (x:WittVector p (BallRing A)):
  ∃ y:WittVector p (BallRing A),
   map (ballRing A).subtype y=A.wProj P U (map (ballRing A).subtype x):=by
 let z:=A.wProj P U (map (ballRing A).subtype x)
 have hz (i) : ‖z.coeff i‖ ≤ 1:=by
  rw [← pow_zero (p:ℝ)⁻¹]
  apply A.norm_wProj_coeff
  exact WittVector.ext (fun i => by rw [map_coeff,zero_coeff,
   Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,pow_zero]; exact one_dvd _)
 exact ⟨WittVector.mk p (fun i => ⟨z.coeff i,hz i⟩),WittVector.ext (fun i => rfl)⟩
def wbProj (x:WittVector p (BallRing A)):WittVector p (BallRing A):=
 (A.exists_wProj_ball P U x).choose
lemma map_wbProj (x:WittVector p (BallRing A)):
  map (ballRing A).subtype (A.wbProj P U x)=A.wProj P U (map (ballRing A).subtype x):=
 (A.exists_wProj_ball P U x).choose_spec
lemma wbProj_sub (x y:WittVector p (BallRing A)):
  A.wbProj P U (x-y)=A.wbProj P U x-A.wbProj P U y:=by
 apply map_injective _ (ballRing A).subtype_injective
 rw [map_wbProj,map_sub,map_sub,map_sub,map_wbProj,map_wbProj]
lemma frobenius_wbProj (x:WittVector p (BallRing A)):
  WittVector.frobenius (A.wbProj P U x) =
   A.wbProj P (U.dilate p) (WittVector.frobenius x):=by
 apply map_injective _ (ballRing A).subtype_injective
 rw [(frobenius_isPoly p).map,map_wbProj,map_wbProj,(frobenius_isPoly p).map,
  frobenius_wProj]
lemma wbProj_residue {x y:WittVector p (BallRing A)}
  (h:map (Ideal.Quotient.mk (Ideal.span {(p:BallRing A)})) x =
   map (Ideal.Quotient.mk _) y):
  map (Ideal.Quotient.mk (Ideal.span {(p:BallRing A)})) (A.wbProj P U x) =
   map (Ideal.Quotient.mk _) (A.wbProj P U y):=by
 rw [← sub_eq_zero, ← map_sub, ← wbProj_sub]
 apply WittVector.ext
 intro i
 rw [map_coeff,zero_coeff,Ideal.Quotient.eq_zero_iff_mem,Ideal.mem_span_singleton,
  ← pow_one (p:BallRing A),BallRing.p_pow_dvd]
 change ‖(ballRing A).subtype _‖ ≤ _
 rw [← map_coeff,map_wbProj]
 exact A.norm_wProj_coeff _ _ (by rw [pow_one,map_sub,h,sub_self]) i
end BandAlg
end
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
open WittVector Filter
variable {p:Nat.Primes}
namespace Font
variable {A:Type*} [NormedCommRing A] [WNice A] [WPrime p A]
def liftBall (h:ℕ) (x:Font p A):WittVector p (BallRing A):=
 mk p fun i => Tilt.sharpPlus (Tilt.phi (i-(h:ℤ)) (x.digit i))
def liftW (h:ℕ) (x:Font p A):WittVector p A:=
 map (ballRing A).subtype (liftBall h x)
lemma coeff_liftW (h:ℕ) (x:Font p A) (i:ℕ):
  (liftW h x).coeff i=Tilt.sharp (Tilt.phi (i-(h:ℤ)) (x.digit i)):=rfl
lemma map_liftBall (h:ℕ) (x:Font p A):
  map (Ideal.Quotient.mk _) (liftBall h x)=stage h x:=
 WittVector.ext fun i => by rw [coeff_stage]; exact Tilt.mk_sharpPlus _
lemma ghost_lift_bound (x:Font p A) (j:ℤ) (n h:ℕ) (hn:(n:ℤ)=j+h)
  (z:WittVector p (BallRing A)) (hz:map (Ideal.Quotient.mk _) z=stage h x):
  Deep ((n+1:ℕ)*Real.log p)
   (ghost j x-ghostComponent n (map (ballRing A).subtype z)):=by
 have hg:=ghost_approx x j n h hn
 rw [← hz,ghostComponentModPPow_map_mk,Ideal.Quotient.eq,
  Ideal.span_singleton_pow,Ideal.mem_span_singleton,BallRing.p_pow_dvd] at hg
 rw [ghost_map,Deep,neg_mul_eq_mul_neg,Real.exp_nat_mul,Ink.exp_neg_logp]
 exact hg
end Font
def wScale (p:Nat.Primes) (h:ℕ):ℝ:=((p:ℝ)^h)⁻¹
lemma wScale_pos (p:Nat.Primes) (h:ℕ):0<wScale p h:=
 inv_pos.mpr (pow_pos (Ink.p_pos _) _)
lemma wScale_mul (p:Nat.Primes) (h i:ℕ):
  (p:ℝ)^i*wScale p h=(p:ℝ)^(i-(h:ℤ)):=by
 rw [wScale,sub_eq_add_neg,zpow_add₀ (Ink.p_pos p).ne',zpow_neg,
  zpow_natCast,zpow_natCast]
lemma wScale_succ (p:Nat.Primes) (h:ℕ):
  (p:ℝ)*wScale p (h+1)=wScale p h:=by
 rw [wScale,pow_succ,mul_inv_rev,mul_inv_cancel_left₀ (Ink.p_pos p).ne',wScale]
def wPrecise (p:Nat.Primes) (h k:ℕ) (b:ℝ):Prop:=
 ∀ i<k,((p:ℝ)^i*wScale p h)*b≤Real.log p
lemma wPrecise.mono {h k m:ℕ} {a b:ℝ} (h':wPrecise p h k b)
  (le:m≤k) (hab:a≤b):
  wPrecise p h m a:=fun _ hi =>
 (mul_le_mul_of_nonneg_left hab (mul_pos (pow_pos (Ink.p_pos _) _) (wScale_pos ..)).le).trans
  (h' _ (hi.trans_le le))
lemma eventually_wPrecise (p:Nat.Primes) (k:ℕ) (b:ℝ):
  ∀ᶠ h in atTop,wPrecise p h k b:=by
 simp only [wPrecise, ← Finset.mem_range,eventually_all_finset]
 intro i _
 have hz:Tendsto (fun h => (p:ℝ)^i*wScale p h*b) atTop (nhds 0):=by
  simpa [wScale] using ((WPrime.tendsto_pow p).const_mul ((p:ℝ)^i)).mul_const b
 exact hz.eventually_le_const (Ink.logp_pos _)
lemma exists_wPrecise (p:Nat.Primes) (k:ℕ) (b:ℝ) : ∃ h,wPrecise p h k b:=
 (eventually_wPrecise ..).exists
lemma Font.deep_lift {A:Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
  (x:Font p A) (h:ℕ) (z:WittVector p (BallRing A))
  (hz:map (Ideal.Quotient.mk _) z=stage h x)
  (i:ℕ) {b:ℝ} (hb:((p:ℝ)^i*wScale p h)*b≤Real.log p):
  Deep (((p:ℝ)^i*wScale p h)*b) ((map (ballRing A).subtype z).coeff i) ↔
   Deep b (x.digit i):=by
 rw [← map_liftBall] at hz
 have he:=congrArg (fun s => s.coeff i) hz
 rw [map_coeff,map_coeff,Ideal.Quotient.eq,Ideal.mem_span_singleton,
  ← pow_one (p:BallRing A),BallRing.p_pow_dvd,pow_one, ← Ink.exp_neg_logp] at he
 change Deep (Real.log p) ((map (ballRing A).subtype z).coeff i-(liftW h x).coeff i) at he
 rw [(he.mono hb).iff_of_sub,coeff_liftW,wScale_mul,Deep,Tilt.norm_sharp,
  ← Deep,Tilt.deep_phi]
namespace BandAlg
open Font
variable (A:BandAlg (CPlus p)) (P:Page) (U:Cell)
def ProjectsStages (x y:Font p A):Prop:=
 ∀ h,map (Ideal.Quotient.mk _) (A.wbProj P (U.dilate (wScale p h)) (liftBall h x)) =
  stage h y
lemma projectsStages_exists (x:Font p A):
  ∃ y,A.ProjectsStages P U x y:=by
 let f (h:ℕ):WittVector p (ModP (BallRing A) p):=
  map (Ideal.Quotient.mk _) (A.wbProj P (U.dilate (wScale p h)) (liftBall h x))
 have compat (h):WittVector.frobenius (f (h+1))=f h:=by
  unfold f
  rw [← (frobenius_isPoly p).map,frobenius_wbProj, ← Cell.dilate_mul,wScale_succ]
  apply A.wbProj_residue
  rw [(frobenius_isPoly p).map,map_liftBall,map_liftBall,stage_compat]
 obtain ⟨y,hy⟩:=stageSurj f compat
 exact ⟨y,fun h => (hy h).symm⟩
lemma projectsStages_ghost {x y:Font p A} (hy:A.ProjectsStages P U x y) (j:ℤ):
  ghost j y=A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x):=by
 apply Deep.eq; intro b
 obtain ⟨k,hk⟩:=exists_nat_gt (b/Real.log p)
 let n:=k+j.toNat
 let h:=k+(-j).toNat
 have hn:(n:ℤ)=j+h:=by unfold n h; omega
 have hb:b≤((n+1:ℕ):ℝ)*Real.log p:=
  (div_le_iff₀ (Ink.logp_pos _)).mp (hk.le.trans (Nat.cast_le.mpr (by unfold n; omega)))
 have fy:=ghost_lift_bound y j n h hn _ (hy h)
 have fx:=A.deep_proj P (U.dilate ((p:ℝ)^j))
  (ghost_lift_bound x j n h hn _ (map_liftBall ..))
 rw [map_wbProj,ghost_wProj, ← Cell.dilate_mul,wScale_mul,
  show (n:ℤ)-h=j by omega] at fy
 rw [map_sub] at fx
 simpa using (fy.sub fx).mono hb
lemma exists_font_proj_impl (x:Font p A):
  ∃ y:Font p A, ∀ j,ghost j y=A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x):=
 (A.projectsStages_exists P U x).imp fun _ => A.projectsStages_ghost P U
lemma deep_wProj_aux {x y:Font p A}
  (hy : ∀ j,ghost j y=A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x))
  (h i:ℕ) {b:ℝ} (hb:((p:ℝ)^i*wScale p h)*b≤Real.log p):
  Deep (((p:ℝ)^i*wScale p h)*b)
   ((A.wProj P (U.dilate (wScale p h)) (liftW h x)).coeff i) ↔
   Deep b (y.digit i):=by
 obtain ⟨z,hz⟩:=A.projectsStages_exists P U x
 have e:y=z:=ext_ghost fun j => (hy j).trans (A.projectsStages_ghost P U hz j).symm
 rw [e,liftW, ← map_wbProj]
 exact deep_lift z h _ (hz h) i hb
end BandAlg
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H
section
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
variable (j i:ℤ) (σ:K →+* CPlus p)
namespace Ink
open Twist
lemma exists_beta:
  ∃ b:Twist (Ink p) K, ∀ {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A],
   ∀ x:Twist (Font p A) K,base _ b∣x ↔ eval 0 σ x=0:=by
 exact exists_beta_impl σ
def beta:Twist (Ink p) K:=
 phi (-j) (exists_beta σ).choose
lemma phi_beta:phi i (beta j σ)=beta (j-i) σ:=by
 rw [beta,beta, ← phi_add,show i + -j = -(j-i) by abel]
lemma base_beta_dvd {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
  (x:Twist (Font p A) K):
  base _ (beta j σ)∣x ↔ eval j σ x=0:=by
 have h:=(exists_beta σ).choose_spec (phi j x)
 rw [eval_phi,zero_add] at h
 rw [← h,beta, ← phi_base]
 nth_rw 1 [← map_dvd_iff (phi (p:=p) (A:=A) (K:=K) j)]
 simp [← phi_add]
lemma beta_dvd (x:Twist (Ink p) K):
  beta j σ∣x ↔ eval j σ x=0:=by simpa using base_beta_dvd j σ x
@[simp] lemma eval_beta:eval j σ (beta j σ)=0:=(beta_dvd ..).mp dvd_rfl
end Ink
namespace Twist
open Ink
variable {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
def Tag (m:ℕ) (x:Twist (Font p A) K):Prop:=
 base _ (beta j σ)^m∣x
def Tint (m:ℕ) (b:ℝ) (x:Twist (Font p A) K):Prop:=
 ∃ y,Tag j σ m (x-shade p b•y)
variable {j σ} {m n:ℕ} {a b:ℝ} {x y:Twist (Font p A) K}
namespace Tag
lemma mono (hx : Tag j σ m x) (hm : n ≤ m) : Tag j σ n x :=
 dvd_trans (pow_dvd_pow _ hm) hx
@[simp] lemma zero:Tag j σ m (0:Twist (Font p A) K):=dvd_zero _
@[simp] lemma zero_order:Tag j σ 0 x:=by simp [Tag]
lemma one_order:Tag j σ 1 x ↔ eval j σ x=0:=by rw [Tag,pow_one,base_beta_dvd]
lemma ink {x:Twist (Ink p) K}:Tag j σ m x ↔ beta j σ^m∣x:=by rw [Tag,base_self]
lemma eval_zero (hx : Tag j σ m x) (hm : 0 < m) : eval j σ x = 0 :=
 one_order.mp (hx.mono hm)
lemma add (hx:Tag j σ m x) (hy:Tag j σ m y):Tag j σ m (x+y):=dvd_add hx hy
lemma neg (hx:Tag j σ m x):Tag j σ m (-x):=dvd_neg.mpr hx
lemma sum {ι:Type*} {s:Finset ι} {f:ι → Twist (Font p A) K} (h : ∀ i∈s,Tag j σ m (f i)):
  Tag j σ m (∑ i∈s,f i):=Finset.dvd_sum h
lemma mul_left (hy:Tag j σ m y) (x:Twist (Font p A) K):Tag j σ m (x*y):=
 dvd_mul_of_dvd_right hy _
lemma mul_right (hx:Tag j σ m x) (y:Twist (Font p A) K):Tag j σ m (x*y):=
 dvd_mul_of_dvd_left hx _
lemma mul (hx:Tag j σ m x) (hy:Tag j σ n y):Tag j σ (m+n) (x*y):=by
 rw [Tag,pow_add]; exact mul_dvd_mul hx hy
lemma pow (hx:Tag j σ m x) (n:ℕ):Tag j σ (m*n) (x^n):=by
 rw [Tag,pow_mul]; exact pow_dvd_pow_of_dvd hx _
lemma base {x:Twist (Ink p) K} (hx:Tag j σ m x):
  Tag j σ m (base (Font p A) x):=by
 rw [Tag, ← map_pow]; exact map_dvd _ (ink.mp hx)
lemma map {B:Type} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B] [FontFrame p B]
  (hx:Tag j σ m x) (f:Font p A →ₗ[Ink p] Font p B):
  Tag j σ m (mapLinear f x):=by
 rw [Tag, ← map_pow] at hx ⊢
 obtain ⟨y,rfl⟩:=hx
 rw [mapLinear_base_mul]; exact dvd_mul_right ..
lemma tint (hx:Tag j σ m x):Tint j σ m b x:=⟨0,by simpa⟩
end Tag
namespace Tint
lemma mono (hx : Tint j σ m b x) (hm : n ≤ m) (hab : a ≤ b) : Tint j σ n a x := by
 obtain ⟨y,hy⟩:=hx
 obtain ⟨z,hz⟩:=shade_dvd p hab
 rw [hz,mul_smul] at hy
 exact ⟨_,hy.mono hm⟩
@[simp] lemma zero:Tint j σ m b (0:Twist (Font p A) K):=Tag.zero.tint
@[simp] lemma zero_order:Tint j σ 0 b x:=Tag.zero_order.tint
lemma nonpos (hb:b≤0):Tint j σ m b x:=
 ⟨x,by rw [shade_of_nonpos p hb,one_smul,sub_self]; exact Tag.zero⟩
@[simp] lemma zero_bound:Tint j σ m 0 x:=nonpos le_rfl
@[simp] lemma posPart:Tint j σ m b⁺ x ↔ Tint j σ m b x:=by simp [Tint]
lemma shade_smul (x:Twist (Font p A) K):Tint j σ m b (shade p b•x):=⟨x,by simp⟩
lemma add (hx:Tint j σ m b x) (hy:Tint j σ m b y):Tint j σ m b (x+y):=by
 obtain ⟨u,hu⟩:=hx
 obtain ⟨v,hv⟩:=hy
 exact ⟨u+v,by rw [smul_add,add_sub_add_comm]; exact hu.add hv⟩
lemma neg (hx:Tint j σ m b x):Tint j σ m b (-x):=by
 obtain ⟨u,hu⟩:=hx
 exact ⟨-u,by rw [smul_neg]; simpa [sub_eq_add_neg,add_comm] using hu.neg⟩
lemma mul_left (hy:Tint j σ m b y) (x:Twist (Font p A) K):Tint j σ m b (x*y):=by
 obtain ⟨v,hv⟩:=hy
 exact ⟨x*v,by rw [← mul_smul_comm, ← mul_sub]; exact hv.mul_left x⟩
lemma mul_right (hx:Tint j σ m b x) (y:Twist (Font p A) K):Tint j σ m b (x*y):=by
 rw [mul_comm]; exact hx.mul_left y
lemma mul_order (hx:Tint j σ m b x) (hy:Tint j σ n b y):
  Tint j σ (m+n) b (x*y):=by
 obtain ⟨u,hu⟩:=hx
 obtain ⟨v,hv⟩:=hy
 refine ⟨u*y+(x-shade p b•u)*v, ?_⟩
 rw [smul_add, ← smul_mul_assoc,sub_add_eq_sub_sub, ← sub_mul, ← mul_smul_comm, ← mul_sub]
 exact hu.mul hv
lemma mul (hx:Tint j σ m a x) (hy:Tint j σ m b y):
  Tint j σ m (a+b) (x*y):=by
 rcases le_total a 0 with h|h
 · exact (hy.mul_left x).mono le_rfl (by linarith)
 rcases le_total b 0 with h'|h'
 · exact (hx.mul_right y).mono le_rfl (by linarith)
 obtain ⟨u,hu⟩:=hx
 obtain ⟨v,hv⟩:=hy
 refine ⟨u*v, ?_⟩
 rw [shade_add p h h',mul_smul, ← mul_smul_comm, ← smul_mul_assoc]
 simpa only [sub_mul,mul_sub,sub_add_sub_cancel] using
  (hu.mul_right y).add (hv.mul_left (shade p a•u))
lemma map {B:Type} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B] [FontFrame p B]
  (hx:Tint j σ m b x) (f:Font p A →ₗ[Ink p] Font p B):
  Tint j σ m b (mapLinear f x):=by
 obtain ⟨u,h⟩:=hx
 exact ⟨mapLinear f u,by rw [← map_smul, ← map_sub]; exact h.map f⟩
end Tint
variable (j σ) (A:Type) [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
 [FontFrame p A]
def tagIdeal (m:ℕ):Ideal (Twist (Font p A) K):=
 Ideal.span {base _ (beta j σ)^m}
def tintIdeal (m:ℕ) (b:ℝ):Ideal (Twist (Font p A) K):=
 tagIdeal j σ A m⊔Ideal.span {algebraMap _ _ (shade p b)}
variable {j σ A} {x:Twist (Font p A) K}
lemma mem_tagIdeal:x∈tagIdeal j σ A m ↔ Tag j σ m x:=
 Ideal.mem_span_singleton
lemma mem_tintIdeal:x∈tintIdeal j σ A m b ↔ Tint j σ m b x:=by
 rw [tintIdeal,Submodule.mem_sup]
 simp only [mem_tagIdeal,Ideal.mem_span_singleton,Tint,smul_eq]
 constructor
 · rintro ⟨u,h,_,⟨v,rfl⟩,rfl⟩
   exact ⟨v,by simpa⟩
 · exact fun ⟨v,h⟩ => ⟨_,h,_,⟨v,rfl⟩,sub_add_cancel ..⟩
end Twist
end
section
open NumberField
namespace BandAlg
section
open Font
variable {p:Nat.Primes} (A:BandAlg (CPlus p)) (P:Page) (U V:Cell)
lemma exists_font_proj (x:Font p A):
  ∃ y:Font p A, ∀ j,ghost j y=A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x):=by
 exact A.exists_font_proj_impl ..
def fontPrism:Prism (Font p A):=
 A.pr.induce ghost (fun _ _ => ext_ghost) (fun j => (p:ℝ)^j) (Ink.pz_pos p)
  (fun P U x => (A.exists_font_proj P U x).choose)
  (fun j P U x => (A.exists_font_proj P U x).choose_spec j)
lemma fontPrism_spec (x:Font p A) (j:ℤ):
  ghost j (A.fontPrism.proj P U x) =
   A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x):=
 (A.exists_font_proj P U x).choose_spec j
def fontProj:Font p A →ₗ[Ink p] Font p A where
 __:=A.fontPrism.proj P U
 map_smul' r x:=by
  change A.fontPrism.proj P U (r•x)=r•A.fontPrism.proj P U x
  apply ext_ghost; intro j
  rw [fontPrism_spec,ghost_smul,ghost_smul,proj_smul,fontPrism_spec]
lemma fontPrism_proj (x:Font p A):A.fontPrism.proj P U x=A.fontProj P U x:=rfl
lemma ghost_fontProj (x:Font p A) (j:ℤ):
  ghost j (A.fontProj P U x)=A.pr.proj P (U.dilate ((p:ℝ)^j)) (ghost j x):=
 fontPrism_spec ..
lemma ghost_zero_fontProj (x:Font p A):
  ghost 0 (A.fontProj P U x)=A.pr.proj P U (ghost 0 x):=by simp [ghost_fontProj]
lemma phi_fontProj (x:Font p A) (j:ℤ):
  phi j (A.fontProj P U x)=A.fontProj P (U.dilate ((p:ℝ)^j)) (phi j x):=by
 apply ext_ghost; intro i
 simp [ghost_phi,ghost_fontProj,zpow_add₀ (Ink.p_pos p).ne',Cell.dilate_mul]
end
open Twist
variable {p:Nat.Primes} (A:BandAlg (CPlus p)) (P:Page) (U V:Cell)
variable {K:Type} [Field K]
def twistProj:Twist (Font p A) K →ₗ[Ink p] Twist (Font p A) K:=
 mapLinear (A.fontProj P U)
lemma coeff_twistProj {ι:Type*} (b:Module.Basis ι ℤ (𝓞 K)) (i:ι)
  (x:Twist (Font p A) K):
  coeff b i (A.twistProj P U x)=A.fontProj P U (coeff b i x):=
 coeff_mapLinear ..
lemma twistProj_simple (r:Font p A) (x:𝓞 K):
  A.twistProj P U (r•inc _ x)=A.fontProj P U r•inc _ x:=
 mapLinear_simple ..
lemma twistProj_base_mul (x:Twist (Ink p) K) (y:Twist (Font p A) K):
  A.twistProj P U (base (Font p A) x*y)=base _ x*A.twistProj P U y:=
 mapLinear_base_mul ..
lemma twistProj_inc_mul (x:𝓞 K) (y:Twist (Font p A) K):
  A.twistProj P U (inc _ x*y)=inc _ x*A.twistProj P U y:=
 mapLinear_inc_mul ..
lemma eval_twistProj (x:Twist (Font p A) K) (j:ℤ) (σ:K →+* CPlus p):
  eval j σ (A.twistProj P U x)=A.pr.proj P (U.dilate ((p:ℝ)^j)) (eval j σ x):=by
 induction x using Twist.induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x =>
   rw [twistProj_simple,eval_smul,eval_smul,eval_inc,ghost_fontProj,mul_comm,
    mul_comm (Font.ghost _ _), ← Algebra.smul_def, ← Algebra.smul_def,proj_smul]
lemma phi_twistProj (x:Twist (Font p A) K) (j:ℤ):
  phi j (A.twistProj P U x)=A.twistProj P (U.dilate ((p:ℝ)^j)) (phi j x):=by
 induction x using Twist.induction with
 | zero => simp
 | add _ _ ih jh => simp [ih,jh]
 | simple r x => simp [phi_smul,phi_inc,twistProj_simple,phi_fontProj]
variable [NumberField K]
variable (K) in
def twistPrism:Prism (Twist (Font p A) K):=
 A.pr.induce (fun j:ℤ×(K →+* CPlus p) => eval j.1 j.2)
  (fun _ _ h => ext_eval fun j σ => h (j,σ)) (fun j => (p:ℝ)^j.1)
  (fun _ => Ink.pz_pos ..) (fun P U x => A.twistProj P U x) (fun _ _ _ _ => eval_twistProj ..)
lemma twistPrism_proj (x:Twist (Font p A) K):
  (A.twistPrism K).proj P U x=A.twistProj P U x:=rfl
section
variable (x:Font p A)
@[simp] lemma fontProj_top:A.fontProj P ⊤ x=x:=
 A.fontPrism.proj_top P x
@[simp] lemma fontProj_bot:A.fontProj P ⊥ x=0:=
 A.fontPrism.proj_bot P x
lemma fontProj_proj:
  A.fontProj P U (A.fontProj P V x)=A.fontProj P (U⊓V) x:=
 A.fontPrism.proj_proj P U V x
@[simp] lemma fontProj_idem:
  A.fontProj P U (A.fontProj P U x)=A.fontProj P U x:=
 A.fontPrism.proj_idem P U x
variable {U V}
lemma fontProj_mono (h:U≤V):
  A.fontProj P U (A.fontProj P V x)=A.fontProj P U x:=by
 rw [fontProj_proj,inf_eq_left.mpr h]
end
section
variable (x:Twist (Font p A) K)
@[simp] lemma twistProj_top:A.twistProj P ⊤ x=x:=
 (A.twistPrism K).proj_top P x
@[simp] lemma twistProj_bot:A.twistProj P ⊥ x=0:=
 (A.twistPrism K).proj_bot P x
lemma twistProj_proj:
  A.twistProj P U (A.twistProj P V x)=A.twistProj P (U⊓V) x:=
 (A.twistPrism K).proj_proj P U V x
@[simp] lemma twistProj_idem:
  A.twistProj P U (A.twistProj P U x)=A.twistProj P U x:=
 (A.twistPrism K).proj_idem P U x
variable {U V}
lemma twistProj_mono (h:U≤V):
  A.twistProj P U (A.twistProj P V x)=A.twistProj P U x:=by
 rw [twistProj_proj,inf_eq_left.mpr h]
lemma twistProj_one_eq_zero (h:0∉U):A.twistProj P U (1:Twist (Font p A) K)=0:=
 (A.twistPrism K).proj_one_eq_zero h P
lemma twistProj_band (Q:Page) (e:Axis) (a b:ℝ):
  A.twistProj P (.band e a b) x=A.twistProj Q (.band e a b) x:=
 (A.twistPrism K).proj_band P Q _ _ _ x
lemma twistProj_cut_add (d:Plane) {b:ℝ} (hb:b≠0):
  A.twistProj P (.cut d b) x+A.twistProj P (.cut (-d) (-b)) x=x:=
 (A.twistPrism K).proj_cut_add P x d hb
end
variable {U}
lemma twistProj_const_eq_zero (r:Twist (Ink p) K) (h:0∉U):
  A.twistProj P U (base _ r)=0:=by
 simpa [A.twistProj_one_eq_zero _ h] using A.twistProj_base_mul P U r 1
end BandAlg
end
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
open Filter Topology
def cells (q:Plane):Filter Cell where
 sets:={s | ∃ U:Cell,q∈U ∧ ∀ V:Cell,q∈V → V≤U → V∈s}
 univ_sets:=⟨⊤,Cell.mem_top _,fun _ _ _ => Set.mem_univ _⟩
 sets_of_superset:=fun ⟨U,h,h'⟩ le => ⟨U,h,fun V m r => le (h' V m r)⟩
 inter_sets:=fun ⟨U,h,h'⟩ ⟨V,g,g'⟩ => ⟨U⊓V,Cell.mem_inf.mpr ⟨h,g⟩,fun W m r =>
  ⟨h' W m (r.trans inf_le_left),g' W m (r.trans inf_le_right)⟩⟩
variable {q:Plane} {U V:Cell}
lemma eventually_cells {p:Cell → Prop}:
  (∀ᶠ V in cells q,p V) ↔ ∃ U:Cell,q∈U ∧ ∀ V:Cell,q∈V → V≤U → p V:=
 Iff.rfl
instance:(cells q).NeBot:=
 ⟨fun h => by
  have hh : ∀ᶠ _ in cells q,False:=by simp [h]
  obtain ⟨U,m,b⟩:=eventually_cells.mp hh
  exact b U m le_rfl⟩
lemma cells_mem (q:Plane) : ∀ᶠ V in cells q,q∈V:=
 ⟨⊤,Cell.mem_top _,fun _ m _ => m⟩
lemma cells_le (m:q∈U) : ∀ᶠ V in cells q,V≤U:=
 ⟨U,m,fun _ _ h => h⟩
lemma cells_exists {p:Cell → Prop} (h : ∀ᶠ V in cells q,p V):
  ∃ V:Cell,q∈V∧p V:=((cells_mem q).and h).exists
variable {p:Nat.Primes} {A:BandAlg (CPlus p)} {P:Page}
variable {K:Type} [Field K] [NumberField K] {j:ℤ} {σ:K →+* CPlus p} {k k':ℕ} {a b:ℝ}
namespace Twist
variable {x:Twist (Font p A) K}
lemma Tag.proj (hx:Tag j σ k x) (P:Page) (U:Cell):
  Tag j σ k (A.twistProj P U x):=hx.map (A.fontProj P U)
lemma Tag.refine_cell (hx:Tag j σ k (A.twistProj P U x)) (le:V≤U):
  Tag j σ k (A.twistProj P V x):=by
 rw [← A.twistProj_mono _ _ le]; exact hx.proj _ _
lemma Tint.proj (hx:Tint j σ k b x) (P:Page) (U:Cell):
  Tint j σ k b (A.twistProj P U x):=hx.map (A.fontProj P U)
lemma Tint.refine_cell (hx:Tint j σ k b (A.twistProj P U x)) (le:V≤U):
  Tint j σ k b (A.twistProj P V x):=by
 rw [← A.twistProj_mono _ _ le]; exact hx.proj _ _
end Twist
namespace Font
variable {x:Font p A}
lemma Depth.proj (hx:Depth k b x) (P:Page) (U:Cell):
  Depth k b (A.fontProj P U x):=hx.map (A.fontProj P U)
lemma Depth.refine_cell (hx:Depth k b (A.fontProj P U x)) (le:V≤U):
  Depth k b (A.fontProj P V x):=by
 rw [← A.fontProj_mono _ _ le]; exact hx.proj _ _
end Font
namespace BandAlg
section
variable (A P)
def GDepth (q:Plane) (k:ℕ) (b:ℝ) (x:Font p A):Prop:=
 ∀ a<b, ∃ U:Cell,q∈U∧Font.Depth k a (A.fontProj P U x)
def GTint (q:Plane) (j:ℤ) (σ:K →+* CPlus p) (m:ℕ) (b:ℝ)
  (x:Twist (Font p A) K):Prop:=
 ∀ a<b, ∃ U:Cell,q∈U∧Twist.Tint j σ m a (A.twistProj P U x)
end
namespace GDepth
open Font
variable {x y:Font p A}
lemma mono (hx:A.GDepth P q k b x) (hk:k'≤k) (hab:a≤b):A.GDepth P q k' a x:=by
 intro c lt
 obtain ⟨U,m,h⟩:=hx c (lt.trans_le hab)
 exact ⟨U,m,h.mono hk le_rfl⟩
lemma of (m:q∈U) (hx:Depth k b (A.fontProj P U x)):A.GDepth P q k b x:=
 fun _ lt => ⟨U,m,hx.mono le_rfl lt.le⟩
lemma of_total (hx:Depth k b x):A.GDepth P q k b x:=
 .of (Cell.mem_top q) (by simpa)
@[simp] lemma zero:A.GDepth P q k b 0:=of_total .zero
@[simp] lemma zero_count:A.GDepth P q 0 b x:=of_total .zero_count
lemma nonpos (hb:b≤0):A.GDepth P q k b x:=of_total (.nonpos hb)
@[simp] lemma zero_bound:A.GDepth P q k 0 x:=nonpos le_rfl
lemma of_forall_lt (h : ∀ a<b,A.GDepth P q k a x):A.GDepth P q k b x:=by
 intro _ lt
 obtain ⟨_,u,v⟩:=exists_between lt
 exact h _ v _ u
lemma near (hx:A.GDepth P q k b x) (lt:a<b):
  ∀ᶠ r in 𝓝 q,A.GDepth P r k a x:=by
 obtain ⟨U,m,h⟩:=hx a lt
 exact (U.isOpen.eventually_mem m).mono fun _ m' => of m' h
lemma cells (hx:A.GDepth P q k b x) (lt:a<b):
  ∀ᶠ U in cells q,Depth k a (A.fontProj P U x):=by
 obtain ⟨U,m,h⟩:=hx a lt
 exact ⟨U,m,fun _ _ le => h.refine_cell le⟩
lemma add (hx:A.GDepth P q k b x) (hy:A.GDepth P q k b y):A.GDepth P q k b (x+y):=by
 intro _ lt
 apply cells_exists
 filter_upwards [hx.cells lt,hy.cells lt] with U h g
 rw [map_add]; exact h.add g
lemma neg (hx:A.GDepth P q k b x):A.GDepth P q k b (-x):=by
 intro _ lt
 obtain ⟨U,m,h⟩:=hx _ lt
 exact ⟨U,m,by rw [map_neg]; exact h.neg⟩
lemma sub (hx:A.GDepth P q k b x) (hy:A.GDepth P q k b y):A.GDepth P q k b (x-y):=
 sub_eq_add_neg x y ▸ hx.add hy.neg
lemma iff_of_sub (h:A.GDepth P q k b (x-y)):A.GDepth P q k b x ↔ A.GDepth P q k b y:=
 ⟨fun hx => by simpa using hx.sub h,fun hy => by simpa using h.add hy⟩
lemma smul (hx:A.GDepth P q k b x) (c:Ink p):A.GDepth P q k b (c•x):=by
 intro _ lt
 obtain ⟨U,m,h⟩:=hx _ lt
 exact ⟨U,m,by rw [map_smul]; exact h.smul _⟩
lemma phi (i:ℤ):A.GDepth P ((p:ℝ)^i•q) k ((p:ℝ)^i*b) (phi i x) ↔
  A.GDepth P q k b x:=by
 have hp:=Ink.pz_pos p i
 constructor
 · intro h a lt
   obtain ⟨V,m,g⟩:=h _ (mul_lt_mul_of_pos_left lt hp)
   refine ⟨V.dilate (((p:ℝ)^i)⁻¹),by simpa [Cell.mem_dilate], ?_⟩
   rwa [← Depth.phi i,phi_fontProj, ← Cell.dilate_mul,mul_inv_cancel₀ hp.ne',Cell.dilate_one]
 · intro h a lt
   obtain ⟨U,m,g⟩:=h _ ((div_lt_iff₀' hp).mpr lt)
   refine ⟨U.dilate ((p:ℝ)^i),(Cell.smul_mem_dilate hp.ne').mpr m, ?_⟩
   rwa [← Depth.phi i,phi_fontProj,mul_div_cancel₀ _ hp.ne'] at g
end GDepth
namespace GTint
open Twist
variable {x y:Twist (Font p A) K}
lemma mono (hx:A.GTint P q j σ k b x) (hk:k'≤k) (hab:a≤b):A.GTint P q j σ k' a x:=by
 intro c lt
 obtain ⟨U,m,h⟩:=hx c (lt.trans_le hab)
 exact ⟨U,m,h.mono hk le_rfl⟩
lemma of (m:q∈U) (hx:Tint j σ k b (A.twistProj P U x)):A.GTint P q j σ k b x:=
 fun _ lt => ⟨U,m,hx.mono le_rfl lt.le⟩
lemma of_total (hx:Tint j σ k b x):A.GTint P q j σ k b x:=
 .of (Cell.mem_top q) (by simpa)
@[simp] lemma zero:A.GTint P q j σ k b 0:=of_total .zero
@[simp] lemma zero_order:A.GTint P q j σ 0 b x:=of_total .zero_order
lemma nonpos (hb:b≤0):A.GTint P q j σ k b x:=of_total (.nonpos hb)
@[simp] lemma zero_bound:A.GTint P q j σ k 0 x:=nonpos le_rfl
lemma cells (hx:A.GTint P q j σ k b x) (lt:a<b):
  ∀ᶠ U in cells q,Tint j σ k a (A.twistProj P U x):=by
 obtain ⟨U,m,h⟩:=hx a lt
 exact ⟨U,m,fun _ _ le => h.refine_cell le⟩
lemma add (hx:A.GTint P q j σ k b x) (hy:A.GTint P q j σ k b y):A.GTint P q j σ k b (x+y):=by
 intro _ lt
 apply cells_exists
 filter_upwards [hx.cells lt,hy.cells lt] with U h g
 rw [map_add]; exact h.add g
lemma neg (hx:A.GTint P q j σ k b x):A.GTint P q j σ k b (-x):=by
 intro _ lt
 obtain ⟨U,m,h⟩:=hx _ lt
 exact ⟨U,m,by rw [map_neg]; exact h.neg⟩
end GTint
open Font
lemma GDepth.p_mul {x:Font p A}:
  A.GDepth P q (k+1) b ((p:Ink p)•x) ↔ A.GDepth P q k b x:=by
 simp only [GDepth,map_smul]
 simp only [Algebra.smul_def,map_natCast,Depth.p_mul]
open Twist
end BandAlg
namespace Listener
open Twist
variable {D:Type} (l:Listener D A) (x:D → Twist (Ink p) K)
end Listener
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H
section
open scoped RealInnerProductSpace
variable {K:Type} [NontriviallyNormedField K] {A B C:BandAlg K}
variable {D E:Type}
namespace Listener
def Moves (d:Plane) (l:Listener D A) (l':Listener D B):Prop:=
 ∃ s:Shuttle A B,
  ∀ (x:D → K) (P:Page) (U:Cell) (t:ℝ),
   (∀ q∈U,⟪d,q⟫≤t) →
   s.Rel t (A.pr.proj P U (l x)) (B.pr.proj P U (l' x))
namespace Moves
variable {d e:Plane} {l:Listener D A} {l':Listener D B} {l'':Listener D C}
variable {x:D → K} {P:Page} {U:Cell} {a b t:ℝ}
lemma deep (h:Moves d l l') (bound : ∀ q∈U,⟪d,q⟫≤t)
  (hx:Deep b (A.pr.proj P U (l x))):
  Deep (b-t) (B.pr.proj P U (l' x)):=by
 obtain ⟨s,hs⟩:=h
 exact s.loss (hs x P U t bound) hx
lemma germ_step {q:Plane} {F G:ℝ → Cell → Prop}
  (mono : ∀ c U V,F c U → V≤U → F c V)
  (step : ∀ c t U,(∀ q∈U,⟪d,q⟫≤t) → F c U → G (c-t) U)
  (h : ∀ a<b, ∃ U,q∈U∧F a U):
  ∀ a<b-⟪d,q⟫, ∃ U,q∈U∧G a U:=by
 intro a ha
 obtain ⟨t,ht,hlt⟩:=exists_between (show ⟪d,q⟫<b-a by linarith)
 obtain ⟨v,hv,hv',hn⟩ : ∃ v,⟪d,q⟫<v∧v≤t∧v≠0:=by
  by_cases ht':t=0
  · obtain ⟨v,hv,hv'⟩:=exists_between ht
    exact ⟨v,hv,hv'.le,ht' ▸ hv'.ne⟩
  exact ⟨t,ht,le_rfl,ht'⟩
 obtain ⟨U,m,f⟩:=h (a+v) (by linarith)
 refine ⟨U ⊓ .cut d v,⟨m,(Cell.mem_cut hn).mpr hv⟩, ?_⟩
 rw [← add_sub_cancel_right a v]
 exact step _ _ _ (fun _ h => ((Cell.mem_cut hn).mp h.2).le) (mono _ _ _ f inf_le_left)
lemma collar_step {R:Type} [CommRing R] (r:Prism R) (z:R) (F:R → Prop) (t:ℝ)
  (add : ∀ x y,F x → F y → F (x+y))
  (bound : ∀ q∈U,⟪d+e,q⟫≤b)
  (near : ∀ V≤U, ∀ t',(∀ q∈V,⟪d,q⟫≤t') → F (r.proj P V z))
  (far : ∀ V≤U,(∀ q∈V,⟪e,q⟫≤t) → F (r.proj P V z)):
  F (r.proj P U z):=by
 obtain ⟨v,hv⟩:=exists_gt (max 0 (b-t))
 obtain ⟨hv,hv'⟩:=max_lt_iff.mp hv
 rw [← r.proj_cut_add P (r.proj P U z) d hv.ne',r.proj_proj,r.proj_proj]
 refine add _ _ (near _ inf_le_right v ?_) (far _ inf_le_right ?_)
 · exact fun _ h => ((Cell.mem_cut hv.ne').mp h.1).le
 · intro q h
   have hn:=(Cell.mem_cut (neg_ne_zero.mpr hv.ne')).mp h.1
   have hb:=bound q h.2
   rw [inner_neg_left] at hn
   rw [inner_add_left] at hb
   linarith
lemma zero (h:Moves d l l') (bound : ∀ q∈U,⟪d,q⟫≤t)
  (hx:A.pr.proj P U (l x)=0):B.pr.proj P U (l' x)=0:=by
 apply Deep.eq_zero
 intro a
 rw [← add_sub_cancel_right a t]
 exact h.deep bound (by simp [hx])
lemma zero_collar (h:Moves d l l') (side:Moves e l'' l')
  (bound : ∀ q∈U,⟪d+e,q⟫≤b) (hx:A.pr.proj P U (l x)=0):
  B.pr.proj P U (l' x)=0:=by
 let c := -Real.log ‖l'' x‖
 apply Deep.eq_zero
 intro a
 refine collar_step B.pr _ (Deep a) (c-a) (fun _ _ => Deep.add) bound ?_ ?_
 · intro V le t ht
   rw [h.zero ht (A.pr.proj_zero_mono le hx)]
   exact .zero _
 · intro V le ht
   rw [← sub_sub_cancel c a]
   exact side.deep ht (C.deep_proj _ _ (.of_log _))
end Moves
end Listener
open Font
variable {p:Nat.Primes}
structure DigitProbe (x:D → Ink p) (P:Page) (U:Cell) (i:ℕ) (b:ℝ) where
 w:ℝ
 pos:0<w
 word:TestWord (CPlus p) D
 support : ∀ {A:BandAlg (CPlus p)} (l:Listener D A),
  A.pr.proj P (U.dilate w) (l.hear word)=l.hear word
 deep : ∀ {A:BandAlg (CPlus p)} {l:Listener D A} {c},c≤b →
  (Deep (w*c) (l.hear word) ↔ Deep c ((A.fontProj P U (l.font x)).digit i))
 refine_cell : ∀ {A:BandAlg (CPlus p)} {l:Listener D A} {c} {V:Cell},c≤b → V≤U →
  Depth i c (A.fontProj P U (l.font x)) →
  Depth (i+1) c (A.fontProj P V (l.font x)) →
  Deep (w*c) (A.pr.proj P (V.dilate w) (l.hear word))
 move : ∀ {A B:BandAlg (CPlus p)} {l:Listener D A} {l':Listener D B} {d:Plane} {c t},
  Listener.Moves d l l' → (∀ q∈U,⟪d,q⟫≤t) →
  Deep (w*c) (l.hear word) → Deep (w*(c-t)) (l'.hear word)
namespace DigitProbe
variable {A:BandAlg (CPlus p)} {l:Listener D A} {x:D → Ink p}
 {P:Page} {U:Cell} {i:ℕ} {b c:ℝ} (z:DigitProbe x P U i b)
def test:TestWord (CPlus p) D := .proj P (U.dilate z.w) z.word
lemma hear_test:l.hear z.test=l.hear z.word:=z.support _
lemma force (hc:c≤b) (h:Depth i c (A.fontProj P U (l.font x)))
  (g:Deep (z.w*c) (l.hear z.test)):
  Depth (i+1) c (A.fontProj P U (l.font x)):=by
 rw [hear_test,z.deep hc] at g
 intro k hk
 rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with lt|rfl
 · exact h k lt
 · exact g
lemma germ {q:Plane} (m:q∈U) (hc:c≤b)
  (h:Depth i c (A.fontProj P U (l.font x)))
  (g:A.GDepth P q (i+1) c (l.font x)):
  A.DeepAt P (z.w•q) (z.w*c) (l.hear z.word):=by
 intro a ha
 have lt:=(div_lt_iff₀' z.pos).mpr ha
 obtain ⟨V,n,d⟩:=g _ lt
 refine ⟨(V⊓U).dilate z.w,(Cell.smul_mem_dilate z.pos.ne').mpr ⟨n,m⟩, ?_⟩
 rw [← mul_div_cancel₀ a z.pos.ne']
 exact z.refine_cell (lt.le.trans hc) inf_le_right (h.mono le_rfl lt.le) (d.refine_cell inf_le_left)
end DigitProbe
end
namespace Twist
open NumberField
section
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K] [Places K]
def Pin (p:Nat.Primes) (π:𝓞 K):Prop:=
 ∀ v:FPlace K,v.p=p → π∈v.asIdeal∧π∉v.asIdeal^2
namespace Pin
lemma asIdeal (I:Ideal (𝓞 K)) (h:I.IsPrime) (hp:(p:𝓞 K)∈I):
  ∃ v:FPlace K,I=v.asIdeal∧v.p=p:=by
 have hn:I≠⊥:=fun he => Nat.cast_ne_zero (R:=𝓞 K) |>.mpr p.2.ne_zero
  (show (p:𝓞 K)∈(⊥:Ideal (𝓞 K)) from he ▸ hp)
 obtain ⟨v,hv⟩:=FPlace.equivPrime.surjective ⟨I,h,hn⟩
 have he:v.asIdeal=I:=congrArg _ hv
 subst I
 exact ⟨v,rfl,Subtype.ext ((Nat.prime_dvd_prime_iff_eq v.p.2 p.2).mp
  ((v.natCast_mem _).mp hp))⟩
variable {π:𝓞 K} (hπ:Pin p π)
include hπ
lemma p_dvd_pow : ∃ n:ℕ,(p:𝓞 K)∣π^n:=by
 simp only [← Ideal.mem_span_singleton, ← Ideal.mem_radical_iff,Ideal.radical_eq_sInf,
  Submodule.mem_sInf,Set.mem_ofPred_eq,Ideal.span_singleton_le_iff_mem]
 rintro _ ⟨hp,h⟩
 obtain ⟨v,rfl,hv⟩:=asIdeal _ h hp
 exact (hπ v hv).1
lemma dvd_of_mem (x:𝓞 K) (hx : ∀ v:FPlace K,v.p=p → x∈v.asIdeal):
  inc (Ink p) π∣inc (Ink p) x:=by
 have:=Ink.twist_complete (p:=p) (K:=K)
 by_contra hn
 obtain ⟨M,hM,h⟩:=Ideal.exists_le_maximal
  ((Ideal.span {inc (Ink p) π}).colon {inc (Ink p) x}) (by
   rwa [Ne,Ideal.eq_top_iff_one,Submodule.mem_colon_singleton,one_smul,
    Ideal.mem_span_singleton])
 have hj:(⊥:Ideal (Twist (Ink p) K)).jacobson≤M:=sInf_le ⟨bot_le,hM⟩
 obtain ⟨v,hv,hp⟩:=asIdeal (p:=p) (M.comap (inc (Ink p))) (by infer_instance) (by
  rw [Ideal.mem_comap,map_natCast]
  exact (Ideal.span_singleton_le_iff_mem ..).mp ((IsAdicComplete.le_jacobson_bot _).trans hj))
 obtain ⟨hv₁,hv₂⟩:=hπ v hp
 obtain ⟨J,hJ⟩:=Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem ..).mpr hv₁)
 have hJ':J≤v.asIdeal:=by
  rw [← hv]
  intro u hu
  apply h
  rw [Submodule.mem_colon_singleton,smul_eq_mul,← map_mul,Ideal.mem_span_singleton]
  apply map_dvd
  rw [← Ideal.mem_span_singleton,hJ,mul_comm u]
  exact Ideal.mul_mem_mul (hx v hp) hu
 apply hv₂
 rw [← Ideal.span_singleton_le_iff_mem,hJ,pow_two]
 exact Ideal.mul_mono le_rfl hJ'
lemma dvd_p:inc (Ink p) π∣(p:Twist (Ink p) K):=by
 simpa using hπ.dvd_of_mem p (fun v hv => by rw [← hv]; exact v.p_mem)
lemma period : ∃ k:ℕ,0<k ∧
  ∀ x:𝓞 K,inc (Ink p) π∣inc (Ink p) x^((p:ℕ)^k)-inc (Ink p) x:=by
 have:=Ink.cut_finite (p:=p) (K:=K)
 have:Fact (¬ IsUnit (p:𝓞 K)):=by
  let σ:K →ₐ[ℚ] CPlus p:=IsAlgClosed.lift
  exact Ink.nonunit_of_map ((Ink.evalBall σ.toRingHom).comp (inc (Ink p)))
 obtain ⟨k,hk,h⟩:=Ink.period (R:=ModP (𝓞 K) p) p
 refine ⟨k,hk,fun x => ?_⟩
 rw [← map_pow,← map_sub]
 apply hπ.dvd_of_mem
 intro v hv
 have hd:(p:𝓞 K)∣(x^((p:ℕ)^k)-x)^((p:ℕ)^k):=by
  rw [← Ink.cut_zero,map_pow,map_sub,map_pow,sub_pow_char_pow,h,sub_self]
 exact (inferInstance:v.asIdeal.IsPrime).mem_of_pow_mem _
  (Ideal.mem_of_dvd v.asIdeal hd (by rw [← hv]; exact v.p_mem))
end Pin
end
variable {p:Nat.Primes} {K:Type} [Field K] [NumberField K]
private lemma addPow {R:Type*} [CommRing R] (x y:R) (k:ℕ):
  (p:R)∣(x+y)^((p:ℕ)^k)-(x^((p:ℕ)^k)+y^((p:ℕ)^k)):=by
 rw [add_pow_prime_pow_eq p.2,add_sub_cancel_left,mul_assoc,mul_assoc]
 exact dvd_mul_right ..
section
variable {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
omit [NumberField K] in
private lemma pow_simple [NumberField K]
  {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
  (a:Font p A) (x:Twist (Font p A) K) (k:ℕ):
  (p:Twist (Font p A) K)∣(a•x)^((p:ℕ)^k)-Font.phi k a•x^((p:ℕ)^k):=by
 rw [smul_pow,← sub_smul,smul_eq]
 apply dvd_mul_of_dvd_left
 rw [← map_natCast (algebraMap (Font p A) (Twist (Font p A) K))]
 apply map_dvd
 rw [← Font.lead_zero,map_sub,map_pow,Font.lead_phi,Tilt.phi_nat,sub_self]
variable (A) [FontFrame p A] [Places K] {π:𝓞 K}
lemma Pin.tw_dvd_p (h:Pin p π):
  inc (Font p A) π∣(p:Twist (Font p A) K):=by
 simpa [base_inc] using map_dvd (base (Font p A)) h.dvd_p
lemma Pin.tw_period (h:Pin p π):
  ∃ k:ℕ,0<k ∧ ∀ x:Twist (Font p A) K,
   inc (Font p A) π∣x^((p:ℕ)^k)-phi k x:=by
 obtain ⟨k,hk,hper⟩:=h.period
 refine ⟨k,hk,fun x => ?_⟩
 induction x using induction with
 | zero => simp [zero_pow (pow_ne_zero k p.2.ne_zero)]
 | add x y ih jh =>
   rw [map_add, ← sub_add_sub_cancel _ (x^((p:ℕ)^k)+y^((p:ℕ)^k))]
   apply dvd_add ((h.tw_dvd_p A).trans (addPow ..))
   rw [add_sub_add_comm]; exact dvd_add ih jh
 | simple a x =>
   rw [phi_smul,phi_inc,← sub_add_sub_cancel _ (Font.phi k a•inc _ x^((p:ℕ)^k))]
   apply dvd_add ((h.tw_dvd_p A).trans (pow_simple ..))
   rw [← smul_sub,smul_eq]
   apply dvd_mul_of_dvd_right
   simpa [base_inc] using map_dvd (base (Font p A)) (hper x)
end
private lemma dvd_chain {R:Type*} [CommRing R] {a x y z:R}
  (h:a∣x-y) (h':a∣y-z):a∣x-z:=by simpa using dvd_add h h'
lemma proj_pow_tower (A:BandAlg (CPlus p)) (P:Page) (U:Cell) (k:ℕ)
  (x:Twist (Font p A) K):
  (p:Twist (Font p A) K) ∣
   A.twistProj P (U.dilate ((p:ℝ)^(k:ℤ))) (x^((p:ℕ)^k))-(A.twistProj P U x)^((p:ℕ)^k):=by
 let f:Twist (Font p A) K →ₗ[Ink p] _:=A.twistProj P (U.dilate ((p:ℝ)^(k:ℤ)))
 have key {x y} (h:(p:Twist (Font p A) K)∣x-y):(p:Twist (Font p A) K)∣f x-f y:=by
  obtain ⟨z,hz⟩:=h
  rw [← map_sub,hz,← nsmul_eq_mul,map_nsmul,nsmul_eq_mul]; exact dvd_mul_right ..
 change _∣f _-_
 induction x using induction with
 | zero => simp [zero_pow (pow_ne_zero k p.2.ne_zero)]
 | add x y ih jh =>
   apply dvd_chain (key (addPow ..))
   rw [map_add,map_add]
   apply dvd_chain _ (dvd_sub_comm.mp (addPow ..))
   rw [add_sub_add_comm]; exact dvd_add ih jh
 | simple a x =>
   apply dvd_chain (key (pow_simple ..))
   unfold f
   rw [← map_pow,A.twistProj_simple, ← A.phi_fontProj,A.twistProj_simple,map_pow]
   exact dvd_sub_comm.mp (pow_simple ..)
lemma proj_pow (A:BandAlg (CPlus p)) (P:Page) (U:Cell)
  (x:Twist (Font p A) K):
  (p:Twist (Font p A) K) ∣
   A.twistProj P (U.dilate p) (x^(p:ℕ))-(A.twistProj P U x)^(p:ℕ):=by
 simpa using proj_pow_tower A P U 1 x
variable {ι:Type} [Fintype ι]
omit [NumberField K] in
lemma mem_map [NumberField K]
  {ι:Type} [Fintype ι] {R:Type} [CommRing R] (b:Module.Basis ι ℤ (𝓞 K))
  (I:Ideal R) (x:Twist R K):
  x∈I.map (algebraMap _ _) ↔ ∀ i,coeff b i x∈I:=by
 rw [← Submodule.restrictScalars_mem R,← Ideal.smul_top_eq_map]
 constructor
 · intro hx i
   have hh:=Submodule.mem_map_of_mem (f:=coeff b i) hx
   rw [Submodule.map_smul''] at hh
   exact (show I•_≤I from Ideal.mul_le_left) hh
 · intro hx
   rw [← sum_coeff b x]
   exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) trivial
section
variable {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
variable (p A K) in
def hush:Ideal (Twist (Font p A) K):=
 Ideal.map (algebraMap _ _) (Font.thick p A)
variable (x:Twist (Font p A) K)
lemma mem_hush (b:Module.Basis ι ℤ (𝓞 K)):
  x∈hush p K A ↔ ∀ i,coeff b i x∈Font.thick p A:=mem_map ..
lemma phi_hush (j:ℤ):
  phi j x∈hush p K A ↔ x∈hush p K A:=by
 simp only [mem_hush _ (RingOfIntegers.basis K),coeff_phi,Font.phi_mem_thick]
lemma p_mul_hush:
  (p:Twist (Font p A) K)*x∈hush p K A ↔ x∈hush p K A:=by
 rw [← nsmul_eq_mul]
 simp only [mem_hush _ (RingOfIntegers.basis K),map_nsmul]
 exact forall_congr' fun i => by rw [nsmul_eq_mul,Font.p_mul_mem_thick]
def blot (z:Twist (Font p A) K):Ideal (Twist (Font p A) K):=
 hush p K A⊔Ideal.span {z}
variable {x} {z:Twist (Font p A) K}
lemma blot_pow (b:Module.Basis ι ℤ (𝓞 K)) (k:ℕ):
  x∈blot ((p:Twist (Font p A) K)^k) ↔ ∀ i,coeff b i x∈Font.blur p A k:=by
 rw [← mem_map,Font.blur_eq,Ideal.map_sup,Ideal.map_span,Set.image_singleton,map_pow,map_natCast]
 rfl
omit [NumberField K] in
lemma mem_blot [NumberField K]
  {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
  {x z:Twist (Font p A) K}:x∈blot z ↔ ∃ y,x-z*y∈hush p K A:=by
 rw [blot,Submodule.mem_sup]
 simp only [Ideal.mem_span_singleton]
 exact ⟨by rintro ⟨u,h,_,⟨y,rfl⟩,rfl⟩; exact ⟨y,by simpa⟩,
  fun ⟨y,h⟩ => ⟨_,h,_,⟨y,rfl⟩,sub_add_cancel ..⟩⟩
omit [NumberField K] in
lemma mem_blot_dvd [NumberField K]
  {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
  {x z:Twist (Font p A) K} (hx:z∣x):x∈blot z:=
 Submodule.mem_sup_right (Ideal.mem_span_singleton.mpr hx)
section
variable [Places K] {π:𝓞 K} (hπ:Pin p π)
include hπ
lemma pin_blot_pow:
  x^(p:ℕ)∈blot (inc (Font p A) π) ↔ x∈blot (inc (Font p A) π):=by
 constructor
 · intro hx
   obtain ⟨k,hk,h⟩:=hπ.tw_period A
   have hp:(p:ℕ)≤(p:ℕ)^k:=Nat.le_self_pow hk.ne' _
   have hy:=Ideal.mem_of_dvd _ (pow_dvd_pow x hp) hx
   have ht:phi k x∈blot (inc (Font p A) π):=by
    simpa using Submodule.sub_mem _ hy (mem_blot_dvd (h x))
   obtain ⟨y,hy⟩:=mem_blot.mp ht
   obtain ⟨y,rfl⟩:=(phi k).surjective y
   exact mem_blot.mpr ⟨y,by rw [← phi_hush _ k,map_sub,map_mul,phi_inc]; exact hy⟩
 · exact Ideal.mem_of_dvd _ (dvd_pow_self _ p.2.ne_zero)
end
variable {R:Type*} [CommRing R]
structure Hushed (f:Twist (Font p A) K →+* R):Prop where
 surj:Function.Surjective f
 ker (x:_):f x=0 ↔ x∈hush p K A
lemma quotient_exists {T:Type} [CommRing T] (I:Ideal T):
  ∃ (R:Type) (_:CommRing R) (f:T →+* R),Function.Surjective f ∧ ∀ x,f x=0 ↔ x∈I:=
 ⟨_,_,Ideal.Quotient.mk I,Ideal.Quotient.mk_surjective,fun _ => Ideal.Quotient.eq_zero_iff_mem⟩
variable (p K) in
omit [NumberField K] in
lemma exists_hushed [NumberField K]
  (A:Type) [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]:
  ∃ (R:Type) (_:CommRing R) (f:Twist (Font p A) K →+* R),Hushed f:=by
 obtain ⟨R,_,f,h₁,h₂⟩:=quotient_exists (hush p K A)
 exact ⟨_,_,f,h₁,h₂⟩
namespace Hushed
variable {f:Twist (Font p A) K →+* R} (hf:Hushed f)
include hf
lemma dvd:f z∣f x ↔ x∈blot z:=by
 rw [mem_blot]
 simp only [← hf.ker,map_sub,map_mul,sub_eq_zero]
 exact ⟨by rintro ⟨u,h⟩; obtain ⟨y,rfl⟩:=hf.surj u; exact ⟨y,h⟩,fun ⟨_,h⟩ => ⟨_,h⟩⟩
omit hf [NumberField K] in
lemma regular_of [NumberField K]
  {A:Type} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
  {z:Twist (Font p A) K} {R:Type*} [CommRing R]
  {f:Twist (Font p A) K →+* R} (hf:Hushed f)
  (h : ∀ x,z*x∈hush p K A ↔ x∈hush p K A):IsRegular (f z):=by
 have hr:IsLeftRegular (f z):=by
  rw [isLeftRegular_iff_right_eq_zero_of_mul]
  intro x; obtain ⟨x,rfl⟩:=hf.surj x
  rw [← map_mul,hf.ker,hf.ker,h]; exact id
 exact ⟨hr,fun x y h => hr (by simpa only [mul_comm] using h)⟩
lemma regular_p:IsRegular (p:R):=by simpa using hf.regular_of p_mul_hush
variable [Places K] {π:𝓞 K} (hπ:Pin p π)
include hπ
lemma reduced (x:R):f (inc _ π)∣x^(p:ℕ) ↔ f (inc _ π)∣x:=by
 obtain ⟨x,rfl⟩:=hf.surj x
 rw [← map_pow,hf.dvd,hf.dvd,pin_blot_pow hπ]
end Hushed
end
variable {A:BandAlg (CPlus p)} (P:Page) (U:Cell)
lemma proj_hush {x:Twist (Font p A) K} (hx:x∈hush p K A):
  A.twistProj P U x∈hush p K A:=by
 simp only [mem_hush _ (RingOfIntegers.basis K),BandAlg.coeff_twistProj] at hx ⊢
 exact fun i => Font.map_mem_thick _ (hx i)
end CurveBSD.BSD.H.Twist
section
open CurveBSD MulChar
namespace CurveBSD
open CurveBSD
open BSD.Common
namespace MulChar
open MulChar
local instance (priority:=2000) (K:Type*) [Field K]:Algebra K (AlgebraicClosure K):=
 inferInstance
variable {R:Type*} [CommMonoidWithZero R] {n:ℕ} [NeZero n]
def geo (χ:DirichletCharacter R n):(Gal(AlgebraicClosure ℚ/ℚ)) →* R where
 toFun g:=χ ((cycMod ℚ n g)⁻¹:(ZMod n)ˣ)
 map_one':=by simp
 map_mul' g h:=by simp [mul_comm]
lemma geo_apply (χ:DirichletCharacter R n) (g:(Gal(AlgebraicClosure ℚ/ℚ))):
  χ.geo g=χ ((cycMod ℚ n g)⁻¹:(ZMod n)ˣ):=rfl
end MulChar
end CurveBSD
end
end
