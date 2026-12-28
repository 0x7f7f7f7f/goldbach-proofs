import Conjectures.Goldbach.Bsd386Dispersion.Volume005
import Conjectures.Goldbach.Bsd386Dispersion.Volume014
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic
import Mathlib.Algebra.Order.Module.Defs
import Mathlib.AlgebraicGeometry.Geometrically.Connected
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.ContinuousDiv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.WithTop
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Order.ConditionallyCompleteLattice.WithTop
import Mathlib.Order.Zorn
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.CharFun
import Mathlib.Probability.Moments.Tilted
import Mathlib.Logic.Function.DependsOn
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
section
open Filter
namespace CurveBSD.BSD.H.Bundles
open Filter Topology
variable {I:Type*}
def Tail (u:Filter I) (f:I → ℝ → ℝ):Prop:=
 ∀ ε>0, ∃ a, ∀ᶠ i in u,f i a<ε
namespace Tail
variable {u:Filter I} {f g h:I → ℝ → ℝ}
lemma of_le (hf:Tail u f) (h : ∀ a, ∀ᶠ i in u,g i a≤f i a):Tail u g:=by
 intro ε hε
 obtain ⟨a,ha⟩:=hf ε hε
 exact ⟨a,((h a).and ha).mono fun _ hi => hi.1.trans_lt hi.2⟩
lemma of_zero (a:ℝ) (hf:Tendsto (fun i => f i a) u (𝓝 0)):Tail u f:=
 fun _ hε => ⟨a,hf.eventually (gt_mem_nhds hε)⟩
lemma add (hf:Tail u f) (hg:Tail u g)
  (H : ∀ a b, ∃ c, ∀ᶠ i in u,h i c≤f i a+g i b):Tail u h:=by
 intro ε hε
 obtain ⟨a,ha⟩:=hf _ (half_pos hε)
 obtain ⟨b,hb⟩:=hg _ (half_pos hε)
 obtain ⟨c,hc⟩:=H a b
 refine ⟨c, ?_⟩
 filter_upwards [hc,ha,hb] with i hi hia hib
 exact hi.trans_lt ((add_lt_add hia hib).trans_eq (add_halves _))
lemma mul (hf : Tail u f) {m : I → ℝ} (nn : ∀ i, 0 ≤ m i)
    (bound : ∃ M, ∀ᶠ i in u, m i ≤ M) : Tail u (fun i a => f i a * m i) := by
  intro ε hε
  obtain ⟨M, hm⟩ := bound
  have hp : 0 < max M 1 := lt_max_of_lt_right zero_lt_one
  have hd := div_pos hε hp
  obtain ⟨a, ha⟩ := hf _ (half_pos hd)
  refine ⟨a, ?_⟩
  filter_upwards [hm, ha] with i hi hia
  exact (mul_le_mul hia.le (hi.trans (le_max_left ..)) (nn i) (half_pos hd).le).trans_lt
    ((lt_div_iff₀ hp).mp (half_lt_self hd))
end Tail
end CurveBSD.BSD.H.Bundles
end
noncomputable section
open Filter
namespace CurveBSD.BSD.P2.Wild
class CostSpace (E:Type*) extends NormedAddCommGroup E,NormedSpace ℝ E,CompleteSpace E,
  DistribLattice E,IsOrderedAddMonoid E,HasSolidNorm E,PosSMulMono ℝ E where
 total:E →L[ℝ] ℝ
 norm_eq {x:E}:0≤x → ‖x‖ = total x
variable {E:Type*} [CostSpace E] {x y:E}
def cost:E →L[ℝ] ℝ:=CostSpace.total
lemma norm_eq_cost (h:0≤x) : ‖x‖ = cost x:=CostSpace.norm_eq h
lemma dist_eq_cost_sub (h:x≤y):dist x y=cost y-cost x:=by
 rw [dist_comm,dist_eq_norm,norm_eq_cost (sub_nonneg.mpr h),map_sub]
lemma cost_strictMono:StrictMono (cost (E:=E)):=by
 intro x y h
 rw [← sub_pos, ← dist_eq_cost_sub h.le,dist_pos]
 exact ne_of_lt h
lemma cost_mono (h:x≤y):cost x≤cost y:=cost_strictMono.monotone h
lemma cost_nonneg (h:0≤x):0≤cost x:=by simpa using cost_mono h
lemma eq_of_cost (h:x≤y) (c:cost x=cost y):x=y:=
 dist_eq_zero.mp (by rw [dist_eq_cost_sub h,c,sub_self])
open Filter Topology
lemma dist_eq_cost_dist (h:x≤y∨y≤x):dist x y=dist (cost x) (cost y):=by
 have h' {x y:E} (h':x≤y):dist x y=dist (cost x) (cost y):=by
  rw [dist_eq_cost_sub h',dist_comm,Real.dist_eq,
   abs_of_nonneg (sub_nonneg.mpr (cost_mono h'))]
 rcases h with h|h
 · exact h' h
 · rw [dist_comm,h' h,dist_comm]
lemma tendsto_of_cost {ι:Type*} {l:Filter ι} {f:ι → E}
  (h : ∀ᶠ i in l,f i≤x∨x≤f i)
  (c:Tendsto (fun i => cost (f i)) l (𝓝 (cost x))):
  Tendsto f l (𝓝 x):=by
 rw [tendsto_iff_dist_tendsto_zero] at c ⊢
 apply c.congr'
 exact h.mono fun i hi => (dist_eq_cost_dist hi).symm
lemma cauchySeq_of_cost {ι:Type*} [Nonempty ι] [SemilatticeSup ι] {f:ι → E}
  (h : ∀ ⦃i j⦄,i≤j → f i≤f j∨f j≤f i)
  (c:CauchySeq fun i => cost (f i)):CauchySeq f:=by
 rw [Metric.cauchySeq_iff'] at c ⊢
 intro ε hε
 obtain ⟨i,hi⟩:=c ε hε
 exact ⟨i,fun j hj => by rw [dist_eq_cost_dist ((h hj).symm)]; exact hi j hj⟩
end CurveBSD.BSD.P2.Wild
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common.GeomConn
variable {R S:Type} [CommRing R] [CommRing S] [Algebra R S]
open PrimeSpectrum
private lemma content [Module.Free R S] (x:S):
  ∃ I:Ideal R,I.FG ∧ ∀ J:Ideal R,x∈J.map (algebraMap R S) ↔ I≤J:=by
 let b:=Module.Free.chooseBasis R S
 let c:=b.repr x
 refine ⟨Ideal.span (c '' c.support),Submodule.fg_span (c.support.finite_toSet.image _), ?_⟩
 intro J
 rw [Ideal.span_le]
 change x∈Submodule.restrictScalars R (J.map (algebraMap R S)) ↔ _
 rw [← Ideal.smul_top_eq_map]
 constructor
 · rintro h _ ⟨i,-,rfl⟩
   change b.coord i x∈J
   refine Submodule.smul_induction_on (p:=fun y => b.coord i y∈J) h
    (fun a ha z _ => ?_) (fun _ _ h₁ h₂ => ?_)
   · rw [map_smul]
     exact J.mul_mem_right _ ha
   · rw [map_add]
     exact J.add_mem h₁ h₂
 · intro h
   rw [← b.linearCombination_repr x,Finsupp.linearCombination_apply,Finsupp.sum]
   exact Submodule.sum_mem _ (fun i hi =>
    Submodule.smul_mem_smul (show c i∈J from h ⟨i,hi,rfl⟩) trivial)
private lemma clopen_comap [Module.Free R S] {U:Set (PrimeSpectrum S)} (h:IsClopen U):
  IsClopen (comap (algebraMap R S) '' U):=by
 obtain ⟨e,he,rfl⟩:=PrimeSpectrum.isClopen_iff.mp h
 obtain ⟨I,hfg,hI⟩:=content (R:=R) e
 have hI':IsIdempotentElem I:=by
  refine le_antisymm Ideal.mul_le_right ((hI _).mp ?_)
  rw [Ideal.map_mul, ← he.eq]
  exact Ideal.mul_mem_mul ((hI I).mpr le_rfl) ((hI I).mpr le_rfl)
 obtain ⟨a,ha,rfl⟩:=(Ideal.isIdempotentElem_iff_of_fg I hfg).mp hI'
 refine PrimeSpectrum.isClopen_iff.mpr ⟨a,ha,?_⟩
 ext p
 change _ ↔ a∉p.asIdeal
 rw [← Ideal.span_singleton_le_iff_mem, ← hI]
 constructor
 · rintro ⟨q,hq,rfl⟩ heq
   exact hq (Ideal.map_comap_le heq)
 · intro hp
   obtain ⟨q,hq,le,heq⟩:=Ideal.exists_le_prime_notMem_of_isIdempotentElem _ e he hp
   obtain ⟨q',le',hq',eq⟩:=Ideal.exists_ideal_le_liesOver_of_le q (q:=q.under R)
    (Ideal.map_le_iff_le_comap.mp le)
   exact ⟨⟨q',hq'⟩,fun h => heq (le' h),PrimeSpectrum.ext eq.1.symm⟩
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
variable {X X':Scheme.{0}} {f:X ⟶ Spec (.of R)} {f':X' ⟶ Spec (.of S)} {g:X' ⟶ X}
private lemma bc_image {X X' Y Y' T T':Scheme.{0}} {f:X ⟶ T} {f':X' ⟶ T'}
  {g:X' ⟶ X} {p:T' ⟶ T}
  (hx:IsPullback g f' f p) (i:Y ⟶ X) {a:Y' ⟶ Y} {b:Y' ⟶ T'}
  (hy:IsPullback a b (i ≫ f) p):
  ∃ j:Y' ⟶ X', ∀ U:Set X',i ⁻¹' (g '' U)=a '' (j ⁻¹' U):=by
 let j:=hx.lift (a ≫ i) b (by rw [Category.assoc,hy.w])
 have h:IsPullback j a g i:=by
  refine IsPullback.of_right ?_ (hx.lift_fst ..) hx.flip
  dsimp [j]; rw [hx.lift_snd]
  exact hy.flip
 refine ⟨j,fun U => ?_⟩
 ext y
 constructor
 · rintro ⟨x,hx,hxy⟩
   obtain ⟨z,rfl,rfl⟩:=Scheme.exists_preimage_of_isPullback h x y hxy
   exact ⟨z,hx,rfl⟩
 · rintro ⟨z,hz,rfl⟩
   exact ⟨j z,hz,congrArg (fun u:(_:Scheme.{0}) ⟶ _ => u z) h.w⟩
private lemma clopen_probe [Module.Free R S]
  (h:IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  {U:Set X'} (hU:IsClopen U) {A:Type} [CommRing A] (i:Spec (.of A) ⟶ X):
  IsClopen (i ⁻¹' (g '' U)):=by
 let:=(Spec.preimage (i ≫ f)).hom.toAlgebra
 have hy:=isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R A S)
 rw [show Spec.map (CommRingCat.ofHom (algebraMap R A))=i ≫ f from Spec.map_preimage _] at hy
 obtain ⟨j,hj⟩:=bc_image h i hy
 rw [hj]
 exact clopen_comap (R:=A) (S:=A ⊗[R] S) (hU.preimage j.continuous)
private lemma clopen_of_probe {U:Set X}
  (h : ∀ (A:CommRingCat.{0}) (i:Spec A ⟶ X),IsClopen (i ⁻¹' U)):IsClopen U:=by
 have aux (V:Set X) (hV : ∀ (A:CommRingCat.{0}) (i:Spec A ⟶ X),IsOpen (i ⁻¹' V)):
   IsOpen V:=by
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨i,y,rfl⟩:=X.affineCover.exists_eq x
  exact ⟨_,Set.image_preimage_subset _ _,(X.affineCover.f i).isOpenMap _ (hV _ _),y,hx,rfl⟩
 exact ⟨isOpen_compl_iff.mp (aux _ (fun A i => (h A i).isClosed.isOpen_compl)),
  aux U (fun A i => (h A i).isOpen)⟩
lemma clopen_image [Module.Free R S]
  (h:IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap R S))))
  {U:Set X'} (hU:IsClopen U):IsClopen (g '' U):=
 clopen_of_probe (fun _ i => clopen_probe h hU i)
private lemma connected_aux {X X' Y Y':Scheme.{0}} {g:X' ⟶ X}
  [PreconnectedSpace X] [ConnectedSpace Y'] [Nonempty Y]
  (i:Y ⟶ X) (j:Y' ⟶ X') (a:Y' ⟶ Y)
  (eqn : ∀ U:Set X',i ⁻¹' (g '' U)=a '' (j ⁻¹' U))
  (h : ∀ {U:Set X'},IsClopen U → IsClopen (g '' U)):
  ConnectedSpace X':=by
 have aux {U:Set X'} (hU:IsClopen U) (hne:U.Nonempty):
   j ⁻¹' U=Set.univ:=by
  apply (hU.preimage j.continuous).eq_univ
  rw [← Set.image_nonempty (f:=a), ← eqn,(h hU).eq_univ (hne.image _),Set.preimage_univ]
  exact Set.univ_nonempty
 have:PreconnectedSpace X':=by
  rw [preconnectedSpace_iff_clopen]
  intro U hU
  by_contra! h
  have:=aux hU.compl (Set.nonempty_compl.mpr h.2)
  rw [Set.preimage_compl,aux hU h.1,Set.compl_univ] at this
  exact Set.empty_ne_univ this
 exact { toNonempty:=Nonempty.map j inferInstance }
variable {K:Type} [Field K]
lemma of_map {Y:Scheme.{0}} (f:X ⟶ Spec (.of K)) [PreconnectedSpace X]
  (i:Y ⟶ X) (hi:GeometricallyConnected (i ≫ f)):GeometricallyConnected f:=by
 constructor
 intro L _ p X' g f' h
 have:ConnectedSpace Y:=
  GeometricallyConnected.connectedSpace_of_subsingleton (i ≫ f)
 have:ConnectedSpace (Limits.pullback (i ≫ f) p:Scheme):=
  hi.geometrically_connectedSpace _ _ _ (.of_hasPullback ..)
 obtain ⟨j,eqn⟩:=bc_image h i (.of_hasPullback ..)
 let:Algebra K L:=(Spec.preimage p).hom.toAlgebra
 have h':IsPullback g f' f (Spec.map (CommRingCat.ofHom (algebraMap K L))):=by
  simpa only [show Spec.map (CommRingCat.ofHom (algebraMap K L))=p from Spec.map_preimage _]
 exact connected_aux i j _ eqn (clopen_image h')
lemma of_section (f:X ⟶ Spec (.of K)) [PreconnectedSpace X]
  (i:Spec (.of K) ⟶ X) (hi:i ≫ f=𝟙 _):GeometricallyConnected f:=by
 refine of_map f i ?_
 rw [hi]
 constructor
 intro L _ p Y g f' h
 let e:=(h.isoIsPullback _ _ .of_id_snd).inv.homeomorph
 exact e.surjective.connectedSpace e.continuous
end CurveBSD.BSD.Common.GeomConn
end
noncomputable section
section
open CurveBSD Filter
namespace CurveBSD.BSD.H2
open CurveBSD
open BSD.CAT Set Filter Filter Topology
structure Solar (X Y:Type*) [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
  [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] where
 toFun:X → Y
 monotone':Monotone toFun
 shift' (t:ℝ) (x:X):toFun (shift t x)=shift t (toFun x)
 norm' (x:X):dist 0 (toFun x)=dist 0 x
 dist_le' (x y:X):dist (toFun x) (toFun y)≤dist x y
namespace Solar
variable {X Y:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
  [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] (R:Solar X Y)
instance:CoeFun (Solar X Y) (fun _ => X → Y):=⟨Solar.toFun⟩
lemma ext {R R':Solar X Y} (h : ∀ x,R x=R' x):R=R':=by
 cases R; cases R'; cases funext h; rfl
lemma monotone:Monotone R:=R.monotone'
@[simp] theorem map_shift (t:ℝ) (x:X):R (shift t x)=shift t (R x):=R.shift' t x
@[simp] theorem norm (x:X):dist 0 (R x)=dist 0 x:=R.norm' x
@[simp] theorem dist_zero (x:X):dist (R x) 0=dist x 0:=by rw [dist_comm,norm,dist_comm]
@[simp] theorem map_zero:R 0=0:=dist_eq_zero.mp <| by simp
lemma dist_le (x y:X):dist (R x) (R y)≤dist x y:=R.dist_le' x y
lemma lipschitz:LipschitzWith 1 R:=
 LipschitzWith.of_dist_le_mul fun x y => by simpa using R.dist_le x y
lemma continuous:Continuous R:=R.lipschitz.continuous
lemma mass_eq [Loose X] [Loose Y] (R:Solar X Y):mass Y=mass X:=by
 have h:=congrArg (· ^ 2) (R.dist_zero (shift 1 0))
 simpa [dist_sq_shift] using h
@[simp] theorem vol_map [Loose X] [Loose Y] [Based X] [Based Y] (x:X):
  vol (R x)=vol x:=by
 have h:=congrArg (· ^ 2) (R.dist_zero (shift 1 x))
 simp only [map_shift,dist_sq_shift,vol_zero,dist_zero,R.mass_eq] at h
 linarith
lemma gap_le [Loose X] [Loose Y] [Based X] [Based Y] (x y:X):
  gap (R x) (R y)≤gap x y:=by
 unfold gap
 rw [vol_map, ←R.vol_map (x⊔y)]
 exact sub_le_sub_right (vol_mono (sup_le (R.monotone le_sup_left)
  (R.monotone le_sup_right))) _
lemma bound {x y:X} (h:Bound x y):Bound (R x) (R y):=by
 obtain ⟨t,ht,h₁,h₂⟩:=h
 exact ⟨t,ht,by simpa using R.monotone h₁,by simpa using R.monotone h₂⟩
lemma map_near {x y:X} (h:Near x y):Near (R x) (R y):=
 (show MapsTo R {z | Bound x z} {z | Bound (R x) z} from fun _ h => R.bound h).closure R.continuous h
def id (X:Type*) [Lattice X] [Shifted X] [MetricSpace X] [Zero X]:Solar X X where
 toFun x:=x
 monotone':=fun _ _ h => h
 shift' _ _:=rfl
 norm' _:=rfl
 dist_le' _ _:=le_rfl
@[simp] theorem id_apply (x:X):id X x=x:=rfl
variable [CAT0 X] [IsCone X]
lemma ray (x:X):Ray (fun t => R (scale t x)) (dist 0 x):=by
 intro s t hs ht
 refine (le_trans (R.dist_le ..) (ray_scale x hs ht).le).antisymm ?_
 have h:=abs_dist_sub_le (R (scale s x)) (R (scale t x)) 0
 rwa [dist_zero,dist_zero,dist_comm _ 0,dist_comm _ 0,
  dist_zero_scale hs,dist_zero_scale ht, ←sub_mul,abs_mul,abs_of_nonneg dist_nonneg] at h
variable [CAT0 Y] [CompleteSpace Y]
def dir (x:X):Direction Y:=(R.ray x).dir
@[simp] theorem dir_speed (x:X):(R.dir x).speed=dist 0 x:=(R.ray x).dir_speed
@[simp] theorem dir_flow (x:X) (t:ℝ):(R.dir x).flow 0 t=R (scale t x):=by
 simpa [dir] using (R.ray x).dir_flow (le_max_right t 0)
lemma dir_dist_le (x y:X):dist (R.dir x) (R.dir y)≤dist x y:=by
 apply Direction.dist_le _ _ 0
 intro t ht
 rw [dir_flow,dir_flow, ←dist_scale_scale ht.le]
 exact R.dist_le _ _
lemma dir_lipschitz:LipschitzWith 1 R.dir:=
 LipschitzWith.of_dist_le_mul fun x y => by simpa using R.dir_dist_le x y
@[simp] theorem dir_zero:R.dir 0=0:=
 Direction.speed_eq_zero _ |>.mp (by simp)
@[simp] theorem id_dir [CompleteSpace X] (x:X):(id X).dir x=asDir x:=
 Direction.ext _ _ 0 fun _ _ => by simp
def J (x:X) (z:Y):ℝ := -(R.dir x).bus 0 z
lemma J_def (x:X) (z:Y):R.J x z = -(R.dir x).bus 0 z:=by unfold J; rfl
@[simp] theorem J_zero (x:X):R.J x 0=0:=by simp [J]
@[simp] theorem zero_J (z:Y):R.J 0 z=0:=by simp [J]
@[simp] theorem id_J [CompleteSpace X] (x y:X):(id X).J x y=pair x y:=by
 simp [J,CAT.pair_comm]
lemma J_le_pair {t:ℝ} (ht:0≤t) (x:X) (z:Y):
  t*R.J x z≤pair (R (scale t x)) z:=by
 have h:=(R.dir x).prox 0 z ht
 rw [dir_flow,dir_speed,dist_comm z 0,dist_comm z] at h
 rw [pair,norm,dist_zero_scale ht,J_def]
 linarith only [h]
lemma pair_le_J {t:ℝ} (ht:0≤t) (x:X) (z:Y):
  pair (R (scale t x)) z≤t*R.J x z+dist 0 z^2/2:=by
 rcases ht.eq_or_lt with rfl | ht
 · simp; positivity
 have h:=(R.dir x).bus_le_q 0 z ht
 rw [Direction.q,dir_flow,dir_speed,le_div_iff₀ (by positivity),dist_comm] at h
 rw [pair,norm,dist_zero_scale ht.le,J_def]
 linarith only [h]
private lemma lin {a b C:ℝ} (h : ∀ t:ℝ,0≤t → t*a≤t*b+C):a≤b:=by
 by_contra! hh
 have h₀:0≤C:=by simpa using h 0 le_rfl
 have hp:0<a-b:=by linarith
 have:=h ((C+1)/(a-b)) (by positivity)
 linarith [div_mul_cancel₀ (C+1) hp.ne']
lemma J_le (x:X) (z:Y) {a:ℝ} (C:ℝ)
  (h : ∀ t:ℝ,0≤t → pair (R (scale t x)) z≤t*a+C):R.J x z≤a:=
 lin fun t ht => (R.J_le_pair ht ..).trans (h t ht)
lemma le_J (x:X) (z:Y) {a:ℝ} (C:ℝ)
  (h : ∀ t:ℝ,0≤t → t*a≤pair (R (scale t x)) z+C):a≤R.J x z:=by
 apply lin (C:=C+dist 0 z^2/2)
 intro t ht
 linarith only [h t ht,R.pair_le_J ht x z]
theorem J_scale {s : ℝ} (hs : 0 ≤ s) (x : X) (z : Y) :
  R.J (scale s x) z=s*R.J x z:=by
 apply le_antisymm
 · apply R.J_le _ _ (dist 0 z^2/2)
   intro t ht
   rw [scale_scale ht hs, ←mul_assoc]
   exact R.pair_le_J (mul_nonneg ht hs) ..
 · apply R.le_J _ _ 0
   intro t ht
   rw [scale_scale ht hs, ←mul_assoc,add_zero]
   exact R.J_le_pair (mul_nonneg ht hs) ..
lemma pair_le_map (x y:X):pair x y≤R.J x (R y):=by
 apply R.le_J _ _ 0
 intro t ht
 rw [←pair_scale_left ht,add_zero,pair,pair,norm,norm]
 gcongr
 exact R.dist_le _ _
@[simp] theorem J_self (x:X):R.J x (R x)=dist 0 x^2:=by
 apply le_antisymm
 · simpa using R.J_le_pair zero_le_one x (R x)
 · simpa using R.pair_le_map x x
lemma J_mix {t:ℝ} (ht:t∈Icc 0 1) (x:X) (z w:Y):
  (1-t)*R.J x z+t*R.J x w≤R.J x (mix t z w):=by
 unfold J
 linarith only [(R.dir x).bus_mix 0 z w ht]
lemma J_mixed (x y:X) (z w:Y):
  |(R.J x z-R.J x w)-(R.J y z-R.J y w)| ≤ dist x y*dist z w:=by
 rw [mul_comm]
 refine le_trans ?_ (mul_le_mul_of_nonneg_left (R.dir_dist_le x y) dist_nonneg)
 have:=(R.dir x).bus_mixed (R.dir y) 0 0 w z
 rw [dist_comm z]
 simpa [J,sub_eq_add_neg,add_comm] using this
lemma J_sub_left (x y:X) (z:Y):
  |R.J x z-R.J y z| ≤ dist x y*dist 0 z:=by
 simpa [dist_comm z] using R.J_mixed x y z 0
lemma J_sub_right (x:X) (z w:Y):
  |R.J x z-R.J x w| ≤ dist 0 x*dist z w:=by
 simpa [dist_comm x] using R.J_mixed x 0 z w
lemma abs_J (x:X) (z:Y) : |R.J x z| ≤ dist 0 x*dist 0 z:=by
 simpa [dist_comm x] using R.J_sub_left x 0 z
lemma J_continuous {α:Type*} [TopologicalSpace α] {f:α → X} {g:α → Y}
  (hf:Continuous f) (hg:Continuous g):Continuous fun a => R.J (f a) (g a):=
 ((R.dir_lipschitz.continuous.comp hf).directionBus continuous_const hg).neg
def defect (x y:X):=R.J x (R y)-pair x y
lemma defect_nonneg (x y:X):0≤R.defect x y:=
 sub_nonneg.mpr (R.pair_le_map x y)
@[simp] theorem defect_zero_left (x:X):R.defect 0 x=0:=by simp [defect]
@[simp] theorem defect_zero_right (x:X):R.defect x 0=0:=by simp [defect]
@[simp] theorem defect_self (x:X):R.defect x x=0:=by simp [defect]
lemma defect_scale {t:ℝ} (ht:0≤t) (x y:X):
  R.defect (scale t x) y=t*R.defect x y:=by
 simp [defect,J_scale _ ht,pair_scale_left ht,mul_sub]
lemma flow_error {t:ℝ} (ht:0≤t) (x y:X):
  dist ((R.dir x).flow (R y) t) (R (plus y (scale t x)))^2≤2*t*R.defect x y:=by
 let z:=plus y (scale t x)
 rw [dist_comm]
 refine ((R.dir x).prox (R y) (R z) ht).trans ?_
 have hd:dist (R z) (R y)≤t*dist 0 x:=by
  refine (R.dist_le ..).trans ?_
  rw [dist_comm]
  exact le_of_eq (by simp [z,dist_zero_scale ht])
 have hs:=R.pair_le_map (scale t x) z
 rw [J_scale _ ht,show z=plus (scale t x) y from plus_comm .., pair_plus_same,
   dist_zero_scale ht,pair_scale_left ht,plus_comm] at hs
 change _≤t*R.J x (R z) at hs
 rw [dir_speed, ← (R.dir x).bus_sub 0 (R z) (R y),defect,J_def]
 rw [J_def] at hs
 linarith only [hs,pow_le_pow_left₀ dist_nonneg hd 2]
end Solar
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [Zero X] [Based X]
private lemma pair_shift_left_aux (s:ℝ) (x y:X):
  pair (shift s x) y=pair x y+s*vol y:=by
 rw [pair,dist_comm 0 (shift s x),dist_sq_shift,dist_sq_shift,pair,vol_zero,
  dist_comm x 0]
 ring
private lemma pair_shift_right_aux (s:ℝ) (x y:X):
  pair x (shift s y)=pair x y+s*vol x:=by
 rw [CAT.pair_comm,pair_shift_left_aux,CAT.pair_comm]
variable [CAT0 X] [IsCone X]
private lemma vol_scale_aux {t:ℝ} (ht:0≤t) (x:X):
  vol (scale t x)=t*vol x:=by
 simpa [pair_shift_right_aux] using pair_scale_left ht x (shift 1 0)
private lemma scale_shift_aux {t:ℝ} (ht:0≤t) (s:ℝ) (x:X):
  scale t (shift s x)=shift (t*s) (scale t x):=by
 have H (a b:X) (h : ∀ z,pair a z=pair b z):a=b:=by
  have e:=h a
  have e':=h b
  rw [pair_self,CAT.pair_comm] at e
  rw [pair_self] at e'
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_pair]
  linarith only [e,e']
 apply H
 intro z
 rw [pair_scale_left ht,pair_shift_left_aux,pair_shift_left_aux,pair_scale_left ht]
 ring
variable {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y]
  [CAT0 Y] [CompleteSpace Y] (R:Solar X Y)
omit [Loose X] [Based X] in
lemma Solar.J_of_pair_add {x x':X} {z z':Y} {c:ℝ}
  (h : ∀ t,0≤t → pair (R (scale t x)) z=pair (R (scale t x')) z'+t*c):
  R.J x z=R.J x' z'+c:=by
 apply le_antisymm
 · apply R.J_le _ _ (dist 0 z'^2/2)
   intro t ht
   rw [h t ht]
   linarith only [R.pair_le_J ht x' z']
 · apply R.le_J _ _ 0
   intro t ht
   rw [h t ht]
   linarith only [R.J_le_pair ht x' z']
variable [Loose Y] [Based Y]
lemma Solar.J_shift_left (s:ℝ) (x:X) (z:Y):
  R.J (shift s x) z=R.J x z+s*vol z:=
 R.J_of_pair_add fun t ht => by rw [scale_shift_aux ht,R.map_shift,pair_shift_left_aux,mul_assoc]
lemma Solar.J_shift_right (s:ℝ) (x:X) (z:Y):
  R.J x (shift s z)=R.J x z+s*vol x:=
 R.J_of_pair_add fun t ht => by rw [pair_shift_right_aux,R.vol_map,vol_scale_aux ht]; ring
@[simp] theorem Solar.defect_shift_left (s:ℝ) (x y:X):
  R.defect (shift s x) y=R.defect x y:=by
 rw [Solar.defect,Solar.defect,R.J_shift_left,pair_shift_left_aux,R.vol_map]
 ring
@[simp] theorem Solar.defect_shift_right (s:ℝ) (x y:X):
  R.defect x (shift s y)=R.defect x y:=by
 rw [Solar.defect,Solar.defect,R.map_shift,R.J_shift_right,pair_shift_right_aux]
 ring
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD
open BSD.CAT Set Filter Filter Topology
namespace BSD.CAT.Direction
variable {Y:Type*} [MetricSpace Y] [CAT0 Y] (D E:Direction Y)
private lemma diff_bus_le (o p:Y) {t:ℝ} (ht:0<t):
  t*(D.bus o p-E.bus o p) ≤
   dist p o*dist (D.flow o t) (E.flow o t)+dist p o^2/2:=by
 have h:=D.bus_le_q o p ht
 rw [q,le_div_iff₀ (by positivity)] at h
 have k:=quad p o (D.flow o t) (E.flow o t)
 rw [D.dist_flow o ht.le,E.dist_flow o ht.le] at k
 linarith only [h,k,E.prox o p ht.le]
lemma abs_diff_bus (o p:Y) {t:ℝ} (ht:0<t):
  t * |D.bus o p-E.bus o p| ≤
   dist p o*dist (D.flow o t) (E.flow o t)+dist p o^2/2:=by
 rcases le_total 0 (D.bus o p-E.bus o p) with h|h
 · rw [abs_of_nonneg h]
   exact diff_bus_le D E o p ht
 · rw [abs_of_nonpos h,neg_sub,dist_comm (D.flow ..)]
   exact diff_bus_le E D o p ht
variable {ι:Type*} {l:Filter ι}
lemma diff_bus_tendsto (o p:ι → Y) {r:ℝ}
  (hr : ∀ᶠ i in l,dist (p i) (o i)≤r)
  {C:ℝ} (h : ∀ u:ℝ,1≤u → ∀ᶠ i in l,
   dist (D.flow (o i) (u^2)) (E.flow (o i) (u^2))≤C*u):
  Tendsto (fun i => D.bus (o i) (p i)-E.bus (o i) (p i)) l (𝓝 0):=by
 refine Metric.tendsto_nhds.mpr fun ε hε => ?_
 obtain ⟨u,hu⟩:=exists_gt (max 1 ((r*C+r^2/2)/ε))
 obtain ⟨hu,hu'⟩:=max_lt_iff.mp hu
 rw [div_lt_iff₀ hε] at hu'
 have up:=zero_lt_one.trans hu
 filter_upwards [hr,h u hu.le] with i hr hi
 rw [Real.dist_eq,sub_zero]
 apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos up)).mp
 apply (abs_diff_bus D E _ _ (sq_pos_of_pos up)).trans_lt
 have hrsq:=pow_le_pow_left₀ dist_nonneg hr 2
 linarith only [hrsq,mul_le_mul hr hi dist_nonneg (dist_nonneg.trans hr),
  mul_lt_mul_of_pos_left hu' up,mul_le_mul_of_nonneg_left hu.le (sq_nonneg r)]
end BSD.CAT.Direction
namespace BSD.H2.Solar
variable {X Y:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
  [CAT0 X] [IsCone X]
  [Lattice Y] [Shifted Y] [MetricSpace Y] [Zero Y] [CAT0 Y] [CompleteSpace Y]
  (R:Solar X Y)
lemma flow_error_sq_time {x m:X} {C:ℝ} (hc:R.defect x m≤C)
  {u:ℝ} (hu:0≤u):
  dist ((R.dir x).flow (R m) (u^2)) (R (plus m (scale (u^2) x)))≤(C+1)*u:=by
 have hC:=(R.defect_nonneg ..).trans hc
 refine le_of_sq_le_sq ((R.flow_error (sq_nonneg u) x m).trans ?_) (by positivity)
 linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg u),sq_nonneg u,sq_nonneg (C*u)]
variable {ι:Type*} {l:Filter ι}
lemma increment {x y:X} {m:ι → X}
  (sep : ∀ L:ℝ,0≤L → Tendsto
   (fun i => dist (plus (m i) (scale L x)) (plus (m i) (scale L y))) l (𝓝 0))
  {C₁ C₂:ℝ}
  (hx : ∀ᶠ i in l,R.defect x (m i)≤C₁)
  (hy : ∀ᶠ i in l,R.defect y (m i)≤C₂)
  {p:ι → Y} {r:ℝ}
  (hr : ∀ᶠ i in l,dist (p i) (R (m i))≤r):
  Tendsto (fun i => (R.J x (p i)-R.J x (R (m i))) -
           (R.J y (p i)-R.J y (R (m i)))) l (𝓝 0):=by
 have step (u:ℝ) (hu:1≤u) : ∀ᶠ i in l,
   dist ((R.dir y).flow (R (m i)) (u^2)) ((R.dir x).flow (R (m i)) (u^2)) ≤
    (C₁+C₂+3)*u:=by
  filter_upwards [hx,hy,(tendsto_order.mp (sep (u^2) (sq_nonneg u))).2 1 zero_lt_one]
   with i hx hy hi
  have up:=zero_le_one.trans hu
  have a:=R.flow_error_sq_time hx up
  have b:=R.flow_error_sq_time hy up
  rw [dist_comm] at b
  rw [dist_comm]
  apply (dist_triangle4 _ _ _ _).trans
  apply (add_le_add (add_le_add a ((R.dist_le ..).trans hi.le)) b).trans
  linarith only [hu]
 apply ((R.dir y).diff_bus_tendsto (R.dir x) _ _ hr step).congr
 intro i
 rw [R.J_def,R.J_def,R.J_def,R.J_def,
  ← (R.dir y).bus_sub 0 (p i), ← (R.dir x).bus_sub 0 (p i)]
 ring
lemma pair_increment [CompleteSpace X] {x y:X} {m:ι → X}
  (sep : ∀ L:ℝ,0≤L → Tendsto
   (fun i => dist (plus (m i) (scale L x)) (plus (m i) (scale L y))) l (𝓝 0))
  {p:ι → X} {r:ℝ}
  (hr : ∀ᶠ i in l,dist (p i) (m i)≤r):
  Tendsto (fun i => (pair x (p i)-pair x (m i)) -
           (pair y (p i)-pair y (m i))) l (𝓝 0):=by
 simpa using (id X).increment sep (C₁:=0) (C₂:=0)
  (by simp [defect]) (by simp [defect]) hr
lemma defect_increment [CompleteSpace X] {x y:X} {m:ι → X}
  (sep : ∀ L:ℝ,0≤L → Tendsto
   (fun i => dist (plus (m i) (scale L x)) (plus (m i) (scale L y))) l (𝓝 0))
  {C₁ C₂:ℝ}
  (hx : ∀ᶠ i in l,R.defect x (m i)≤C₁)
  (hy : ∀ᶠ i in l,R.defect y (m i)≤C₂)
  {p:ι → X} {r:ℝ}
  (hr : ∀ᶠ i in l,dist (p i) (m i)≤r):
  Tendsto (fun i => (R.defect x (p i)-R.defect x (m i)) -
           (R.defect y (p i)-R.defect y (m i))) l (𝓝 0):=by
 have hr' : ∀ᶠ i in l,dist (R (p i)) (R (m i))≤r:=
  hr.mono fun _ e => (R.dist_le ..).trans e
 have h:=(R.increment sep hx hy hr').sub (pair_increment sep hr)
 rw [sub_zero] at h
 exact h.congr fun i => by unfold defect; ring
lemma J_along {p:ℝ → Y} {v:ℝ} (ray:Ray p v)
  {d:X} {r:ℝ}
  (hr : ∀ᶠ t in atTop,dist (p t) (R (scale t d))≤r)
  (x : X) {s : ℝ} (hs : 0 ≤ s) :
  R.J x (p 0)+s*pair x d≤R.J x (p s):=by
 have a:Tendsto (fun t:ℝ => s/t) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_id
 have lim:=((((a.const_sub 1).mul_const (R.J x (p 0))).add_const
  (s*pair x d))).sub (a.mul_const (dist 0 x*r))
 rw [sub_zero,one_mul,zero_mul,sub_zero] at lim
 apply le_of_tendsto lim
 filter_upwards [hr,eventually_gt_atTop s] with t ht h
 rw [(ray.radial_div hs h.le).eq_mix (in_div hs h.le)]
 apply le_trans _ (R.J_mix (in_div hs h.le) ..)
 rw [add_sub_assoc]
 apply add_le_add le_rfl
 have hp:=hs.trans_lt h
 rw [show s*pair x d=(s/t)*(t*pair x d) from by
  rw [← mul_assoc,div_mul_cancel₀ _ hp.ne'], ← mul_sub, ← pair_scale_right hp.le]
 apply mul_le_mul_of_nonneg_left _ (div_nonneg hs hp.le)
 have l:=(abs_le.mp (R.J_sub_right x (p t) (R (scale t d)))).1
 linarith only [l,R.pair_le_map x (scale t d),
  mul_le_mul_of_nonneg_left ht (dist_nonneg (x:=0) (y:=x))]
theorem J_flow_lower (d x : X) (z : Y) {s : ℝ} (hs : 0 ≤ s) :
  R.J x z+s*pair x d≤R.J x ((R.dir d).flow z s):=by
 have h:=R.J_along ((R.dir d).ray z) (d:=d) (r:=dist z 0)
  (Eventually.of_forall fun t => by simpa using (R.dir d).short z 0 t) x hs
 rwa [Direction.flow_zero] at h
theorem mono_defect_scale (x d : X) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
  R.defect x (scale s d)≤R.defect x (scale t d):=by
 unfold defect
 rw [pair_scale_right hs,pair_scale_right (hs.trans ht),← R.dir_flow,← R.dir_flow]
 have h:=R.J_flow_lower d x ((R.dir d).flow 0 s) (sub_nonneg.mpr ht)
 rw [← Direction.flow_add _ _ hs (sub_nonneg.mpr ht),add_sub_cancel] at h
 linarith only [h]
lemma defect_scale_limit {x d:X} {C:ℝ}
  (h : ∀ t,0≤t → R.defect x (scale t d)≤C):
  ∃ c,Tendsto (fun t => R.defect x (scale t d)) atTop (𝓝 c):=
 convergence_mono (fun _ hs _ ht => R.mono_defect_scale x d hs.le ht)
  (fun t ht => h t ht.le)
def step (d:X) (t:ℝ) (x:X):Y:=
 (R.dir x).flow (R (scale t d)) 1
lemma step_prox (d:X) (t:ℝ) (x:X) (z:Y):
  dist z (R.step d t x)^2 ≤
   dist z (R (scale t d))^2+dist 0 x^2 +
    2*(R.J x (R (scale t d))-R.J x z):=by
 apply ((R.dir x).prox _ _ zero_le_one).trans
 rw [R.dir_speed,R.J_def,R.J_def,← (R.dir x).bus_sub 0 z]
 exact le_of_eq (by ring)
theorem step_proj (d x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
  dist (R (scale s d)) (R.step d t x)^2 ≤
   (s-t)^2*dist 0 d^2+dist 0 x^2-2*(s-t)*pair x d +
    2*(R.defect x (scale t d)-R.defect x (scale s d)):=by
 apply (R.step_prox ..).trans
 rw [R.ray d hs ht,mul_pow,sq_abs,defect,defect,
  pair_scale_right hs,pair_scale_right ht]
 exact le_of_eq (by ring)
theorem step_continue (d x : X) {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
  dist ((R.dir d).flow (R.step d s x) (t-s)) (R.step d t x)^2 ≤
   2*(R.defect x (scale t d)-R.defect x (scale s d)):=by
 have a:dist ((R.dir d).flow (R.step d s x) (t-s)) (R (scale t d))≤dist 0 x:=by
  have h:=(R.dir d).short ((R.dir d).flow 0 s) (R.step d s x) (t-s)
  rw [← Direction.flow_add _ _ hs (sub_nonneg.mpr ht),add_sub_cancel,
   R.dir_flow,R.dir_flow,step,Direction.dist_flow_one,R.dir_speed] at h
  rw [dist_comm]
  exact h
 have b:R.J x (R.step d s x)=R.J x (R (scale s d))+dist 0 x^2:=by
  rw [R.J_def,step,R.J_def,Direction.bus_flow _ _ _ zero_le_one,R.dir_speed]
  ring
 have c:=R.J_flow_lower d x (R.step d s x) (sub_nonneg.mpr ht)
 apply (R.step_prox ..).trans
 rw [defect,defect,pair_scale_right hs,pair_scale_right (hs.trans ht)]
 linarith only [b,c,pow_le_pow_left₀ dist_nonneg a 2]
lemma step_contract {d x y:X} {C₁ C₂:ℝ}
  (hx : ∀ᶠ t in atTop,R.defect x (scale t d)≤C₁)
  (hy : ∀ᶠ t in atTop,R.defect y (scale t d)≤C₂)
  {s ε : ℝ} (hs : 0 ≤ s) (he : 0 < ε) :
  ∀ᶠ t in atTop,dist (R.step d t x) (R.step d t y) ≤
   dist (plus x (scale s d)) (plus y (scale s d))+ε:=by
 obtain ⟨u,hu⟩:=exists_gt (max 1 ((C₁+C₂+2)/ε))
 obtain ⟨hu,hu'⟩:=max_lt_iff.mp hu
 rw [div_lt_iff₀ he] at hu'
 have up:=zero_lt_one.trans hu
 have hL:1≤u^2:=one_le_pow₀ hu.le
 filter_upwards [eventually_ge_atTop (s*u^2),hx,hy] with t ht hx hy
 have hD:dist (plus (scale t d) (scale (u^2) x)) (plus (scale t d) (scale (u^2) y))
   ≤ u^2*dist (plus x (scale s d)) (plus y (scale s d)):=by
  rw [← dist_scale_scale (sq_nonneg u),scale_plus,scale_plus,
   scale_scale (sq_nonneg u) hs,mul_comm (u^2) s,plus_comm (scale t d),
   plus_comm (scale t d)]
  have a:=(asDir d).short ((asDir d).flow (scale (u^2) x) (s*u^2))
   ((asDir d).flow (scale (u^2) y) (s*u^2)) (t-s*u^2)
  have hs':=mul_nonneg hs (sq_nonneg u)
  have ht':=sub_nonneg.mpr ht
  rw [← Direction.flow_add _ _ hs' ht', ← Direction.flow_add _ _ hs' ht', add_sub_cancel] at a

  exact a
 have h:=(R.dir x).dist_div_mono (R.dir y) (R (scale t d)) zero_lt_one hL
 rw [div_one] at h
 apply h.trans
 rw [div_le_iff₀' (sq_pos_of_pos up)]
 have b:=R.flow_error_sq_time hy up.le
 rw [dist_comm] at b
 apply (dist_triangle4 _ _ _ _).trans
 apply (add_le_add (add_le_add (R.flow_error_sq_time hx up.le)
  ((R.dist_le ..).trans hD)) b).trans
 linarith only [mul_lt_mul_of_pos_left hu' up]
end BSD.H2.Solar
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology
open CAT
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
section Pair
variable [Zero X] [Based X]
lemma pair_shift_left (t:ℝ) (x y:X):
  pair (shift t x) y=pair x y+t*vol y:=by
 unfold pair
 rw [dist_sq_shift_right,dist_sq_shift,vol_zero]
 ring
lemma pair_shift_right (t:ℝ) (x y:X):
  pair x (shift t y)=pair x y+t*vol x:=by
 rw [CAT.pair_comm,pair_shift_left,CAT.pair_comm y]
end Pair
variable [CAT0 X]
lemma vol_mix (ht:t∈Icc 0 1) (x y:X):
  vol (mix t x y)=(1-t)*vol x+t*vol y:=by
 have h (s:ℝ):=dist_mix_sq_le ht (shift s (mix t x y)) x y
 have hn (s : ℝ) : 0 ≤ s * (vol (mix t x y) - ((1-t)*vol x + t*vol y)) := by
  specialize h s
  simp only [dist_sq_shift,dist_self] at h
  rw [dist_comm _ x,(isMix_mix ht x y).left,(isMix_mix ht x y).right] at h
  linarith only [h]
 linarith only [hn 1,hn (-1)]
lemma vol_mid (x y:X):vol (mid x y)=(vol x+vol y)/2:=by
 rw [mid,vol_mix in_half]
 ring
lemma mix_shift_right (ht:t∈Icc 0 1) (s:ℝ) (x y:X):
  mix t x (shift s y)=shift (t*s) (mix t x y):=by
 let p:=shift (t*s) (mix t x y)
 have h:dist p (mix t x (shift s y))^2≤0:=by
  refine (dist_mix_sq_le ht p x (shift s y)).trans_eq ?_
  unfold p
  rw [dist_sq_shift,dist_sq_shift,dist_sq_shift_right,dist_sq_shift_right,
   vol_shift,vol_mix ht,dist_comm (mix t x y) x,
   (isMix_mix ht x y).left,(isMix_mix ht x y).right]
  ring
 exact (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))).symm
lemma mix_shift_left (ht:t∈Icc 0 1) (s:ℝ) (x y:X):
  mix t (shift s x) y=shift ((1-t)*s) (mix t x y):=by
 rw [← mix_flip,mix_shift_right (in_flip ht),mix_flip]
private lemma mix_mono_aux (ht:t∈Icc 0 1) (hx:x≤z) (hy:y≤w):
  mix t x y ≤ mix t z w := by
 let p:=mix t x y
 let q:=mix t z w
 have hp:IsMix t x y p:=isMix_mix ht x y
 have hq:IsMix t z w q:=isMix_mix ht z w
 have h₁:=mul_le_mul_of_nonneg_left (dist_sq_sort p q x z) (sub_nonneg.mpr ht.2)
 have h₂:=mul_le_mul_of_nonneg_left (dist_sq_sort p q y w) ht.1
 rw [inf_eq_left.mpr hx,sup_eq_right.mpr hx,
  dist_comm p x,dist_comm q z,hp.left,hq.left] at h₁
 rw [inf_eq_left.mpr hy,sup_eq_right.mpr hy,hp.right,hq.right] at h₂
 have h:dist (p⊓q) p^2≤0:=by
  linarith only [hp.dist_sq_le ht (p⊓q),hq.dist_sq_le ht (p⊔q),h₁,h₂,
   sq_nonneg (dist (p⊔q) q)]
 exact inf_eq_left.mp (dist_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _))))
lemma mix_mono (t : ℝ) (hx : x ≤ z) (hy : y ≤ w) : mix t x y ≤ mix t z w := by
 simpa using mix_mono_aux (clip_mem t) hx hy
lemma mid_mono (hx : x ≤ z) (hy : y ≤ w) : mid x y ≤ mid z w := mix_mono _ hx hy
lemma inf_le_mix (t : ℝ) (x y : X) : x ⊓ y ≤ mix t x y := by
 simpa using mix_mono t (show x⊓y≤x from inf_le_left) (show x⊓y≤y from inf_le_right)
lemma mix_le_sup (t:ℝ) (x y:X):mix t x y≤x⊔y:=by
 simpa using mix_mono t (show x≤x⊔y from le_sup_left) (show y≤x⊔y from le_sup_right)
variable [Zero X] [IsCone X]
private lemma scale_le_scale_small (ht:0<t) (ht1:t≤1):
  scale t x ≤ scale t y ↔ x ≤ y := by
 have mono:Monotone (scale t:X → X):=by
  intro x y h
  rw [← mix_zero_eq_scale ⟨ht.le,ht1⟩, ← mix_zero_eq_scale ⟨ht.le,ht1⟩]
  exact mix_mono _ le_rfl h
 exact ⟨le_reflect mono ht (fun a b => (dist_scale_scale ht.le a b).le)
  (dist_scale_scale ht.le ..),fun h => mono h⟩
omit [Lattice X] [Shifted X] [Loose X] in
lemma scale_inv_scale (ht:0<t) (x:X):scale t⁻¹ (scale t x)=x:=by
 rw [scale_scale (inv_nonneg.mpr ht.le) ht.le,inv_mul_cancel₀ ht.ne',scale_one]
lemma scale_le_scale_iff (ht : 0 < t) : scale t x ≤ scale t y ↔ x ≤ y := by
 rcases le_total t 1 with h|h
 · exact scale_le_scale_small ht h
 rw [← scale_le_scale_small (inv_pos.mpr ht) (inv_le_one_of_one_le₀ h),
  scale_inv_scale ht,scale_inv_scale ht]
def scaleIso (t:ℝ) (ht:0<t):X ≃o X where
 toFun:=scale t
 invFun:=scale t⁻¹
 left_inv:=scale_inv_scale ht
 right_inv x:=by simpa using scale_inv_scale (inv_pos.mpr ht) x
 map_rel_iff':=scale_le_scale_iff ht
lemma scale_mono (t : ℝ) (h : x ≤ y) : scale t x ≤ scale t y := by
 rcases lt_or_ge 0 t with ht|ht
 · exact (scale_le_scale_iff ht).mpr h
 · simp [scale_nonpos ht]
lemma scale_sup (t:ℝ) (x y:X):scale t (x⊔y)=scale t x⊔scale t y:=by
 rcases lt_or_ge 0 t with ht|ht
 · exact (scaleIso t ht).map_sup ..
 · simp [scale_nonpos ht]
lemma scale_inf (t:ℝ) (x y:X):scale t (x⊓y)=scale t x⊓scale t y:=by
 rcases lt_or_ge 0 t with ht|ht
 · exact (scaleIso t ht).map_inf ..
 · simp [scale_nonpos ht]
lemma plus_mono (hx:x≤z) (hy:y≤w):plus x y≤plus z w:=
 scale_mono _ (mid_mono hx hy)
lemma scale_shift (ht:0≤t) (s:ℝ) (x:X):
  scale t (shift s x)=shift (t*s) (scale t x):=by
 have small {t:ℝ} (ht:t∈Icc 0 1) (s:ℝ) (x:X):
   scale t (shift s x)=shift (t*s) (scale t x):=by
  rw [← mix_zero_eq_scale ht,mix_shift_right ht,mix_zero_eq_scale ht]
 rcases le_total t 1 with h|h
 · exact small ⟨ht,h⟩ ..
 have ht':0<t:=lt_of_lt_of_le zero_lt_one h
 apply scale_injective (inv_pos.mpr ht')
 rw [scale_inv_scale ht',small ⟨inv_nonneg.mpr ht,inv_le_one_of_one_le₀ h⟩,
  scale_inv_scale ht',inv_mul_cancel_left₀ ht'.ne']
lemma plus_shift_left (t:ℝ) (x y:X):plus (shift t x) y=shift t (plus x y):=by
 unfold plus mid
 rw [mix_shift_left in_half,scale_shift (by norm_num)]
 congr 1
 ring
variable [Based X]
lemma vol_scale (ht:0≤t) (x:X):vol (scale t x)=t*vol x:=by
 simpa [pair_shift_right] using pair_scale_left ht x (shift 1 0)
@[simp] lemma vol_plus (x y:X):vol (plus x y)=vol x+vol y:=by
 rw [plus,vol_scale (by norm_num),vol_mid]
 ring
lemma gap_scale_scale (ht:0≤t) (x y:X):
  gap (scale t x) (scale t y)=t*gap x y:=by
 rw [gap, ← scale_sup,vol_scale ht,vol_scale ht,gap,mul_sub]
omit [Based X]
lemma scale_nonneg (t : ℝ) (hx : 0 ≤ x) : 0 ≤ scale t x := by simpa using scale_mono t hx
lemma scale_of_nonpos (t:ℝ) (hx:x≤0):scale t x≤0:=by simpa using scale_mono t hx
lemma scale_mono_nonneg (hx : 0 ≤ x) (hst : s ≤ t) : scale s x ≤ scale t x := by
 rcases le_total s 0 with h|h
 · rw [scale_nonpos h]
   exact scale_nonneg _ hx
 conv_rhs => rw [← sub_add_cancel t s,scale_add (sub_nonneg.mpr hst) h]
 simpa using plus_mono (scale_nonneg (t-s) hx) (le_refl (scale s x))
lemma scale_anti_nonpos (hx : x ≤ 0) (hst : s ≤ t) : scale t x ≤ scale s x := by
 rcases le_total s 0 with h|h
 · rw [scale_nonpos h]
   exact scale_of_nonpos _ hx
 conv_lhs => rw [← sub_add_cancel t s,scale_add (sub_nonneg.mpr hst) h]
 simpa using plus_mono (scale_of_nonpos (t-s) hx) (le_refl (scale s x))
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology CAT
variable {X:Type*} [Lattice X] [Shifted X]
variable {x y z w:X} {r s t:ℝ}
inductive Fold (x y:X):X → X → Prop
 | start:Fold x y x y
 | sort {a b}:Fold x y a b → Fold x y (a⊓b) (a⊔b)
 | move {a b}:Fold x y a b → ∀ t,Fold x y (shift t a) (shift (-t) b)
variable [MetricSpace X] [Loose X]
variable {a b c d:X}
namespace Fold
lemma near (h:Fold x y a b) (hn:Near x y):Near a b:=by
 induction h with
 | start => exact hn
 | @sort a b _ ih =>
   exact ((Near.refl a).inf ih).symm.trans ((Near.refl a).sup ih)
 | move _ t ih => exact (ih.symm.shift_right t).symm.shift_right _
lemma transfer (h:Fold x y a b) (z w:X):
  ∃ c d,Fold z w c d ∧
   dist a c^2+dist b d^2≤dist x z^2+dist y w^2:=by
 induction h with
 | start => exact ⟨_,_,.start,le_rfl⟩
 | sort _ ih =>
   obtain ⟨_,_,k,v⟩:=ih
   exact ⟨_,_,k.sort,(dist_sq_sort ..).trans v⟩
 | move _ t ih =>
   obtain ⟨_,_,k,v⟩:=ih
   exact ⟨_,_,k.move t,by simpa⟩
def energy (z x y:X):=dist z x^2+dist z y^2-dist x y^2/2
omit [Loose X] [Shifted X] [Lattice X] in
lemma energy_nonneg (z x y:X):0≤energy z x y:=by
 have h:=dist_triangle x z y
 rw [dist_comm x z] at h
 unfold energy
 linarith only [pow_le_pow_left₀ dist_nonneg h 2,sq_nonneg (dist z x-dist z y)]
lemma energy_le (h:Fold x y a b) (hn:Near x y) (z:X):
  energy z a b≤energy z x y:=by
 induction h with
 | start => exact le_rfl
 | @sort a b h ih =>
   refine le_trans ?_ ih
   rw [energy,energy,dist_comm (a⊓b),(h.near hn).dist_sup_inf]
   exact sub_le_sub_right (by simpa using dist_sq_sort z z a b) _
 | move _ t ih =>
   refine le_trans (le_of_eq ?_) ih
   rw [energy,energy,dist_sq_shift,vol_shift]
   simp only [dist_sq_shift_right]
   ring
lemma energy_self (h:Fold x y a b) (hn:Near x y):
  energy a x y≤dist a b^2:=by
 have hx:=h.energy_le hn x
 have hy:=h.energy_le hn y
 have hb:=energy_nonneg b x y
 simp only [energy,dist_self] at hx hy hb ⊢
 rw [dist_comm y x] at hy
 rw [dist_comm b x,dist_comm b y] at hb
 rw [dist_comm a x,dist_comm a y]
 linarith only [hx,hy,hb]
lemma dist_le (h:Fold x y a b) (k:Fold x y c d) (hn:Near x y):
  dist a c≤dist a b+dist c d:=by
 have he:=(k.energy_le hn a).trans (h.energy_self hn)
 unfold energy at he
 apply le_of_sq_le_sq _ (by positivity)
 linarith only [he,sq_nonneg (dist a d),sq_nonneg (dist c d),
  show 0≤dist a b*dist c d by positivity]
omit [Loose X] [MetricSpace X] in
private lemma pinched (ht:0≤t) (h:Fold x y a b)
  (ha : a ≤ shift t b) (hb : b ≤ shift t a) :
  ∃ c d, Fold x y c d ∧ c ≤ d ∧ d ≤ shift t c := by
 refine ⟨_,_,h.sort,inf_le_left.trans le_sup_left,?_⟩
 rw [shift_inf]
 exact sup_le (le_inf (le_shift_self ht _) ha) (le_inf hb (le_shift_self ht _))
omit [Loose X] [MetricSpace X] in
private lemma halve (ht:0≤t) (h:Fold x y a b)
  (ha : a ≤ b) (hb : b ≤ shift t a) :
  ∃ c d, Fold x y c d ∧ c ≤ d ∧ d ≤ shift (t/2) c := by
 apply pinched (by positivity) (h.move (t/4))
 · rw [shift_shift,show t/2 + -(t/4)=t/4 by ring]
   exact monotone_shift _ ha
 · rwa [shift_le_iff,shift_shift,shift_shift,
    show - -(t/4)+t/2+t/4=t by ring]
lemma short_of_bound (h:Bound x y) {ε:ℝ} (hε:0<ε):
  ∃ a b,Fold x y a b∧dist a b<ε:=by
 obtain ⟨R,hR,h₁,h₂⟩:=h
 have aux (n : ℕ) : ∃ a b, Fold x y a b ∧ a ≤ b ∧ b ≤ shift (R/2^n) a := by
  induction n with
  | zero => simpa using pinched hR .start (le_shift_iff.mpr h₁) h₂
  | succ n ih =>
    obtain ⟨_,_,k,l,r⟩:=ih
    rw [pow_succ,show R/(2^n*2)=R/2^n/2 by ring]
    exact halve (by positivity) k l r
 have hl:Tendsto (fun n:ℕ => (R/2^n)*√(mass X)) atTop (𝓝 0):=by
  simpa using ((tendsto_const_nhds (x:=R)).div_atTop
   (tendsto_pow_atTop_atTop_of_one_lt (by norm_num:(1:ℝ)<2))).mul_const (√(mass X))
 obtain ⟨n,hn⟩:=(hl.eventually (gt_mem_nhds hε)).exists
 obtain ⟨_,_,k,l,r⟩:=aux n
 exact ⟨_,_,k,(dist_le_shift (by positivity) l r).trans_lt hn⟩
lemma short (h:Near x y) {ε:ℝ} (hε:0<ε):
  ∃ a b,Fold x y a b∧dist a b<ε:=by
 have ht:0<ε/3:=by positivity
 obtain ⟨z,hb,hz⟩:=h.approx ht
 obtain ⟨a,b,k,v⟩:=short_of_bound hb ht
 obtain ⟨c,d,r,u⟩:=k.transfer x y
 rw [dist_self,dist_comm z y] at u
 have hc:dist a c≤dist y z:=le_of_sq_le_sq (by
  linarith only [u,sq_nonneg (dist b d)]) dist_nonneg
 have hd:dist b d≤dist y z:=le_of_sq_le_sq (by
  linarith only [u,sq_nonneg (dist a c)]) dist_nonneg
 refine ⟨_,_,r,?_⟩
 linarith only [dist_triangle c a d,dist_triangle a b d,dist_comm c a,hz,hc,hd,v]
lemma short_seq (h:Near x y):
  ∃ a b:ℕ → X,(∀ n,Fold x y (a n) (b n)) ∧
   Tendsto (fun n => dist (a n) (b n)) atTop (𝓝 0):=by
 obtain ⟨r,-,hr,hlim⟩:=exists_seq_strictAnti_tendsto (0:ℝ)
 choose a b k v using fun n => short h (hr n)
 exact ⟨a,b,k,squeeze_zero (fun _ => dist_nonneg) (fun n => (v n).le) hlim⟩
end Fold
open Fold
lemma Near.exists_mid [CompleteSpace X] (h:Near x y):
  ∃ m, ∀ z,dist z m^2≤(dist z x^2+dist z y^2)/2-dist x y^2/4:=by
 obtain ⟨a,b,k,v⟩:=short_seq h
 have hc:CauchySeq a:=by
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨n,hn⟩:=eventually_atTop.mp (v.eventually (gt_mem_nhds (half_pos he)))
  exact ⟨n,fun i hi j hj => ((k i).dist_le (k j) h).trans_lt
   ((add_lt_add (hn i hi) (hn j hj)).trans_eq (add_halves ε))⟩
 obtain ⟨m,ha⟩:=cauchySeq_tendsto_of_complete hc
 have hb:=ha.congr_dist v
 refine ⟨m,fun z => ?_⟩
 have hl:Tendsto (fun n => energy z (a n) (b n)) atTop (𝓝 (energy z m m)):=
  (((tendsto_const_nhds.dist ha).pow 2).add ((tendsto_const_nhds.dist hb).pow 2)).sub
   (((ha.dist hb).pow 2).div_const 2)
 have u:=le_of_tendsto' hl (fun n => (k n).energy_le h z)
 unfold energy at u
 rw [dist_self] at u
 linarith only [u]
lemma cat0 [CompleteSpace X] [Tight X]:CAT0 X:=
 CAT0.of_exists_mid fun x y => (near x y).exists_mid
lemma Near.fold_mid (h:Near x y) (hm:IsMix (1/2) x y z):
  ∃ a b:ℕ → X,(∀ n,Fold x y (a n) (b n)) ∧
   Tendsto a atTop (𝓝 z)∧Tendsto b atTop (𝓝 z):=by
 obtain ⟨a,b,k,v⟩:=short_seq h
 have ha:Tendsto a atTop (𝓝 z):=by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) v
  have u:=(k n).energy_le h z
  unfold energy at u
  rw [dist_comm z x,hm.left,hm.right,dist_comm z (a n)] at u
  apply le_of_sq_le_sq _ dist_nonneg
  linarith only [u,sq_nonneg (dist z (b n)),sq_nonneg (dist (a n) (b n))]
 exact ⟨a,b,k,ha,ha.congr_dist v⟩
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology CAT
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma dist_sq_submod (z x y:X):
  dist z (x⊓y)^2+dist z (x⊔y)^2≤dist z x^2+dist z y^2:=by
 simpa using dist_sq_sort z z x y
lemma distrib_of_modular (hx:Near z x) (hy:Near z y)
  (he:dist z (x⊓y)^2+dist z (x⊔y)^2=dist z x^2+dist z y^2):
  z⊔(x⊓y)=(z⊔x)⊓(z⊔y) ∧
  z⊓(x⊔y)=(z⊓x)⊔(z⊓y):=by
 have u:=dist_sq_submod z (z⊔x) (z⊔y)
 have l:=dist_sq_submod z (z⊓x) (z⊓y)
 rw [show (z⊔x)⊔(z⊔y)=z⊔(x⊔y) by simp [sup_assoc,sup_left_comm x z]] at u
 rw [show (z⊓x)⊓(z⊓y)=z⊓(x⊓y) by simp [inf_assoc,inf_left_comm x z]] at l
 have hu:z⊔(x⊓y)≤(z⊔x)⊓(z⊔y):=
  le_inf (sup_le_sup le_rfl inf_le_left) (sup_le_sup le_rfl inf_le_right)
 have hl:(z⊓x)⊔(z⊓y)≤z⊓(x⊔y):=
  sup_le (inf_le_inf le_rfl le_sup_left) (inf_le_inf le_rfl le_sup_right)
 have dl:=dist_sq_add_of_le hl inf_le_left
 rw [dist_comm _ z,dist_comm _ z] at dl
 have e:dist (z⊔(x⊓y)) ((z⊔x)⊓(z⊔y))^2 +
   dist ((z⊓x)⊔(z⊓y)) (z⊓(x⊔y))^2≤0:=by
  linarith only [dist_sq_add_of_le le_sup_left hu,dl,u,l,he,hx.pyth,hy.pyth,
   (hx.inf hy).pyth,(hx.sup hy).pyth]
 have k:=(add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
  (le_antisymm e (by positivity))
 simp at k
 exact ⟨k.1,k.2.symm⟩
variable [CAT0 X] [Zero X] [IsCone X]
lemma Near.norm_sq_modular (h:Near x y):
  dist 0 (x⊓y)^2+dist 0 (x⊔y)^2=dist 0 x^2+dist 0 y^2:=by
 refine le_antisymm (dist_sq_submod ..) ?_
 have e (a:X):=pair_scale_left (by norm_num:(0:ℝ)≤2) x a
 unfold pair at e
 have ex:=e x
 rw [dist_self] at ex
 linarith only [h.pyth,dist_sq_submod (scale 2 x) x y,ex,e y,e (x⊓y),e (x⊔y)]
lemma distrib_scalar (hx:Near 0 x) (hy:Near 0 y) (t:ℝ):
  shift t 0⊔(x⊓y)=(shift t 0⊔x)⊓(shift t 0⊔y) ∧
  shift t 0⊓(x⊔y)=(shift t 0⊓x)⊔(shift t 0⊓y):=by
 refine distrib_of_modular (hx.symm.shift_right t).symm (hy.symm.shift_right t).symm ?_
 simp only [dist_sq_shift]
 linarith only [(hx.symm.trans hy).norm_sq_modular,
  congrArg (fun u => t*u) (vol_modular x y)]
variable [Based X]
lemma IsInd.sort (hx:IsInd x) (hy:IsInd y):IsInd (x⊓y)∧IsInd (x⊔y):=by
 have au:=sup_le hx.le hy.le
 have al:=le_inf hx.nonneg hy.nonneg
 have bu:=inf_le_left.trans hx.le (a:=x⊓y)
 have bl:0≤x⊔y:=hx.nonneg.trans le_sup_left
 have u:=dist_sq_le_vol_unit bl au
 have l:=dist_sq_le_vol_unit al bu
 have e:=((bound_ind hx).symm.trans (bound_ind hy)).near.norm_sq_modular
 rw [hx.dist_sq,hy.dist_sq,← vol_modular] at e
 exact ⟨⟨al,bu,by linarith only [u,l,e]⟩,⟨bl,au,by linarith only [u,l,e]⟩⟩
lemma IsInd.inf (hx:IsInd x) (hy:IsInd y):IsInd (x⊓y):=(hx.sort hy).1
lemma IsInd.sup (hx:IsInd x) (hy:IsInd y):IsInd (x⊔y):=(hx.sort hy).2
section
omit [CAT0 X] [IsCone X] [Based X]
lemma pair_rect (hx:x≤z) (hy:y≤w):
  pair x w+pair z y≤pair x y+pair z w:=by
 have h:=dist_sq_sort x z w y
 simp [hx,hy] at h
 unfold pair
 linarith only [h]
lemma pair_mono (hx:0≤x) (hy:y≤z):pair x y≤pair x z:=by
 simpa using pair_rect hx hy
end
omit [Based X] in
lemma Near.pair_sort_self (h:Near x y):
  pair x (x⊓y)+pair x (x⊔y)=pair x x+pair x y:=by
 unfold pair
 rw [dist_self]
 linarith only [h.norm_sq_modular,h.pyth]
theorem IsInd.pair_unit (hx : IsInd x) (hp : 0 ≤ y) (hu : y ≤ shift 1 0) :
  pair x y=vol (x⊓y):=by
 have hsup:pair x (x⊔y)=pair x x:=
  le_antisymm
   ((pair_mono hx.nonneg (sup_le hx.le hu)).trans (by simp [pair_shift_right,hx.dist_sq]))
   (pair_mono hx.nonneg le_sup_left)
 have l:=pair_rect hx.le (le_inf hx.nonneg hp)
 have u:=pair_rect hx.le (show x⊓y≤x from inf_le_left)
 simp [pair_shift_left,hx.dist_sq] at l u
 have by':Bound 0 y:=Bound.of_window (a:=0) (by simpa) hu
 linarith only [l,u,hsup,((bound_ind hx).symm.trans by').near.pair_sort_self]
lemma IsInd.dist_sq_eq (hx:IsInd x) (hy:IsInd y):
  dist x y^2=vol (x⊔y)-vol (x⊓y):=by
 have h:=hx.pair_unit hy.nonneg hy.le
 unfold pair at h
 linarith only [h,hx.dist_sq,hy.dist_sq,vol_modular x y]
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild
open MeasureTheory Filter Topology Set
open scoped ENNReal
variable {Ω:Type*} [MeasurableSpace Ω]
structure Paid (P:Measure Ω) (f:Ω → ℝ≥0∞) (a:ℝ≥0∞):Prop where
 meas:AEMeasurable f P
 mean : ∫⁻ ω,f ω ∂P=a
structure UnitPaid (P:Measure Ω) (f:Ω → ℝ):Prop where
 nonneg : ∀ ω,0≤f ω
 meas:Measurable f
 paid:Paid P (fun ω => ENNReal.ofReal (f ω)) 1
namespace Paid
variable {P:Measure Ω} {f g:Ω → ℝ≥0∞} {a:ℝ≥0∞}
lemma congr (h:Paid P f a) (he:f =ᵐ[P] g):Paid P g a:=
 ⟨h.meas.congr he,(lintegral_congr_ae he.symm).trans h.mean⟩
lemma mul (h:Paid P f a) (b:ℝ≥0∞):Paid P (fun ω => f ω*b) (a*b):=
 ⟨h.meas.mul_const b,by rw [lintegral_mul_const'' b h.meas,h.mean]⟩
lemma finite (h:Paid P f a) (ha:a ≠ ∞) : ∀ᵐ ω ∂P,f ω < ∞ :=
 ae_lt_top' h.meas (by rwa [h.mean])
lemma saturate (h:Paid P f a) (k:Paid P g a) (ha:a ≠ ∞) (hle:f ≤ᵐ[P] g):
  f =ᵐ[P] g:=
 ae_eq_of_ae_le_of_lintegral_le hle (by rwa [h.mean]) k.meas (by rw [h.mean,k.mean])
lemma saturate_measure {X ι:Type*} [MeasurableSpace X] [Countable ι]
  (s:ι → Set X) (cover : ⋃ i,s i=univ)
  {μ ν:Ω → Measure X}
  (paid : ∀ i, ∃ b,b ≠ ∞ ∧
   Paid P (fun ω => μ ω (s i)) b∧Paid P (fun ω => ν ω (s i)) b)
  (hle:μ ≤ᵐ[P] ν):
  μ =ᵐ[P] ν:=by
 have step (i) : ∀ᵐ ω ∂P,(μ ω).restrict (s i)=(ν ω).restrict (s i):=by
  obtain ⟨b,hb,h,g⟩:=paid i
  filter_upwards [hle,h.finite hb,
   h.saturate g hb (hle.mono fun _ hw => hw _)] with ω hw lt eq
  have:IsFiniteMeasure ((μ ω).restrict (s i)):=isFiniteMeasure_restrict.mpr lt.ne
  exact Measure.eq_of_le_of_measure_univ_eq (Measure.restrict_mono Subset.rfl hw) (by simpa)
 filter_upwards [ae_all_iff.mpr step] with ω hw
 simpa [cover] using Measure.restrict_iUnion_congr.mpr hw
end Paid
lemma UnitPaid.mul {P:Measure Ω} {f} (h:UnitPaid P f) (b:ℝ≥0∞):
  Paid P (fun ω => ENNReal.ofReal (f ω)*b) b:=by
 simpa only [one_mul] using h.paid.mul b
end CurveBSD.BSD.P2.Wild
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Kakutani
open Set Function Filter Topology
variable {E:Type*} [CostSpace E]
def Perp (x y:E):=x⊓y=0
namespace Perp
variable {x y z:E}
lemma left (h:Perp x y):0≤x:=h ▸ inf_le_left
lemma symm (h:Perp x y):Perp y x:=(inf_comm ..).trans h
lemma right (h:Perp x y):0≤y:=h.symm.left
lemma zero (hx:0≤x):Perp x 0:=inf_eq_right.mpr hx
lemma mono (h:Perp x y) (hz:0≤z) (hle:z≤y):Perp x z:=by
 exact le_antisymm ((inf_le_inf_left _ hle).trans_eq h) (le_inf h.left hz)
lemma add (h:Perp x y) (h':Perp x z):Perp x (y+z):=by
 refine le_antisymm (le_trans (le_inf inf_le_left ?_) (le_of_eq h'))
  (le_inf h.left (add_nonneg h.right h'.right))
 calc
  x⊓(y+z)≤(x+z)⊓(y+z):=
   inf_le_inf (le_add_of_nonneg_right h'.right) le_rfl
  _=z:=by rw [← inf_add,show x⊓y=0 from h,zero_add]
lemma smul (h:Perp x y) {r:ℝ} (hr:0≤r):Perp x (r•y):=by
 obtain ⟨n,hn⟩:=exists_nat_gt r
 have hp (m:ℕ):Perp x ((m:ℝ)•y):=by
  induction m with
  | zero => simpa using zero h.left
  | succ m ih => rw [Nat.cast_succ,add_smul,one_smul]; exact ih.add h
 exact (hp n).mono (smul_nonneg hr h.right) (smul_le_smul_of_nonneg_right hn.le h.right)
lemma join (h:Perp x y):x⊔y=x+y:=by
 rw [← inf_add_sup x y,show x⊓y=0 from h,zero_add]
end Perp
variable {x y z h:E}
lemma unit {f:ℕ → E} (hf : ∀ i,0≤f i) (hne : ∃ i,f i≠0):
  ∃ h:E,0≤h∧cost h=1 ∧ ∀ i, ∃ M:ℕ,f i≤M•h:=by
 let a (i:ℕ):=((1/2:ℝ)^i)/(1 + ‖f i‖)
 have ha (i):0<a i:=by unfold a; positivity
 have nn (i):0≤a i•f i:=smul_nonneg (ha i).le (hf i)
 have hs:Summable (fun i => a i•f i):=by
  apply (summable_geometric_of_lt_one (by norm_num) (by norm_num:(1/2:ℝ)<1)).of_norm_bounded
  intro i
  rw [norm_smul,Real.norm_of_nonneg (ha i).le]
  unfold a
  field_simp
  grind
 let s := ∑' i,a i•f i
 have hl (i) : a i • f i ≤ s := hs.le_tsum i fun j _ => nn j
 have hp:0<s:=by
  obtain ⟨i,hi⟩:=hne
  exact lt_of_lt_of_le (lt_of_le_of_ne (nn i) (smul_ne_zero (ha i).ne' hi).symm) (hl i)
 have hc:0<cost s:=by simpa using cost_strictMono hp
 refine ⟨(cost s)⁻¹•s,smul_nonneg (by positivity) hp.le, ?_, ?_⟩
 · simp [hc.ne']
 · intro i
   obtain ⟨M,hM⟩:=exists_nat_gt ((a i)⁻¹*cost s)
   use M
   rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
   refine le_trans ?_ (smul_le_smul_of_nonneg_right
    ((le_mul_inv_iff₀ hc).mpr hM.le) hp.le)
   simpa [(ha i).ne'] using smul_le_smul_of_nonneg_left (hl i) (inv_nonneg.mpr (ha i).le)
lemma doubling (hh:0≤h) (hz:0≤z):
  h⊓z⊓(h-(h⊓z))=h⊓(z+z)-(h⊓z):=by
 rw [eq_sub_iff_add_eq,inf_add,sub_add_cancel,inf_comm _ h,inf_add, ← inf_assoc,
  inf_eq_left.mpr (le_add_of_nonneg_right (le_inf hh hz)),add_inf, ← inf_assoc,
  inf_eq_left.mpr (le_add_of_nonneg_left hz)]
structure Shadow (h z e:E):Prop where
 component:Perp e (h-e)
 lower:h⊓z≤e
 perp (x:E):Perp x z → Perp x e
lemma shadow (hh:0≤h) (hz:0≤z) : ∃ e,Shadow h z e:=by
 let f (n:ℕ):=h⊓(n•z)
 have mono:Monotone f:=fun _ _ hn => inf_le_inf le_rfl (nsmul_le_nsmul_left hz hn)
 have hc:CauchySeq f:=by
  apply cauchySeq_of_cost (fun _ _ hn => .inl (mono hn))
  exact (tendsto_atTop_ciSup (fun _ _ hn => cost_mono (mono hn))
   ⟨cost h,by rintro _ ⟨i,rfl⟩; exact cost_mono inf_le_left⟩).cauchySeq
 obtain ⟨e,he⟩:=cauchySeq_tendsto_of_complete hc
 refine ⟨e, ?_, ?_, ?_⟩
 · have t:Tendsto (fun n:ℕ => n+n) atTop atTop:=tendsto_atTop_mono (by simp) tendsto_id
   unfold Perp
   rw [← sub_self e]
   refine tendsto_nhds_unique_of_eventuallyEq
    (he.inf_nhds (tendsto_const_nhds.sub he)) ((he.comp t).sub he) ?_
   filter_upwards with n
   simpa [f,add_smul] using doubling hh (nsmul_nonneg hz n)
 · simpa [f] using mono.ge_of_tendsto he 1
 · intro x hp
   refine tendsto_nhds_unique_of_eventuallyEq (tendsto_const_nhds.inf_nhds he) tendsto_const_nhds ?_
   filter_upwards with n
   have p:Perp x (n•z):=by simpa [Nat.cast_smul_eq_nsmul] using hp.smul (Nat.cast_nonneg (α:=ℝ) n)
   exact p.mono (le_inf hh p.right) inf_le_right
lemma truncate (hh:0≤h):
  z⁺ - (z-h)⁺ = h⊓z⁺ := by
 rw [inf_comm,inf_eq_sub_posPart_sub,posPart_def z,sup_sub z 0 h,posPart_def (z-h),
  posPart_def (_⊔_),sup_assoc,sup_eq_right.mpr (sub_nonpos.mpr hh)]
lemma step_le (hh:0≤h) (he:Shadow h (z-h)⁺ x):
  x≤h⊓z⁺ := by
 have hp:Perp (h-(h⊓z⁺)) (z-h)⁺ := by
  rw [inf_eq_sub_posPart_sub,sub_sub_cancel]
  apply Perp.symm
  refine Perp.mono (posPart_inf_negPart_eq_zero _) (posPart_nonneg _) ?_
  rw [negPart_def,neg_sub]
  exact posPart_mono (sub_le_sub le_rfl (le_posPart _))
 have:x+(h-(h⊓z⁺))≤h:=by
  rw [← (he.perp _ hp).symm.join]
  exact sup_le (sub_nonneg.mp he.component.right) (sub_le_self _ (le_inf hh (posPart_nonneg _)))
 simpa [add_comm x,sub_add] using this
lemma sandwich (hh:0≤h) (hx:0≤x) (M:ℕ) (hle:x≤M•h) (e:ℕ → E)
  (he : ∀ k,Shadow h (x-k•h)⁺ (e k)):
  x ≤ ∑ k∈Finset.range M,e k∧(∑ k∈Finset.range M,e k)≤x+h:=by
 let z (k:ℕ):=x-k•h
 have step (k:ℕ):z (k+1)=z k-h:=by simp [z,add_smul,sub_add_eq_sub_sub]
 let d (k:ℕ):=h⊓(z k)⁺
 have sum : ∑ k∈Finset.range M,d k=x:=by
  have s:=Finset.sum_range_sub' (fun k => (z k)⁺) M
  simp_rw [step,truncate hh] at s
  simpa [d,z,hx,hle] using s
 have lower:(∑ k∈Finset.range M,e (k+1))≤x:=
  le_trans (Finset.sum_le_sum fun k _ => step_le hh ((step k) ▸ he (k+1))) sum.le
 constructor
 · exact le_trans sum.ge (Finset.sum_le_sum fun k _ => (he k).lower)
 · calc
    _=(∑ k∈Finset.range M,e (k+1))+(e 0-e M):=by
     rw [← Finset.sum_range_sub' e,Finset.sum_sub_distrib,add_sub_cancel]
    _≤x+h:=add_le_add lower ((sub_le_self _ (he M).component.left).trans
     (sub_nonneg.mp (he 0).component.right))
lemma freudenthal {x:ℕ → E} (hx : ∀ i,0≤x i) (hne : ∃ i,x i≠0):
  ∃ (h:E) (e:ℕ → E),0≤h∧cost h=1∧(∀ i,Perp (e i) (h-e i)) ∧
   ∀ V:Submodule ℝ E,IsClosed (V:Set E) → (∀ i,e i∈V) → ∀ i,x i∈V:=by
 obtain ⟨h,hh,hc,hm⟩:=unit hx hne
 choose b hb using fun (i n k:ℕ) => shadow hh (posPart_nonneg (n•x i-k•h))
 obtain ⟨ι,hι⟩:=exists_surjective_nat (ℕ×ℕ×ℕ)
 refine ⟨h,fun j => b (ι j).1 (ι j).2.1 (ι j).2.2,hh,hc,fun j => (hb ..).component, ?_⟩
 intro V hV he i
 obtain ⟨M,hM⟩:=hm i
 let approx (n:ℕ):=(n:ℝ)⁻¹ • ∑ k∈Finset.range (n*M),b i n k
 have bound (n:ℕ) (hn:0<n):x i≤approx n∧approx n≤x i+(n:ℝ)⁻¹•h:=by
  obtain ⟨lo,hi⟩:=sandwich hh (nsmul_nonneg (hx i) n) (n*M)
   (by rw [mul_smul]; exact nsmul_le_nsmul_right hM n) (b i n) (hb i n)
  have pos:0<(n:ℝ):=by positivity
  rw [← Nat.cast_smul_eq_nsmul ℝ] at lo hi
  have nn:=inv_nonneg.mpr pos.le
  constructor
  · simpa only [inv_smul_smul₀ pos.ne'] using smul_le_smul_of_nonneg_left lo nn
  · simpa only [smul_add,inv_smul_smul₀ pos.ne'] using smul_le_smul_of_nonneg_left hi nn
 have often:=(eventually_gt_atTop 0).mono bound
 have t:Tendsto approx atTop (𝓝 (x i)):=by
  apply tendsto_of_cost (often.mono fun n h => .inr h.1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
   (often.mono fun n h => cost_mono h.1) (often.mono fun n h => cost_mono h.2)
  simpa [hc] using (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_add (cost (x i))
 apply hV.mem_of_tendsto t
 filter_upwards with n
 apply V.smul_mem
 apply V.sum_mem
 intro k _
 obtain ⟨j,hj⟩:=hι (i,n,k)
 simpa [hj] using he j
end CurveBSD.BSD.P2.Wild.Kakutani
end
end
section
noncomputable section
open Filter
namespace CurveBSD.BSD.H2
open BSD.CAT Set Filter Filter Topology
open scoped NNReal
private lemma add_cost {ι:Type*} {l:Filter ι} {f g:ι → WithTop ℝ} {x y:WithTop ℝ}
  (hf:Tendsto f l (𝓝 x)) (hg:Tendsto g l (𝓝 y)):
  Tendsto (fun i => f i+g i) l (𝓝 (x+y)):=by
 refine tendsto_order.mpr ⟨fun z hz => ?_,fun z hz => ?_⟩
 · obtain ⟨r,h₁,h₂⟩:=Cost.between hz
   obtain ⟨t,u,ht,hu,hr⟩:=Cost.coe_lt_add h₂
   filter_upwards [(tendsto_order.mp hf).1 _ ht,(tendsto_order.mp hg).1 _ hu] with i h k
   apply h₁.trans_le
   apply (WithTop.coe_le_coe.mpr hr.le).trans
   simpa using add_le_add h.le k.le
 · obtain ⟨r,h₁,h₂⟩:=Cost.between hz
   cases x with
   | top => simp at h₁
   | coe x =>
     cases y with
     | top => simp at h₁
     | coe y =>
       rw [←WithTop.coe_add,WithTop.coe_lt_coe] at h₁
       let t:=(x+r-y)/2
       filter_upwards [
         (tendsto_order.mp hf).2 (↑t) (WithTop.coe_lt_coe.mpr (by dsimp [t]; linarith)),
         (tendsto_order.mp hg).2 (↑(r-t:ℝ)) (WithTop.coe_lt_coe.mpr (by dsimp [t]; linarith))]
        with i h k
       exact lt_of_le_of_lt (by simpa only [←WithTop.coe_add,add_sub_cancel] using add_le_add h.le k.le) h₂
scoped instance:ContinuousAdd (WithTop ℝ):=
 ⟨continuous_iff_continuousAt.mpr fun _ => add_cost continuousAt_fst continuousAt_snd⟩
section
variable {X:Type*} [MetricSpace X] [Zero X]
def objective (g:X → WithTop ℝ) (x:X):WithTop ℝ:=
 g x + ↑(dist 0 x^2/2:ℝ)
def prox (g:X → WithTop ℝ):X:=
 open Classical in
 if h : ∃ p, ∀ x,objective g p≤objective g x then h.choose else 0
lemma prox_le_of_exists {g:X → WithTop ℝ}
  (h : ∃ p, ∀ x,objective g p≤objective g x) (x:X):
  objective g (prox g)≤objective g x:=by
 rw [prox,dite_eq_left h]
 exact h.choose_spec x
def valMin (g:X → WithTop ℝ):ℝ := -(dist 0 (prox g)^2/2)
end
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
  [CAT0 X] [IsCone X]
variable {V:Type*} {Y:V → Type*}
  [∀ v,Lattice (Y v)] [∀ v,Shifted (Y v)] [∀ v,MetricSpace (Y v)]
  [∀ v,Zero (Y v)] [∀ v,CAT0 (Y v)] [∀ v,CompleteSpace (Y v)]
variable (wt:V → ℝ) (R : ∀ v,Solar X (Y v)) (h:X → WithTop ℝ)
  (S:Finset V) (z : ∀ v,Y v)
structure IsExpense (g:X → WithTop ℝ) (slope:ℝ):Prop where
 zero:g 0=0
 lsc:LowerSemicontinuous g
 map_scale {t:ℝ}:0≤t → ∀ x,g (scale t x)=t.toNNReal•g x
 map_shift (t:ℝ) (x:X):g (shift t x)=g x + ↑(t*slope:ℝ)
 submod (x y:X):g (x⊓y)+g (x⊔y)≤g x+g y
def Jsum (x:X):ℝ:=
 ∑ v∈S,wt v*(R v).J x (z v)
def aug (x:X):WithTop ℝ:=
 h x + ↑(-Jsum wt R S z x:ℝ)
def expense (f x:X):WithTop ℝ:=
 aug wt R h S z x + ↑(-pair x f:ℝ)
def expenses {ι:Type*} [Fintype ι] (f:ι → X) (x:X):WithTop ℝ:=
 aug wt R h S z x + ↑((-∑ i,pair x (f i)):ℝ)
lemma expenses_single {ι:Type*} [Fintype ι] [Unique ι] (f:ι → X):
  expenses wt R h S z f=expense wt R h S z (f default):=by
 funext x
 simp [expenses,expense]
structure IsAR:Prop where
 wt_pos : ∀ v,0<wt v
 zero:h 0=0
 nonneg (x:X):0≤h x
 lsc:LowerSemicontinuous h
 map_scale {t:ℝ}:0≤t → ∀ x,h (scale t x)=t.toNNReal•h x
 map_shift (t:ℝ) (x:X):h (shift t x)=h x
 aug_submod (S:Finset V) (z : ∀ v,Y v) (x y:X):
  aug wt R h S z (x⊓y)+aug wt R h S z (x⊔y) ≤
   aug wt R h S z x+aug wt R h S z y
@[simp] theorem Jsum_empty (z : ∀ v,Y v) (x:X):
  Jsum wt R ∅ z x=0:=Finset.sum_empty
@[simp] theorem Jsum_zero_left (z : ∀ v,Y v):
  Jsum wt R S z 0=0:=by simp [Jsum]
@[simp] theorem Jsum_zero_right (x:X):
  Jsum wt R S 0 x=0:=by simp [Jsum]
lemma Jsum_scale {t:ℝ} (ht:0≤t) (x:X):
  Jsum wt R S z (scale t x)=t*Jsum wt R S z x:=by
 simp only [Jsum,Finset.mul_sum,Solar.J_scale _ ht]
 apply Finset.sum_congr rfl
 intros
 ring
lemma Jsum_continuous {α:Type*} [TopologicalSpace α] {f:α → X}
  {g:α → ∀ v,Y v} (hf:Continuous f) (hg:Continuous g):
  Continuous (fun a => Jsum wt R S (g a) (f a)):=by unfold Jsum; exact continuous_finsetSum _ (fun v _ => continuous_const.mul ((R v).J_continuous hf ((continuous_apply v).comp hg)))
@[simp] theorem aug_empty:aug wt R h ∅ z=h:=by funext x; simp [aug]
@[simp] theorem aug_zero:aug wt R h S 0=h:=by funext x; simp [aug]
@[simp] theorem expense_zero:expense wt R h S z 0=aug wt R h S z:=by
 funext x; simp [expense]
variable [Loose X] [Based X] [∀ v,Loose (Y v)] [∀ v,Based (Y v)]
lemma Jsum_shift_left (t:ℝ) (x:X):
  Jsum wt R S z (shift t x) =
   Jsum wt R S z x+t * ∑ v∈S,wt v*vol (z v):=by
 simp only [Jsum,Solar.J_shift_left,Finset.mul_sum,← Finset.sum_add_distrib]
 apply Finset.sum_congr rfl
 intros
 ring
namespace IsAR
variable {wt R h}
lemma isExpense_aug (H:IsAR wt R h):
  IsExpense (aug wt R h S z) (-(∑ v∈S,wt v*vol (z v))) where
 zero:=by simp [aug,H.zero]
 lsc:=by
  apply H.lsc.add
  exact (show Continuous (fun x ↦ ((-Jsum wt R S z x:ℝ):WithTop ℝ)) from
   WithTop.continuous_coe.comp (Jsum_continuous wt R S (f:=fun x:X => x) (g:=fun _ => z) continuous_id continuous_const).neg).lowerSemicontinuous
 map_scale {t} ht x:=by
  unfold aug
  rw [Jsum_scale _ _ _ _ ht,H.map_scale ht,smul_add,Cost.smul_coe,Real.coe_toNNReal _ ht,
    mul_neg]
 map_shift t x:=by
  unfold aug
  rw [H.map_shift,Jsum_shift_left,neg_add,mul_neg,WithTop.coe_add,add_assoc]
 submod:=H.aug_submod S z
lemma isExpense (H:IsAR wt R h):IsExpense h 0:=by
 simpa using H.isExpense_aug ∅ 0
end IsAR
end CurveBSD.BSD.H2
end
end
noncomputable section
namespace CurveBSD.BSD.H2.Budgeting
open scoped NNReal
variable {M:Type*} [CommMonoid M]
structure Demand (F:M → WithTop ℝ):Prop where
 nonneg (x):0≤F x
 mul (x y):F x+F y≤F (x*y)
structure Budget (F:M → WithTop ℝ) (B:M → ℝ → Prop):Prop where
 neutral:B 1 0
 tensor ⦃x y a b⦄:B x a → B y b → B (x*y) (a+b)
 covers ⦃x a⦄:B x a → F x ≤ ↑a
structure Price (F h:M → WithTop ℝ):Prop where
 neutral:h 1=0
 tensor (x y):h (x*y)=h x+h y
 covers (x):F x≤h x
 witness ⦃x:M⦄ ⦃a:ℝ⦄ : ↑a<h x →
  ∃ (k:ℕ) (y:M) (b:ℝ),k≠0∧h y ≤ ↑b ∧ ↑(k*a+b)<F (x^k*y)
variable {F:M → WithTop ℝ} {B:M → ℝ → Prop}
lemma extend_budget (b:Budget F B):
  ∃ B',B≤B'∧Maximal (Budget F) B':=by
 apply zorn_le_nonempty₀ { B | Budget F B } _ B b
 intro c hc ht t ht'
 refine ⟨fun x a => ∃ t∈c,t x a,⟨⟨t,ht',(hc ht').neutral⟩, ?_, ?_⟩, ?_⟩
 · rintro x y r s ⟨u,hu,hr⟩ ⟨v,hv,hs⟩
   obtain ⟨w,hw,h₁,h₂⟩:=ht.directedOn u hu v hv
   exact ⟨w,hw,(hc hw).tensor (h₁ _ _ hr) (h₂ _ _ hs)⟩
 · rintro x r ⟨u,hu,hr⟩
   exact (hc hu).covers hr
 · intro u hu x r hr
   exact ⟨u,hu,hr⟩
lemma mem_of_trials (b:Maximal (Budget F) B) {x:M} {a:ℝ}
  (ha : ∀ (k:ℕ) (y:M) (r:ℝ),k≠0 → B y r →
   F (x^k*y) ≤ ↑(k*a+r)):B x a:=by
 let D:=fun z s => ∃ (k:ℕ) (y:M) (r:ℝ),
  B y r∧x^k*y=z∧k*a+r=s
 have sub:B≤D:=fun z s hs => ⟨0,z,s,hs,by simp,by simp⟩
 have d:Budget F D:=by
  refine ⟨sub _ _ b.1.neutral, ?_, ?_⟩
  · rintro _ _ _ _ ⟨i,y,r,hr,rfl,rfl⟩ ⟨j,z,s,hs,rfl,rfl⟩
    exact ⟨i+j,y*z,r+s,b.1.tensor hr hs,
     by rw [pow_add,mul_mul_mul_comm],
     by rw [Nat.cast_add,add_mul,add_add_add_comm]⟩
  · rintro _ _ ⟨i,y,r,hr,rfl,rfl⟩
    by_cases hi:i=0
    · simpa [hi] using b.1.covers hr
    · exact ha i y r hi hr
 exact b.2 d sub x a ⟨1,1,0,b.1.neutral,by simp,by simp⟩
lemma Budget.pow (b:Budget F B) {x a} (ha:B x a) (k:ℕ):B (x^k) (k*a):=by
 induction k with
 | zero => simpa using b.neutral
 | succ k ih => rw [pow_succ,Nat.cast_succ,add_mul,one_mul]; exact b.tensor ih ha
private lemma graph (b:Maximal (Budget F) B) (x:M):
  ∃ c:WithTop ℝ, ∀ a:ℝ,B x a ↔ c ≤ ↑a:=by
 let s:=insert (⊤:WithTop ℝ) ((↑) '' {a | B x a})
 have gl:IsGLB s (sInf s):=by
  refine isGLB_csInf ⟨⊤, .inl rfl⟩ ?_
  refine ⟨F x, ?_⟩
  rintro _ (rfl | ⟨a,ha,rfl⟩)
  · exact le_top
  · exact b.1.covers ha
 refine ⟨_,fun a => ⟨fun ha => gl.1 (.inr ⟨a,ha,rfl⟩),fun ha => mem_of_trials b ?_⟩⟩
 intro k y r hk hr
 have hk':0<(k:ℝ):=by positivity
 refine Cost.lower fun t ht => ?_
 rw [WithTop.coe_le_coe, ← sub_le_iff_le_add, ← div_le_iff₀' hk', ← WithTop.coe_le_coe]
 apply le_trans _ ha
 apply gl.2
 rintro _ (rfl | ⟨u,hu,rfl⟩)
 · exact le_top
 · rw [WithTop.coe_le_coe,div_le_iff₀' hk',sub_le_iff_le_add, ← WithTop.coe_le_coe]
   exact ht.le.trans (b.1.covers (b.1.tensor (b.1.pow hu k) hr))
lemma Demand.pow (f:Demand F) {x:M} {a:ℝ} (ha : ↑a≤F x) (k:ℕ):
  ↑(k*a)≤F (x^k):=by
 induction k with
 | zero => simpa using f.nonneg (1:M)
 | succ k ih =>
   rw [pow_succ,Nat.cast_succ,add_mul,one_mul,WithTop.coe_add]
   exact (add_le_add ih ha).trans (f.mul ..)
lemma price_exists (f:Demand F) (b₀:Budget F B):
  ∃ h,Price F h ∧ ∀ ⦃x a⦄,B x a → h x ≤ ↑a:=by
 obtain ⟨C,sub,b⟩:=extend_budget b₀
 choose h g using graph b
 have cov (x):F x≤h x:=
  Cost.upper fun a e => b.1.covers ((g _ _).mpr e.le)
 have wit {x:M} {a:ℝ} (ha : ↑a<h x):
   ∃ (k:ℕ) (y:M) (c:ℝ),k≠0∧C y c ∧ ↑(k*a+c)<F (x^k*y):=by
  by_contra! neglect
  exact ha.not_ge ((g _ _).mp (mem_of_trials b neglect))
 refine ⟨h,⟨le_antisymm ((g _ _).mp b.1.neutral) ((f.nonneg _).trans (cov _)), ?_,cov, ?_⟩,
  fun x a hx => (g _ _).mp (sub _ _ hx)⟩
 · intro x y
   refine le_antisymm (Cost.upper_add fun r s hr hs =>
    (g _ _).mp (b.1.tensor ((g _ _).mpr hr.le) ((g _ _).mpr hs.le))) ?_
   refine Cost.lower_add fun r s hr hs => Cost.upper fun t ht => ?_
   obtain ⟨k,u,a,hk,hu,ha⟩:=wit hr
   obtain ⟨l,v,c,hl,hv,hc⟩:=wit hs
   have lower:=(add_le_add (f.pow ha.le l) (f.pow hc.le k)).trans (f.mul ..)
   rw [mul_pow,mul_pow,mul_mul_mul_comm, ← pow_mul, ← pow_mul,
    mul_comm l k, ← mul_pow, ← WithTop.coe_add] at lower
   have upper:=b.1.covers (b.1.tensor (b.1.pow ((g _ _).mpr ht.le) (k*l))
    (b.1.tensor (b.1.pow hu l) (b.1.pow hv k)))
   have hreal:=WithTop.coe_le_coe.mp (lower.trans upper)
   rw [Nat.cast_mul] at hreal
   have pos:0<(k:ℝ)*l:=by positivity
   exact WithTop.coe_le_coe.mpr ((mul_le_mul_iff_right₀ pos).mp (by linarith only [hreal]))
 · intro x a ha
   obtain ⟨k,y,c,hk,hc,hl⟩:=wit ha
   exact ⟨k,y,c,hk,(g _ _).mp hc,hl⟩
variable {h:M → WithTop ℝ}
lemma Price.pow (H:Price F h) (x:M) (n:ℕ):
  h (x^n)=(n:ℝ≥0)•h x:=by
 induction n with
 | zero => simp [H.neutral]
 | succ n ih => rw [pow_succ,H.tensor,ih,Nat.cast_succ,add_smul,one_smul]
lemma burn (N:ℕ) {p q:ℝ} (hp:0≤p) (hq:0≤q) (hs:p+q=1)
  (P:ℕ → ℕ → ℕ → ℝ → Prop)
  (leaf : ∀ i j,i+j=N → P i j 0 |(i:ℝ)-p*N|)
  (node : ∀ i j m a b,i+j+(m+1)=N → P (i+1) j m a → P i (j+1) m b →
   P i j (m+1) (p*a+q*b)):
  ∃ e,e^2≤(N:ℝ)∧P 0 0 N e:=by
 have inter (m i j:ℕ) (h:i+j+m=N):
   ∃ e,e^2≤((i:ℝ)-p*((N:ℝ)-m))^2+m∧P i j m e:=by
  induction m generalizing i j with
  | zero => exact ⟨_,by simp [sq_abs],leaf _ _ (by omega)⟩
  | succ m ih =>
    obtain ⟨a,ha,pa⟩:=ih (i+1) j (by omega)
    obtain ⟨b,hb,pb⟩:=ih i (j+1) (by omega)
    refine ⟨_, ?_,node _ _ _ _ _ h pa pb⟩
    obtain rfl:q=1-p:=by linarith
    rw [Nat.cast_add,Nat.cast_one] at ha ⊢
    have slack:=mul_nonneg (mul_nonneg hp hq) (sq_nonneg (a-b))
    linarith only [mul_le_mul_of_nonneg_left ha hp,mul_le_mul_of_nonneg_left hb hq,
     slack,sq_nonneg (p-1/2)]
 simpa using inter N 0 0 (by omega)
private lemma absorb {r s n i j:ℕ} (hr:0<r) (hs:0<s)
  (h:i+j=n*(r+s)):
  ∃ t ≤ n, r*t ≤ i ∧ s*t ≤ j ∧ (n:ℝ)-t ≤ |(i:ℝ) - (r:ℝ)*n| := by
 rw [mul_comm n _,add_mul] at h
 have aux (a b l k:ℕ) (ha:0<a) (hle:l≤a*n) (hsum:l+k=a*n+b*n):
   ∃ t≤n,a*t≤l∧b*t≤k∧n≤t+(a*n-l):=by
  let d:=a*n-l
  refine ⟨n-d,Nat.sub_le _ _, ?_, ?_,by omega⟩
  · have hd:d≤a*d:=Nat.le_mul_of_pos_left d ha
    rw [Nat.mul_sub]
    omega
  · exact (Nat.mul_le_mul_left _ (Nat.sub_le _ _)).trans (by omega)
 rcases le_total i (r*n) with hi | hi
 · obtain ⟨t,h₁,h₂,h₃,h₄⟩:=aux r s i j hr hi h
   refine ⟨t,h₁,h₂,h₃, ?_⟩
   have hint:n+i≤t+r*n:=by omega
   have:(n:ℝ)+i≤t+r*n:=by exact_mod_cast hint
   exact (show (n:ℝ)-t ≤ -_ from by linarith).trans (neg_le_abs _)
 · obtain ⟨t,h₁,h₂,h₃,h₄⟩:=aux s r j i hs (by omega) (by omega)
   refine ⟨t,h₁,h₃,h₂, ?_⟩
   have hint:n+r*n≤t+i:=by omega
   have:(n:ℝ)+r*n≤t+i:=by exact_mod_cast hint
   apply le_trans _ (le_abs_self _)
   linarith
lemma vanish {a C L:ℝ}
  (h : ∀ n:ℕ, ∃ e:ℝ,e^2≤n*L∧n*a≤C*e):a≤0:=by
 by_contra! ha
 obtain ⟨n,hn⟩:=exists_nat_gt (max 0 (C^2*L/a^2))
 obtain ⟨hn,hn'⟩:=max_lt_iff.mp hn
 rw [div_lt_iff₀ (sq_pos_of_pos ha)] at hn'
 obtain ⟨e,he,h'⟩:=h n
 have ha':=pow_le_pow_left₀ (mul_nonneg hn.le ha.le) h' 2
 linarith only [mul_lt_mul_of_pos_left hn' hn,
  mul_le_mul_of_nonneg_left he (sq_nonneg C),ha']
private lemma batch (f:Demand F) (H:Price F h)
  {x y z:M} {p q:ℝ≥0} (hsum:p+q=1) {g:ℝ}
  (split : ∀ v,p•F (y*v)+q•F (z*v) + ↑g≤F (x*v))
  {r s:ℕ} (hr:0<r) (hs:0<s)
  (hp:(p:ℝ)*((r:ℝ)+s)=r)
  {u:M} {b w c:ℝ} (hb:h u ≤ ↑b)
  (hw : ↑w≤F (y^r*z^s*u)) (hc:h x ≤ ↑c):
  w+((r:ℝ)+s)*g≤((r:ℝ)+s)*c+b:=by
 refine sub_nonpos.mp (vanish (C:= |w|) (L:=(r:ℝ)+s) fun n => ?_)
 let N:=n*(r+s)
 have hN:(N:ℝ)=n*((r:ℝ)+s):=by simp [N]
 let v (i j m:ℕ):=y^i*z^j*x^m*u^n
 let P (i j m:ℕ) (e:ℝ) := ↑(n*w+m*g - |w| *e)≤F (v i j m)
 have hone:(p:ℝ)+q=1:=by exact_mod_cast hsum
 have leaf : ∀ i j,i+j=N → P i j 0 |(i:ℝ)-p*N| := by
  intro i j hn
  obtain ⟨t,ht,h₁,h₂,h₃⟩:=absorb hr hs hn
  have hd:(y^r*z^s*u)^t∣v i j 0:=by
   dsimp [v]
   rw [pow_zero,mul_one,mul_pow,mul_pow,← pow_mul,← pow_mul]
   exact mul_dvd_mul (mul_dvd_mul (pow_dvd_pow _ h₁) (pow_dvd_pow _ h₂)) (pow_dvd_pow _ ht)
  unfold P
  rw [hN,mul_comm (n:ℝ) ((r:ℝ)+s), ← mul_assoc (p:ℝ),hp]
  apply le_trans _ ((f.pow hw t).trans _)
  · have:0≤(n:ℝ)-t:=sub_nonneg.mpr (by exact_mod_cast ht)
    rw [WithTop.coe_le_coe,Nat.cast_zero]
    linarith only [mul_le_mul_of_nonneg_left (le_abs_self w) this,
     mul_le_mul_of_nonneg_left h₃ (abs_nonneg w)]
  · obtain ⟨a,ha⟩:=hd
    rw [ha]
    exact (le_add_of_nonneg_right (f.nonneg a)).trans (f.mul ..)
 obtain ⟨e,he,low⟩:=burn N p.coe_nonneg q.coe_nonneg hone P leaf (by
  intro i j m a b hm h₁ h₂
  unfold P at *
  rw [show v i j (m+1)=x*v i j m by unfold v; rw [pow_succ]; ac_rfl]
  rw [show v (i+1) j m=y*v i j m by unfold v; rw [pow_succ]; ac_rfl] at h₁
  rw [show v i (j+1) m=z*v i j m by unfold v; rw [pow_succ]; ac_rfl] at h₂
  apply le_trans _ (split _)
  apply le_trans _ (add_le_add (add_le_add (Cost.smul_le h₁ p) (Cost.smul_le h₂ q)) le_rfl)
  rw [Cost.smul_coe,Cost.smul_coe, ← WithTop.coe_add, ← WithTop.coe_add,
   WithTop.coe_le_coe,Nat.cast_succ,show (q:ℝ)=1-p by linarith only [hone]]
  exact le_of_eq (by ring))
 unfold P v at low
 rw [pow_zero,pow_zero,mul_one,one_mul] at low
 refine ⟨e,by rwa [hN] at he, ?_⟩
 have hi:=low.trans (H.covers _)
 rw [H.tensor,H.pow,H.pow] at hi
 have t:=hi.trans (add_le_add (Cost.smul_le hc _) (Cost.smul_le hb _))
 rw [Cost.smul_coe,Cost.smul_coe,NNReal.coe_natCast,NNReal.coe_natCast,
  ← WithTop.coe_add,WithTop.coe_le_coe,hN] at t
 linarith only [t]
lemma Price.grade (H:Price F h) (f:Demand F) {r s:ℕ}
  {x y z:M} {p q:ℝ≥0} (hsum:p+q=1)
  (hr:0<r) (hs:0<s) (hp:((r:ℝ≥0)+s)*p=r) {g:ℝ}
  (split : ∀ v,p•F (y*v)+q•F (z*v) + ↑g≤F (x*v)):
  p•h y+q•h z + ↑g≤h x:=by
 have nz:(r:ℝ≥0)+s≠0:=by positivity
 have hq:((r:ℝ≥0)+s)*q=s:=by
  apply add_left_cancel (a:=(r:ℝ≥0))
  calc
   _=((r:ℝ≥0)+s)*(p+q):=by rw [mul_add,hp]
   _=_:=by rw [hsum,mul_one]
 refine Cost.upper fun c hc => (Cost.smul_le_iff nz).mp ?_
 rw [smul_add,smul_add, ← mul_smul, ← mul_smul,hp,hq, ← H.pow, ← H.pow, ← H.tensor,
  Cost.smul_coe,Cost.smul_coe,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_natCast]
 refine Cost.lower_add fun a t ha ht => ?_
 obtain ⟨k,u,b,hk,hb,hw⟩:=H.witness ha
 rw [mul_pow, ← pow_mul, ← pow_mul] at hw
 have hk':0<k:=Nat.pos_of_ne_zero hk
 have hp':(p:ℝ)*(((r*k:ℕ):ℝ)+ ↑(s*k:ℕ)) = ↑(r*k:ℕ):=by
  have:(p:ℝ)*((r:ℝ)+s)=(r:ℝ):=by rw [mul_comm]; exact_mod_cast hp
  rw [Nat.cast_mul,Nat.cast_mul, ← add_mul, ← mul_assoc,this]
 have lim:=batch f H hsum split (Nat.mul_pos hr hk') (Nat.mul_pos hs hk')
  hp' hb hw.le hc.le
 rw [Nat.cast_mul,Nat.cast_mul] at lim
 rw [WithTop.coe_lt_coe] at ht
 have hkR:0<(k:ℝ):=by positivity
 rw [WithTop.coe_le_coe]
 exact (mul_le_mul_iff_right₀ hkR).mp (by linarith only [lim,mul_lt_mul_of_pos_left ht hkR])
end CurveBSD.BSD.H2.Budgeting
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology CAT
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
lemma near_mix [CAT0 X] (t:ℝ) (h:Near z x) (k:Near z y):
  Near z (mix t x y):=
 (h.inf k).of_between (h.sup k) (inf_le_mix ..) (mix_le_sup ..)
variable (f:X → WithTop ℝ) (c:ℝ)
 (lsc:LowerSemicontinuous f)
 (submod : ∀ a b,f (a⊓b)+f (a⊔b)≤f a+f b)
 (aff : ∀ t a,f (shift t a)=f a + ↑(t*c))
include submod aff
omit [MetricSpace X] [Loose X] in
lemma fold_cost {a b} (h:Fold x y a b):f a+f b≤f x+f y:=by
 induction h with
 | start => exact le_rfl
 | sort _ ih => exact (submod ..).trans ih
 | @move a b _ t ih =>
   rw [aff,aff,add_add_add_comm, ← WithTop.coe_add,neg_mul,add_neg_cancel,
    WithTop.coe_zero,add_zero]
   exact ih
include lsc
lemma midpoint_convex_cost (h:Near x y) (hz:IsMix (1/2) x y z):
  f z+f z≤f x+f y:=by
 obtain ⟨a,b,k,ha,hb⟩:=h.fold_mid hz
 refine Cost.lower_add fun s t hs ht => ?_
 obtain ⟨n,hn,hn'⟩:=((ha.eventually (lsc z _ hs)).and (hb.eventually (lsc z _ ht))).exists
 rw [WithTop.coe_add]
 exact (add_le_add hn.le hn'.le).trans (fold_cost f c submod aff (k n))
variable [CAT0 X]
lemma mix_convex_cost_real (h:Near x y) (hx:f x ≤ ↑r) (hy:f y ≤ ↑s)
  (ht:t∈Icc 0 1):
  f (mix t x y) ≤ ↑((1-t)*r+t*s):=by
 let g (t:ℝ):=(1-t)*r+t*s
 have cg:Continuous g:=by unfold g; fun_prop
 let S:=Icc (0:ℝ) 1∩{t | f (mix t x y) ≤ ↑(g t)}
 refine (interval_of_mid (s:=S) ?_ ?_ ?_ ?_ ht).2
 · refine isClosed_Icc.inter (isClosed_iff_frequently.mpr fun a ha => ?_)
   refine Cost.lower fun u hu => WithTop.coe_le_coe.mpr (le_of_not_gt fun k => ?_)
   have cm:Continuous fun t => mix t x y:=Continuous.catMix continuous_id' (continuous_const (y:=x)) (continuous_const (y:=y))
   obtain ⟨b,hb,lo,hi⟩:=(ha.and_eventually
    (((cm.tendsto a).eventually (lsc _ _ hu)).and
     ((cg.tendsto a).eventually (gt_mem_nhds k)))).exists
   exact hi.not_ge (WithTop.coe_le_coe.mp (lo.le.trans hb))
 · simpa [S,g]
 · refine ⟨by simp, ?_⟩
   rw [Set.mem_ofPred,show g 1=s by simp [g]]
   simpa
 · rintro a ⟨ha,la⟩ b ⟨hb,lb⟩
   simp only [Set.mem_ofPred] at la lb
   rw [show (a+b)/2=(1-1/2)*a+1/2*b by ring]
   refine ⟨in_combo ha hb in_half, ?_⟩
   simp only [Set.mem_ofPred, ← mix_mix ha hb in_half]
   have hn:=((near_mix a (.refl x) h).symm.trans (near_mix b (.refl x) h))
   have e:=(midpoint_convex_cost f c lsc submod aff hn (isMix_mix in_half ..)).trans
    (add_le_add la lb)
   refine Cost.lower fun u hu => ?_
   have v:=(add_le_add hu.le hu.le).trans e
   rw [← WithTop.coe_add, ← WithTop.coe_add,WithTop.coe_le_coe] at v
   rw [WithTop.coe_le_coe]
   unfold g at *
   linarith only [v]
lemma mix_convex_cost (h:Near x y) (ht:t∈Icc 0 1):
  f (mix t x y)≤(1-t).toNNReal•f x+t.toNNReal•f y:=by
 rcases ht.1.eq_or_lt with e|p
 · simp [← e]
 rcases ht.2.eq_or_lt with e|q
 · simp [e]
 refine Cost.upper_lin (Real.toNNReal_pos.mpr (sub_pos.mpr q)).ne'
  (Real.toNNReal_pos.mpr p).ne' (fun a b ha hb => ?_)
 rw [Real.coe_toNNReal _ (sub_nonneg.mpr ht.2),Real.coe_toNNReal _ ht.1]
 exact mix_convex_cost_real f c lsc submod aff h ha.le hb.le ht
end CurveBSD.BSD.H2
end
end
namespace CurveBSD.BSD.H2.AR
open BSD.CAT
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [Zero X]
  [CAT0 X] [IsCone X] [Tight X]
lemma fold_bridge {g:X → WithTop ℝ} {slope:ℝ} (H:IsExpense g slope) (x y:X):
  g (plus x y)≤g x+g y:=by
 rw [plus,H.map_scale (by norm_num),show (2:ℝ).toNNReal=2 by norm_num,two_smul]
 exact midpoint_convex_cost g slope H.lsc H.submod H.map_shift (near x y)
  (isMix_mix in_half x y)
end AR
section
open BSD.CAT
lemma IsExpense.subadd {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
  [Zero X] [Based X] [CAT0 X] [IsCone X] [Tight X] [CompleteSpace X]
  {g:X → WithTop ℝ} {slope:ℝ} (H:IsExpense g slope) (x y:X):
  g (plus x y)≤g x+g y:=by
 exact AR.fold_bridge H x y
end
end CurveBSD.BSD.H2
noncomputable section
section
open Filter
namespace CurveBSD.BSD.H2
open BSD.CAT Set Filter Filter Topology
structure IsConeCost {X:Type*} [MetricSpace X] [CAT0 X] [Zero X] [IsCone X]
  (g:X → WithTop ℝ):Prop where
 zero:g 0=0
 lsc:LowerSemicontinuous g
 map_scale {t:ℝ}:0≤t → ∀ x,g (scale t x)=t.toNNReal•g x
 subadd (x y):g (plus x y)≤g x+g y
namespace IsConeCost
variable {X:Type*} [MetricSpace X] [CAT0 X] [Zero X] [IsCone X]
  {g:X → WithTop ℝ}
lemma minorant (H:IsConeCost g):
  ∃ C:ℝ,0<C ∧ ∀ x, ↑(-C*dist 0 x:ℝ)≤g x:=by
 obtain ⟨r,hr,h⟩:=Metric.mem_nhds_iff.mp
  (H.lsc 0 _ (show ↑(-1:ℝ)<g 0 from by rw [H.zero]; norm_cast))
 refine ⟨2/r,by positivity,fun x => Cost.upper fun a ha => WithTop.coe_le_coe.mpr ?_⟩
 rcases eq_or_ne 0 x with rfl | hx
 · rw [H.zero] at ha
   simp
   exact WithTop.coe_le_coe.mp ha.le
 let t:=r/2/dist 0 x
 have hp:0<dist 0 x:=dist_pos.mpr hx
 have ht:0<t:=by unfold t; positivity
 have e:t*dist 0 x=r/2:=div_mul_cancel₀ _ hp.ne'
 have hh : ↑(-1:ℝ)<g (scale t x):=h (by
  rw [Metric.mem_ball,dist_comm,dist_zero_scale ht.le,e]; linarith)
 rw [H.map_scale ht.le,ha,Cost.smul_coe,Real.coe_toNNReal _ ht.le,WithTop.coe_lt_coe] at hh
 apply le_of_mul_le_mul_left _ ht
 convert hh.le using 1
 calc
  _ = -(2/r)*(t*dist 0 x):=by ring
  _ = -1:=by rw [e]; field_simp
lemma objective_zero (H:IsConeCost g):objective g 0=0:=by simp [objective,H.zero]
lemma objective_lsc (H:IsConeCost g):LowerSemicontinuous (objective g):=
 H.lsc.add (WithTop.continuous_coe.comp (by fun_prop)).lowerSemicontinuous
lemma objective_minorant (H:IsConeCost g):
  ∃ m:ℝ, ∀ x, ↑m≤objective g x:=by
 obtain ⟨C,_,hc⟩:=H.minorant
 refine ⟨-(C^2/2),fun x => le_trans ?_ (add_le_add (hc x) le_rfl)⟩
 rw [←WithTop.coe_add,WithTop.coe_le_coe]
 nlinarith [sq_nonneg (C-dist 0 x)]
lemma mix_le (H:IsConeCost g) {t:ℝ} (ht:t∈Icc 0 1) (x y:X):
  g (mix t x y)≤(1-t).toNNReal•g x+t.toNNReal•g y:=by
 rw [mix_eq_plus ht, ←H.map_scale ht.1, ←H.map_scale (sub_nonneg.mpr ht.2)]
 exact H.subadd ..
lemma objective_mix_le (H:IsConeCost g) {t:ℝ} (ht:t∈Icc 0 1) (x y:X):
  objective g (mix t x y) + ↑(t*(1-t)*dist x y^2/2:ℝ) ≤
   (1-t).toNNReal•objective g x+t.toNNReal•objective g y:=by
 unfold objective
 rw [add_assoc,smul_add,smul_add,add_add_add_comm
   ((1-t).toNNReal•g x)]
 apply add_le_add (H.mix_le ht x y)
 rw [Cost.nn_smul_coe ht.1,Cost.nn_smul_coe (sub_nonneg.mpr ht.2),
  ←WithTop.coe_add, ←WithTop.coe_add,WithTop.coe_le_coe,dist_zero_mix_sq ht]
 exact le_of_eq (by ring)
variable [CompleteSpace X]
lemma exists_minimum (H:IsConeCost g):
  ∃ p, ∀ x,objective g p≤objective g x:=by
 let S:={a:ℝ | ∃ x,objective g x = ↑a}
 have ne:S.Nonempty:=⟨0,0,H.objective_zero⟩
 have hb:BddBelow S:=by
  obtain ⟨m,hm⟩:=H.objective_minorant
  refine ⟨m, ?_⟩
  rintro a ⟨x,hx⟩
  exact WithTop.coe_le_coe.mp ((hm x).trans_eq hx)
 obtain ⟨a,_,_,hl,ha⟩:=(isGLB_csInf ne hb).exists_seq_antitone_tendsto ne
 choose p hp using (show ∀ n, ∃ x,objective g x = ↑(a n) from ha)
 have hlo (x:X) : ↑(sInf S)≤objective g x:=
  Cost.upper fun _ hc => WithTop.coe_le_coe.mpr (csInf_le hb ⟨x,hc⟩)
 have hc:CauchySeq p:=by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N,hN⟩:=eventually_atTop.mp
   ((tendsto_order.mp hl).2 (sInf S+ε^2/8) (lt_add_of_pos_right _ (by positivity)))
  refine ⟨N,fun m hm n hn => ?_⟩
  have hhalf:(1/2:ℝ)∈Icc 0 1:=by constructor <;> norm_num
  have h:=(add_le_add (hlo _) le_rfl).trans (H.objective_mix_le hhalf (p m) (p n))
  rw [hp,hp,Cost.nn_smul_coe hhalf.1,Cost.nn_smul_coe (sub_nonneg.mpr hhalf.2),
   ←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe] at h
  nlinarith only [h,hε,hN m hm,hN n hn]
 obtain ⟨P,hP⟩:=cauchySeq_tendsto_of_complete hc
 have hi:objective g P ≤ ↑(sInf S):=
  H.objective_lsc.isClosed_epigraph.mem_of_tendsto
   (hP.prodMk_nhds ((WithTop.continuous_coe.tendsto _).comp hl))
   (Eventually.of_forall fun n => (hp n).le)
 exact ⟨P,fun x => hi.trans (hlo x)⟩
lemma prox_le (H:IsConeCost g) (x:X):
  objective g (prox g)≤objective g x:=prox_le_of_exists H.exists_minimum _
lemma strong (H:IsConeCost g) (x:X):
  objective g (prox g) + ↑(dist (prox g) x^2/2:ℝ)≤objective g x:=by
 apply Cost.upper
 intro b hb
 let p:=prox g
 have:objective g p ≤ ↑b:=(H.prox_le x).trans_eq hb
 obtain ⟨a,ha⟩:=Cost.get (ne_top_of_le_ne_top WithTop.coe_ne_top this)
 change objective g p + ↑(dist p x^2/2:ℝ) ≤ ↑b
 rw [ha, ←WithTop.coe_add,WithTop.coe_le_coe]
 have h (t:ℝ) (ht:t∈Ioc 0 1):a+(1-t)*dist p x^2/2≤b:=by
  have h:=(add_le_add (show objective g p≤_ from H.prox_le _) le_rfl).trans
   (H.objective_mix_le (Ioc_subset_Icc_self ht) p x)
  rw [ha,hb,Cost.nn_smul_coe ht.1.le,Cost.nn_smul_coe (sub_nonneg.mpr ht.2),
   ←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe] at h
  exact le_of_mul_le_mul_left (by linarith only [h]) ht.1
 let F (t:ℝ):=a+(1-t)*dist p x^2/2
 have:F 0≤b:=
  le_of_tendsto (show Tendsto F (𝓝[>] 0) (𝓝 (F 0)) from
   (show Continuous F by fun_prop).continuousWithinAt)
   (mem_of_superset (Ioc_mem_nhdsGT zero_lt_one) (fun t => h t))
 simpa [F] using this
lemma prox_cost (H:IsConeCost g):
  g (prox g) = ↑(-(dist 0 (prox g)^2):ℝ):=by
 let p:=prox g
 have h₀:=H.strong 0
 rw [objective_zero H,dist_comm _ 0,objective] at h₀
 change g p = ↑(-(dist 0 p^2):ℝ)
 cases ha:g p with
 | top =>
   change g p+_+_≤_ at h₀
   simp [ha] at h₀
 | coe a =>
   have h₂:=H.strong (scale 2 p)
   have ht:(0:ℝ)≤2:=by norm_num
   have hd:dist p (scale 2 p)=dist 0 p:=by rw [← plus_self,dist_plus]
   rw [hd,objective,objective,H.map_scale ht,dist_zero_scale ht] at h₂
   rw [show prox g=p from rfl,ha] at h₀ h₂
   rw [Cost.nn_smul_coe ht] at h₂
   rw [←WithTop.coe_add,←WithTop.coe_add] at h₀ h₂
   rw [←WithTop.coe_add,WithTop.coe_le_coe] at h₂
   have h₀:=WithTop.coe_le_coe.mp h₀
   congr 1
   linarith only [h₀,h₂]
lemma prox_value (H:IsConeCost g):
  objective g (prox g) = ↑(valMin g):=by
 rw [objective,H.prox_cost, ←WithTop.coe_add,valMin]
 congr 1
 ring
lemma strong_min (H:IsConeCost g) (x:X):
  ↑(valMin g+dist (prox g) x^2/2:ℝ)≤objective g x:=by
 rw [WithTop.coe_add, ←H.prox_value]; exact H.strong _
lemma support (H:IsConeCost g) (x:X):
  ↑(-pair x (prox g):ℝ)≤g x:=by
 have h:=H.strong_min x
 apply Cost.upper
 intro b hb
 rw [WithTop.coe_le_coe,pair,dist_comm x (prox g)]
 rw [objective,hb,←WithTop.coe_add,WithTop.coe_le_coe,valMin] at h
 linarith only [h]
lemma objective_le_min_iff (H:IsConeCost g) (x:X):
  objective g x ≤ ↑(valMin g) ↔ x=prox g:=by
 refine ⟨fun h => ?_,fun e => e ▸ H.prox_value.le⟩
 have h':=WithTop.coe_le_coe.mp ((H.strong_min x).trans h)
 apply Eq.symm
 apply dist_eq_zero.mp
 nlinarith only [h']
lemma eq_prox_of_le (H:IsConeCost g) {x:X}
  (h : ∀ y,objective g x≤objective g y):x=prox g:=
 (H.objective_le_min_iff x).mp ((h _).trans_eq H.prox_value)
end IsConeCost
section Expense
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X] [Zero X] [Based X]
  [CAT0 X] [IsCone X] [Tight X] [CompleteSpace X]
variable {g:X → WithTop ℝ} {slope:ℝ}
lemma IsExpense.cone (H:IsExpense g slope):IsConeCost g:=
 ⟨H.zero,H.lsc,H.map_scale,H.subadd⟩
lemma IsExpense.vol_prox (H:IsExpense g slope):
  vol (prox g) = -slope:=by
 have h (t:ℝ):=H.cone.support (shift t 0)
 have e (t:ℝ):=(Solar.id X).J_shift_left t 0 (prox g)
 simp only [Solar.id_J,pair_zero_left,zero_add] at e
 simp only [e,H.map_shift,H.zero,zero_add,WithTop.coe_le_coe] at h
 linarith only [h 1,h (-1)]
omit [Tight X] [Based X] [CompleteSpace X] in
lemma pair_supermod (x y z:X):
  pair x z+pair y z≤pair (x⊓y) z+pair (x⊔y) z:=by
 by_contra! hh
 let a:=pair x z+pair y z-(pair (x⊓y) z+pair (x⊔y) z)
 have ha:0<a:=sub_pos.mpr hh
 let t:=(dist 0 x^2+dist 0 y^2+1)/a
 have ht:0≤t:=by unfold t; positivity
 have e:t*a=dist 0 x^2+dist 0 y^2+1:=div_mul_cancel₀ _ ha.ne'
 have h:=dist_sq_sort x y (scale t z) (scale t z)
 simp only [inf_idem,sup_idem] at h
 rw [dist_sq_pair,dist_sq_pair (x⊔y),dist_sq_pair x,dist_sq_pair y] at h
 simp only [pair_scale_right ht] at h
 unfold a at e
 nlinarith only [h,e]
omit [Tight X] in
lemma IsExpense.sub_pair (H:IsExpense g slope) (z:X):
  IsExpense (fun x => g x + ↑(-pair x z:ℝ)) (slope-vol z) where
 zero:=by simp [H.zero]
 lsc:=H.lsc.add (WithTop.continuous_coe.comp (Continuous.catPair (f:=fun x:X => x) (g:=fun _ => z) continuous_id continuous_const).neg).lowerSemicontinuous
 map_scale {t} ht x:=by
  rw [H.map_scale ht,pair_scale_left ht,smul_add,Cost.nn_smul_coe ht,mul_neg]
 map_shift t x:=by
  have h:=(Solar.id X).J_shift_left t x z
  rw [Solar.id_J,Solar.id_J] at h
  rw [H.map_shift,h,add_assoc,add_assoc,←WithTop.coe_add,←WithTop.coe_add]
  congr 2
  ring
 submod x y:=by
  rw [add_add_add_comm,add_add_add_comm (g x)]
  apply add_le_add (H.submod x y)
  rw [←WithTop.coe_add,←WithTop.coe_add,WithTop.coe_le_coe]
  linarith only [pair_supermod x y z]
omit [Tight X] in
lemma IsExpense.sub_sum_pair (H:IsExpense g slope) {ι:Type*} (s:Finset ι) (z:ι → X):
  IsExpense (fun x => g x + ↑((-∑ i∈s,pair x (z i)):ℝ)) (slope - ∑ i∈s,vol (z i)):=by
 classical
 induction s using Finset.induction with
 | empty => simpa
 | @insert i s hi ih =>
   simp only [Finset.sum_insert hi,neg_add_rev,WithTop.coe_add,←add_assoc]
   rw [add_comm (vol (z i)),sub_add_eq_sub_sub]
   exact ih.sub_pair _
end Expense
namespace IsAR
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
  [CAT0 X] [IsCone X]
variable {V:Type*} {Y:V → Type*}
  [∀ v,Lattice (Y v)] [∀ v,Shifted (Y v)] [∀ v,MetricSpace (Y v)]
  [∀ v,Zero (Y v)] [∀ v,CAT0 (Y v)] [∀ v,CompleteSpace (Y v)]
variable (wt:V → ℝ) (R : ∀ v,Solar X (Y v)) (h:X → WithTop ℝ)
  (S:Finset V) (z : ∀ v,Y v)
variable [Loose X] [Based X] [CompleteSpace X] [∀ v,Loose (Y v)] [∀ v,Based (Y v)]
variable {wt R h}
lemma isExpense_expense (H:IsAR wt R h) (f:X):
  IsExpense (expense wt R h S z f) (-(∑ v∈S,wt v*vol (z v))-vol f):=
 (H.isExpense_aug S z).sub_pair _
lemma isExpense_expenses (H:IsAR wt R h) {ι:Type*} [Fintype ι] (f:ι → X):
  IsExpense (expenses wt R h S z f) (-(∑ v∈S,wt v*vol (z v)) - ∑ i,vol (f i)):=
 (H.isExpense_aug S z).sub_sum_pair Finset.univ f
omit [Loose X] [Based X] [CompleteSpace X] [∀ v,Loose (Y v)] [∀ v,Based (Y v)] in
lemma lower_aug (H:IsAR wt R h) (x:X):
  ↑(-(∑ v∈S,wt v*dist 0 (z v))*dist 0 x:ℝ)≤aug wt R h S z x:=by
 rw [aug]
 refine le_trans ?_ (add_le_add (H.nonneg x) le_rfl)
 rw [zero_add,WithTop.coe_le_coe,neg_mul,neg_le_neg_iff,Jsum]
 rw [Finset.sum_mul]
 apply Finset.sum_le_sum
 intro v _
 rw [mul_assoc,mul_comm (dist _ (z v))]
 exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((R v).abs_J x (z v))) (H.wt_pos v).le
variable [Tight X]
lemma prox_geom (H:IsAR wt R h) {y:X} (hy:h y=0):
  prox (aug wt R h S (fun v => R v y))=scale (∑ v∈S,wt v) y:=by
 let s := ∑ v∈S,wt v
 have hs : 0 ≤ s := Finset.sum_nonneg fun v _ => (H.wt_pos v).le
 apply Eq.symm
 apply (H.isExpense_aug S _).cone.eq_prox_of_le
 intro x
 refine le_trans ?_ (add_le_add (H.lower_aug ..) le_rfl)
 rw [objective,(H.isExpense_aug S _).map_scale hs,aug,hy,zero_add]
 simp only [Jsum,Solar.J_self,Solar.norm, ←Finset.sum_mul]
 rw [dist_zero_scale hs,Cost.nn_smul_coe hs, ←WithTop.coe_add, ←WithTop.coe_add,WithTop.coe_le_coe]
 nlinarith only [sq_nonneg (s*dist 0 y-dist 0 x)]
lemma defect_le_height (H:IsAR wt R h) {y:X} (hy:h y=0) (x:X):
  ↑(∑ v∈S,wt v*(R v).defect x y:ℝ)≤h x:=by
 have hs:0 ≤ ∑ v∈S,wt v:=Finset.sum_nonneg fun v _ => (H.wt_pos v).le
 have hsupp:=(H.isExpense_aug S (fun v => R v y)).cone.support x
 rw [H.prox_geom S hy,pair_scale_right hs,aug] at hsupp
 apply Cost.upper
 intro b hb
 rw [hb, ←WithTop.coe_add,WithTop.coe_le_coe,Jsum] at hsupp
 rw [WithTop.coe_le_coe]
 simp only [Solar.defect,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul]
 linarith only [hsupp]
variable {ι:Type*} [Fintype ι]
end IsAR
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology MeasureTheory OrderDual
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Loose X]
variable {x y z w:X} {r s t:ℝ}
variable {Y:Type*} [Lattice Y] [Shifted Y] [MetricSpace Y] [Loose Y]
variable {a b:Y}
lemma area_le_area
  (h : ∀ t,0<t → gap a (shift t b)≤gap x (shift t y)):
  area a b≤area x y:=
 mul_le_mul_of_nonneg_left
  (setIntegral_mono_on (integrableOn_gap ..) (integrableOn_gap ..) measurableSet_Ioi h)
  (by norm_num)
lemma dist_le_of_gap (hn:Near a b)
  (h : ∀ t,0<t → gap a (shift t b)≤gap x (shift t y))
  (k : ∀ t,0<t → gap b (shift t a)≤gap y (shift t x)):
  dist a b≤dist x y:=by
 apply le_of_sq_le_sq _ dist_nonneg
 rw [← hn.area_sum]
 exact (add_le_add (area_le_area h) (area_le_area k)).trans (area_sum_le ..)
omit [MetricSpace X] [MetricSpace Y] [Loose X] [Loose Y] in
lemma gap_map_le (f:X → Y) (mf:Monotone f)
  (vf : ∀ x y,vol (f x)-vol (f y)=vol x-vol y) (x y:X):
  gap (f x) (f y)≤gap x y:=by
 rw [gap,gap, ← vf]
 exact sub_le_sub_right (vol_mono (sup_le (mf le_sup_left) (mf le_sup_right))) _
lemma dist_map_le (f:X → Y) (mf:Monotone f)
  (sf : ∀ t x,f (shift t x)=shift t (f x))
  (vf : ∀ x y,vol (f x)-vol (f y)=vol x-vol y)
  (hn:Near (f x) (f y)):
  dist (f x) (f y)≤dist x y:=by
 apply dist_le_of_gap hn <;> intro t _ <;> rw [← sf] <;> exact gap_map_le f mf vf ..
lemma map_sort_of_dist (f:X → Y) (mf:Monotone f)
  (df : ∀ x y,dist (f x) (f y)≤dist x y)
  (hn:Near (f x) (f y))
  (he:dist (f x) (f y)=dist x y):
  f (x⊓y)=f x⊓f y∧f (x⊔y)=f x⊔f y:=by
 have hu:_+_≤dist x (x⊔y)^2:=
  (dist_sq_add_of_le le_sup_left
   (sup_le (mf le_sup_left) (mf le_sup_right))).trans
   (pow_le_pow_left₀ dist_nonneg (df ..) _)
 have hl:_+_≤dist (x⊓y) x^2:=
  (dist_sq_add_of_le (le_inf (mf inf_le_left) (mf inf_le_right)) inf_le_left).trans
   (pow_le_pow_left₀ dist_nonneg (df ..) _)
 rw [dist_comm _ (f x),dist_comm _ x] at hl
 have e:dist (f (x⊓y)) (f x⊓f y)^2+dist (f x⊔f y) (f (x⊔y))^2≤0:=by
  linarith only [hl,hu,hn.pyth.trans (congrArg (·^2) he),dist_sq_sort_self_le x y]
 obtain ⟨l,r⟩:=(add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)).mp
  (le_antisymm e (by positivity))
 simp at l r
 exact ⟨l,r.symm⟩
variable (f:X → Y) (mf:Monotone f)
  (sf : ∀ t x,f (shift t x)=shift t (f x)) (o:X)
  (df : ∀ x,dist (f o) (f x)=dist o x)
include sf df
lemma mass_of_radial:mass Y=mass X:=by
 have h:=dist_sq_shift 1 (f o) (f o)
 rw [← sf,dist_comm,df,dist_comm,dist_sq_shift] at h
 simpa using h.symm
lemma vol_of_radial (x y:X):
  vol (f x)-vol (f y)=vol x-vol y:=by
 have h (z:X):=dist_sq_shift_right 1 (f o) (f z)
 simp only [mass_of_radial f sf o df, ← sf,df,dist_sq_shift_right] at h
 linarith only [h x,h y]
include mf
private lemma near_of_radial_aux (h:Near o x) (l:o≤x):Near (f o) (f x):=by
 have t:Tendsto (fun t => f (crop o t x)) atTop (𝓝 (f x)):=by
  rw [tendsto_iff_dist_tendsto_zero]
  have u:=((tendsto_const_nhds (x:=dist o x^2)).sub
   (((tendsto_const_nhds (x:=o)).dist h.tendsto_crop).pow 2)).sqrt
  rw [sub_self,Real.sqrt_zero] at u
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ u
  filter_upwards [eventually_ge_atTop 0] with t ht
  have l₁:o≤crop o t x:=by
   simpa [crop_self o ht] using crop_mono t (le_refl o) l
  have l₂:crop o t x≤x:=
   inf_le_left.trans (sup_le le_rfl ((shift_le_self (neg_nonpos.mpr ht) _).trans l))
  apply Real.le_sqrt_of_sq_le
  rw [le_sub_iff_add_le', ← df, ← df]
  exact dist_sq_add_of_le (mf l₁) (mf l₂)
 exact Near.of_tendsto tendsto_const_nhds t
  (Eventually.of_forall fun _ => ((bound_crop ..).map f mf sf).near)
lemma near_of_radial (h:Near o x):Near (f o) (f x):=by
 have l:Near (f o) (f (o⊓x)):=by
  apply near_toDual_iff.mp
  refine near_of_radial_aux (X:=Xᵒᵈ) (Y:=Yᵒᵈ) (x:=toDual (o⊓x))
   (fun z:Xᵒᵈ => toDual (f (ofDual z))) ?_ ?_ (toDual o) ?_ ?_ ?_
  · exact fun _ _ h => mf h
  · exact fun t z => sf (-t) (ofDual z)
  · exact fun _ => df _
  · exact near_toDual_iff.mpr ((Near.refl o).inf h)
  · exact (inf_le_left (a:=o))
 have u:=near_of_radial_aux f mf sf o df ((Near.refl o).sup h) le_sup_left
 exact l.of_between u (mf inf_le_right) (mf le_sup_right)
lemma dist_le_of_radial [Tight X] (x y:X):dist (f x) (f y)≤dist x y:=
 dist_map_le f mf sf (vol_of_radial f sf o df)
  ((near_of_radial f mf sf o df (near o x)).symm.trans
   (near_of_radial f mf sf o df (near o y)))
end CurveBSD.BSD.H2
end
section
open Filter
namespace CurveBSD.BSD.Ad
open MeasureTheory Set Filter Topology
variable {X:Type*} [MeasurableSpace X] [MetricSpace X] [BorelSpace X]
def momentBall (g:X → ℝ) (B:ℝ):Set (ProbabilityMeasure X):=
 {μ | Integrable g μ ∧ ∫ x,g x ∂μ≤B}
variable {f g:X → ℝ} {B:ℝ}
lemma isClosed_momentBall (hg:Continuous g) (h:0≤g) (B):
  IsClosed (momentBall g B):=by
 let f (n:ℕ):BoundedContinuousFunction X ℝ:=
  .mkOfBound ⟨fun x => min (g x) n,hg.min continuous_const⟩ n fun x y => by
   change dist (min (g x) (n:ℝ)) (min (g y) n)≤_
   rw [Real.dist_eq,abs_le]
   have hx:0≤g x:=h x
   have hy:0≤g y:=h y
   grind
 have hf (n x):0≤f n x:=le_min (h x) (Nat.cast_nonneg _)
 have hball:momentBall g B =
   ⋂ n,{μ:ProbabilityMeasure X | ∫ x,f n x ∂μ≤B}:=by
  ext μ
  simp only [momentBall,mem_iInter,Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hi,hl⟩ n
    exact (integral_mono ((f n).integrable _) hi (fun _ => min_le_left ..)).trans hl
  intro hb
  have hlin : ∫⁻ x,ENNReal.ofReal (g x) ∂μ≤ENNReal.ofReal B:=by
   have hs (x):ENNReal.ofReal (g x) = ⨆ n,ENNReal.ofReal (f n x):=by
    refine le_antisymm ?_ (iSup_le fun _ => ENNReal.ofReal_le_ofReal (min_le_left ..))
    obtain ⟨n,hn⟩:=exists_nat_ge (g x)
    exact le_iSup_of_le n (ENNReal.ofReal_le_ofReal (le_min le_rfl hn))
   simp_rw [hs]
   rw [lintegral_iSup]
   · refine iSup_le fun n => ?_
     rw [← ofReal_integral_eq_lintegral_ofReal ((f n).integrable _) (Eventually.of_forall (hf n))]
     exact ENNReal.ofReal_le_ofReal (hb n)
   · exact fun n => ((f n).continuous.measurable).ennreal_ofReal
   · exact fun _ _ hn _ => ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr hn))
  have p:0 ≤ᵐ[(μ:Measure X)] g:=Eventually.of_forall h
  refine ⟨⟨hg.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal p).mpr
   (hlin.trans_lt ENNReal.ofReal_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae p hg.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal ((integral_nonneg (hf _)).trans (hb 0)) hlin
 rw [hball]
 exact isClosed_iInter fun _ => isClosed_le
  (ProbabilityMeasure.continuous_integral_boundedContinuousFunction _) continuous_const
lemma isCompact_momentBall (hg:Continuous g) (h:0≤g)
  (hc : ∀ r,IsCompact {x | g x≤r}) (B):
  IsCompact (momentBall g B):=by
 rw [← (isClosed_momentBall hg h B).closure_eq]
 apply isCompact_closure_of_isTightMeasureSet
 rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
 intro ε hε
 rcases eq_or_ne ε ⊤ with rfl | hne
 · exact ⟨∅, isCompact_empty,fun _ _ => le_top⟩
 have hp:=ENNReal.toReal_pos hε.ne' hne
 obtain ⟨r,hr⟩:=exists_gt (max 0 (B/ε.toReal))
 rw [max_lt_iff,div_lt_iff₀ hp] at hr
 refine ⟨_,hc r, ?_⟩
 rintro _ ⟨μ,⟨hi,hl⟩,rfl⟩
 calc
  (μ:Measure X) {x | g x≤r}ᶜ≤(μ:Measure X) {x | r≤g x}:=
   measure_mono fun x hn => (lt_of_not_ge (show ¬ g x≤r from hn)).le
  _≤ε:=by
   rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _) hne]
   apply le_of_mul_le_mul_left _ hr.1
   exact (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall h) hi r).trans
    (hl.trans hr.2.le)
structure Mild (g f:X → ℝ):Prop where
 continuous:Continuous f
 bound : ∀ ε:ℝ,0<ε → ∃ C, ∀ x, |f x| ≤ C+ε*g x
namespace Mild
omit [MeasurableSpace X] [BorelSpace X] in
lemma neg (hf:Mild g f):Mild g (-f):=
 ⟨hf.continuous.neg,fun _ h => by simpa using hf.bound _ h⟩
lemma integrable (hf:Mild g f) {μ:Measure X} [IsFiniteMeasure μ]
  (hi:Integrable g μ):Integrable f μ:=by
 obtain ⟨C,hC⟩:=hf.bound _ one_pos
 exact ((integrable_const C).add (hi.const_mul 1)).mono' hf.continuous.aestronglyMeasurable
  (Eventually.of_forall fun x => by simpa using hC x)
private lemma half (hg:Continuous g) (h:0≤g) (hf:Mild g f)
  {μ} (hm:μ∈momentBall g B) {a} (ha:a < ∫ x,f x ∂μ):
  ∀ᶠ ν:ProbabilityMeasure X in 𝓝[momentBall g B] μ,a < ∫ x,f x ∂ν:=by
 obtain ⟨ε,he,he'⟩ : ∃ ε:ℝ,0<ε∧a+ε*B < ∫ x,f x ∂μ:=by
  have hl:Tendsto (fun ε:ℝ => a+ε*B) (𝓝[>] 0) (𝓝 a):=by
   simpa using tendsto_const_nhds (x:=a) |>.add
    ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id:Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0)).mul_const B)
  exact ((eventually_mem_nhdsWithin.and (hl.eventually (gt_mem_nhds ha)))).exists
 obtain ⟨C,hc⟩:=hf.bound _ he
 let cost x:=f x+(C+ε*g x)
 have cl:=isClosed_momentBall (g:=cost)
  (hf.continuous.add (continuous_const.add (continuous_const.mul hg)))
  (fun x => by dsimp [cost]; linarith [(abs_le.mp (hc x)).1]) (a+ε*B+C)
 have mem (ν) (hn:ν∈momentBall g B):
   ν∈momentBall cost (a+ε*B+C) ↔
   (∫ x,f x ∂ν)+(C+ε * ∫ x,g x ∂ν)≤a+ε*B+C:=by
  have h₁:=hf.integrable hn.1
  have h₂:Integrable (fun x => C+ε*g x) ν:=(integrable_const C).add (hn.1.const_mul ε)
  rw [momentBall,Set.mem_ofPred_eq,and_iff_right (show Integrable cost ν from h₁.add h₂)]
  simp [cost,integral_add h₁ h₂,integral_add (integrable_const _) (hn.1.const_mul ε),
   integral_const_mul]
 have hu:μ∉momentBall cost (a+ε*B+C):=by
  rw [mem μ hm]
  have:0≤ε * ∫ x,g x ∂μ:=mul_nonneg he.le (integral_nonneg h)
  linarith
 filter_upwards [eventually_mem_nhdsWithin,
  mem_nhdsWithin_of_mem_nhds (cl.isOpen_compl.mem_nhds hu)] with ν hn hν
 have:=not_le.mp ((mem ν hn).not.mp hν)
 linarith [mul_le_mul_of_nonneg_left hn.2 he.le]
lemma continuousOn (hg:Continuous g) (h:0≤g) (hf:Mild g f) (B):
  ContinuousOn (fun μ:ProbabilityMeasure X => ∫ x,f x ∂μ) (momentBall g B):=by
 intro μ hm
 refine tendsto_order.2 ⟨fun _ ha => half hg h hf hm ha,fun a ha => ?_⟩
 have : -a < ∫ x,(-f) x ∂μ:=by simpa [integral_neg] using ha
 simpa [integral_neg] using half hg h hf.neg hm this
omit [MeasurableSpace X] [BorelSpace X] in
lemma square (hf:Continuous f) (a b:ℝ) (h : ∀ x, |f x| ≤ a+b * |g x|):
  Mild (fun x => g x^2) f:=by
 refine ⟨hf,fun ε he => ⟨a+b^2/(4*ε),fun x => (h x).trans ?_⟩⟩
 rw [← sq_abs (g x)]
 field_simp
 nlinarith [sq_nonneg (b-2*ε * |g x|)]
end Mild
variable {ι:Type*} {l:Filter ι} [l.NeBot]
 {μ:ι → ProbabilityMeasure X} {ν:ProbabilityMeasure X}
lemma moment_closed (hg:Continuous g) (h:0≤g)
  (hw:Tendsto μ l (𝓝 ν)) (hμ : ∀ᶠ i in l,μ i∈momentBall g B):
  ν∈momentBall g B:=
 (isClosed_momentBall hg h _).mem_of_tendsto hw hμ
lemma Mild.tendsto (hf:Mild g f) (hg:Continuous g) (h:0≤g)
  (hw:Tendsto μ l (𝓝 ν)) (hμ : ∀ᶠ i in l,μ i∈momentBall g B):
  Tendsto (fun i => ∫ x,f x ∂(μ i)) l (𝓝 (∫ x,f x ∂ν)):=
 (hf.continuousOn hg h _ ν (moment_closed hg h hw hμ)).tendsto.comp
  (tendsto_nhdsWithin_iff.mpr ⟨hw,hμ⟩)
end CurveBSD.BSD.Ad
end
namespace CurveBSD
section
open Finset Polynomial Real
namespace BSD.P2.Collision
structure Gauge (K:Type*) [Field K] where
 av:AbsoluteValue K ℝ
 H:ℝ
 cases:H=0∨H=1
 ultra:H=0 → IsNonarchimedean av
namespace Gauge
variable {K:Type*} [Field K] (v:Gauge K)
structure Fits (p:K[X]) (r:ℝ):Prop where
 coeff (i):v.av (p.coeff i)≤exp r
 total:v.H=1 → ∀ s:Finset ℕ, ∑ i∈s,v.av (p.coeff i)≤exp r
lemma H_nn:0≤v.H:=by rcases v.cases with h|h <;> simp [h]
variable {ι:Type*} {r s:ℝ} {p q:K[X]} {a:K} {d:ℕ}
lemma two_exp:(2:ℝ)≤exp 1:=(add_one_le_exp 1).trans' (by norm_num)
lemma of_modes
  (h0:v.H=0 → ∀ i,v.av (p.coeff i)≤exp r)
  (h1:v.H=1 → ∀ s:Finset ℕ, ∑ i∈s,v.av (p.coeff i)≤exp r):
  v.Fits p r:=by
 refine ⟨fun i => ?_,h1⟩
 rcases v.cases with h|h
 · exact h0 h i
 · simpa using h1 h {i}
lemma of_ultra (h0:v.H=0) (h : ∀ i,v.av (p.coeff i)≤exp r):v.Fits p r:=
 ⟨h,fun h1 => (zero_ne_one (h0.symm.trans h1)).elim⟩
lemma monomial_fit (i) (h:v.av a≤exp r):v.Fits (monomial i a) r:=by
 apply v.of_modes
 · intro _ j
   rw [coeff_monomial,Finsupp.single_apply]; split
   · exact h
   · rw [map_zero]; exact (exp_pos _).le
 · intro _ s
   simp only [coeff_monomial,Finsupp.single_apply,apply_ite v.av,map_zero,sum_ite_eq]
   split
   · exact h
   · exact (exp_pos r).le
lemma C_fit (h:v.av a≤exp r):v.Fits (C a) r:=v.monomial_fit 0 h
lemma zero_fit (r:ℝ):v.Fits 0 r:=by
 rw [← C_0]
 apply v.C_fit
 rw [map_zero]
 exact (exp_pos _).le
lemma one_fit:v.Fits 1 0:=v.C_fit (a:=1) (by simp)
lemma X_fit:v.Fits X 0:=v.monomial_fit 1 (a:=1) (by simp)
lemma sum_ultra (h0:v.H=0) {s:Finset ι} {f:ι → K} (h : ∀ i∈s,v.av (f i)≤exp r):
  v.av (∑ i∈s,f i)≤exp r:=by
 rcases s.eq_empty_or_nonempty with he|hne
 · rw [he,sum_empty,map_zero]; exact (exp_pos _).le
 · exact ((v.ultra h0).apply_sum_le_sup hne).trans (sup'_le _ _ h)
lemma av_nat (n:ℕ):v.av n≤(n:ℝ):=by
 induction n with
 | zero => simp
 | succ n h =>
   rw [Nat.cast_succ,Nat.cast_succ]
   exact (v.av.add_le _ _).trans (add_le_add h (map_one _).le)
lemma av_choose (n k:ℕ):v.av (n.choose k)≤exp (n*v.H):=by
 rcases v.cases with h|h
 · rw [h,mul_zero,exp_zero]
   exact (v.ultra h).apply_natCast_le_one (map_zero_le v.av 1) (map_one v.av)
 · rw [h,exp_nat_mul]
   apply (v.av_nat _).trans
   apply le_trans _ (pow_le_pow_left₀ (by norm_num) two_exp n)
   exact_mod_cast Nat.choose_le_two_pow n k
lemma sum_fit (s:Finset ι) (hd:s.card≤d+1) {f:ι → K[X]}
  (h : ∀ i∈s,v.Fits (f i) r):
  v.Fits (∑ i∈s,f i) (r+d*v.H):=by
 apply v.of_modes
 · intro h0 i
   rw [finsetSum_coeff,h0,mul_zero,add_zero]
   exact v.sum_ultra h0 fun j hj => (h j hj).coeff _
 · intro h1 t
   rw [h1,mul_one,exp_add,mul_comm]
   calc
    _ ≤ ∑ i∈t, ∑ j∈s,v.av ((f j).coeff i):=
     sum_le_sum fun i _ => by rw [finsetSum_coeff]; exact v.av.sum_le _ _
    _ ≤ ∑ _∈s,exp r:=by
     rw [sum_comm]
     exact sum_le_sum fun j hj => (h j hj).total h1 t
    _≤_:=by
     rw [sum_const,nsmul_eq_mul]
     exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast hd) (add_one_le_exp d)) (exp_pos _).le
namespace Fits
variable {v} (hp:v.Fits p r)
include hp
lemma mono (h : r ≤ s) : v.Fits p s :=
 ⟨fun i => (hp.coeff i).trans (exp_le_exp.mpr h),
  fun h1 t => (hp.total h1 t).trans (exp_le_exp.mpr h)⟩
lemma dominated (h : ∀ i,v.av (q.coeff i)≤v.av (p.coeff i)):v.Fits q r:=
 ⟨fun i => (h i).trans (hp.coeff i),
  fun h1 t => (sum_le_sum fun i _ => h i).trans (hp.total h1 t)⟩
lemma neg:v.Fits (-p) r:=hp.dominated (by simp)
lemma add (hq:v.Fits q r):v.Fits (p+q) (r+v.H):=by
 let f (b:Bool):=if b then p else q
 have hf (b:Bool):v.Fits (f b) r:=by cases b; exact hq; exact hp
 simpa [Fintype.sum_bool,f] using v.sum_fit (d:=1) univ (by simp) (fun i _ => hf i)
lemma sub (hq:v.Fits q r):v.Fits (p-q) (r+v.H):=by rw [sub_eq_add_neg]; exact hp.add hq.neg
lemma mul (hq:v.Fits q s):v.Fits (p*q) (r+s):=by
 apply v.of_modes
 · intro h0 i
   rw [coeff_mul]
   exact v.sum_ultra h0 fun t _ => by
    rw [map_mul,exp_add]
    exact mul_le_mul (hp.coeff _) (hq.coeff _) (v.av.nonneg _) (exp_pos _).le
 · intro h1 t
   simp_rw [coeff_mul]
   let u:=t.biUnion antidiagonal
   calc
    _ ≤ ∑ i∈t, ∑ j∈antidiagonal i,v.av (p.coeff j.1*q.coeff j.2):=
     sum_le_sum fun _ _ => v.av.sum_le _ _
    _ = ∑ j∈u,v.av (p.coeff j.1*q.coeff j.2):=by
     symm
     refine sum_biUnion ?_
     intro i _ j _ hne
     exact disjoint_left.mpr fun _ hi hj =>
      hne ((mem_antidiagonal.mp hi).symm.trans (mem_antidiagonal.mp hj))
    _ ≤ ∑ j∈u.image Prod.fst ×ˢ u.image Prod.snd,v.av (p.coeff j.1*q.coeff j.2):=by
     apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => v.av.nonneg _)
     exact fun _ h => mem_product.mpr ⟨mem_image_of_mem _ h,mem_image_of_mem _ h⟩
    _≤exp (r+s):=by
     simp_rw [sum_product,map_mul]
     rw [← sum_mul_sum,exp_add]
     exact mul_le_mul (hp.total h1 _) (hq.total h1 _)
      (sum_nonneg fun _ _ => v.av.nonneg _) (exp_pos _).le
lemma pow (n:ℕ):v.Fits (p^n) (n*r):=by
 induction n with
 | zero => simpa using v.one_fit
 | succ n h => rw [pow_succ,Nat.cast_succ,add_one_mul]; exact h.mul hp
end Fits
lemma of_coeff (h : ∀ i,v.av (p.coeff i)≤exp r) (hd:p.natDegree≤d):
  v.Fits p (r+d*v.H):=by
 rw [p.as_sum_range]
 exact v.sum_fit _ (by simpa) (fun i _ => v.monomial_fit _ (h i))
lemma taylor_fit (h : ∀ i,v.av (p.coeff i)≤exp r) (hd:p.natDegree≤d)
  (hs : 0 ≤ s) (ha : v.av a ≤ exp s) :
  v.Fits (taylor a p) (r+d*(s+2*v.H)):=by
 rw [p.as_sum_range,map_sum,
  show r+d*(s+2*v.H)=(r+d*(s+v.H))+d*v.H by ring]
 refine v.sum_fit _ (by simpa) (fun i hi => ?_)
 rw [taylor_monomial]
 refine (v.C_fit (h i)).mul ((((v.X_fit.mono hs).add (v.C_fit ha)).pow i).mono ?_)
 exact mul_le_mul_of_nonneg_right
  (Nat.cast_le.mpr ((Nat.lt_succ_iff.mp (mem_range.mp hi)).trans hd))
  (add_nonneg hs v.H_nn)
lemma Fits.taylor_bound {v:Gauge K} (hp:v.Fits p r) (hd:p.natDegree≤d)
  (hs : 0 ≤ s) (ha : v.av a ≤ exp s) :
  v.Fits (taylor a p) (r+d*(s+2*v.H)):=
 v.taylor_fit hp.coeff hd hs ha
lemma sum_av (s:Finset ι) (hd:s.card≤d+1) {f:ι → K} (h : ∀ i∈s,v.av (f i)≤exp r):
  v.av (∑ i∈s,f i)≤exp (r+d*v.H):=by
 simpa [finsetSum_coeff] using (v.sum_fit s hd (fun i hi => v.C_fit (h i hi))).coeff 0
lemma close (h : ∀ i,v.av (p.coeff i)≤exp r) (hd:p.natDegree≤d)
  {l:ℕ} (hz : ∀ i<l,p.coeff i=0)
  (hs : 0 ≤ s) (ha : v.av a ≤ exp (-s)) (i : ℕ) :
  v.av ((taylor a p).coeff i)≤exp (r-((l:ℝ)-i)*s+2*d*v.H):=by
 rw [p.as_sum_range,map_sum,finsetSum_coeff,
   show r-((l:ℝ)-i)*s+2*d*v.H=(r+(-(((l:ℝ)-i)*s))+d*v.H)+d*v.H by ring]
 refine v.sum_av _ (by simpa) fun n hn => ?_
 rw [taylor_monomial]
 rcases lt_or_ge n l with hn'|hn'
 · rw [hz n hn',map_zero,zero_mul,coeff_zero,map_zero]; exact (exp_pos _).le
 have hm:((l:ℝ)-i)≤(↑(n-i):ℝ):=by
  rw [sub_le_iff_le_add]; exact_mod_cast (show l≤n-i+i by omega)
 rw [coeff_C_mul,coeff_X_add_C_pow,map_mul,map_mul,exp_add,exp_add,mul_assoc]
 refine mul_le_mul (h _) (mul_le_mul ?_ ?_ (v.av.nonneg _) (exp_pos _).le)
  (mul_nonneg (v.av.nonneg _) (v.av.nonneg _)) (exp_pos _).le
 · rw [map_pow]
   refine (pow_le_pow_left₀ (v.av.nonneg _) ha _).trans ?_
   rw [← exp_nat_mul,mul_neg]
   exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hm hs))
 · exact (v.av_choose n i).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((Nat.lt_succ_iff.mp (mem_range.mp hn)).trans hd)) v.H_nn))
end Gauge
end BSD.P2.Collision
end
section
open Finset Polynomial Real
namespace BSD.P2.Collision
variable {K L:Type*} [Field K] [Field L] {p q g:K[X]} {k:ℕ}
def low (k:ℕ) (p:K[X]):K[X] := ∑ i∈range k,monomial i (p.coeff i)
@[simp] lemma coeff_low (p:K[X]) (i):(low k p).coeff i=if i<k then p.coeff i else 0:=by
 simp [low,coeff_monomial,Finsupp.single_apply]
lemma low_eq_low:low k p=low k q ↔ X^k∣p-q:=by
 rw [X_pow_dvd_iff]
 refine ⟨fun h i hi => ?_,fun h => ?_⟩
 · have:=congrArg (fun f:K[X] => f.coeff i) h
   rw [coeff_sub,sub_eq_zero]
   simpa [hi] using this
 · ext i
   rw [coeff_low,coeff_low]
   split
   · simpa [sub_eq_zero] using h i ‹_›
   · rfl
@[simp] lemma low_sub (p q:K[X]):low k (p-q)=low k p-low k q:=by
 ext; simp only [coeff_sub,coeff_low]; split <;> simp
@[simp] lemma low_zero:low k (0:K[X])=0:=by ext; simp
lemma degree_low:(low k p).degree<k:=by
 rw [degree_lt_iff_coeff_zero]
 intro i hi; simp [hi.not_gt]
lemma natDegree_low:(low k p).natDegree≤k:=
 natDegree_le_iff_degree_le.mpr degree_low.le
lemma low_self (h:p.degree<k):low k p=p:=by
 rw [degree_lt_iff_coeff_zero] at h
 ext i
 rw [coeff_low]
 split
 · rfl
 · exact (h i (not_lt.mp ‹_›)).symm
@[simp] lemma low_low:low k (low k p)=low k p:=low_self degree_low
lemma low_mul (h:low k p=low k q) (g:K[X]):
  low k (g*p)=low k (g*q):=by
 rw [low_eq_low, ← mul_sub]; exact dvd_mul_of_dvd_right (low_eq_low.mp h) _
@[simp] lemma map_low (φ:K →+* L) (p:K[X]):
  (low k p).map φ=low k (p.map φ):=by
 ext; simp [coeff_map,apply_ite φ]
def splitter (k l:ℕ) (g:K[X]):=
 ∑ i∈range k,(1-g)^i*g^(k-i)*((k+l).choose i:K[X])
@[simp] lemma map_splitter (φ:K →+* L) (l:ℕ) (g:K[X]):
  (splitter k l g).map φ=splitter k l (g.map φ):=by simp [splitter,Polynomial.map_sum]
lemma low_splitter (k l:ℕ) (hg:g.coeff 0=1):
  low k (g^l*splitter k l g)=low k 1:=by
 let f (i:ℕ):=(1-g)^i*g^(k+l-i)*((k+l).choose i:K[X])
 have all:1 = ∑ i∈range k,f i + ∑ i∈range (l+1),f (k+i):=by
  rw [← sum_range_add, ← add_assoc]
  simpa only [sub_add_cancel,one_pow] using add_pow (1-g) g (k+l)
 have low:g^l*splitter k l g = ∑ i∈range k,f i:=by
  rw [splitter,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  dsimp only [f]
  rw [show k+l-i=k-i+l by omega,pow_add]
  ac_rfl
 symm
 rw [low_eq_low,all,low,add_sub_cancel_left]
 refine dvd_sum fun i hi => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ?_ _) _
 rw [pow_add]
 exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd (X_dvd_iff.mpr (by simp [hg])) _) _
def solve (k l:ℕ) (g p:K[X]):=low k (splitter k l g*p)
def patched (k l:ℕ) (g p:K[X]):=g^l*solve k l g p
variable {l:ℕ}
lemma degree_solve:(solve k l g p).degree<k:=degree_low
lemma solve_low:solve k l g (low k p)=solve k l g p:=low_mul low_low _
lemma low_patched (hg:g.coeff 0=1):low k (patched k l g p)=low k p:=by
 rw [patched,solve,low_mul low_low, ← mul_assoc,mul_comm _ p,
  low_mul (low_splitter k l hg),mul_one]
lemma solve_mul (hg:g.coeff 0=1):solve k l g (g^l*p)=low k p:=by
 rw [solve, ← mul_assoc,mul_comm _ (g^l),mul_comm _ p,low_mul (low_splitter k l hg),mul_one]
lemma solve_sub:solve k l g (p-q)=solve k l g p-solve k l g q:=by simp [solve,mul_sub]
lemma degree_patched {d:ℕ} (hg:g.natDegree≤d):
  (patched k l g p).degree<(↑(l*d+k):WithBot ℕ):=by
 rw [patched]
 by_cases hz:solve k l g p=0
 · rw [hz,mul_zero,degree_zero]; exact WithBot.bot_lt_coe _
 apply lt_of_le_of_lt degree_le_natDegree
 gcongr
 apply lt_of_le_of_lt natDegree_mul_le
 exact Nat.add_lt_add_of_le_of_lt
  (natDegree_pow_le_of_le l hg) ((natDegree_lt_iff_degree_lt hz).mpr degree_solve)
@[simp] lemma map_patched (φ:K →+* L):
  (patched k l g p).map φ=patched k l (g.map φ) (p.map φ):=by simp [patched,solve]
namespace Gauge
variable {v:Gauge K} {r s:ℝ}
lemma Fits.low_bound (hp:v.Fits p r):v.Fits (low k p) r:=by
 apply hp.dominated; intro i
 rw [coeff_low]
 split
 · exact le_rfl
 · rw [map_zero]; exact v.av.nonneg _
lemma splitter_fit (hg : v.Fits g s) (hs : 0 ≤ s) :
  v.Fits (splitter k l g) (k*s+(3*k+l)*v.H):=by
 have h1:=(v.one_fit.mono hs).sub hg
 have h2:=hg.mono (le_add_of_nonneg_right v.H_nn)
 rw [show k*s+(3*k+l)*v.H=(k*(s+v.H)+(k+l)*v.H)+k*v.H by ring]
 unfold splitter
 apply v.sum_fit _ (by simp)
 intro i hi
 have ha:=(h1.pow i).mul (h2.pow (k-i))
 rw [← add_mul, ← Nat.cast_add,Nat.add_sub_of_le (mem_range.mp hi).le] at ha
 apply ha.mul
 simpa using v.C_fit (v.av_choose (k+l) i)
lemma solve_fit (hp : v.Fits (low k p) r) (hg : v.Fits g s) (hs : 0 ≤ s) :
  v.Fits (solve k l g p) (r+k*s+(3*k+l)*v.H):=by
 rw [← solve_low,add_assoc,add_comm r]
 exact ((splitter_fit hg hs).mul hp).low_bound
lemma patched_fit (hp : v.Fits (low k p) r) (hg : v.Fits g s) (hs : 0 ≤ s) :
  v.Fits (patched k l g p) (r+(k+l)*s+(3*k+l)*v.H):=by
 unfold patched
 convert (hg.pow l).mul (solve_fit (l:=l) hp hg hs) using 1
 ring
lemma low_fit (v:Gauge K) (h : ∀ i<k,v.av (p.coeff i)≤exp r):
  v.Fits (low k p) (r+k*v.H):=by
 apply v.of_coeff _ natDegree_low
 intro i
 rw [coeff_low]
 split
 · exact h i ‹_›
 · rw [map_zero]; exact (exp_pos _).le
lemma close_low (v:Gauge K) (hp:v.Fits p r) {d:ℕ} (hd:p.natDegree≤d)
  (hz : X^l ∣ p) (hs : 0 ≤ s) {a : K} (ha : v.av a ≤ exp (-s)) :
  v.Fits (low k (taylor a p)) (r-((l:ℝ)-k)*s+2*d*v.H+k*v.H):=by
 apply v.low_fit
 intro i hi
 refine (v.close hp.coeff hd (X_pow_dvd_iff.mp hz) hs ha i).trans (exp_le_exp.mpr ?_)
 gcongr
end Gauge
end BSD.P2.Collision
end
section
open Finset Polynomial Real
namespace BSD.P2.Collision
variable {K L:Type*} [Field K] [Field L]
def Vanish (p:K[X]) (x:K) (k:ℕ):Prop:=X^k∣taylor x p
variable {p q g:K[X]} {x:K} {k l d:ℕ}
lemma vanish_iff:Vanish p x k ↔ (X-C x)^k∣p:=by
 constructor
 · intro h
   simpa [taylor_X,taylor_pow,taylor_taylor,sub_eq_add_neg] using
    map_dvd (taylorAlgHom (-x)) h
 · intro h
   simpa [Vanish,taylor_pow,taylor_X,taylor_C] using
    map_dvd (taylorAlgHom x) h
lemma Vanish.weaken (h:Vanish p x k) (hl:l≤k):Vanish p x l:=
 dvd_trans (pow_dvd_pow X hl) h
lemma vanish_sub:Vanish (p-q) x k ↔ low k (taylor x p)=low k (taylor x q):=by
 rw [Vanish,map_sub,low_eq_low]
lemma Vanish.sub (hp:Vanish p x k) (hq:Vanish q x k):Vanish (p-q) x k:=by
 rw [Vanish,map_sub]
 exact dvd_sub hp hq
lemma vanish_map_iff (φ:K →+* L):
  Vanish (p.map φ) (φ x) k ↔ Vanish p x k:=by
 rw [Vanish, ← map_taylor,X_pow_dvd_iff,Vanish,X_pow_dvd_iff]
 simp only [coeff_map,map_eq_zero]
def atPatch (k l:ℕ) (x:K) (g p:K[X]):=
 taylor (-x) (patched k l g (taylor x p))
lemma degree_atPatch (hg:g.natDegree≤d):
  (atPatch k l x g p).degree<(↑(l*d+k):WithBot ℕ):=by
 rw [atPatch,degree_taylor]
 exact degree_patched hg
lemma vanish_sub_atPatch (hg:g.coeff 0=1):
  Vanish (p-atPatch k l x g p) x k:=by
 rw [vanish_sub,atPatch,taylor_taylor,add_neg_cancel,taylor_zero,low_patched hg]
lemma vanish_atPatch {y:K} (hg:g.IsRoot (y-x)):
  Vanish (atPatch k l x g p) y l:=by
 rw [Vanish,atPatch,taylor_taylor,← sub_eq_add_neg,patched,taylor_mul,taylor_pow]
 refine dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd ?_ _) _
 rw [X_dvd_iff,taylor_coeff_zero]
 exact hg
@[simp] lemma map_atPatch (φ:K →+* L):
  (atPatch k l x g p).map φ=atPatch k l (φ x) (g.map φ) (p.map φ):=by simp [atPatch]
def linkPoly (D:K):K[X]:=1-C D*X
@[simp] lemma linkPoly_coeff (D:K):(linkPoly D).coeff 0=1:=by simp [linkPoly]
lemma degree_linkPoly (D:K):(linkPoly D).natDegree≤1:=
 natDegree_sub_le_of_le (n:=1) (m:=1) (by simp) (natDegree_mul_le.trans (by simp))
lemma root_linkPoly {D:K} (h:D≠0):(linkPoly D).IsRoot (D⁻¹):=by simp [IsRoot,linkPoly,h]
@[simp] lemma map_linkPoly (φ:K →+* L) (D:K):
  (linkPoly D).map φ=linkPoly (φ D):=by simp [linkPoly]
namespace Gauge
variable {v:Gauge K} {r t u:ℝ}
lemma patch_fit_low (hd:(atPatch k l x g p).natDegree≤d)
  (hu:0≤u) (hx:v.av x≤exp u) (hp:v.Fits (low k (taylor x p)) r)
  (hg:v.Fits g t) (ht:0≤t):
  v.Fits (atPatch k l x g p) (r+((k:ℝ)+l)*t+(3*k+l)*v.H+d*(u+2*v.H)):=by
 rw [atPatch,natDegree_taylor] at hd
 exact (patched_fit hp hg ht).taylor_bound hd hu (by simpa)
lemma link_fit {D:K} (ht:0≤t) (hD:v.av D≤exp t):
  v.Fits (linkPoly D) (t+v.H):=
 (v.one_fit.mono ht).sub (by simpa using (v.C_fit hD).mul v.X_fit)
end Gauge
end BSD.P2.Collision
end
end CurveBSD
section
open Filter
namespace CurveBSD
open MeasureTheory ProbabilityTheory Filter Real Set
namespace BSD.H.Restrict.Prob
variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
 (μ:Measure E)
def avg:StrongDual ℝ E →ₗ[ℝ] ℝ where
 toFun X:=X (∫ x,x ∂μ)
 map_add' _ _:=rfl
 map_smul' _ _:=rfl
variable [BorelSpace E]
abbrev cvs:=covarianceBilinDual μ
def cg (X:StrongDual ℝ E):ℝ:=
 avg μ X+cvs μ X X/2
lemma cvs_comm (X Y:StrongDual ℝ E):cvs μ X Y=cvs μ Y X:=
 covarianceBilinDual_comm ..
lemma cvs_nonneg (X:StrongDual ℝ E):0≤cvs μ X X:=
 covarianceBilinDual_self_nonneg ..
lemma cg_add (X Y:StrongDual ℝ E):
  cg μ (X+Y)=cg μ X+cg μ Y+cvs μ X Y:=by
 simp only [cg,map_add,add_apply]
 rw [cvs_comm μ X Y]
 ring
variable [SecondCountableTopology E] [CompleteSpace E] [IsGaussian μ]
lemma memLp_id:MemLp id 2 μ:=
 IsGaussian.hasGaussianLaw_id.memLp_two
lemma avg_eq (X:StrongDual ℝ E):avg μ X = ∫ x,X x ∂μ:=
 (X.integral_comp_comm IsGaussian.hasGaussianLaw_id.integrable).symm
lemma cvs_eq (X Y:StrongDual ℝ E):cvs μ X Y=cov[X,Y; μ]:=
 covarianceBilinDual_eq_covariance (memLp_id μ) ..
lemma cvs_self (X:StrongDual ℝ E):cvs μ X X=Var[X; μ]:=
 covarianceBilinDual_self_eq_variance (memLp_id μ) ..
lemma map_normal (X:StrongDual ℝ E):
  μ.map X=gaussianReal (avg μ X) (cvs μ X X).toNNReal:=by
 rw [IsGaussian.map_eq_gaussianReal,avg_eq,cvs_self]
lemma exp_cg (X:StrongDual ℝ E) : ∫ x,exp (X x) ∂μ=exp (cg μ X):=by
 have h:HasLaw X (gaussianReal (avg μ X) (cvs μ X X).toNNReal) μ:=
  ⟨X.continuous.measurable.aemeasurable,map_normal μ X⟩
 simpa [mgf,cg,cvs_nonneg] using mgf_gaussianReal h 1
lemma integrable_exp (X:StrongDual ℝ E):Integrable (fun x => exp (X x)) μ:=by
 by_contra h
 simpa [exp_cg] using integral_undef h
def shift (μ:Measure E) (X:StrongDual ℝ E):=μ.tilted X
lemma map_shift (X Y:StrongDual ℝ E):
  (shift μ X).map Y =
   gaussianReal (avg μ Y+cvs μ X Y) (cvs μ Y Y).toNNReal:=by
 unfold shift
 let ν:=gaussianReal (avg μ Y+cvs μ X Y) (cvs μ Y Y).toNNReal
 change _=ν
 rw [← Measure.map_id (μ:=ν)]
 symm
 refine Measure.ext_of_complexMGF_eq (by fun_prop) Y.continuous.measurable.aemeasurable ?_
 suffices hh:mgf id ν=mgf Y (μ.tilted X) from
  funext fun z => eqOn_complexMGF_of_mgf hh (x:=z) (by simp [ν,integrableExpSet_id_gaussianReal])
 unfold ν
 rw [mgf_id_gaussianReal]
 funext t
 symm
 rw [mgf,integral_tilted,exp_cg]
 simp_rw [smul_eq_mul,div_mul_eq_mul_div, ← exp_add]
 rw [integral_div]
 change (∫ x,exp ((X+t•Y) x) ∂μ)/_=_
 rw [exp_cg, ← exp_sub,cg_add]
 simp [cg]
 ring
instance (X:StrongDual ℝ E):IsGaussian (shift μ X):=
 isGaussian_of_map_eq_gaussianReal fun Y => ⟨_,_,map_shift μ X Y⟩
lemma avg_shift (X Y:StrongDual ℝ E):
  avg (shift μ X) Y=avg μ Y+cvs μ X Y:=
 (gaussianReal_ext_iff.mp ((map_normal _ _).symm.trans (map_shift μ X Y))).1
lemma cvs_shift (X Y Z:StrongDual ℝ E):
  cvs (shift μ X) Y Z=cvs μ Y Z:=by
 have sq (Z):cvs (shift μ X) Z Z=cvs μ Z Z:=by
  have:=(gaussianReal_ext_iff.mp ((map_normal _ _).symm.trans (map_shift μ X Z))).2
  simpa [cvs_nonneg] using congrArg (fun n:NNReal => (n:ℝ)) this
 have:=sq (Y+Z)
 simp only [map_add,add_apply,sq] at this
 rw [cvs_comm _ Z Y,cvs_comm _ Z Y] at this
 linarith
lemma integral_shift (X:StrongDual ℝ E) (f:E → ℝ):
  ∫ x,f x ∂(shift μ X) = ∫ x,exp (X x-cg μ X)*f x ∂μ:=by
 rw [shift,integral_tilted,exp_cg]
 simp_rw [smul_eq_mul, ← exp_sub]
lemma real_shift (X:StrongDual ℝ E) {A:Set E} (ha:MeasurableSet A):
  (shift μ X).real A = ∫ x in A,exp (X x-cg μ X) ∂μ:=by
 have h (x:E):exp (X x-cg μ X)*A.indicator (fun _ => 1) x =
   A.indicator (fun x => exp (X x-cg μ X)) x:=by
  by_cases hx:x∈A <;> simp [hx]
 simpa [h,integral_indicator ha] using
  integral_shift μ X (A.indicator (fun _ => 1))
lemma integrable_density (X:StrongDual ℝ E):
  Integrable (fun x => exp (X x-cg μ X)) μ:=by
 simp_rw [exp_sub]
 exact (integrable_exp μ X).div_const _
lemma real_shift_le (X:StrongDual ℝ E) {A} (ha:MeasurableSet A) {a:ℝ}
  (h : ∀ x∈A,X x-cg μ X≤a):
  (shift μ X).real A≤exp a*μ.real A:=by
 rw [real_shift μ X ha,mul_comm]
 rw [← smul_eq_mul, ← setIntegral_const]
 exact setIntegral_mono_on (integrable_density μ X).integrableOn
  (integrable_const _).integrableOn ha (fun x hx => exp_le_exp.mpr (h x hx))
lemma real_le_shift (X:StrongDual ℝ E) {A} (ha:MeasurableSet A) {a:ℝ}
  (h : ∀ x∈A,a≤X x-cg μ X):
  μ.real A≤exp (-a)*(shift μ X).real A:=by
 rw [real_shift μ X ha,exp_neg, ← div_eq_inv_mul,le_div_iff₀ (exp_pos _),
  ← smul_eq_mul, ← setIntegral_const]
 exact setIntegral_mono_on (integrable_const _).integrableOn
  (integrable_density μ X).integrableOn ha (fun x hx => exp_le_exp.mpr (h x hx))
lemma chernoff (X:StrongDual ℝ E) {A} (ha:MeasurableSet A) {a:ℝ}
  (h : ∀ x∈A,a≤X x-cg μ X):μ.real A≤exp (-a):=
 (real_le_shift μ X ha h).trans
  (mul_le_of_le_one_right (exp_pos _).le measureReal_le_one)
lemma ae_zero_of_sq (X:StrongDual ℝ E) (h:avg μ X=0)
  (hs:cvs μ X X≤0) : ∀ᵐ x ∂μ,X x=0:=by
 have hm:μ.map X=Measure.dirac 0:=by
  simp [map_normal,h,toNNReal_of_nonpos hs]
 have he : ∀ᵐ x ∂(μ.map X),x=0:=by simp [hm]
 exact ae_of_ae_map X.continuous.measurable.aemeasurable he
variable {F:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
 [BorelSpace F] [SecondCountableTopology F] [CompleteSpace F]
lemma avg_map (L:E →L[ℝ] F) (X:StrongDual ℝ F):
  avg (μ.map L) X=avg μ (X.comp L):=by
 rw [avg_eq,avg_eq,integral_map] <;> try fun_prop
 rfl
lemma cvs_map (L:E →L[ℝ] F) (X Y:StrongDual ℝ F):
  cvs (μ.map L) X Y=cvs μ (X.comp L) (Y.comp L):=by
 rw [cvs_eq,cvs_eq,covariance_map] <;> try fun_prop
 rfl
variable {ι:Type*}
def coord (i:ι):StrongDual ℝ (ι → ℝ):=ContinuousLinearMap.proj i
@[simp] lemma coord_apply (i:ι) (x:ι → ℝ):coord i x=x i:=rfl
abbrev listen (X:ι → StrongDual ℝ E):E →L[ℝ] (ι → ℝ):=
 ContinuousLinearMap.pi X
variable [Fintype ι]
lemma avg_listen (X:ι → StrongDual ℝ E) (i):
  avg (μ.map (listen X)) (coord i)=avg μ (X i):=avg_map ..
lemma cvs_listen (X:ι → StrongDual ℝ E) (i j):
  cvs (μ.map (listen X)) (coord i) (coord j)=cvs μ (X i) (X j):=cvs_map ..
lemma linear_coord (X:StrongDual ℝ (ι → ℝ)):
  ∃ a:ι → ℝ,X = ∑ i,a i•coord i:=by
 classical
 refine ⟨fun i => X (Pi.single i 1), ?_⟩
 refine ContinuousLinearMap.ext fun x => ?_
 have e:x = ∑ i,x i•Pi.single i (1:ℝ):=by
  ext
  simp [Pi.single_apply]
 nth_rw 1 [e]
 simp [mul_comm]
lemma gaussian_ext_coord {P Q:Measure (ι → ℝ)} [IsGaussian P] [IsGaussian Q]
  (hm : ∀ i,avg P (coord i)=avg Q (coord i))
  (hc : ∀ i j,cvs P (coord i) (coord j)=cvs Q (coord i) (coord j)):P=Q:=by
 apply IsGaussian.ext_covarianceBilinDual
 · exact funext hm
 · change cvs P=cvs Q
   refine ContinuousLinearMap.ext fun X => ContinuousLinearMap.ext fun Y => ?_
   obtain ⟨a,rfl⟩:=linear_coord X
   obtain ⟨b,rfl⟩:=linear_coord Y
   simp [hc]
lemma map_listen_eq (ν:Measure F) [IsGaussian ν]
  {X:ι → StrongDual ℝ E} {Y:ι → StrongDual ℝ F}
  (hm : ∀ i,avg μ (X i)=avg ν (Y i))
  (hc : ∀ i j,cvs μ (X i) (X j)=cvs ν (Y i) (Y j)):
  μ.map (listen X)=ν.map (listen Y):=
 gaussian_ext_coord (by simpa only [avg_listen]) (by simpa only [cvs_listen])
structure Share (P Q:Measure (ι → ℝ)) (S:Set ι):Prop where
 mean : ∀ i∈S,avg P (coord i)=avg Q (coord i)
 cov : ∀ i∈S, ∀ j∈S,cvs P (coord i) (coord j)=cvs Q (coord i) (coord j)
namespace Share
variable {P Q:Measure (ι → ℝ)} [IsGaussian P] [IsGaussian Q] {S:Set ι}
private def mask (S:Set ι):(ι → ℝ) →L[ℝ] (ι → ℝ):=
 open scoped Classical in listen fun i => if i∈S then coord i else 0
private lemma mask_eq {i} (hi:i∈S) (x:ι → ℝ):mask S x i=x i:=by
 simp [mask,listen,hi]
private lemma agree (h:Share P Q S):P.map (mask S)=Q.map (mask S):=by
 unfold mask
 apply map_listen_eq
 · intro i; split
   · exact h.mean _ (by assumption)
   · simp
 · intro i j
   split
   · split
     · exact h.cov _ (by assumption) _ (by assumption)
     · simp
   · simp
lemma measure_eq (h:Share P Q S) {A} (ha:MeasurableSet A)
  (dep:DependsOn (· ∈ A) S):P A=Q A:=by
 have eq:mask S ⁻¹' A=A:=
  Set.ext fun x => Iff.of_eq (dep (fun _ hi => mask_eq hi x))
 simpa [Measure.map_apply (mask S).continuous.measurable ha,eq]
  using congrArg (fun m:Measure _ => m A) h.agree
lemma cvs_eq (h:Share P Q S) {X Y:StrongDual ℝ (ι → ℝ)}
  (hx:DependsOn X S) (hy:DependsOn Y S):cvs P X Y=cvs Q X Y:=by
 have ex:X.comp (mask S)=X:=
  ContinuousLinearMap.ext fun x => hx fun _ hi => mask_eq hi x
 have ey:Y.comp (mask S)=Y:=
  ContinuousLinearMap.ext fun x => hy fun _ hi => mask_eq hi x
 simpa [cvs_map,ex,ey] using congrArg (fun m => cvs m X Y) h.agree
lemma tilted (h:Share P Q S) {X Y:StrongDual ℝ (ι → ℝ)}
  (ht : ∀ i∈S,cvs P X (coord i)=cvs Q Y (coord i)):
  Share (shift P X) (shift Q Y) S where
 mean i hi:=by rw [avg_shift,avg_shift,h.mean i hi,ht i hi]
 cov i hi j hj:=by rw [cvs_shift,cvs_shift,h.cov i hi j hj]
end Share
lemma real_listen_prod {κ:ι → Type*} [∀ i,Finite (κ i)]
  {X : ∀ i,κ i → StrongDual ℝ E}
  (h : ∀ i j,i≠j → ∀ a b,cvs μ (X i a) (X j b)=0)
  {A : ∀ i,Set (κ i → ℝ)} (ha : ∀ i,MeasurableSet (A i)):
  μ.real (⋂ i,listen (X i) ⁻¹' A i) =
  ∏ i,μ.real (listen (X i) ⁻¹' A i):=by
 have hind:iIndepFun (fun i => ⇑(listen (X i))) μ:=by
  refine HasGaussianLaw.iIndepFun_of_covariance_eval
   (X:=fun i a => X i a) ?_ ?_
  · change HasGaussianLaw (ContinuousLinearMap.pi (fun i => listen (X i))) μ
    exact IsGaussian.hasGaussianLaw_id.map_of_measurable
     (ContinuousLinearMap.pi (fun i => listen (X i))) (ContinuousLinearMap.continuous _).measurable
  · intro i j hij a b
    rw [← cvs_eq,h i j hij]
 have:=congrArg ENNReal.toReal (hind.measure_inter_preimage_eq_mul Finset.univ
  (fun i _ => ha i))
 simpa [Measure.real,ENNReal.toReal_prod] using this
lemma real_listen_and_prod {κ:ι → Type} [∀ i,Finite (κ i)] {κ₀:Type} [Finite κ₀]
  {X : ∀ i,κ i → StrongDual ℝ E} {Y:κ₀ → StrongDual ℝ E}
  (h : ∀ i j,i≠j → ∀ a b,cvs μ (X i a) (X j b)=0)
  (h₀ : ∀ a i b,cvs μ (Y a) (X i b)=0)
  {A : ∀ i,Set (κ i → ℝ)} {B} (ha : ∀ i,MeasurableSet (A i)) (hb:MeasurableSet B):
  μ.real ((listen Y ⁻¹' B) ∩ ⋂ i,listen (X i) ⁻¹' A i) =
  μ.real (listen Y ⁻¹' B) * ∏ i,μ.real (listen (X i) ⁻¹' A i):=by
 let J:Option ι → Type:=Option.rec (motive:=fun _ => Type) κ₀ κ
 let fin : ∀ o,Finite (J o):=by intro o; cases o <;> simp [J] <;> infer_instance
 let z : ∀ o,J o → StrongDual ℝ E:=Option.rec Y X
 let C : ∀ o,Set (J o → ℝ):=Option.rec B A
 have he : ∀ i j,i≠j → ∀ a b,cvs μ (z i a) (z j b)=0:=by
  intro i j e a b
  cases i <;> cases j
  · contradiction
  · exact h₀ a _ b
  · rw [cvs_comm]
    exact h₀ b _ a
  · exact h _ _ (fun he => e (congrArg some he)) a b
 have hm (i:Option ι) : @MeasurableSet _ MeasurableSpace.pi (C i):=by
  cases i
  · exact hb
  · exact ha _
 have := @real_listen_prod _ _ _ _ μ _ _ _ _ _ _ J fin z he C hm
 rw [iInter_option,Fintype.prod_option] at this
 exact this
end BSD.H.Restrict.Prob
end CurveBSD
end
end
