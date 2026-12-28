import Conjectures.Goldbach.Bsd386Dispersion.Volume014
import Conjectures.Goldbach.Bsd386Dispersion.Volume016
import Conjectures.Goldbach.Bsd386Dispersion.Volume018
import Conjectures.Goldbach.Bsd386Dispersion.Volume019
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.Monoid.Defs
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Order.Extension.Well
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.GroupTheory.QuotientGroup.Basic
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
def place (c:ι → Base) (P:Page) (i:ι) (d:Plane):Point:=
 P.place (d+Base.plane (c i))
def off (c:ι → Base) (P:Page) (d:Plane) (i:ι):Point:=
 place c P i d
lemma place_iso (c:ι → Base) (P:Page) (i:ι):Isometry (place c P i):=
 P.isometry.comp (isometry_add_right _)
@[simp] lemma place_zero (c:ι → Base) (P:Page) (i):
  place c P i 0=locs c i:=by simp [place,Base.plane]
@[simp] lemma off_zero (c:ι → Base) (P:Page):
  off c P 0=locs c:=funext (place_zero _ _)
lemma place_as_map (c:ι → Base) (P:Page) (i d):
  place c P i d=Space.map (· + c i) (P.place d):=
 P.place_add_ofBase _ _
abbrev freq (z:Zoom ι) (i:ι):Measure Plane:=nu (z.t i)
lemma ae_freq (z:Zoom ι) (i):ae (freq z i)=ae volume:=ae_nu (tpos _)
structure Cost (z:Zoom ι) (f:ι → Plane → ℝ) (d:ℝ):Prop where
 integrable : ∀ᶠ i in z.ul,Integrable (f i) (freq z i)
 nonneg : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume,0≤f i q
 tendsto:Tendsto (fun i => ∫ q,f i q ∂freq z i) z.ul (𝓝 d)
lemma Cost.zero:Cost z (fun _ _ => 0) 0:=
 ⟨by simp,by simp,by simp⟩
lemma Cost.add {f g:ι → Plane → ℝ} {a b}
  (h:Cost z f a) (k:Cost z g b):Cost z (fun i q => f i q+g i q) (a+b):=by
 have both:=h.integrable.and k.integrable
 constructor
 · exact both.mono fun _ p => p.1.add p.2
 · filter_upwards [h.nonneg,k.nonneg] with _ u v
   filter_upwards [u,v] with _ u v using add_nonneg u v
 · apply (h.tendsto.add k.tendsto).congr'
   filter_upwards [both] with _ p using (integral_add p.1 p.2).symm
lemma Cost.fixed {f:Plane → ℝ} (h:Integrable f Lam)
  (k : ∀ᵐ q ∂volume,0≤f q):Cost z (fun _ => f) (∫ q,f q ∂Lam):=
 ⟨.of_forall fun _ => integrable_nu _ h, .of_forall fun _ => k,
  (tendsto_nu h).comp z.grow⟩
section Span
variable {L:Type} {s t:Tape K L} {f:Plane → Point}
 {x:Vec K L} {a b:ℝ} {q:Plane}
lemma in_span (d:Pair Plane) (mem:(x,d.mapX f)∈s) (le:a≤d.eval q):
  x∈Bose.span s f q a:=
 AddSubgroup.subset_closure ⟨d,mem,le⟩
lemma span_le (h:s⊆t) (l:b≤a):
  Bose.span s f q a≤Bose.span t f q b:=by
 apply (AddSubgroup.closure_le _).mpr
 rintro x ⟨d,m,e⟩
 exact in_span d (h m) (l.trans e)
lemma span_lower (l:b≤a):Bose.span s f q a≤Bose.span s f q b:=
 span_le (List.Subset.refl _) l
end Span
def Read (w:World v) (c:ι → Base) (P:Page) (S:Set Plane) (x:Run v)
  (f:Plane → ℝ):Prop:=
 ∃ s:World v,Free w s ∧ ∃ e,Cost z e 0 ∧
  ∀ᶠ i in z.ul, ∀ᵐ q ∂volume,q∈S →
   x i∈Bose.span (s.t i) (place c P i) q (f q-e i q)
variable {c c':ι → Base} {P:Page}
 {S T R:Set Plane} {f g k:Plane → ℝ} {b:ℝ} {d:Plane}
namespace Read
lemma mono (h:Read w c P S x f) (l:w≤r):Read r c P S x f:=by
 rcases h with ⟨s,hs,m⟩
 exact ⟨s,hs.mono l,m⟩
lemma of_free {s:World v} (h:Free w s)
  (k : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume,q∈S →
   x i∈Bose.span (s.t i) (place c P i) q (f q)):
  Read w c P S x f:=
 ⟨s,h,_,Cost.zero,by simpa⟩
lemma zero:Read w c P S 0 f:=
 of_free (.self w) (by simp)
lemma lower (h:Read w c P S x f)
  (l : ∀ᵐ q ∂volume,q∈T → q∈S∧g q≤f q):
  Read w c P T x g:=by
 rcases h with ⟨s,hs,e,he,h⟩
 refine ⟨s,hs,e,he,?_⟩
 filter_upwards [h] with i hi
 filter_upwards [hi,l] with q h l m
 exact span_lower (sub_le_sub (l m).2 le_rfl) (h (l m).1)
lemma restrict (h:Read w c P S x f) (l:T⊆S):
  Read w c P T x f:=
 h.lower (.of_forall fun _ m => ⟨l m,le_rfl⟩)
lemma weaken (h:Read w c P S x f) (l : ∀ q∈S,g q≤f q):
  Read w c P S x g:=
 h.lower (.of_forall fun _ m => ⟨m,l _ m⟩)
lemma null (l : ∀ᵐ q ∂volume,q∉S):Read w c P S x f:=
 of_free (.self w) (.of_forall fun _ => l.mono fun _ n m => (n m).elim)
lemma neg (h:Read w c P S x f):Read w c P S (-x) f:=by
 rcases h with ⟨s,hs,e,he,h⟩
 exact ⟨s,hs,e,he,h.mono fun _ hi => hi.mono fun _ h m => neg_mem (h m)⟩
private lemma joint (h:Read w c P S x f) (k:Read w c P T y g):
  ∃ s:World v,Free w s ∧ ∃ e,Cost z e 0 ∧
   ∀ᶠ i in z.ul, ∀ᵐ q ∂volume,
    (q∈S → x i∈Bose.span (s.t i) (place c P i) q (f q-e i q)) ∧
    (q∈T → y i∈Bose.span (s.t i) (place c P i) q (g q-e i q)):=by
 rcases h with ⟨s,hs,a,ha,h⟩
 rcases k with ⟨t,ht,b,hb,k⟩
 refine ⟨s ++ t,hs.append ht,fun i q => a i q+b i q,by simpa using ha.add hb,?_⟩
 filter_upwards [h,k,ha.nonneg,hb.nonneg] with i h k a b
 filter_upwards [h,k,a,b] with _ h k a b
 exact ⟨fun m => span_le (fun _ => List.mem_append_left _) (by linarith) (h m),
  fun m => span_le (fun _ => List.mem_append_right _) (by linarith) (k m)⟩
lemma add (h:Read w c P S x f) (l:Read w c P S y f):
  Read w c P S (x+y) f:=by
 obtain ⟨s,hs,e,he,m⟩:=h.joint l
 exact ⟨s,hs,e,he,m.mono fun _ hi => hi.mono fun _ p m => add_mem (p.1 m) (p.2 m)⟩
lemma sub (h:Read w c P S x f) (l:Read w c P S y f):
  Read w c P S (x-y) f:=by rw [sub_eq_add_neg]; exact h.add l.neg
lemma glue (h:Read w c P S x f) (l:Read w c P T x g)
  (cover : ∀ᵐ q ∂volume,q∈R → (q∈S∧k q≤f q)∨(q∈T∧k q≤g q)):
  Read w c P R x k:=by
 obtain ⟨s,hs,e,he,m⟩:=h.joint l
 refine ⟨s,hs,e,he,?_⟩
 filter_upwards [m] with i hi
 filter_upwards [hi,cover] with q p cv m
 rcases cv m with a|a
 · exact span_lower (sub_le_sub a.2 le_rfl) (p.1 a.1)
 · exact span_lower (sub_le_sub a.2 le_rfl) (p.2 a.1)
lemma cover (h:Read w c P S x f) (l:Read w c P T x f)
  (cv : ∀ q∈R,q∈S∪T):Read w c P R x f:=
 h.glue l (.of_forall fun q m => (cv q m).imp (fun s => ⟨s,le_rfl⟩) (fun t => ⟨t,le_rfl⟩))
lemma total (h:Read w c P S x f) (l:Read w c P Sᶜ x f):
  Read w c P Set.univ x f:=
 h.cover l (by simp)
lemma shift {d:Base} (h:Read w c P S x f)
  (eq : ∀ᶠ i in z.ul,c' i=c i+d) (le : ∀ q∈S,g q+⟪Base.plane d,q⟫≤f q):
  Read w c' P S x g:=by
 rcases h with ⟨s,hs,e,he,h⟩
 refine ⟨s,hs,e,he,?_⟩
 filter_upwards [h,eq] with i hi eq
 filter_upwards [hi] with q h m
 refine SetLike.le_def.mp ?_ (h m)
 apply AddSubgroup.closure_mono
 rintro y ⟨a,mem,l⟩
 refine ⟨(a.1-Base.plane d,a.2),?_,?_⟩
 · change (_,P.place (_+_),_)∈_
   rw [eq,map_add,show a.1-Base.plane d+(Base.plane (c i)+Base.plane d) =
    a.1+Base.plane (c i) by abel]
   exact mem
 · simp only [Pair.eval,inner_sub_left] at l ⊢
   linarith [le q m]
end Read
lemma Cheap.read_var {d:ι → Plane} (h:Cheap w (fun i => place c P i (d i)) b x)
  (l : ∀ᶠ i in z.ul, ∀ q∈S,f q≤b+⟪d i,q⟫):
  Read w c P S x f:=by
 refine Read.of_free h ?_
 filter_upwards [l] with i hi
 refine .of_forall fun q m => in_span (d i,b) (List.mem_singleton_self _) ?_
 simpa only [Pair.eval,add_comm b] using hi q m
lemma Cheap.read (h:Cheap w (off c P d) b x):
  Read w c P S x (fun q => b+⟪d,q⟫):=
 Cheap.read_var (d:=fun _ => d) h (.of_forall fun _ _ _ => le_rfl)
lemma Cheap.flat (h:Cheap w (locs c) b x):
  Read w c P S x (fun _ => b):=by
 rw [← off_zero c P] at h
 simpa using (h.read (S:=S))
namespace Read
lemma spend (h:Read w c P Set.univ x f)
  {m:ι → Plane → ℝ} (hg:Integrable g Lam)
  (ng : ∀ᵐ q ∂volume,0≤g q)
  (bound : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume,m i q-g q≤f q):
  ∃ s:World v,Free w s ∧ ∃ e,Cost z e (∫ q,g q ∂Lam) ∧
   ∀ᶠ i in z.ul, ∀ᵐ q ∂freq z i,0≤e i q ∧
    x i∈Bose.span ((s ++ w).t i) (place c P i) q (m i q-e i q):=by
 rcases h with ⟨s,hs,e,he,h⟩
 have tot:=he.add (Cost.fixed hg ng)
 rw [zero_add] at tot
 refine ⟨s,hs,_,tot,?_⟩
 filter_upwards [h,tot.nonneg,bound] with i h n l
 rw [ae_freq]
 filter_upwards [h,n,l] with q h n l
 exact ⟨n,span_le (fun _ => List.mem_append_left _) (by linarith) (h trivial)⟩
lemma toll (h:Read w c P Set.univ x f) (hg:Integrable g Lam)
  (ng : ∀ᵐ q ∂volume,0≤g q)
  (bound : ∀ᵐ q ∂volume,b+⟪d,q⟫-g q≤f q):
  Toll w (tap x fun i => (off c P d i,b)) 0 (∫ q,g q ∂Lam):=by
 let a:Pair Plane:=(d,b)
 have l : ∀ᶠ i in z.ul, ∀ᵐ q ∂volume,a.eval q-g q≤f q:=
  .of_forall fun _ => by simpa [a,Pair.eval,add_comm b] using bound
 obtain ⟨s,hs,e,he,u⟩:=h.spend hg ng (m:=fun _ => a.eval) l
 refine Toll.drop ?_ hs.toll
 apply Cap.of_limit he.tendsto
 filter_upwards [u,he.integrable,v.ok] with i u inte ok
 rw [Pi.zero_apply,zero_add]
 exact Bose.price_read ok.realizes (tpos (z.t i)) (place_iso c P i) (v.s i).bg loc (a:=a) inte u
lemma flat_toll (h:Read w c P Set.univ x (fun q => b-g q))
  (hg:Integrable g Lam) (ng : ∀ᵐ q ∂volume,0≤g q):
  Toll w (tap x fun i => (locs c i,b)) 0 (∫ q,g q ∂Lam):=by
 rw [← off_zero c P]
 exact h.toll hg ng (by simp)
lemma cheap (h:Read w c P Set.univ x (fun q => b+⟪d,q⟫)):
  Cheap w (off c P d) b x:=by
 intro _ l
 simpa using (h.mono l).toll (d:=d) (b:=b)
  (integrable_zero _ _ _) (by simp) (by simp)
lemma cheap_flat (h:Read w c P Set.univ x (fun _ => b)):
  Cheap w (locs c) b x:=by
 rw [← off_zero c P]
 exact cheap (by simpa)
end Read
namespace Shot
def value (σ:Shot K) (t:Temp) (s:Tape K σ.L):EReal:=
 (σ.bg*Bose.fac t loc s).price σ.p
variable {σ:Shot K} {t:Temp} {s m:Tape K σ.L}
lemma value_mono (h:s⊆m):σ.value t s≤σ.value t m:=
 Bose.price_mono _ _ _ _ h
lemma batch (h : ∀ a∈m, ∀ r,s⊆r → σ.value t (a :: r)≤σ.value t r):
  σ.value t (m ++ s)≤σ.value t s:=by
 induction m with
 | nil => exact le_rfl
 | cons a m ih =>
   exact (h a List.mem_cons_self _ (List.subset_append_right m s)).trans
    (ih fun _ b => h _ (.tail _ b))
lemma value_smul (ok:LocalTF t σ.p) {p:Point} {a b:ℝ} {x:Vec K σ.L} {r:K}
  (mem:(x,p,b)∈s) (h:Deep a r):
  σ.value t ((r•x,p,a+b) :: s)≤σ.value t s:=by
 have sc:r•x=Signal.C (fun _ => r)*x:=by
  rw [Algebra.smul_def]
  congr 1
 rw [sc]
 let u:Tape K σ.L:=(Signal.C (fun _ => r),p,a) :: s
 refine le_trans (b:=σ.value t ((Signal.C (fun _ => r)*x,p,a+b) :: u)) (value_mono ?_) ?_
 · exact List.cons_subset_cons _ (List.subset_cons_of_subset _ (List.Subset.refl s))
 · refine le_of_eq (Eq.trans (b:=σ.value t u) ?_ ?_)
   · exact Bose.price_mul _ _ _ _ List.mem_cons_self (.tail _ mem)
   · exact Bose.price_held _ _ _ _ (fun _ _ _ => rfl) (fun _ => (temp_iff ok).mpr h)
end Shot
lemma Read.smul {r:K} {a:ℝ} (h:Read w c P S x f) (d:Deep a r):
  Read w c P S (r•x) (fun q => a+f q):=by
 rcases h with ⟨s,hs,e,he,h⟩
 let m:World v:=
  ⟨fun i => (s.t i).map fun u => (r•u.1,u.2.1,a+u.2.2)⟩
 refine ⟨m,?_,e,he,?_⟩
 · apply Free.import_taps hs
   intro _ _ l
   apply Cap.of_le
   filter_upwards [World.le.mp l,v.ok] with i l ok
   refine Shot.batch (σ:=v.s i) ?_
   intro u mem t incl
   obtain ⟨y,my,rfl⟩:=List.mem_map.mp mem
   exact Shot.value_smul ok (incl (l my)) d
 · filter_upwards [h] with i hi
   filter_upwards [hi] with q h z
   rw [Pi.smul_apply]
   refine AddSubgroup.closure_induction (p:=fun y _ => r•y ∈
    Bose.span (m.t i) (place c P i) q (a+f q-e i q)) ?_ ?_ ?_ ?_ (h z)
   · rintro y ⟨d,m,l⟩
     apply in_span (d.1,a+d.2) (List.mem_map.mpr ⟨_,m,rfl⟩)
     simp only [Pair.eval] at *
     linarith
   · rw [smul_zero]; exact zero_mem _
   · intros; rw [smul_add]; exact add_mem ‹_› ‹_›
   · intros; rw [smul_neg]; exact neg_mem ‹_›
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
def Gone (w:World v) (c:ι → Base) (P:Page) (d:Plane)
  (S:Set Plane) (x:Run v):Prop:=
 ∀ b:ℝ,Read w c P S x (fun q => b+⟪d,q⟫)
structure Patch (w:World v) (c:ι → Base) (P:Page) (d:Plane)
  (U:Cell) (x y:Run v):Prop where
 inside:Gone w c P d U (x-y)
 outside:Gone w c P d (U:Set Plane)ᶜ y
abbrev Part (w:World v) (c:ι → Base) (P:Page):=
 Patch w c P 0
def Piece (w:World v) (c:ι → Base) (P:Page) (U:Cell)
  (x y:Run v):Prop:=
 ∀ d,Patch w c P d U x y
variable {c c':ι → Base} {P:Page}
 {S T R:Set Plane} {d:Plane} {a b:ℝ}
 {U V:Cell} {x' y':Run v}
namespace Gone
lemma mono (h:Gone w c P d S x) (l:w≤r):Gone r c P d S x:=
 fun _ => (h _).mono l
lemma restrict (h:Gone w c P d S x) (l:T⊆S):Gone w c P d T x:=
 fun _ => (h _).restrict l
lemma zero:Gone w c P d S 0:=fun _ => .zero
lemma neg (h:Gone w c P d S x):Gone w c P d S (-x):=
 fun _ => (h _).neg
lemma add (h:Gone w c P d S x) (k:Gone w c P d S y):
  Gone w c P d S (x+y):=
 fun _ => (h _).add (k _)
lemma sub (h:Gone w c P d S x) (k:Gone w c P d S y):
  Gone w c P d S (x-y):=
 fun _ => (h _).sub (k _)
lemma sum {J:Type*} {s:Finset J} {x:J → Run v}
  (h : ∀ j∈s,Gone w c P d S (x j)):
  Gone w c P d S (∑ j∈s,x j):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty]; exact zero
 | @insert _ _ hj ih =>
   rw [Finset.sum_insert hj]
   simp only [Finset.mem_insert,forall_eq_or_imp] at h
   exact h.1.add (ih h.2)
lemma smul (h:Gone w c P d S x) (r:K):
  Gone w c P d S (r•x):=by
 intro b
 obtain ⟨a,l⟩:=Deep.exists_deep r
 exact ((h (b-a)).smul l).weaken (by intros; linarith)
lemma ae (h:Gone w c P d S x) (cv : ∀ᵐ q ∂volume,q∈R → q∈S):
  Gone w c P d R x:=
 fun _ => (h _).lower (cv.mono fun _ h m => ⟨h m,le_rfl⟩)
lemma empty:Gone w c P d ∅ x:=
 fun _ => Read.null (by simp)
lemma cover (h:Gone w c P d S x) (k:Gone w c P d T x)
  (cv : ∀ q∈R,q∈S∪T):Gone w c P d R x:=
 fun _ => (h _).cover (k _) cv
lemma cover_finset {J:Type*} (s:Finset J) (U:J → Set Plane)
  (cv : ∀ᵐ q ∂volume,q∈S → ∃ i∈s,q∈U i)
  (h : ∀ i∈s,Gone w c P d (U i) x):
  Gone w c P d S x:=by
 classical
 suffices Gone w c P d (⋃ i∈s,U i) x from this.ae (by simpa)
 clear cv
 induction s using Finset.induction_on with
 | empty => simpa using (empty (w:=w) (c:=c) (P:=P) (d:=d) (x:=x))
 | @insert _ _ hj ih =>
   simp only [Finset.mem_insert,forall_eq_or_imp] at h
   exact h.1.cover (ih h.2) (by simp)
lemma shift {e:Base} (h:Gone w c P (d+Base.plane e) S x)
  (eq : ∀ᶠ i in z.ul,c' i=c i+e):Gone w c' P d S x:=
 fun b => (h b).shift eq (by simp [inner_add_left,add_assoc])
lemma flat (h:Gone w c P 0 S x) (a:ℝ):Read w c P S x (fun _ => a):=by
 simpa using h a
end Gone
lemma Like.gone (h:Like w c x y) (P:Page) (S:Set Plane):
  Gone w c P 0 S (x-y):=by
 intro b
 simp only [inner_zero_left,add_zero]
 obtain ⟨_,l⟩:=exists_gt b
 exact (h _ b l).flat
namespace Patch
lemma mono (h:Patch w c P d U x y) (l:w≤r):
  Patch r c P d U x y:=
 ⟨h.inside.mono l,h.outside.mono l⟩
lemma sub (h:Patch w c P d U x y) (k:Patch w c P d U x' y'):
  Patch w c P d U (x-x') (y-y'):=
 ⟨by rw [sub_sub_sub_comm]; exact h.inside.sub k.inside,h.outside.sub k.outside⟩
lemma add (h:Patch w c P d U x y) (k:Patch w c P d U x' y'):
  Patch w c P d U (x+x') (y+y'):=
 ⟨by rw [add_sub_add_comm]; exact h.inside.add k.inside,h.outside.add k.outside⟩
lemma smul (h:Patch w c P d U x y) (r:K):
  Patch w c P d U (r•x) (r•y):=
 ⟨by rw [← smul_sub]; exact h.inside.smul r,h.outside.smul r⟩
lemma top:Patch w c P d ⊤ x x:=
 ⟨by rw [sub_self]; exact .zero,
  by rw [Cell.coe_top,Set.compl_univ]; exact .empty⟩
lemma inf (h:Patch w c P d U x y) (k:Patch w c P d V y y'):
  Patch w c P d (U⊓V) x y':=by
 constructor
 · rw [Cell.coe_inf,show x-y'=x-y+(y-y') by abel]
   exact (h.inside.restrict Set.inter_subset_left).add
    (k.inside.restrict Set.inter_subset_right)
 · have g:Gone w c P d ((U:Set Plane)ᶜ∩V) y':=by
    rw [show y'=y-(y-y') by abel]
    exact (h.outside.restrict Set.inter_subset_left).sub
     (k.inside.restrict Set.inter_subset_right)
   refine g.cover k.outside ?_
   intro q n
   rw [Cell.coe_inf] at n
   by_cases m:q∈V
   · exact Or.inl ⟨fun u => n ⟨u,m⟩,m⟩
   · exact Or.inr m
lemma tiling {J:Type*} {s:Finset J} {V:J → Cell} {y:J → Run v}
  (t:Tiling U s V) (h : ∀ j∈s,Patch w c P d (V j) x (y j)):
  Patch w c P d U x (∑ j∈s,y j):=by
 classical
 constructor
 · refine Gone.cover_finset s (fun j => V j) t.cover ?_
   intro i mi
   rw [← Finset.add_sum_erase _ y mi,← sub_sub]
   refine (h i mi).inside.sub (Gone.sum fun j m => ?_)
   obtain ⟨e,mj⟩:=Finset.mem_erase.mp m
   exact (h j mj).outside.restrict fun _ u v =>
    Cell.disjoint_iff.mp (t.disjoint mj mi e) v u
 · exact Gone.sum fun j m => (h j m).outside.restrict fun _ n v => n (t.le m v)
lemma opp (h:Patch w c P d U x y) (cv : ∀ᵐ q ∂volume,q∈V ↔ q∉U):
  Patch w c P d V x (x-y):=by
 constructor
 · rw [sub_sub_cancel]
   exact h.outside.ae (cv.mono fun _ e => e.mp)
 · exact h.inside.ae (cv.mono fun _ e m => by_contra fun n => m (e.mpr n))
lemma opp_cut {e:Plane} (h:Patch w c P d (.cut e b) x y) (l:b≠0):
  Patch w c P d (.cut (-e) (-b)) x (x-y):=by
 apply h.opp
 filter_upwards [Cell.ae_cut e l] with _ h
 rw [Cell.mem_cut (neg_ne_zero.mpr l),Cell.mem_cut l,inner_neg_left,neg_lt_neg_iff,
  not_lt,le_iff_lt_or_eq]
 exact (or_iff_left h.symm).symm
lemma read {f:Plane → ℝ} (h:Part w c P U x y)
  (hx:Read w c P U x f) (l : ∀ q,f q≤a):
  Read w c P Set.univ y f:=by
 have inU:Read w c P U y f:=by
  rw [show y=x-(x-y) by abel]
  exact hx.sub ((h.inside.flat a).weaken fun q _ => l q)
 exact inU.total ((h.outside.flat a).weaken fun q _ => l q)
lemma of_read (h:Part w c P U x y) (hx:Read w c P U x (fun _ => b)):
  Cheap w (locs c) b y:=
 (h.read hx (fun _ => le_rfl)).cheap_flat
lemma to_read (h:Part w c P U x y) (hy:Cheap w (locs c) b y):
  Read w c P U x (fun _ => b):=by
 simpa using (h.inside.flat b).add hy.flat
lemma val (h:Part w c P U x y) (hx:Val w c b x):Val w c b y:=
 fun _ l => h.of_read (hx _ l).flat
lemma bounded (h:Part w c P U x y) (hx:Bounded w c x):Bounded w c y:=by
 obtain ⟨_,v⟩:=hx
 exact (h.val v).bounded
lemma like (h:Part w c P U x y) (k:Part w c P U x' y')
  (l:Like w c x x'):Like w c y y':=
 fun b => (h.sub k).val (l b)
lemma congr (h:Part w c P U x y)
  (lx:Like w c x x') (ly:Like w c y y'):Part w c P U x' y':=by
 constructor
 · rw [show x'-y'=x-y-(x-x')+(y-y') by abel]
   exact (h.inside.sub (lx.gone _ _)).add (ly.gone _ _)
 · rw [show y'=y-(y-y') by abel]
   exact h.outside.sub (ly.gone _ _)
end Patch
namespace Piece
lemma part (h:Piece w c P U x y):Part w c P U x y:=h 0
lemma mono (h:Piece w c P U x y) (l:w≤r):Piece r c P U x y:=
 fun d => (h d).mono l
lemma top:Piece w c P ⊤ x x:=fun _ => .top
lemma inf (h:Piece w c P U x y) (k:Piece w c P V y y'):
  Piece w c P (U⊓V) x y':=
 fun d => (h d).inf (k d)
lemma opp_cut (h:Piece w c P (.cut d b) x y) (l:b≠0):
  Piece w c P (.cut (-d) (-b)) x (x-y):=
 fun e => (h e).opp_cut l
lemma shift {e:Base} (h:Piece w c P U x y) (eq : ∀ᶠ i in z.ul,c' i=c i+e):
  Piece w c' P U x y:=
 fun _ => ⟨(h _).inside.shift eq,(h _).outside.shift eq⟩
lemma off (h:Piece w c P U x y)
  (hy:Cheap w (locs c) a y) (l : ∀ q∈U,b+⟪d,q⟫≤a):
  Cheap w (off c P d) b y:=
 ((hy.flat.weaken l).total ((h d).outside b)).cheap
end Piece
def Weight (w:World v) (c:ι → Base) (P:Page) (d:Plane) (h:ℝ)
  (x:Run v):Prop:=
 ∃ a, ∀ n:ℝ,0≤n → Cheap w (off c P (n•d)) (a-n*h) x
variable {h h':ℝ}
lemma Piece.weight (p:Piece w c P U x y) (by':Bounded w c y)
  (l : ∀ q∈U,⟪d,q⟫≤h):
  Weight w c P d h y:=by
 obtain ⟨a,ch⟩:=by'.cheap
 refine ⟨a,fun n hn => p.off ch fun q m => ?_⟩
 rw [real_inner_smul_left]
 linarith [mul_le_mul_of_nonneg_left (l q m) hn]
namespace Weight
lemma mono (wx:Weight w c P d h x) (l:h≤h'):Weight w c P d h' x:=by
 obtain ⟨a,g⟩:=wx
 exact ⟨a,fun n hn => (g n hn).lower (sub_le_sub le_rfl (by gcongr))⟩
lemma zero:Weight w c P d h 0:=⟨0,fun _ _ => .zero⟩
lemma scalar (k:K):Weight w c P d 0 (algebraMap K (Run v) k):=
 ⟨-Real.log ‖k‖,fun _ _ => Cheap.scalar ((Deep.of_log k).mono (by simp))⟩
lemma one:Weight w c P d 0 1:=by rw [← map_one (algebraMap K (Run v))]; exact scalar _
lemma add (wx:Weight w c P d h x) (wy:Weight w c P d h y):
  Weight w c P d h (x+y):=by
 obtain ⟨a,g⟩:=wx
 obtain ⟨b,k⟩:=wy
 exact ⟨min a b,fun n hn =>
  ((g n hn).lower (sub_le_sub (min_le_left ..) le_rfl)).add
   ((k n hn).lower (sub_le_sub (min_le_right ..) le_rfl))⟩
lemma mul (wx:Weight w c P d h x) (wy:Weight w c P d h' y):
  Weight w c P d (h+h') (x*y):=by
 obtain ⟨a,g⟩:=wx
 obtain ⟨b,k⟩:=wy
 exact ⟨a+b,fun n hn => ((g n hn).mul (k n hn)).lower (by linarith)⟩
lemma prod {J:Type*} {s:Finset J} {x:J → Run v} {h:J → ℝ}
  (hx : ∀ j∈s,Weight w c P d (h j) (x j)):
  Weight w c P d (∑ j∈s,h j) (∏ j∈s,x j):=by
 classical
 induction s using Finset.induction_on with
 | empty => rw [Finset.sum_empty,Finset.prod_empty]; exact one
 | @insert _ _ hj ih =>
   rw [Finset.sum_insert hj,Finset.prod_insert hj]
   simp only [Finset.mem_insert,forall_eq_or_imp] at hx
   exact hx.1.mul (ih hx.2)
lemma loss (wx:Weight w c P d h x) (eq:off c P d =ᶠ[z.ul] locs c')
  (vx:Val w c b x):Val w c' (b-h) x:=by
 intro r lr
 obtain ⟨a,g⟩:=wx
 obtain ⟨s,ls,sb⟩:=exists_between (show r+h<b by linarith)
 obtain ⟨n,hn,large⟩ : ∃ n:ℝ,1<n∧s-a≤n*(s-(r+h)):=by
  obtain ⟨n,g⟩:=exists_gt (max 1 ((s-a)/(s-(r+h))))
  exact ⟨_,(max_lt_iff.mp g).1,
   ((div_lt_iff₀ (by linarith)).mp (max_lt_iff.mp g).2).le⟩
 refine Cheap.change_pos (Read.cheap ?_) eq
 apply Read.glue ((vx s sb).flat (S:=Set.univ))
  ((g n (by linarith)).read (S:=Set.univ))
 simp only [Set.mem_univ,true_implies,true_and,real_inner_smul_left]
 refine .of_forall fun q => ?_
 by_cases l:r+⟪d,q⟫≤s
 · exact Or.inl l
 · right
   nlinarith [mul_nonneg (sub_nonneg.mpr hn.le)
    (sub_nonneg.mpr (not_le.mp l).le)]
lemma change_page {Q:Page} {e:Plane}
  (wx:Weight w c P d h x) (eq:P.place d=Q.place e):
  Weight w c Q e h x:=by
 obtain ⟨a,g⟩:=wx
 refine ⟨a,fun n hn => (g n hn).change_pos (.of_forall fun i => ?_)⟩
 rw [off,off,place_as_map,place_as_map,← P.dilate_place hn,eq,Q.dilate_place hn]
lemma base_page {d:Base} {Q:Page}
  (wx:Weight w c P (Base.plane d) h x):
  Weight w c Q (Base.plane d) h x:=
 wx.change_page (by simp [Base.plane])
lemma base_loss {d:Base}
  (wx:Weight w c P (Base.plane d) h x) (eq : ∀ᶠ i in z.ul,c' i=c i+d)
  (vx:Val w c b x):Val w c' (b-h) x:=by
 refine wx.loss ?_ vx
 filter_upwards [eq] with i hi
 rw [off,place,add_comm,← map_add,← hi]
 exact P.place_ofBase _
end Weight
end BSD.H.BN
end CurveBSD
end
section
namespace CurveBSD.BSD.H.Model
open P2
structure Shade (F:Level) where
 K:IntermediateField ℚ Qbar
 le:K≤F.toIntermediateField
 τ:K →ₐ[ℚ] F
namespace Shade
variable {F:Level} (s:Shade F)
def incl:s.K →ₐ[ℚ] F:=IntermediateField.inclusion s.le
instance:NumberField s.K:=by
 let:=FiniteDimensional.of_injective s.incl.toLinearMap s.incl.injective
 exact NumberField.of_module_finite ℚ _
def deg:ℕ:=Module.finrank ℚ s.K
lemma deg_pos:0<s.deg:=Module.finrank_pos
end Shade
def Generators (K:IntermediateField ℚ Qbar) (H:ℝ):Prop:=
 1≤H∧IntermediateField.adjoin ℚ {x | x∈K∧hgt x≤H}=K
namespace Generators
open IntermediateField
variable {K:IntermediateField ℚ Qbar} {H:ℝ}
lemma pos (h:Generators K H):0<H:=zero_lt_one.trans_le h.1
lemma of_adjoin {S:Set Qbar} (h₁:1≤H) (hh : ∀ x∈S,hgt x≤H) (h:adjoin ℚ S=K):
  Generators K H:=
 ⟨h₁,le_antisymm (adjoin_le_iff.mpr (fun _ h => h.1))
  (h.ge.trans (adjoin_le_iff.mpr fun x hx => subset_adjoin ℚ _
   ⟨adjoin_le_iff.mp h.le hx,hh x hx⟩))⟩
lemma exists_bound (K:IntermediateField ℚ Qbar) [NumberField K]:
  ∃ H,Generators K H:=by
 have h:K.FG:=essFiniteType_iff.mp inferInstance
 obtain ⟨S,hS,h⟩:=fg_def.mp h
 obtain ⟨H,hH⟩:=(hS.image hgt).bddAbove
 exact ⟨max 1 H,of_adjoin (le_max_left ..)
  (fun x hx => (hH (Set.mem_image_of_mem _ hx)).trans (le_max_right ..)) h⟩
end Generators
structure Tariff where
 C:ℝ
 pos:0<C
 A:ℕ
namespace Tariff
variable {F:Level} (t:Tariff) (s:Shade F) (H:ℝ) (B:FreqBox)
def error:ℝ:=t.C*(s.deg:ℝ)^t.A*H/B.len
def price (ρ w:ℝ):ℝ:=ρ*B.ν*(w+B.h*t.error s H B)
variable {s H} in
lemma error_pos (h:Generators s.K H):0<t.error s H B:=
 div_pos (mul_pos (mul_pos t.pos (pow_pos (Nat.cast_pos.mpr s.deg_pos) _)) h.pos) B.len_pos
lemma price_diff (ρ w w':ℝ):
  t.price s H B ρ w'=t.price s H B ρ w+ρ*B.ν*(w'-w):=by
 unfold price
 ring
end CurveBSD.BSD.H.Model.Tariff
end
end
namespace CurveBSD.BSD.P2.Level
open NumberField Topology
lemma exists_sup_field (E:Level) (L:FiniteGaloisIntermediateField ℚ Qbar):
  ∃ F:Level,F.field=E.field⊔L:=by
 let M:=E.field⊔L
 let:Algebra E M:=(IntermediateField.inclusion le_sup_left).toAlgebra
 exact ⟨⟨M,isTotallyComplex_of_algebra E M⟩,rfl⟩
lemma ker_res_of_sup_field (E F:Level) (L:FiniteGaloisIntermediateField ℚ Qbar)
  (h:F.field=E.field⊔L):
  F.res.ker=E.res.ker⊓L.toIntermediateField.fixingSubgroup:=by
 rw [ker_res,ker_res, ← IntermediateField.fixingSubgroup_sup]
 unfold toIntermediateField; rw [h]; rfl
lemma exists_ker_res_subset {s:Set GQ} (hs:s∈𝓝 1):
  ∃ F:Level,(F.res.ker:Set GQ)⊆s:=by
 obtain ⟨L,hL⟩:=(InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois s).mp hs
 obtain ⟨E⟩:=(inferInstance:Nonempty Level)
 obtain ⟨F,hF⟩:=exists_sup_field E L
 refine ⟨F, ?_⟩
 rw [ker_res_of_sup_field E F L hF]
 exact fun _ h => hL h.2
end CurveBSD.BSD.P2.Level
noncomputable section
section
open Filter
namespace CurveBSD
open Real
namespace BSD.P2.FreqBox
variable (B:FreqBox)
def halfL:FreqBox where
 x:=B.x
 y:=(B.x+B.y)/2
 h:=B.h
 xy:=by linarith only [B.xy]
 len_le:=by linarith only [B.len_le]
 pos:=B.pos
def halfR:FreqBox where
 x:=(B.x+B.y)/2
 y:=B.y
 h:=B.h
 xy:=by linarith only [B.xy]
 len_le:=by linarith only [B.len_le]
 pos:=B.pos
@[simp] theorem halfL_x:B.halfL.x=B.x:=rfl
@[simp] theorem halfL_y:B.halfL.y=(B.x+B.y)/2:=rfl
@[simp] theorem halfR_x:B.halfR.x=(B.x+B.y)/2:=rfl
@[simp] theorem halfR_y:B.halfR.y=B.y:=rfl
@[simp] theorem halfL_h:B.halfL.h=B.h:=rfl
@[simp] theorem halfR_h:B.halfR.h=B.h:=rfl
@[simp] theorem halfL_len:B.halfL.len=B.len/2:=by
 rw [len,len,halfL_x,halfL_y]; ring
@[simp] theorem halfR_len:B.halfR.len=B.len/2:=by
 rw [len,len,halfR_x,halfR_y]; ring
lemma halfL_le:B.halfL≤B:=
 le_iff.mpr ⟨band_subset.mpr ⟨le_rfl,B.halfR.xy.le⟩,le_rfl⟩
lemma halfR_le:B.halfR≤B:=
 le_iff.mpr ⟨band_subset.mpr ⟨B.halfL.xy.le,le_rfl⟩,le_rfl⟩
lemma half_disjoint:Disjoint B.halfL.band B.halfR.band:=
 band_disjoint.mpr (.inl le_rfl)
lemma half_union:B.halfL.band∪B.halfR.band=B.band:=
 Set.Ico_union_Ico_eq_Ico B.halfL.xy.le B.halfR.xy.le
lemma half_ν_add:B.halfL.ν+B.halfR.ν=B.ν:=by
 unfold ν
 rw [halfL_h,halfR_h, ← mul_add,halfL_y,halfR_x,add_comm,sub_add_sub_cancel]; rfl
lemma trans_halfL (s:ℝ):(B.trans s).halfL=B.halfL.trans s:=by
 refine FreqBox.ext rfl ?_ rfl
 simp; ring
lemma trans_halfR (s:ℝ):(B.trans s).halfR=B.halfR.trans s:=by
 refine FreqBox.ext ?_ rfl rfl
 simp; ring
open Filter Topology
lemma bisect_ν {c:ℝ} (hc:0≤c) (f:FreqBox → ℝ)
  (low : ∀ C≤B,C.h=B.h → C.μ*exp C.x*c≤f C)
  (add : ∀ C≤B,C.h=B.h → f C.halfL+f C.halfR≤f C):
  B.ν*c≤f B:=by
 have aux (n:ℕ) : ∀ C≤B,C.h=B.h →
   C.ν*c≤f C*exp (C.len/2^n):=by
  induction n with
  | zero =>
    intro C h eq
    rw [pow_zero,div_one]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (low C h eq) (exp_pos _).le)
    rw [mul_right_comm (_*_),mul_assoc C.μ, ← exp_add,len,add_sub_cancel]
    exact mul_le_mul_of_nonneg_right C.ν_le_μ_mul_exp hc
  | succ n ih =>
    intro C h eq
    have H:=add_le_add (ih C.halfL (C.halfL_le.trans h) eq)
     (ih C.halfR (C.halfR_le.trans h) eq)
    rw [← add_mul,half_ν_add,halfL_len,halfR_len,div_div, ← pow_succ', ← add_mul] at H
    exact H.trans (mul_le_mul_of_nonneg_right (add C h eq) (exp_pos _).le)
 have hh:Tendsto (fun n:ℕ => f B*exp (B.len/2^n)) atTop (𝓝 (f B)):=by
  simpa using (((tendsto_const_nhds (x:=B.len)).div_atTop (tendsto_pow_atTop_atTop_of_one_lt
   (by norm_num:(1:ℝ)<2))).rexp.const_mul (f B))
 exact ge_of_tendsto' hh (fun n => aux n B le_rfl rfl)
end BSD.P2.FreqBox
end CurveBSD
end
namespace CurveBSD.BSD.P2
inductive Tint
 | all
 | single (F:Level) (g:F.G)
inductive Sector
 | whole (p:Nat.Primes)
 | single (F:Level) (v:FPlace F)
inductive Route
 | whole (p:Nat.Primes)
 | single (F:Level) (v:FPlace F) (g:F.G)
def Sector.p:Sector → Nat.Primes
 | .whole p => p
 | .single _ v => v.p
def Sector.pole:Sector → Pole
 | .whole p => Pole.atBase (.finite (ratPlace p))
 | .single F v => (Cell.place F (.finite v)).pole
namespace Tint
def level:Tint → Option Level
 | .all => none
 | .single F _ => some F
def deg:Tint → ℕ
 | .all => 1
 | .single F _ => F.degree
def Allowed (allow:Set Level):Tint → Prop
 | .all => True
 | .single F _ => F∈allow
end Tint
namespace Route
def tint:Route → Tint
 | .whole _ => .all
 | .single F _ g => .single F g
def sec:Route → Sector
 | .whole p => .whole p
 | .single F v _ => .single F v
def prime (r:Route):=r.sec.p
def target:Route → Sector
 | .whole p => .whole p
 | .single F v g => .single F (g•v)
def Unram:Route → Prop
 | .whole _ => True
 | .single F v _ => F.Unram v.p
def turn (r:Route) (i:ℤ):Tint:=
 match r with
 | .whole _ => .all
 | .single F v g => .single F (g*v.frobOver ℚ ^ i)
end Route
open Real
def logPeriod (p:Nat.Primes):ℝ:=log p.val
def Route.group:Route → Set GQ
 | .whole _ => Set.univ
 | .single F v g => {σ | F.res σ•v=g•v}
open Classical in
def Route.pool (a:Route) (x:ℝ):Pole:=
 Pole.ofFun (Sum.elim 0 fun z =>
  if z.t∈Set.Ico x (x+logPeriod a.prime)∧z.g∈a.group then (logPeriod a.prime)⁻¹ else 0)
namespace FreqBox
variable (B:FreqBox)
def cell (F:Level) (g:F.G):TimeCell:=
 ⟨F,g,B.x,B.y,B.xy⟩
def strip:Pole:=
 Pole.ofFun (Sum.elim 0 (({z:TimeAxis | z.t∈B.band}:Set TimeAxis).indicator 1))
def pole (t:Tint):Pole:=B.h•(match t with
 | .all => B.strip
 | .single F g => (B.cell F g).pole)
def bound (t:Tint) (r:Option Level → ℝ) (w:ℝ):=
 B.ν/(t.deg:ℝ)*(w+r t.level*B.h*B.len⁻¹)
def Active (p:Nat.Primes) (w:ℝ):=B.h*logPeriod p≤w
def digitDur (p:Nat.Primes) (s:ℝ):=exp B.x*(s-B.h*logPeriod p)
def crossDur (p:Nat.Primes) (C:FreqBox):=
 min (exp B.x) (exp C.x)*logPeriod p*(C.h-B.h)
end FreqBox
inductive PeriodTest (p:Nat.Primes) (B:FreqBox) {ι:Type} (s:Finset ι):
  Tint → (ι → FreqBox) → (ι → Tint) → Prop
 | period (x:ℝ) (C:ι → FreqBox) (b:B.band⊆Set.Ico x (x+logPeriod p))
    (c : ∀ i∈s,(C i).band⊆Set.Ico x (x+logPeriod p))
    (eq : ∀ i∈s,(C i).h=B.h)
    (disj : ∀ i∈s,Disjoint B.band (C i).band)
    (pair:(s:Set ι).PairwiseDisjoint (fun i => (C i).band)):
    PeriodTest p B s .all C (fun _ => .all)
 | colors (F:Level) (unram:F.Unram p) (g:F.G) (f:ι → F.G) (hne : ∀ i∈s,g≠f i)
    (inj:Set.InjOn f s):
    PeriodTest p B s (.single F g) (fun _ => B) (fun i => .single F (f i))
structure LocTests (X:Type*) where
 costLe:X → ℝ → Prop
 span:Sector → X → X → X → Prop
 le:Sector → ℝ → X → X → Prop
variable {X:Type*} [SemilatticeInf X]
structure Period (r:Option Level → ℝ) (allow:Set Level) (w:ℝ) (L:LocTests X)
  (cut:Pole → X) (full:Bool:=false):Prop where
 cost (B:FreqBox) (t:Tint) (hw:B.μ≤w) (ht:t.Allowed allow):
  L.costLe (cut (B.pole t)) (B.bound t r w)
 span {p B} {ι:Type} {s:Finset ι} {t C f} (test:PeriodTest p B s t C f)
   (hs:s.Nonempty) (act:B.Active p w) (ht:t.Allowed allow):
  L.span (.whole p) (cut 0) (cut (B.pole t)) (s.inf' hs (fun i => cut ((C i).pole (f i))))
 cross (a:Route) (i:ℤ) (B C:FreqBox) (unram:a.Unram) (ok:a.tint.Allowed allow)
   (band:(B.trans (i*logPeriod a.prime)).band=C.band) (lt:B.h<C.h)
   (act:C.Active a.prime w):
  L.le a.sec (B.crossDur a.prime C) (cut (C.pole (a.turn i))) (cut (B.pole a.tint))
 digit (a:Route) (x:ℝ) {t s:ℝ} (ok:a.tint.Allowed allow)
   (ht:0<t) (lt:t<s)
   (hw:(if full then s*a.target.pole.width else s)≤w):
  L.le a.sec (exp x*(s-t)) (cut (s•a.target.pole)) (cut (t•a.pool x))
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD
open Filter Real
open scoped Classical
namespace BSD.P2
namespace Tint
lemma deg_pos (t:Tint):0<t.deg:=by
 cases t
 · exact Nat.zero_lt_one
 · exact Level.degree_pos _
lemma cast_deg_pos (t:Tint):0<(t.deg:ℝ):=Nat.cast_pos.mpr t.deg_pos
def colors:Tint → Set GQ
 | .all => Set.univ
 | .single F g => {z | F.res z=g}
lemma colors_nonempty (t:Tint):t.colors.Nonempty:=by
 cases t with
 | all => exact Set.univ_nonempty
 | single F g => exact F.surjective_res g
def fiber (t:Tint) (F:Level):Finset F.G:=
 (Set.toFinite (F.res '' t.colors)).toFinset
abbrev Good (t:Tint) (F:Level):=t.Allowed (Set.Iic F)
lemma good_eventually (t:Tint) : ∀ᶠ F in atTop,t.Good F:=by
 cases t with
 | all => exact Eventually.of_forall fun _ => trivial
 | single F _ => exact eventually_ge_atTop F
@[simp] lemma allowed_univ (t:Tint):t.Allowed Set.univ:=by cases t <;> trivial
variable {F L:Level}
@[simp] lemma mem_fiber_all (g:F.G):g∈Tint.all.fiber F:=by
 obtain ⟨z,rfl⟩:=F.surjective_res g
 simpa only [fiber,Set.Finite.mem_toFinset] using
  Set.mem_image_of_mem F.res (show z∈Tint.all.colors from trivial)
lemma mem_fiber_single (h:L≤F) (g:L.G) (b:F.G):
  b∈(Tint.single L g).fiber F ↔ Level.restr h b=g:=by
 rw [fiber,Set.Finite.mem_toFinset]
 constructor
 · rintro ⟨z,hz,rfl⟩
   rw [Level.restr_res]; exact hz
 · intro hz
   obtain ⟨z,rfl⟩:=F.surjective_res b
   rw [Level.restr_res] at hz
   exact ⟨z,hz,rfl⟩
@[simp] lemma fiber_single_self (g:F.G):(Tint.single F g).fiber F={g}:=by
 ext; simp only [mem_fiber_single le_rfl,Level.restr_rfl,Finset.mem_singleton]
lemma res_mem_fiber {t:Tint} (ht:t.Good F) (z:GQ):
  F.res z∈t.fiber F ↔ z∈t.colors:=by
 cases t with
 | all => simp [colors]
 | single L g =>
   rw [mem_fiber_single (show L≤F from ht),Level.restr_res]
   rfl
lemma fiber_nonempty (t:Tint) (F:Level):(t.fiber F).Nonempty:=by
 obtain ⟨z,hz⟩:=t.colors_nonempty
 refine ⟨F.res z, ?_⟩
 rw [fiber,Set.Finite.mem_toFinset]
 exact Set.mem_image_of_mem _ hz
end Tint
lemma Route.turn_allowed (r:Route) {allow:Set Level}
  (h:r.tint.Allowed allow) (i:ℤ):(r.turn i).Allowed allow:=by
 cases r <;> exact h
lemma lt_logPeriod (p:Nat.Primes):0.54<logPeriod p:=
 FreqBox.log_two.trans_le (Real.log_le_log (by norm_num) (by exact_mod_cast p.prop.two_le))
lemma logPeriod_pos (p:Nat.Primes):0<logPeriod p:=
 lt_trans (by norm_num) (lt_logPeriod p)
namespace FreqBox
lemma μ_lt_active (B:FreqBox) (p:Nat.Primes):B.μ<B.h*logPeriod p:=
 mul_lt_mul_of_pos_left (B.len_le'.trans_lt (lt_logPeriod p)) B.pos
structure Tile (F:Level) where
 slot:FreqBox
 g:F.G
lemma Tile.ext {F:Level} {a₁ a₂:Tile F}
  (h1:a₁.slot=a₂.slot) (h2:a₁.g=a₂.g):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Tile.mk.injEq]
 exact ⟨h1,h2⟩
variable {F:Level}
namespace Tile
def pole (i:Tile F):Pole:=i.slot.pole (.single F i.g)
instance:PartialOrder (Tile F) where
 le i j:=i.g=j.g∧i.slot≤j.slot
 le_refl _:=⟨rfl,le_rfl⟩
 le_trans _ _ _ h k:=⟨h.1.trans k.1,h.2.trans k.2⟩
 le_antisymm _ _ h k:=Tile.ext (h.2.antisymm k.2) h.1
def Apart (i j:Tile F):Prop:=i.g=j.g → Disjoint i.slot.band j.slot.band
end Tile
structure Tiling (s:Finset (Tile F)) (P:Pole):Prop where
 apart:(s:Set (Tile F)).Pairwise Tile.Apart
 eq_sum:P = ∑ i∈s,i.pole
end FreqBox
def Tint.tiles (t:Tint) (B:FreqBox) (F:Level):Finset (FreqBox.Tile F):=
 (t.fiber F).image (fun g => ⟨B,g⟩)
end BSD.P2
end CurveBSD
end
section
open Filter
namespace CurveBSD
open Filter Real
open scoped Topology
namespace BSD.P2
structure ThinBox (x:ℝ) (B:ℕ → FreqBox):Prop where
 tendsto_x:Tendsto (fun n => (B n).x) atTop (𝓝 x)
 tendsto_len:Tendsto (fun n => (B n).len) atTop (𝓝 0)
 tendsto_ratio:Tendsto (fun n => (B n).h/(B n).len) atTop (𝓝 0)
namespace ThinBox
open FreqBox
variable {x:ℝ} {B:ℕ → FreqBox} (h:ThinBox x B)
include h
lemma tendsto_y:Tendsto (fun n => (B n).y) atTop (𝓝 x):=by
 simpa [len] using h.tendsto_len.add h.tendsto_x
lemma tendsto_h:Tendsto (fun n => (B n).h) atTop (𝓝 0):=by
 have t:=h.tendsto_ratio.mul h.tendsto_len
 simpa [fun n => div_mul_cancel₀ (B n).h (B n).len_pos.ne'] using t
lemma tendsto_μ:Tendsto (fun n => (B n).μ) atTop (𝓝 0):=by
 simpa [μ] using h.tendsto_h.mul h.tendsto_len
lemma tendsto_ν:Tendsto (fun n => (B n).ν) atTop (𝓝 0):=by
 simpa [ν] using h.tendsto_h.mul (h.tendsto_y.rexp.sub h.tendsto_x.rexp)
lemma tendsto_ν_div_μ:Tendsto (fun n => (B n).ν/(B n).μ) atTop (𝓝 (exp x)):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le h.tendsto_x.rexp h.tendsto_y.rexp ?_ ?_
 · intro n
   exact (le_div_iff₀' (B n).μ_pos).mpr (B n).μ_mul_exp_le_ν
 · intro n
   exact (div_le_iff₀' (B n).μ_pos).mpr (B n).ν_le_μ_mul_exp
lemma tendsto_h_sq_div_μ:Tendsto (fun n => (B n).h^2/(B n).μ) atTop (𝓝 0):=by
 refine h.tendsto_ratio.congr' (Eventually.of_forall fun n => ?_)
 simpa [μ,pow_two] using (mul_div_mul_left _ _ (B n).pos.ne').symm
lemma tendsto_h_mul_inv:
  Tendsto (fun n => (B n).h*(B n).len⁻¹) atTop (𝓝 0):=by
 simpa [div_eq_mul_inv] using h.tendsto_ratio
lemma trans (t:ℝ):ThinBox (x+t) (fun n => (B n).trans t) where
 tendsto_x:=h.tendsto_x.add_const _
 tendsto_len:=by simpa using h.tendsto_len
 tendsto_ratio:=by simpa using h.tendsto_ratio
lemma subseq {f:ℕ → ℕ} (hf:Tendsto f atTop atTop):ThinBox x (B∘f):=
 ⟨h.tendsto_x.comp hf,h.tendsto_len.comp hf,h.tendsto_ratio.comp hf⟩
end ThinBox
namespace FreqBox
def testBox (x:ℝ) (n:ℕ):FreqBox:=
 ofLen x (n+2:ℝ)⁻¹ ((n+2:ℝ)⁻¹^2)
  (by positivity) (by
   rw [inv_le_comm₀ (by positivity) (by norm_num)]
   linarith only [Nat.cast_nonneg (α:=ℝ) n]) (by positivity)
variable (x:ℝ) (n:ℕ)
@[simp] lemma testBox_x:(testBox x n).x=x:=rfl
lemma testBox_h:(testBox x n).h=(n+2:ℝ)⁻¹^2:=rfl
lemma testBox_len:(testBox x n).len=(n+2:ℝ)⁻¹:=ofLen_len ..
lemma testBox_thin:ThinBox x (testBox x):=by
 have t:Tendsto (fun n:ℕ => (n+2:ℝ)⁻¹) atTop (𝓝 0):=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).inv_tendsto_atTop
 refine ⟨tendsto_const_nhds,by simpa only [testBox_len], ?_⟩
 refine t.congr' (Eventually.of_forall fun n => ?_)
 simp only [testBox_len,testBox_h,pow_two]
 exact (mul_div_cancel_right₀ _ (by positivity)).symm
end FreqBox
namespace ThinBox
open FreqBox
variable {x:ℝ} {B:ℕ → FreqBox}
lemma enlarge (h:ThinBox x B):
  ∃ C:ℕ → FreqBox,ThinBox x C∧Tendsto (fun n => (C n).μ/(B n).μ) atTop (𝓝 1) ∧
  ∀ᶠ n in atTop,(C n).x<(B n).x∧(B n).y<(C n).y∧(B n).h<(C n).h:=by
 let l (n:ℕ):=(B n).len
 let k (n:ℕ):=1+l n
 have kl (n):1<k n:=lt_add_of_pos_right _ (B n).len_pos
 have kp (n):0<k n:=zero_lt_one.trans (kl n)
 have tk:Tendsto k atTop (𝓝 1):=by simpa using h.tendsto_len.const_add 1
 have tl:Tendsto l atTop (𝓝 0):=h.tendsto_len
 have tl':=tl.mul tk
 rw [zero_mul] at tl'
 have ev:=tl'.eventually (gt_mem_nhds (show (0:ℝ)<0.54 by norm_num))
 let C (n:ℕ):FreqBox:=
  if h':l n*k n<0.54 then ofLen ((B n).x-l n^2/2)
   (l n*k n) ((B n).h*k n) (mul_pos (B n).len_pos (kp _))
   h'.le (mul_pos (B n).pos (kp _))
  else B n
 refine ⟨C,⟨?_, ?_, ?_⟩, ?_, ?_⟩
 · have t:=h.tendsto_x.sub ((tl.pow 2).div_const 2)
   norm_num at t
   refine t.congr' (ev.mono fun n hn => ?_)
   simp [C,hn]
 · refine tl'.congr' (ev.mono fun n hn => ?_)
   simp [C,hn]
 · refine h.tendsto_ratio.congr' (ev.mono fun n hn => ?_)
   simp [C,hn,mul_div_mul_right _ _ (kp n).ne',l]
 · have t:=tk.pow 2
   rw [one_pow] at t
   refine t.congr' (ev.mono fun n hn => ?_)
   dsimp only
   rw [eq_div_iff (B n).μ_pos.ne']
   simp [μ,C,hn,l]
   ring
 · refine ev.mono fun n hn => ?_
   have p:0<l n^2:=sq_pos_of_pos (B n).len_pos
   simp only [C,hn, ↓reduceDIte,ofLen_x,ofLen_y,ofLen_h]
   refine ⟨sub_lt_self _ (half_pos p), ?_,lt_mul_of_one_lt_right (B n).pos (kl n)⟩
   have e:l n=(B n).y-(B n).x:=rfl
   dsimp only [k]
   linarith only [p,e]
end ThinBox
end BSD.P2
end CurveBSD
end
end
section
section
noncomputable section
namespace CurveBSD.BSD.P2
class Mass (P:Type*) (W:outParam (Type*)) [AddCommGroup P] [PartialOrder P]
  [AddCommGroup W] [PartialOrder W] where
 mass:P →+o W
export Mass (mass)
class SeamFlip (S:Type*) [AddCommGroup S] [PartialOrder S] where
 rev:S →+o S
 rev_rev (s):rev (rev s)=s
export SeamFlip (rev)
@[simp] theorem rewrite1784L25p1:BsdAux.TypeOf (@SeamFlip.rev_rev) := @SeamFlip.rev_rev
structure SeamTuple (I:Type*) (S:Type*) [AddCommGroup S] [PartialOrder S] [SeamFlip S] where
 atPair:I → I → S
 diagonal (i:I):atPair i i=0
 symm (i j:I):SeamFlip.rev (atPair i j)=atPair j i
lemma SeamTuple.ext {I:Type*} {S:Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] {a₁ a₂:SeamTuple I S}
  (h1:a₁.atPair=a₂.atPair):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [SeamTuple.mk.injEq]
 exact h1
structure Twist (I:Type*) (P:Type*) (S:Type*)
  [AddCommGroup S] [PartialOrder S] [SeamFlip S] where
 pole:I → P
 seam:SeamTuple I S
lemma Twist.ext {I:Type*} {P:Type*} {S:Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S] {a₁ a₂:Twist I P S}
  (h1:a₁.pole=a₂.pole) (h2:a₁.seam=a₂.seam):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Twist.mk.injEq]
 exact ⟨h1,h2⟩
variable {I J P S W:Type*} [AddCommGroup S] [PartialOrder S] [SeamFlip S]
namespace SeamTuple
instance:CoeFun (SeamTuple I S) (fun _ => I → I → S):=⟨atPair⟩
lemma inj:Function.Injective (atPair (I:=I) (S:=S)):=
 fun _ _ h => SeamTuple.ext h
@[simp] theorem rewrite1784L49p1:BsdAux.TypeOf (@diagonal) := @diagonal
@[simp] theorem rewrite1784L49p2:BsdAux.TypeOf (@symm) := @symm
instance:Zero (SeamTuple I S):=
 ⟨⟨0,by simp,by simp⟩⟩
instance:Add (SeamTuple I S):=
 ⟨fun x y => ⟨x.atPair+y.atPair,by simp,by simp⟩⟩
instance:Neg (SeamTuple I S):=
 ⟨fun x => ⟨-x.atPair,by simp,by simp⟩⟩
instance:Sub (SeamTuple I S):=
 ⟨fun x y => ⟨x.atPair-y.atPair,by simp,by simp⟩⟩
instance:SMul ℕ (SeamTuple I S):=
 ⟨fun n x => ⟨n•x.atPair,by simp,by simp⟩⟩
instance:SMul ℤ (SeamTuple I S):=
 ⟨fun n x => ⟨n•x.atPair,by simp,by simp⟩⟩
instance:AddCommGroup (SeamTuple I S):=
 inj.addCommGroup atPair rfl (by intros; rfl) (by intros; rfl) (by intros; rfl)
  (by intros; rfl) (by intros; rfl)
instance:PartialOrder (SeamTuple I S) := .lift atPair inj
instance [IsOrderedAddMonoid S]:IsOrderedAddMonoid (SeamTuple I S) :=
 { add_le_add_left _ _ h z i j:=add_le_add_left (h i j) (z i j) }
end SeamTuple
namespace Twist
instance [Zero P]:Zero (Twist I P S):=⟨⟨0,0⟩⟩
section Add
variable [AddCommGroup P]
instance:Add (Twist I P S):=
 ⟨fun x y => ⟨x.pole+y.pole,x.seam+y.seam⟩⟩
instance:Neg (Twist I P S):=
 ⟨fun x => ⟨-x.pole, -x.seam⟩⟩
instance:Sub (Twist I P S):=
 ⟨fun x y => ⟨x.pole-y.pole,x.seam-y.seam⟩⟩
instance:SMul ℕ (Twist I P S):=
 ⟨fun n x => ⟨n•x.pole,n•x.seam⟩⟩
instance:SMul ℤ (Twist I P S):=
 ⟨fun n x => ⟨n•x.pole,n•x.seam⟩⟩
instance:AddCommGroup (Twist I P S):=
 Function.Injective.addCommGroup (fun x => (x.pole,x.seam))
  (by rintro ⟨_,_⟩ ⟨_,_⟩ h; exact Twist.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
  rfl (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl) (by intros; rfl)
end Add
instance [PartialOrder P]:PartialOrder (Twist I P S):=
 .lift (fun x => (x.pole,x.seam))
  (fun _ _ h => Twist.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2)
instance [AddCommGroup P] [PartialOrder P] [IsOrderedAddMonoid P] [IsOrderedAddMonoid S]:
  IsOrderedAddMonoid (Twist I P S) :=
 { add_le_add_left _ _ h z:=⟨fun i => add_le_add_left (h.1 i) (z.pole i), add_le_add_left h.2 z.seam⟩ }

end Twist
open scoped Classical
def SeamTuple.pair (i j:I) (s:S):SeamTuple I S where
 atPair a b:=
  if a=b then 0 else if a=i∧b=j then s else if b=i∧a=j then rev s else 0
 diagonal _:=by simp
 symm a b:=by
  by_cases h:a=b
  · subst b; simp
  by_cases h₁:a=i∧b=j
  · rcases h₁ with ⟨rfl,rfl⟩
    simp [h,Ne.symm h]
  by_cases h₂:b=i∧a=j
  · rcases h₂ with ⟨rfl,rfl⟩
    simp [h,Ne.symm h]
  · simp [h,Ne.symm h,h₁,h₂]
namespace Twist
def rectangle (p:I → P):Twist I P S:=⟨p,0⟩
def pair [Zero P] (i j:I) (s:S):Twist I P S:=
 ⟨0,SeamTuple.pair i j s⟩
end Twist
def SeamTuple.restrict (s:SeamTuple I S) (f:J → I):SeamTuple J S where
 atPair a b:=s (f a) (f b)
 diagonal _:=s.diagonal _
 symm _ _:=s.symm _ _
def Twist.restrict (D:Twist I P S) (f:J → I):Twist J P S:=
 ⟨fun j => D.pole (f j),D.seam.restrict f⟩
def Twist.support [Zero P] (D:Twist I P S):Set I:=
 {i | D.pole i≠0 ∨ ∃ j,D.seam i j≠0}
variable [AddCommGroup W] [PartialOrder W] [Mass S W]
def SeamTuple.offset (s:SeamTuple I S) (i:I):W:=
 ∑ᶠ j,mass (s i j)
variable [AddCommGroup P] [PartialOrder P] [Mass P W]
def Twist.width (D:Twist I P S) (i:I):W:=
 mass (D.pole i)+D.seam.offset i
end CurveBSD.BSD.P2
end
end
end
section
section
noncomputable section
namespace CurveBSD.BSD.P2
class Apart (P:Type*) [Zero P] where
 apart:P → P → Prop
 symm : ∀ ⦃p q⦄,apart p q → apart q p
 zero_left : ∀ p,apart 0 p
export Apart (apart)
class Nulls (S:Type*) [AddCommGroup S] where
 subgroup:AddSubgroup S
def nulls (S:Type*) [AddCommGroup S] [Nulls S]:AddSubgroup S:=
 Nulls.subgroup
section Pole
variable (P:Type*) {W:Type*}
variable [AddCommGroup P] [PartialOrder P] [Apart P]
variable [AddCommGroup W] [PartialOrder W] [Mass P W]
structure Atlas where
 ray:Bool → W →+o P
 mass_ray (b:Bool) (w:W):mass (ray b w)=w
 apart_ray {x y:W} (hx:0≤x) (hy:0≤y):
  apart (ray false x) (ray true y)
class PoleSite:Prop where
 atlas_exists:Nonempty (Atlas P)
 fresh : ∀ {p:P} {w:W},0≤p → 0≤w → ∃ q,0≤q∧apart p q∧mass q=w
end Pole
variable {I P S W:Type*}
structure SwitchPair (S:Type*) where
 plus:Bool → S
 minus:Bool → S
lemma SwitchPair.ext {S:Type*} {a₁ a₂:SwitchPair S}
  (h1:a₁.plus=a₂.plus) (h2:a₁.minus=a₂.minus):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [SwitchPair.mk.injEq]
 exact ⟨h1,h2⟩
variable [AddCommGroup S] [PartialOrder S] [Apart S] [Nulls S]
def SwitchPair.part (t:SwitchPair S) (b:Bool):S:=t.plus b+t.minus b
def SwitchPair.total (t:SwitchPair S):S:=t.part false+t.part true
structure SwitchPair.Fits (t:SwitchPair S) (s:S):Prop where
 plus_nonneg (b:Bool):0≤t.plus b
 minus_nonneg (b:Bool):0≤t.minus b
 plus_packet (b:Bool):t.plus b-s∈nulls S
 minus_packet (b:Bool):t.minus b+s∈nulls S
 apart_parts:apart (t.part false) (t.part true)
variable [SeamFlip S]
variable (S) in
class SeamSite:Prop where
 rev_mem_nulls : ∀ ⦃s:S⦄,s∈nulls S → rev s∈nulls S
 apart_rev : ∀ ⦃s t:S⦄,apart s t → apart (rev s) (rev t)
 switch : ∀ s:S, ∃ t:SwitchPair S,t.Fits s
variable [AddCommGroup W] [PartialOrder W] [Mass S W]
def Allowance (s:S) (a b:W):Prop:=
 ∃ t:SwitchPair S,t.Fits s∧mass t.total=a∧mass (rev t.total)=b
structure SeamTuple.Bill (s:SeamTuple I S) (U:Set I) (c:I → I → W):Prop where
 applies : ∀ i∈U, ∀ j∈U,Allowance (s i j) (c i j) (c j i)
 finite : ∀ i∈U,(U∩Function.support (c i)).Finite
def SeamTuple.Fits (s:SeamTuple I S) (U:Set I) (budget:I → W):Prop:=
 ∃ c:I → I → W,s.Bill U c ∧ ∀ i∈U, ∑ᶠ j∈U,c i j≤budget i
namespace Twist
section Wide
variable [AddCommGroup P] [PartialOrder P] [Mass P W]
def BigOn (D:Twist I P S) (U:Set I) (margin:I → W):Prop:=
 D.seam.Fits U (D.width-margin)
def WideWith (margin:I → W) (D:Twist I P S):Prop:=D.BigOn Set.univ margin
def Wide (D:Twist I P S):Prop:=D.WideWith 0
end Wide
section Local
variable {J:Type*}
def base (r:P):Twist I P S:=rectangle (fun _ => r)
variable [AddCommGroup P]
end Local
end Twist
end CurveBSD.BSD.P2
end
end
end
namespace CurveBSD.BSD.P2.Score
open Set
variable {L:Type*} [CompleteLattice L]
 {K:Type*} [CompleteLattice K]
 {f g:Score L}
 {x y:L}
def AlignedAt (f:Score L) (x:L):Prop:=
 ∀ t,x≤f.level t∨f.level t≤x
lemma restrictMap_inf (x a b:L):
  restrictMap x (a⊓b)=restrictMap x a⊓restrictMap x b:=
 Subtype.ext (by
  rw [Iic.coe_inf,coe_restrictMap,coe_restrictMap,coe_restrictMap]
  calc
   _=(a⊓b)⊓(x⊓x):=by rw [inf_idem]
   _=_:=by ac_rfl)
private lemma distr [IsModularLattice L] {a b:L} (h:x≤a∨a≤x):
  (a⊔b)⊓x=(a⊓x)⊔(b⊓x):=by
 rcases h with h|h
 · rw [inf_eq_right.mpr (h.trans le_sup_left),inf_eq_right.mpr h,
    sup_eq_left.mpr inf_le_right]
 · rw [sup_inf_assoc_of_le _ h,inf_eq_left.mpr h]
lemma restrictMap_sup [IsModularLattice L] {a b:L} (h:x≤a∨a≤x):
  restrictMap x (a⊔b)=restrictMap x a⊔restrictMap x b:=
 Subtype.ext (distr h)
section
variable [Fact (x≤y)] [IsModularLattice L] {a b:L}
end
variable [HasGap L]
section
variable [HasGap K] (f g) (φ:L → K) (h:IsMap φ)
lemma map_add_le_levels
  (hs : ∀ a b,φ (f.level a⊔g.level b)=φ (f.level a)⊔φ (g.level b)):
  (f+g).map φ h≤f.map φ h+g.map φ h:=by
 rw [le_add_iff']
 intro a b
 rw [level_map,level_map,level_map, ← hs]
 exact h.mono (level_add_le_sup le_rfl)
end
lemma restrict_inf (f g:Score L) (x:L):
  (f⊓g).restrict x=f.restrict x⊓g.restrict x:=
 map_inf_of _ _ _ _ (restrictMap_inf x)
lemma restrict_add_ge (f g:Score L) (x:L):
  f.restrict x+g.restrict x≤(f+g).restrict x:=
 map_add_ge _ _ _ _ (restrictMap_inf x)
lemma AlignedAt.restrict_add (h:f.AlignedAt x) (g:Score L):
  (f+g).restrict x=f.restrict x+g.restrict x:=by
 obtain ⟨_,_,_⟩:=gap L
 exact le_antisymm
  (map_add_le_levels f g _ (isMap_restrict x) fun a _ => restrictMap_sup (h a))
  (restrict_add_ge f g x)
variable [Fact (x≤y)]
variable {a:ℝ}
end CurveBSD.BSD.P2.Score
noncomputable section
namespace CurveBSD.BSD.H2.Cost
open scoped NNReal ENNReal
def ofENN (e:ℝ≥0∞):WithTop ℝ:=WithTop.map (fun x:ℝ≥0 => (x:ℝ)) e
def enn (x:WithTop ℝ):ℝ≥0∞ := WithTop.map Real.toNNReal x
variable {e f:ℝ≥0∞} {x y:WithTop ℝ} {r:ℝ}
@[simp] theorem ofENN_top:ofENN ∞ = ⊤:=rfl
@[simp] theorem ofENN_coe (a:ℝ≥0):ofENN a = ↑(a:ℝ):=rfl
@[simp] theorem ofENN_zero:ofENN 0=0:=rfl
lemma ofENN_ofReal (hr:0≤r):ofENN (ENNReal.ofReal r) = ↑r:=by
 rw [ENNReal.ofReal,ofENN_coe,Real.coe_toNNReal r hr]
lemma strictMono_ofENN:StrictMono ofENN:=by
 intro e f h
 cases e <;> cases f <;> simp_all
lemma monotone_ofENN:Monotone ofENN:=strictMono_ofENN.monotone
lemma injective_ofENN:Function.Injective ofENN:=strictMono_ofENN.injective
@[simp] theorem ofENN_le_ofENN:ofENN e≤ofENN f ↔ e≤f:=strictMono_ofENN.le_iff_le
@[simp] theorem ofENN_lt_ofENN:ofENN e<ofENN f ↔ e<f:=strictMono_ofENN.lt_iff_lt
@[simp] theorem ofENN_inj:ofENN e=ofENN f ↔ e=f:=injective_ofENN.eq_iff
@[simp] theorem ofENN_nonneg (e:ℝ≥0∞):0≤ofENN e:=
 ofENN_zero ▸ monotone_ofENN (zero_le (a:=e))
@[simp] theorem ofENN_eq_top:ofENN e=⊤ ↔ e = ∞ := ofENN_inj (f := ∞)
@[simp] theorem ofENN_add (e f:ℝ≥0∞):ofENN (e+f)=ofENN e+ofENN f:=by
 cases e <;> cases f <;> simp [← ENNReal.coe_add]
lemma ofENN_sum {ι:Type*} (s:Finset ι) (f:ι → ℝ≥0∞):
  ofENN (∑ i∈s,f i) = ∑ i∈s,ofENN (f i):=by
 classical
 induction s using Finset.induction_on <;> simp [*]
@[simp] theorem enn_top:enn ⊤ = ∞ := rfl
@[simp] theorem enn_coe (r:ℝ):enn r=ENNReal.ofReal r:=rfl
@[simp] theorem enn_zero:enn 0=0:=by simpa using enn_coe 0
@[simp] theorem enn_ofENN (e:ℝ≥0∞):enn (ofENN e)=e:=by
 cases e <;> simp
lemma ofENN_enn_max (x:WithTop ℝ):ofENN (enn x)=max x 0:=by
 cases x
 · simp
 rw [enn_coe,ENNReal.ofReal,ofENN_coe,Real.coe_toNNReal',WithTop.coe_max,WithTop.coe_zero]
lemma ofENN_enn (hx:0≤x):ofENN (enn x)=x:=by rw [ofENN_enn_max,max_eq_left hx]
lemma enn_le:enn x≤e ↔ x≤ofENN e:=by
 rw [← ofENN_le_ofENN,ofENN_enn_max,max_le_iff,and_iff_left (ofENN_nonneg _)]
lemma enn_le_ofReal (hr:0≤r):enn x≤ENNReal.ofReal r ↔ x ≤ ↑r:=by
 rw [enn_le,ofENN_ofReal hr]
lemma monotone_enn:Monotone enn:=
 fun _ _ h => enn_le.mpr (h.trans (enn_le.mp le_rfl))
@[simp] theorem enn_eq_top:enn x = ∞ ↔ x=⊤:=by cases x <;> simp
lemma surjective_enn:Function.Surjective enn:=fun e => ⟨_,enn_ofENN e⟩
def ennIso:ℝ≥0∞ ≃o Set.Ici (0:WithTop ℝ) where
 toFun e:=⟨_,ofENN_nonneg e⟩
 invFun x:=enn x.val
 left_inv:=enn_ofENN
 right_inv x:=Subtype.ext (ofENN_enn x.property)
 map_rel_iff':=ofENN_le_ofENN
lemma continuous_enn:Continuous enn:=
 monotone_enn.continuous_of_surjective surjective_enn
lemma continuous_ofENN:Continuous ofENN:=
 continuous_subtype_val.comp ennIso.continuous
variable {X:Type*} [TopologicalSpace X]
lemma lsc_enn {f:X → WithTop ℝ} (hf:LowerSemicontinuous f):
  LowerSemicontinuous (fun x => enn (f x)):=
 continuous_enn.comp_lowerSemicontinuous hf monotone_enn
end CurveBSD.BSD.H2.Cost
end
section
open Filter
namespace CurveBSD
open Set Filter
section
namespace BSD.H2.Sat
universe u
lemma lex_min {K:Type} [LinearOrder K] [WellFoundedLT K]
  {A:Type u} [Nonempty A] (f:A → K → EReal)
  (compact : ∀ (I:Type) (l:Ultrafilter I),
   (∃ d:I → ℕ,Tendsto d (l:Filter I) atTop) →
   ∀ g:I → A, ∃ a:A, ∀ k x,(∀ᶠ i in l,f (g i) k≤x) → f a k≤x):
  ∃ a, ∀ b k,(∀ j<k,f b j≤f a j) → f a k≤f b k:=by
 let step (k:K) (r : ∀ j:K,j<k → EReal):=
  sInf {x | ∃ a:A,(∀ j hj,f a j≤r j hj)∧f a k=x}
 let v:K → EReal:=wellFounded_lt.fix step
 have eq (k):v k=step k (fun j _ ↦ v j):=wellFounded_lt.fix_eq step k
 suffices ∃ a, ∀ k,f a k≤v k by
  obtain ⟨a,ha⟩:=this
  refine ⟨a,fun b k hb ↦ (ha k).trans ?_⟩
  rw [eq k]
  exact sInf_le (show _ from ⟨b,fun j h ↦ (hb j h).trans (ha j),rfl⟩)
 let T:={k:K ×ₗ ERealᵒᵈ // v (ofLex k).1<OrderDual.ofDual (ofLex k).2}
 by_cases hT:Nonempty T
 swap
 · refine ⟨Classical.ofNonempty,fun k ↦ le_of_not_gt fun h ↦ hT ?_⟩
   exact ⟨⟨toLex (k,OrderDual.toDual _),h⟩⟩
 let k (t:T):K:=(ofLex t.val).1
 let x (t:T):EReal:=OrderDual.ofDual (ofLex t.val).2
 have h (t:T):v (k t)<x t:=t.property
 have w (u:T) : ∃ a, ∀ t≤u,f a (k t)≤x t:=by
  have:=h u
  rw [eq] at this
  obtain ⟨z,⟨a,ha,rfl⟩,hz⟩:=sInf_lt_iff.mp this
  refine ⟨a,fun t htu ↦ ?_⟩
  rcases (show k t<k u∨(k t=k u∧x u≤x t) from Prod.Lex.le_iff.mp htu)
   with hlt | ⟨he,hx⟩
  · exact (ha _ hlt).trans (h t).le
  rw [he]
  exact hz.le.trans hx
 choose p hp using w
 let l:=Ultrafilter.of ((atTop:Filter T) ×ˢ (atTop:Filter ℕ))
 obtain ⟨a,ha⟩:=compact _ l ⟨_,tendsto_snd.mono_left (Ultrafilter.of_le _)⟩
  (fun i ↦ p i.1)
 have hit (t:T):f a (k t)≤x t:=by
  apply ha
  filter_upwards [(tendsto_fst.mono_left (Ultrafilter.of_le _)).eventually (eventually_ge_atTop t)]
  exact fun i ↦ hp i.1 t
 exact ⟨a,fun j ↦ le_of_forall_gt_imp_ge_of_dense fun z hz ↦
  hit ⟨toLex (j,_),hz⟩⟩
structure Shape (S:Type) where
 I:Type
 sort:I → S
structure Profile where
 sort:Type
 op:Type
 args:op → Shape sort
 outs:op → Shape sort
structure Game (P:Profile) (M:Type u) where
 X:M → P.sort → Type
 small : ∀ {m s},X m s → ℕ → Prop
 seed : ∀ m s n, ∃ x:X m s,small x n
 cost : ∀ {m:M} (t:P.op),
  (∀ j,X m ((P.args t).sort j)) →
  (∀ j,X m ((P.outs t).sort j)) → EReal
variable {P:Profile} {M:Type u} (G:Game P M)
namespace Game
abbrev In (m:M) (t:P.op) := ∀ j,G.X m ((P.args t).sort j)
abbrev Out (m:M) (t:P.op) := ∀ j,G.X m ((P.outs t).sort j)
structure Map (m m':M) where
 send : ∀ {s},G.X m s → G.X m' s
 small : ∀ {s n} {x:G.X m s},G.small x n → G.small (send x) n
 cost_le : ∀ t (a:G.In m t) (b:G.Out m t),
  G.cost t (fun j ↦ send (a j)) (fun j ↦ send (b j))≤G.cost t a b
variable {G} {m m' m'':M}
def Map.trans (f:G.Map m m') (g:G.Map m' m''):G.Map m m'' where
 send x:=g.send (f.send x)
 small h:=g.small (f.small h)
 cost_le t a b:=(g.cost_le t _ _).trans (f.cost_le t a b)
variable (G)
def Map.id (m):G.Map m m where
 send x:=x
 small h:=h
 cost_le _ _ _:=le_rfl
def Bd {I:Type} {ms:I → M} {s} (x : ∀ i,G.X (ms i) s):=
 ∃ n, ∀ i,G.small (x i) n
structure Limit {I:Type} (l:Ultrafilter I) (ms:I → M) where
 target:M
 lim : ∀ {s},(∀ i,G.X (ms i) s) → G.X target s
 small : ∀ {s n} (x : ∀ i,G.X (ms i) s),(∀ i,G.small (x i) n) → G.small (lim x) n
 cost_le : ∀ t (a : ∀ i,G.In (ms i) t) (b : ∀ i,G.Out (ms i) t),
  (∀ j,G.Bd (fun i ↦ a i j)) → (∀ j,G.Bd (fun i ↦ b i j)) →
  ∀ r,(∀ᶠ i in l,G.cost t (a i) (b i)≤r) →
   G.cost t (fun j ↦ lim (fun i ↦ a i j)) (fun j ↦ lim (fun i ↦ b i j))≤r
def Robust (Y : ∀ s,Set (G.X m s)):Prop:=
 ∀ t (a:G.In m t),(∀ j,a j∈Y _) →
 ∀ n, ∃ b:G.Out m t,
  (∀ j,b j∈Y _∧G.small (b j) n) ∧
  ∀ (m') (f:G.Map m m') (c:G.Out m' t),(∀ j,G.small (c j) n) →
   G.cost t a b≤G.cost t (fun j ↦ f.send (a j)) c
variable {G}
lemma Robust.image {Y} (h:G.Robust Y) (f:G.Map m m'):
  G.Robust (fun s ↦ f.send '' Y s):=by
 intro t a ha n
 choose a' ha' e using ha
 obtain ⟨b,hb,h⟩:=h t a' ha' n
 refine ⟨fun j ↦ f.send (b j),fun j ↦ ⟨⟨_,(hb j).1,rfl⟩,f.small (hb j).2⟩,
  fun m'' g c hc ↦ ?_⟩
 rw [← funext e]
 exact (f.cost_le t a' b).trans (h m'' (f.trans g) c hc)
end Game
end BSD.H2.Sat
end
namespace BSD.H2.Sat
universe u
private structure Socket (P:Profile) (s:P.sort) where
 t:P.op
 j:(P.outs t).I
 matches_sort:(P.outs t).sort j=s
private inductive Tree (P:Profile):P.op → Type where
 | mk {t} (n:ℕ) (w : ∀ j,Socket P ((P.args t).sort j))
     (pred : ∀ j,Tree P (w j).t):Tree P t
variable {P:Profile}
private abbrev Name (P:Profile):=Σ t,Tree P t
private structure Pin (P:Profile) (s:P.sort) where
 e:Socket P s
 p:Tree P e.t
private def Pin.name {s} (x:Pin P s):Name P:=⟨_,x.p⟩
private def rad (k:Name P):ℕ:=match k.2 with
 | .mk n _ _ => n
private def input (k:Name P) : ∀ j,Pin P ((P.args k.1).sort j):=
 match k.2 with
 | .mk _ w pred => fun j ↦ ⟨w j,pred j⟩
private lemma wf (P:Profile):
  WellFounded (fun p k:Name P ↦ ∃ j,(input k j).name=p):=by
 constructor
 rintro ⟨k,t⟩
 induction t with
 | mk n w pred ih =>
   constructor
   rintro _ ⟨j,rfl⟩
   exact ih j
namespace Game
variable {M:Type u} (G:Game P M)
private structure Ballot where
 model:M
 out : ∀ k:Name P,G.Out model k.1
 small : ∀ k j,G.small (out k j) (rad k)
private local instance [Nonempty M]:Nonempty (Ballot G):=by
 obtain ⟨m⟩ := ‹Nonempty M›
 choose f hf using G.seed m
 exact ⟨⟨m,fun k j ↦ f _ (rad k),fun k j ↦ hf _ _⟩⟩
variable {G}
namespace Ballot
private def read (b:Ballot G) {s} (x:Pin P s):G.X b.model s:=
 x.e.matches_sort ▸ b.out x.name x.e.j
private lemma small_read (b:Ballot G) {s} (x:Pin P s):
  G.small (b.read x) (rad x.name):=by
 rcases x with ⟨⟨_,_,rfl⟩,_⟩
 exact b.small _ _
private def args (b:Ballot G) (k:Name P):G.In b.model k.1:=
 fun j ↦ b.read (input k j)
private def score (b:Ballot G) (k:Name P):=
 G.cost k.1 (b.args k) (b.out k)
private lemma compact {I:Type} (l:Ultrafilter I)
  (bs:I → Ballot G)
  (L:G.Limit l (fun i ↦ (bs i).model)):
  ∃ b:Ballot G, ∀ k x,(∀ᶠ i in l,score (bs i) k≤x) → b.score k≤x:=by
 let b:Ballot G:=
  { model:=L.target
    out:=fun k j ↦ L.lim (fun i ↦ (bs i).out k j)
    small:=fun k j ↦ L.small _ (fun i ↦ (bs i).small k j) }
 have E {s} (p:Pin P s):b.read p=L.lim (fun i ↦ (bs i).read p):=by
  rcases p with ⟨⟨_,_,rfl⟩,_⟩
  rfl
 refine ⟨b,fun k x h ↦ ?_⟩
 unfold score args
 simp only [E]
 exact L.cost_le k.1 (fun i ↦ (bs i).args k) (fun i ↦ (bs i).out k)
  (fun j ↦ ⟨_,fun i ↦ (bs i).small_read (input k j)⟩)
  (fun j ↦ ⟨_,fun i ↦ (bs i).small k j⟩)
  x h
private lemma optimal [LinearOrder (Name P)]
  (leaves : ∀ (k:Name P) j,(input k j).name<k)
  (b:Ballot G)
  (win : ∀ b':Ballot G, ∀ k,(∀ z<k,b'.score z≤b.score z) → b.score k≤b'.score k)
  (k:Name P) (m') (f:G.Map b.model m') (c:G.Out m' k.1)
  (hc : ∀ j,G.small (c j) (rad k)):
  b.score k≤G.cost k.1 (fun j ↦ f.send (b.args k j)) c:=by
 let b':Ballot G:=
  { model:=m'
    out:=Function.update (fun z:Name P ↦ fun j ↦ f.send (b.out z j)) k c
    small:=by
     intro z j
     by_cases h:z=k
     · subst z
       rw [Function.update_self]
       exact hc j
     rw [Function.update_of_ne h]
     exact f.small (b.small _ _) }
 have out₀:b'.out k=c:=by simp [b']
 have out₁ (z:Name P) (hz:z<k):b'.out z=fun j ↦ f.send (b.out z j):=
  by simp [b',hz.ne]
 have read₁ {s} (x:Pin P s) (hx:x.name<k):b'.read x=f.send (b.read x):=by
  rcases x with ⟨⟨t,j,rfl⟩,p⟩
  exact congrFun (out₁ _ hx) j
 have args₁ (z:Name P) (hz:z≤k):b'.args z=fun j ↦ f.send (b.args z j):=
  funext fun j ↦ read₁ _ ((leaves z j).trans_le hz)
 have old (z) (hz:z<k):b'.score z≤b.score z:=by
  rw [score,args₁ z hz.le,out₁ z hz]
  exact f.cost_le _ _ _
 have:=win b' k old
 unfold score at this
 rw [args₁ k le_rfl,out₀] at this
 exact this
private lemma robust [LinearOrder (Name P)]
  (leaves : ∀ (k:Name P) j,(input k j).name<k)
  (b:Ballot G)
  (win : ∀ b':Ballot G, ∀ k,(∀ z<k,b'.score z≤b.score z) → b.score k≤b'.score k):
  ∃ Y : ∀ s,Set (G.X b.model s),G.Robust Y:=by
 refine ⟨fun _ ↦ Set.range b.read, ?_⟩
 intro t a ha n
 choose x hx using ha
 let k:Name P:=⟨t, .mk n (fun j ↦ (x j).e) (fun j ↦ (x j).p)⟩
 have ea:b.args k=a:=funext hx
 refine ⟨b.out k,fun j ↦ ⟨⟨⟨⟨t,j,rfl⟩,k.2⟩,rfl⟩,b.small k j⟩,
  fun m' f c hc ↦ ?_⟩
 rw [← ea]
 exact optimal leaves b win k m' f c hc
end Ballot
variable (G)
lemma exists_robust [Nonempty M]
  (h : ∀ (I:Type) (l:Ultrafilter I),(∃ d:I → ℕ,Tendsto d (l:Filter I) atTop) →
   ∀ ms:I → M,Nonempty (G.Limit l ms)):
  ∃ (m:M) (Y : ∀ s,Set (G.X m s)),G.Robust Y:=by
 let r (p k:Name P) := ∃ j,(input k j).name=p
 have:WellFounded r:=wf P
 obtain ⟨s,hs,hw⟩:=WellFounded.exists_well_order_ge r
 let:=IsWellOrder.linearOrder s
 have:WellFoundedLT (Name P):=show WellFounded s from inferInstance
 obtain ⟨b,hb⟩:=lex_min (A:=Ballot G) Ballot.score (by
  intro I l d bs
  obtain ⟨L⟩:=h I l d (fun i ↦ (bs i).model)
  exact Ballot.compact l bs L)
 exact ⟨_,Ballot.robust (fun k j ↦ hs _ _ ⟨j,rfl⟩) b hb⟩
end Game
end BSD.H2.Sat
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2
universe u v
structure Tags (C:Type*) [Category C] [Preadditive C] [MonoidalCategory C]
  [SymmetricCategory C] where
 fiber:C → Type u
 mul {a b}:fiber a → fiber b → fiber (a ⊗ b)
 unit:fiber (𝟙_ C)
 ok {a b}:fiber a → fiber b → (a ⟶ b) → Prop
 id {a} (x:fiber a):ok x x (𝟙 _)
 comp {a b c} {x:fiber a} {y:fiber b} {z:fiber c} {f g}:
  ok x y f → ok y z g → ok x z (f ≫ g)
 zero {a b} (x:fiber a) (y:fiber b):ok x y 0
 add {a b} {x:fiber a} {y:fiber b} {f g}:ok x y f → ok x y g → ok x y (f+g)
 neg {a b} {x:fiber a} {y:fiber b} {f}:ok x y f → ok x y (-f)
 tensor {a b c d} {x:fiber a} {x':fiber b} {y:fiber c} {y':fiber d} {f g}:
  ok x x' f → ok y y' g → ok (mul x y) (mul x' y') (f ⊗ₘ g)
 assoc {a b c} (x:fiber a) (y:fiber b) (z:fiber c):
  ok (mul (mul x y) z) (mul x (mul y z)) (α_ _ _ _).hom ∧
  ok (mul x (mul y z)) (mul (mul x y) z) (α_ _ _ _).inv
 left {a} (x:fiber a):
  ok (mul unit x) x (λ_ _).hom∧ok x (mul unit x) (λ_ _).inv
 right {a} (x:fiber a):
  ok (mul x unit) x (ρ_ _).hom∧ok x (mul x unit) (ρ_ _).inv
 braid {a b} (x:fiber a) (y:fiber b):ok (mul x y) (mul y x) (β_ _ _).hom
variable {C:Type*} [Category C] [Preadditive C] [MonoidalCategory C]
 [SymmetricCategory C]
structure Tagged (T:Tags C) where
 obj:C
 tag:T.fiber obj
namespace Tagged
variable {T:Tags C}
instance:Category (Tagged T) where
 Hom X Y:={ f // T.ok X.tag Y.tag f }
 id _:=⟨𝟙 _,T.id _⟩
 comp f g:=⟨f.1 ≫ g.1,T.comp f.2 g.2⟩
 id_comp _:=Subtype.ext (Category.id_comp _)
 comp_id _:=Subtype.ext (Category.comp_id _)
 assoc _ _ _:=Subtype.ext (Category.assoc ..)
def homSubgroup (X Y:Tagged T):AddSubgroup (X.obj ⟶ Y.obj) :=
 { carrier:={ f | T.ok X.tag Y.tag f }
 , zero_mem':=T.zero ..
 , add_mem':=T.add
 , neg_mem':=T.neg }
instance:Preadditive (Tagged T) :=
 { homGroup X Y:=inferInstanceAs (AddCommGroup (homSubgroup X Y))
 , add_comp:=fun _ _ _ _ _ _ => Subtype.ext (Preadditive.add_comp ..)
 , comp_add:=fun _ _ _ _ _ _ => Subtype.ext (Preadditive.comp_add ..) }
def mkIso {X Y:Tagged T} (e:X.obj ≅ Y.obj)
  (h:T.ok X.tag Y.tag e.hom∧T.ok Y.tag X.tag e.inv):X ≅ Y where
 hom:=⟨e.hom,h.1⟩
 inv:=⟨e.inv,h.2⟩
 hom_inv_id:=Subtype.ext e.hom_inv_id
 inv_hom_id:=Subtype.ext e.inv_hom_id
instance:MonoidalCategory (Tagged T) where
 tensorObj X Y:=⟨_,T.mul X.tag Y.tag⟩
 tensorUnit:=⟨_,T.unit⟩
 tensorHom f g:=⟨_,T.tensor f.2 g.2⟩
 whiskerLeft X _ _ f:=⟨X.obj ◁ f.1,by rw [← id_tensorHom]; exact T.tensor (T.id _) f.2⟩
 whiskerRight f Y:=⟨f.1 ▷ Y.obj,by rw [← tensorHom_id]; exact T.tensor f.2 (T.id _)⟩
 associator _ _ _:=mkIso (α_ _ _ _) (T.assoc ..)
 leftUnitor _:=mkIso (λ_ _) (T.left ..)
 rightUnitor _:=mkIso (ρ_ _) (T.right ..)
 tensorHom_def:=by intros; exact Subtype.ext (tensorHom_def ..)
 id_tensorHom_id:=by intros; exact Subtype.ext (id_tensorHom_id ..)
 tensorHom_comp_tensorHom:=by intros; exact Subtype.ext (tensorHom_comp_tensorHom ..)
 whiskerLeft_id:=by intros; exact Subtype.ext (whiskerLeft_id ..)
 id_whiskerRight:=by intros; exact Subtype.ext (id_whiskerRight ..)
 associator_naturality:=by intros; exact Subtype.ext (associator_naturality ..)
 leftUnitor_naturality:=by intros; exact Subtype.ext (leftUnitor_naturality ..)
 rightUnitor_naturality:=by intros; exact Subtype.ext (rightUnitor_naturality ..)
 pentagon:=by intros; exact Subtype.ext (pentagon ..)
 triangle:=by intros; exact Subtype.ext (triangle ..)
open BraidedCategory SymmetricCategory in
instance:SymmetricCategory (Tagged T) where
 braiding _ _:=mkIso (β_ _ _) ⟨T.braid .., by
  rw [← braiding_swap_eq_inv_braiding]; exact T.braid ..⟩
 braiding_naturality_right:=by intros; exact Subtype.ext (braiding_naturality_right ..)
 braiding_naturality_left:=by intros; exact Subtype.ext (braiding_naturality_left ..)
 hexagon_forward:=by intros; exact Subtype.ext (hexagon_forward ..)
 hexagon_reverse:=by intros; exact Subtype.ext (hexagon_reverse ..)
 symmetry:=by intros; exact Subtype.ext (symmetry ..)
open MonoidalPreadditive in
instance [MonoidalPreadditive C]:MonoidalPreadditive (Tagged T) :=
 { whiskerLeft_zero:=by intros; exact Subtype.ext (whiskerLeft_zero ..)
 , whiskerLeft_add:=by intros; exact Subtype.ext (whiskerLeft_add ..)
 , zero_whiskerRight:=by intros; exact Subtype.ext (zero_whiskerRight ..)
 , add_whiskerRight:=by intros; exact Subtype.ext (add_whiskerRight ..) }
variable (T)
def forget:Tagged T ⥤ C where
 obj X:=X.obj
 map f:=f.1
instance:(forget T).Faithful where map_injective h:=Subtype.ext h
instance:(forget T).Additive where
instance:(forget T).Monoidal:=
 Functor.CoreMonoidal.toMonoidal
  { εIso := .refl _
    μIso:=fun _ _ => .refl _
    μIso_hom_natural_left:=by intro X Y f Z; change f.1 ▷ Z.obj ≫ 𝟙 _=𝟙 _ ≫ f.1 ▷ Z.obj; simp
    μIso_hom_natural_right:=by intro X Y Z f; change Z.obj ◁ f.1 ≫ 𝟙 _=𝟙 _ ≫ Z.obj ◁ f.1; simp
    associativity:=by intro X Y Z; change 𝟙 _ ▷ Z.obj ≫ 𝟙 _ ≫ (α_ X.obj Y.obj Z.obj).hom=(α_ X.obj Y.obj Z.obj).hom ≫ X.obj ◁ 𝟙 _ ≫ 𝟙 _; simp
    left_unitality:=by intro X; change (λ_ X.obj).hom=𝟙 _ ▷ X.obj ≫ 𝟙 _ ≫ (λ_ X.obj).hom; simp
    right_unitality:=by intro X; change (ρ_ X.obj).hom=X.obj ◁ 𝟙 _ ≫ 𝟙 _ ≫ (ρ_ X.obj).hom; simp }
open Functor.Monoidal in
@[simp] theorem forget_μ (X Y:Tagged T):μIso (forget T) X Y=Iso.refl _:=rfl
open Functor.Monoidal in
@[simp] theorem forget_ε:εIso (forget T)=Iso.refl _:=rfl
instance:(forget T).Braided where
 braided X Y:=by
  change 𝟙 _ ≫ (β_ X.obj Y.obj).hom=(β_ X.obj Y.obj).hom ≫ 𝟙 _
  simp
variable {D:Type*} [Category D] (F:D ⥤ C)
structure Lift where
 tag (X:D):T.fiber (F.obj X)
 map_ok {X Y} (f:X ⟶ Y):T.ok (tag X) (tag Y) (F.map f)
namespace Lift
variable {T F} (L:Lift T F)
def lift:D ⥤ Tagged T where
 obj X:=⟨_,L.tag X⟩
 map f:=⟨_,L.map_ok f⟩
 map_id _:=Subtype.ext (F.map_id _)
 map_comp _ _:=Subtype.ext (F.map_comp ..)
instance [Preadditive D] [F.Additive]:L.lift.Additive where
 map_add:=by intros; exact Subtype.ext (F.map_add ..)
variable [MonoidalCategory D]
section
variable [F.Monoidal]
open Functor.Monoidal
class Strong:Prop where
 μ (X Y:D):T.ok (T.mul (L.tag X) (L.tag Y)) (L.tag (X ⊗ Y)) (μIso F X Y).hom ∧
  T.ok (L.tag (X ⊗ Y)) (T.mul (L.tag X) (L.tag Y)) (μIso F X Y).inv
 ε:T.ok T.unit (L.tag (𝟙_ D)) (εIso F).hom ∧
  T.ok (L.tag (𝟙_ D)) T.unit (εIso F).inv
open Functor.LaxMonoidal
instance [L.Strong]:L.lift.Monoidal:=
 Functor.CoreMonoidal.toMonoidal
  { εIso:=mkIso (εIso F) (Strong.ε (L:=L))
    μIso:=fun X Y => mkIso (μIso F X Y) (Strong.μ (L:=L) X Y)
    μIso_hom_natural_left:=by intros; exact Subtype.ext (μ_natural_left F ..)
    μIso_hom_natural_right:=by intros; exact Subtype.ext (μ_natural_right F ..)
    associativity:=by intros; exact Subtype.ext (associativity F ..)
    left_unitality:=by intros; exact Subtype.ext (left_unitality F ..)
    right_unitality:=by intros; exact Subtype.ext (right_unitality F ..) }
end
instance [BraidedCategory D] [F.Braided] [L.Strong]:L.lift.Braided where
 braided _ _:=Subtype.ext (Functor.LaxBraided.braided (F:=F) ..)
end Lift
end Tagged
end BSD.H2
end CurveBSD
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2
open Set Filter Topology
structure Fence where
 posts:Set ℝ
 left : ∀ x, ∃ a∈posts,a<x
 right : ∀ x, ∃ a∈posts,x<a
 finite : ∀ a b,(posts∩Icc a b).Finite
namespace Fence
variable {G H:Fence} {a b c d x y z:ℝ}
def star (G:Fence) (x:ℝ):Set ℝ:=
 {y | ∀ a∈G.posts,(a<x → a≤y)∧(x<a → y≤a)}
lemma prev (G:Fence) (x) : ∃ a∈G.posts,a<x ∧ ∀ t∈G.posts,t<x → t≤a:=by
 obtain ⟨z,hz,hzx⟩:=G.left x
 obtain ⟨a,⟨ha,_,hax⟩,h⟩:=
  ((G.finite z x).subset (inter_subset_inter_right G.posts Ico_subset_Icc_self)
   ).isCompact.exists_isGreatest ⟨_,hz,le_rfl,hzx⟩
 refine ⟨_,ha,hax,fun t ht hx => ?_⟩
 rcases le_total z t with le|le
 · exact h ⟨ht,le,hx⟩
 · exact le.trans (h ⟨hz,le_rfl,hzx⟩)
lemma next (G:Fence) (x) : ∃ a∈G.posts,x<a ∧ ∀ t∈G.posts,x<t → a≤t:=by
 obtain ⟨z,hz,hzx⟩:=G.right x
 obtain ⟨a,⟨ha,hax,_⟩,h⟩:=
  ((G.finite x z).subset (inter_subset_inter_right G.posts Ioc_subset_Icc_self)
   ).isCompact.exists_isLeast ⟨_,hz,hzx,le_rfl⟩
 refine ⟨_,ha,hax,fun t ht hx => ?_⟩
 rcases le_total t z with le|le
 · exact h ⟨ht,hx,le⟩
 · exact (h ⟨hz,hzx,le_rfl⟩).trans le
lemma mem_star (G:Fence) (x):x∈G.star x:=
 fun _ _ => ⟨le_of_lt,le_of_lt⟩
lemma compact_star (G:Fence) (x):IsCompact (G.star x):=by
 obtain ⟨a,ha,ha',ha''⟩:=G.prev x
 obtain ⟨b,hb,hb',hb''⟩:=G.next x
 have eq:G.star x=Icc a b:=by
  ext z
  exact ⟨fun h => ⟨(h a ha).1 ha',(h b hb).2 hb'⟩,
   fun h _ ht => ⟨fun hx => (ha'' _ ht hx).trans h.1,fun hx => h.2.trans (hb'' _ ht hx)⟩⟩
 rw [eq]; exact isCompact_Icc
lemma eventually_star (G:Fence) (x) : ∀ᶠ y in 𝓝 x,G.star y⊆G.star x:=by
 obtain ⟨a,ha,ha',ha''⟩:=G.prev x
 obtain ⟨b,hb,hb',hb''⟩:=G.next x
 filter_upwards [Ioo_mem_nhds ha' hb'] with y hy z hz t ht using
  ⟨fun hx => (ha'' _ ht hx).trans ((hz a ha).1 hy.1),
   fun hx => ((hz b hb).2 hy.2).trans (hb'' _ ht hx)⟩
lemma braid (hab:a≤b) (hx:x∈G.star a) (hy:y∈G.star b)
  (hyx:y≤x):y∈G.star a∧x∈G.star b:=
 ⟨fun _ ht => ⟨fun h => (hy _ ht).1 (h.trans_le hab),fun h => hyx.trans ((hx _ ht).2 h)⟩,
  fun _ ht => ⟨fun h => ((hy _ ht).1 h).trans hyx,fun h => (hx _ ht).2 (hab.trans_lt h)⟩⟩
structure Gap (G:Fence) (a b:ℝ):Prop where
 left:a∈G.posts
 right:b∈G.posts
 lt:a<b
 free : ∀ t∈G.posts,t≤a∨b≤t
lemma gap (hx:x∉G.posts) : ∃ a b,G.Gap a b∧x∈Ioo a b:=by
 obtain ⟨a,ha,ha',ha''⟩:=G.prev x
 obtain ⟨b,hb,hb',hb''⟩:=G.next x
 refine ⟨a,b,⟨ha,hb,ha'.trans hb',fun t ht => ?_⟩,ha',hb'⟩
 exact (lt_or_gt_of_ne (ne_of_mem_of_not_mem ht hx)).imp (ha'' t ht) (hb'' t ht)
lemma Gap.notMem (h:G.Gap a b) (hx:x∈Ioo a b):x∉G.posts:=
 fun he => (h.free x he).elim hx.1.not_ge hx.2.not_ge
lemma Gap.star (h:G.Gap a b) (hx:x∈Ioo a b):G.star x=Icc a b:=by
 ext y
 refine ⟨fun hy => ⟨(hy a h.left).1 hx.1,(hy b h.right).2 hx.2⟩,fun hy t ht => ?_⟩
 exact ⟨fun lt => ((h.free t ht).resolve_right (lt.trans hx.2).not_ge).trans hy.1,
  fun lt => hy.2.trans ((h.free t ht).resolve_left (hx.1.trans lt).not_ge)⟩
lemma Gap.eq (h:G.Gap a b) (k:G.Gap c d) (hx:x∈Ioo a b) (hx':x∈Ioo c d):
  a=c∧b=d:=by
 have e:=(h.star hx).symm.trans (k.star hx')
 obtain ⟨h₁,h₂⟩:=(Icc_subset_Icc_iff h.lt.le).mp e.le
 obtain ⟨h₃,h₄⟩:=(Icc_subset_Icc_iff k.lt.le).mp e.ge
 exact ⟨h₃.antisymm h₁,h₂.antisymm h₄⟩
lemma Gap.free_right (h:G.Gap a b) (k:G.Gap c b):a=c:=
 le_antisymm ((k.free a h.left).resolve_right h.lt.not_ge)
  ((h.free c k.left).resolve_right k.lt.not_ge)
def Co (G:Fence) (x y:ℝ):Prop := ∀ a∈G.posts,x<a∧y<a∨a<x∧a<y
lemma Gap.co (h:G.Gap a b) (hx:x∈Ioo a b) (hy:y∈Ioo a b):G.Co x y:=
 fun _ ht => (h.free _ ht).symm.imp (fun le => ⟨hx.2.trans_le le,hy.2.trans_le le⟩)
  (fun le => ⟨le.trans_lt hx.1,le.trans_lt hy.1⟩)
lemma Co.star (h:G.Co x y):G.star x=G.star y:=by
 ext z
 unfold Fence.star
 simp only [Set.mem_ofPred]
 refine forall₂_congr fun t ht => ?_
 rcases h t ht with h'|h' <;> simp [h'.1,h'.2,h'.1.not_gt,h'.2.not_gt]
def Repeats (G:Fence) (L:ℝ):Prop:=
 ∀ (k:ℤ) (x:ℝ),x+k*L∈G.posts ↔ x∈G.posts
lemma Repeats.gap {L} (r:G.Repeats L) (h:G.Gap a b) (k:ℤ):
  G.Gap (a+k*L) (b+k*L):=
 ⟨(r _ _).mpr h.left,(r _ _).mpr h.right,by gcongr; exact h.lt,fun t ht =>
  (h.free (t-k*L) ((r k _).mp (by rwa [sub_add_cancel]))).imp
   (sub_le_iff_le_add.mp) (le_sub_iff_add_le.mp)⟩
def Fine (G:Fence) (δ:ℝ):Prop:=
 ∀ x, ∀ y∈G.star x, |x-y| ≤ δ
lemma Fine.relax (h:G.Fine a) (hab:a≤b):G.Fine b:=
 fun x y hy => (h x y hy).trans hab
lemma Fine.gap (h:G.Fine d) (g:G.Gap a b):b-a≤d:=by
 refine (le_abs_self _).trans (h b a fun t ht => ?_)
 exact ⟨fun lt => (g.free t ht).resolve_right lt.not_ge,fun lt => (g.lt.trans lt).le⟩
def union (G H:Fence):Fence where
 posts:=G.posts∪H.posts
 left x:=by obtain ⟨_,ha,hax⟩:=G.left x; exact ⟨_,.inl ha,hax⟩
 right x:=by obtain ⟨_,ha,hax⟩:=G.right x; exact ⟨_,.inl ha,hax⟩
 finite a b:=by
  rw [union_inter_distrib_right]
  exact (G.finite a b).union (H.finite a b)
lemma union_left (G H:Fence):G.posts⊆(G.union H).posts:=subset_union_left
lemma union_right (G H:Fence):H.posts⊆(G.union H).posts:=subset_union_right
lemma Repeats.union {L} (h:G.Repeats L) (k:H.Repeats L):(G.union H).Repeats L:=
 fun _ _ => or_congr (h _ _) (k _ _)
section
private lemma stride (hd:0<d) (x:ℝ):
  ∃ k:ℤ,x<k*d∧k*d≤x+d:=by
 refine ⟨⌊x/d⌋ + 1, ?_⟩
 rw [Int.cast_add,Int.cast_one]
 exact ⟨(div_lt_iff₀ hd).mp (Int.lt_floor_add_one _),by
  rw [add_mul,one_mul]; exact add_le_add_left ((le_div_iff₀ hd).mp (Int.floor_le _)) _⟩
private lemma stride' (hd:0<d) (x:ℝ):
  ∃ k:ℤ,k*d<x∧x≤k*d+d:=by
 obtain ⟨k,h₁,h₂⟩:=stride hd (-x)
 exact ⟨-k,by rw [Int.cast_neg,neg_mul]; constructor <;> linarith⟩
def lattice (hd:0<d) (a:ℝ):Fence where
 posts:=range (fun k:ℤ => k*d+a)
 left x:=by
  obtain ⟨k,h,_⟩:=stride' hd (x-a)
  exact ⟨_,mem_range_self k,lt_sub_iff_add_lt.mp h⟩
 right x:=by
  obtain ⟨k,h,_⟩:=stride hd (x-a)
  exact ⟨_,mem_range_self k,sub_lt_iff_lt_add.mp h⟩
 finite x y:=by
  obtain ⟨j,h,_⟩:=stride' hd (x-a)
  obtain ⟨k,i,_⟩:=stride hd (y-a)
  apply ((finite_Icc j k).image (fun k:ℤ => k*d+a)).subset
  rintro _ ⟨⟨l,rfl⟩,hxl,hly⟩
  refine ⟨l,⟨?_,?_⟩,rfl⟩
  · exact_mod_cast (mul_le_mul_iff_of_pos_right hd).mp (h.le.trans (sub_le_iff_le_add.mpr hxl))
  · exact_mod_cast (mul_le_mul_iff_of_pos_right hd).mp ((le_sub_iff_add_le.mpr hly).trans i.le)
lemma mem_lattice (hd:0<d) (a:ℝ):a∈(lattice hd a).posts:=
 ⟨0,by simp⟩
lemma repeats_lattice (hd:0<d) (a:ℝ):(lattice hd a).Repeats d:=by
 intro k x
 constructor
 · rintro ⟨j,hj⟩
   exact ⟨j-k,by beta_reduce; rw [Int.cast_sub,sub_mul]; linarith⟩
 · rintro ⟨j,rfl⟩
   exact ⟨j+k,by beta_reduce; rw [Int.cast_add,add_mul]; ring⟩
lemma exists_posts (hd:0<d) {S:Set ℝ} (h:S.Finite):
  ∃ G:Fence,S⊆G.posts∧G.Repeats d:=by
 induction S,h using Finite.induction_on with
 | empty => exact ⟨_,empty_subset _,repeats_lattice hd 0⟩
 | @insert a S _ _ ih =>
   obtain ⟨G,h,r⟩:=ih
   exact ⟨G.union (lattice hd a),insert_subset (Or.inr (mem_lattice hd a)) (h.trans (union_left ..)),
    r.union (repeats_lattice hd a)⟩
end
def dyadic (hd:0<d) (n:ℕ):Fence:=lattice (d:=d/2^n) (by positivity) 0
lemma fine_dyadic (hd:0<d) (n:ℕ):(dyadic hd n).Fine (d/2^n):=by
 intro x y hy
 have pos:0<d/2^n:=by positivity
 obtain ⟨j,hj,hj'⟩:=stride pos x
 obtain ⟨k,hk,hk'⟩:=stride' pos x
 rw [abs_le]
 constructor
 · linarith [(hy _ ⟨j,add_zero _⟩).2 hj]
 · linarith [(hy _ ⟨k,add_zero _⟩).1 hk]
lemma repeats_dyadic (hd:0<d) (n:ℕ):(dyadic hd n).Repeats d:=by
 intro k x
 have e:(k:ℝ)*d=((k*2^n:ℤ):ℝ)*(d/2^n):=by
  push_cast; field_simp
 rw [e]
 exact repeats_lattice ..
lemma eventually_fine (hd:0<d) (ha:0<a):
  ∀ᶠ n in atTop,(dyadic hd n).Fine a:=by
 filter_upwards [(tendsto_const_nhds (x:=d) |>.div_atTop
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).eventually
  (ge_mem_nhds ha)] with n hn using (fine_dyadic hd n).relax hn
def val (G:Fence) (f:ℝ → ℝ) (x:ℝ):ℝ:=sInf (f '' G.star x)
variable {f:ℝ → ℝ}
lemma Co.val (h:G.Co x y) (f:ℝ → ℝ):G.val f x=G.val f y:=by
 unfold Fence.val
 rw [h.star]
lemma least (G:Fence) (hf:LowerSemicontinuous f) (x):
  IsLeast (f '' G.star x) (G.val f x):=by
 obtain ⟨t,ht,hmin⟩:=(hf.lowerSemicontinuousOn _).exists_isMinOn
  ⟨_,G.mem_star x⟩ (G.compact_star x)
 have h:IsLeast (f '' G.star x) (f t):=by
  refine ⟨⟨_,ht,rfl⟩, ?_⟩
  rintro _ ⟨_,h,rfl⟩
  exact hmin h
 rwa [val,h.csInf_eq]
lemma val_le (hf:LowerSemicontinuous f) (hy:y∈G.star x):
  G.val f x≤f y:=
 (G.least hf x).2 ⟨_,hy,rfl⟩
lemma vals (hf:LowerSemicontinuous f) (h:H.star y⊆G.star x):
  G.val f x≤H.val f y:=(G.least hf x).2 (image_mono h (H.least hf y).1)
lemma lsc (G:Fence) (hf:LowerSemicontinuous f):LowerSemicontinuous (G.val f):=
 fun x _ hx => (G.eventually_star x).mono fun _ sub => hx.trans_le (vals hf sub)
lemma selector (G:Fence) (hf:LowerSemicontinuous f):
  ∃ s,Monotone s∧G.val f=f∘s:=by
 have ex (x) : ∃ t,IsLeast (G.star x∩f ⁻¹' Iic (G.val f x)) t:=by
  obtain ⟨t,ht,he⟩:=(G.least hf x).1
  exact ((G.compact_star x).inter_right (hf.isClosed_preimage _)).exists_isLeast ⟨_,ht,he.le⟩
 choose s hs using ex
 have mem x:=(hs x).1.1
 have eq x:G.val f x=f (s x):=le_antisymm (val_le hf (mem x)) (hs x).1.2
 refine ⟨s,fun x y h => ?_,funext eq⟩
 rcases le_total (s x) (s y) with le|le
 · exact le
 obtain ⟨hy,hx⟩:=braid h (mem x) (mem y) le
 exact (hs x).2 ⟨hy,(eq y).ge.trans ((val_le hf hx).trans (eq x).ge)⟩
lemma tendsto_dyadic (hd:0<d) (hf:LowerSemicontinuous f) (x):
  Tendsto (fun n => (dyadic hd n).val f x) atTop (𝓝 (f x)):=by
 refine tendsto_order.2 ⟨fun a ha => ?_,fun b hb => Eventually.of_forall fun n =>
  (val_le hf (mem_star _ _)).trans_lt hb⟩
 obtain ⟨ε,hε,h⟩:=Metric.mem_nhds_iff.mp (hf x a ha)
 filter_upwards [eventually_fine hd (half_pos hε)] with n hn
 obtain ⟨y,hy,e⟩:=((dyadic hd n).least hf x).1
 rw [← e]
 exact h (by rw [Metric.mem_ball,dist_comm,Real.dist_eq]; exact (hn _ _ hy).trans_lt (half_lt_self hε))
end Fence
end CurveBSD.BSD.P2
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Test
open MeasureTheory Topology TopologicalSpace Set Filter
open scoped CompactlySupported
variable {X:Type*} [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
omit [SecondCountableTopology X] in
lemma cutoff {s:Set X} (hs:IsCompact s):
  ∃ f:C_c(X,ℝ),0≤f ∧ ∀ x∈s,f x=1:=by
 obtain ⟨f,h,_,hc,r⟩:=exists_continuous_one_zero_of_isCompact hs isClosed_empty (by simp)
 exact ⟨⟨f,hc⟩,fun x => (r x).1,fun _ hx => h hx⟩
private def Gap {V:Type*} [AddCommGroup V] [PartialOrder V] [Module ℝ V]
  (f g b:V) (δ:ℝ):Prop:=
 f-g≤δ•b∧g-f≤δ•b
private def Rich (tests:ℕ → C_c(X,ℝ)):Prop:=
 ∀ f, ∃ i, ∀ δ>(0:ℝ), ∃ j,Gap f (tests j) (tests i) δ
private lemma rich : ∃ tests:ℕ → C_c(X,ℝ),Rich tests:=by
 let K:=CompactExhaustion.choice X
 choose b nn one using fun n => cutoff (K.isCompact n)
 let dense:=denseSeq C(X,ℝ)
 let bank:ℕ⊕(ℕ×ℕ) → C_c(X,ℝ)
  | .inl n => b n
  | .inr (n,m) =>
    ⟨(b n).toContinuousMap*dense m,(b n).hasCompactSupport.mul_right⟩
 obtain ⟨e,he⟩:=exists_surjective_nat (ℕ⊕(ℕ×ℕ))
 use bank∘e
 intro f
 obtain ⟨n,hn⟩:=K.exists_superset_of_isCompact f.hasCompactSupport
 obtain ⟨i,hi⟩:=he (.inl n)
 refine ⟨i,fun δ hδ => ?_⟩
 have ht:Tendsto (fun g => g) (𝓝 f.toContinuousMap) (𝓝 f.toContinuousMap):=tendsto_id
 rw [ContinuousMap.tendsto_iff_forall_isCompact_tendstoUniformlyOn] at ht
 have evt:=Metric.tendstoUniformlyOn_iff.mp (ht _ (b n).hasCompactSupport) δ hδ
 obtain ⟨_,close,m,rfl⟩:=mem_closure_iff_nhds.mp (denseRange_denseSeq C(X,ℝ) _) _ evt
 obtain ⟨j,hj⟩:=he (.inr (n,m))
 use j
 rw [Function.comp_apply,Function.comp_apply,hi,hj]
 have bound (x) : |f x-b n x*dense m x| ≤ δ*b n x:=by
  have e:b n x*f x=f x:=by
   by_cases hz:f x=0
   · rw [hz,mul_zero]
   · rw [one n x (hn (subset_closure hz)),one_mul]
  have hx:0≤b n x:=nn n x
  rw [← e, ← mul_sub,abs_mul,abs_of_nonneg hx,mul_comm δ]
  rcases hx.eq_or_lt with h|h
  · simp [← h]
  · exact mul_le_mul_of_nonneg_left (close x (subset_closure h.ne')).le hx
 exact ⟨fun x => (le_abs_self _).trans (bound x),fun x => (le_abs_self _).trans
  ((abs_sub_comm _ _).trans_le (bound x))⟩
variable {V W:Type*} [AddCommGroup V] [PartialOrder V] [Module ℝ V]
 [AddCommGroup W] [PartialOrder W] [Module ℝ W]
variable {Ω:Type*} [MeasurableSpace Ω] {μ:Measure Ω}
private lemma Gap.map {x y b:V} {δ} (h:Gap x y b δ) (A:V →ₚ[ℝ] W):
  Gap (A x) (A y) (A b) δ:=by
 simpa only [Gap, ← map_sub, ← map_smul] using!
  And.intro (A.monotone h.1) (A.monotone h.2)
private lemma Gap.ae {x y b:Lp ℝ 1 μ} {δ} (h:Gap x y b δ):
  ∀ᵐ ω ∂μ,Gap (x ω) (y ω) (b ω) δ:=by
 filter_upwards [(Lp.coeFn_le _ _).mpr h.1,(Lp.coeFn_le _ _).mpr h.2,
  Lp.coeFn_sub x y,Lp.coeFn_sub y x,Lp.coeFn_smul δ b] with ω h₁ h₂ e₁ e₂ e
 rw [e₁,e] at h₁
 rw [e₂,e] at h₂
 exact ⟨h₁,h₂⟩
private lemma close_limit {a b:ℝ} {g:ℕ → ℝ} (h : ∀ n,Gap a (g n) b (1/(n+1))):
  Tendsto g atTop (𝓝 a):=by
 rw [tendsto_iff_dist_tendsto_zero]
 refine squeeze_zero (g:=fun n:ℕ => 1/((n:ℝ)+1)*b)
  (fun _ => dist_nonneg) (fun n => ?_) ?_
 · rw [Real.dist_eq,abs_le,neg_le,neg_sub]
   exact h n
 · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const b
private lemma approach {Y:Ω → ℕ → ℝ} (hY:Measurable Y) {y}
  (hy:y∈(μ.map Y).support):
  ∃ l:Ultrafilter Ω,(l:Filter Ω)≤ae μ∧Tendsto Y l (𝓝 y):=by
 let f:=ae μ⊓comap Y (𝓝 y)
 have:f.NeBot:=by
  refine inf_neBot_iff.mpr ?_
  rintro s hs t ⟨u,hu,hut⟩
  obtain ⟨v,hv,o,yv⟩:=mem_nhds_iff.mp hu
  have pos:=(Measure.mem_support_iff_forall _).mp hy v (o.mem_nhds yv)
  rw [Measure.map_apply hY o.measurableSet] at pos
  by_contra hn
  have hsub:Y ⁻¹' v⊆sᶜ:=fun ⦃ω⦄ hω h => hn ⟨ω,h,hut (hv hω)⟩
  exact pos.ne' (measure_mono_null hsub hs)
 exact ⟨Ultrafilter.of f,(Ultrafilter.of_le f).trans inf_le_left,
  tendsto_iff_comap.mpr ((Ultrafilter.of_le f).trans inf_le_right)⟩
private lemma extend {t:ℕ → V}
  (rich : ∀ f, ∃ i, ∀ δ>(0:ℝ), ∃ j,Gap f (t j) (t i) δ)
  (A:V →ₚ[ℝ] Lp ℝ 1 μ) (l:Ultrafilter Ω) (hl:(l:Filter Ω)≤ae μ)
  (z:ℕ → ℝ) (hz : ∀ i,Tendsto (A (t i)) l (𝓝 (z i))):
  ∃ B:V →ₚ[ℝ] ℝ, ∀ i,B (t i)=z i:=by
 have conv (f:V) : ∃ x,Tendsto (A f) l (𝓝 x):=by
  obtain ⟨i,h⟩:=rich f
  obtain ⟨j,hj⟩:=h 1 one_pos
  obtain ⟨a,ha⟩:=exists_lt (z j-z i)
  obtain ⟨b,hb⟩:=exists_gt (z j+z i)
  have ev : ∀ᶠ ω in (l:Filter Ω),A f ω∈Icc a b:=by
   filter_upwards [(hj.map A).ae.filter_mono hl,
    ((hz j).sub (hz i)).eventually (le_mem_nhds ha),
    ((hz j).add (hz i)).eventually (ge_mem_nhds hb)] with ω hω hl' hu'
   simp only [Gap,one_smul] at hω
   exact ⟨hl'.trans (sub_le_comm.mp hω.2),(sub_le_iff_le_add'.mp hω.1).trans hu'⟩
  obtain ⟨x,_,hx⟩:=(isCompact_Icc (a:=a) (b:=b)).ultrafilter_le_nhds
   (l.map (A f)) (le_principal_iff.mpr ev)
  exact ⟨x,hx⟩
 choose B hB using conv
 refine ⟨{ toFun:=B,map_add' := ?_,map_smul' := ?_,monotone' := ?_ },
  fun i => tendsto_nhds_unique (hB _) (hz i)⟩
 · intro f g
   refine tendsto_nhds_unique_of_eventuallyEq (hB _) ((hB _).add (hB _)) ?_
   rw [map_add]
   exact (Lp.coeFn_add _ _).filter_mono hl
 · intro r f
   refine tendsto_nhds_unique_of_eventuallyEq (hB _) ((hB _).const_smul r) ?_
   rw [map_smul]
   exact (Lp.coeFn_smul _ _).filter_mono hl
 · intro f g h
   exact le_of_tendsto_of_tendsto (hB f) (hB g)
    (((Lp.coeFn_le _ _).mpr (A.monotone h)).filter_mono hl)
lemma versions (A:C_c(X,ℝ) →ₚ[ℝ] Lp ℝ 1 μ):
  ∃ B:Ω → (C_c(X,ℝ) →ₚ[ℝ] ℝ),
   ∀ f,Measurable (fun ω => B ω f)∧(A f:Ω → ℝ) =ᵐ[μ] (fun ω => B ω f):=by
 classical
 obtain ⟨t,ht⟩:=rich (X:=X)
 let Y ω i:=A (t i) ω
 have hY:Measurable Y:=Measurable.of_eval fun _ => (Lp.stronglyMeasurable _).measurable
 let s:=Y ⁻¹' (μ.map Y).support
 have meas:MeasurableSet s:=Measure.isClosed_support.measurableSet.preimage hY
 have conull : ∀ᵐ ω ∂μ,ω∈s:=ae_of_ae_map hY.aemeasurable Measure.support_mem_ae
 have ex (ω) : ∃ P:C_c(X,ℝ) →ₚ[ℝ] ℝ, ∀ i,P (t i)=if ω∈s then Y ω i else 0:=by
  by_cases h:ω∈s
  · obtain ⟨l,hl,hy⟩:=approach hY h
    simpa [h] using extend ht A l hl (Y ω) (tendsto_pi_nhds.mp hy)
  · exact ⟨0,fun _ => (ite_eq_right h).symm⟩
 choose B hB using ex
 refine ⟨B,fun f => ?_⟩
 obtain ⟨i,hi⟩:=ht f
 choose j hj using fun n:ℕ => hi (1/(n+1)) (by positivity)
 have lim (ω):Tendsto (fun n => B ω (t (j n))) atTop (𝓝 (B ω f)):=
  close_limit fun n => (hj n).map (B ω)
 constructor
 · apply measurable_of_tendsto_metrizable (f:=fun n ω => B ω (t (j n))) _ (tendsto_pi_nhds.mpr lim)
   intro n
   simp_rw [hB]
   exact Measurable.ite meas ((measurable_pi_apply _).comp hY) measurable_const
 · filter_upwards [conull,ae_all_iff.mpr (fun n => ((hj n).map A).ae)] with ω hω h
   exact tendsto_nhds_unique_of_eventuallyEq (close_limit h) (lim ω)
    (Eventually.of_forall fun n => ((hB ω _).trans (ite_eq_left hω)).symm)
end CurveBSD.BSD.P2.Wild.Test
end
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Test
open ProbabilityTheory MeasureTheory Set Function Filter Topology
open scoped CompactlySupported
variable {Ω X:Type*} [MeasurableSpace Ω]
variable [TopologicalSpace X] [LocallyCompactSpace X] [T2Space X] [SecondCountableTopology X]
 [MeasurableSpace X] [BorelSpace X]
private lemma measurable_compact (ν:Ω → Measure X) [∀ ω,IsLocallyFiniteMeasure (ν ω)]
  (h : ∀ f:C_c(X,ℝ),Measurable fun ω => ∫ x,f x ∂ν ω)
  {s:Set X} (hs:IsCompact s):Measurable (fun ω => ν ω s):=by
 obtain ⟨b,hb,one⟩:=cutoff hs
 have:=hs.isClosed.isOpen_compl.locallyCompactSpace
 let K:=CompactExhaustion.choice ↥(sᶜ)
 choose f here away hc r using fun n => exists_continuous_one_zero_of_isCompact hs
  ((K.isCompact n).image continuous_subtype_val).isClosed
  (disjoint_left.mpr (by rintro _ hx ⟨y,_,rfl⟩; exact y.property hx))
 let g (n:ℕ):=b*(⟨f n,hc n⟩:C_c(X,ℝ))
 apply measurable_of_tendsto_metrizable (fun n => (h (g n)).ennreal_ofReal)
 apply tendsto_pi_nhds.mpr
 intro ω
 rw [← ofReal_measureReal hs.measure_ne_top, ← integral_indicator_one hs.measurableSet]
 apply ENNReal.tendsto_ofReal
 apply tendsto_integral_of_dominated_convergence b
  (fun n => (g n).integrable.1) b.integrable
 · intro n
   filter_upwards with x
   have z:0≤b x:=hb x
   change ‖b x*f n x‖ ≤ _
   rw [Real.norm_of_nonneg (mul_nonneg z (r n x).1)]
   exact mul_le_of_le_one_right z (r n x).2
 · filter_upwards with x
   refine tendsto_const_nhds.congr' ?_
   change (fun _ => s.indicator 1 x) =ᶠ[atTop] (fun n => b x*f n x)
   by_cases hx:x∈s
   · filter_upwards with n
     rw [here n hx,one x hx,indicator_of_mem hx,one_mul]
   · let y : ↥(sᶜ):=⟨x,hx⟩
     obtain ⟨m,hm⟩:=mem_iUnion.mp (show y ∈ ⋃ m,K m from K.iUnion_eq.symm ▸ mem_univ y)
     filter_upwards [eventually_ge_atTop m] with n hn
     rw [indicator_of_notMem hx,away n ⟨y,K.subset hn hm,rfl⟩,Pi.zero_apply,mul_zero]
private lemma kernel_measurable (ν:Ω → Measure X) [∀ ω,IsLocallyFiniteMeasure (ν ω)]
  (h : ∀ f:C_c(X,ℝ),Measurable fun ω => ∫ x,f x ∂ν ω):
  Measurable ν:=by
 have loc {t:Set X} (ht:IsCompact t):Measurable (fun ω => (ν ω).restrict t):=by
  have key (s:Set X) (hs:IsClosed s):Measurable (fun ω => (ν ω).restrict t s):=by
   simp_rw [Measure.restrict_apply hs.measurableSet]
   exact measurable_compact ν h (ht.inter_left hs)
  have : ∀ ω,IsFiniteMeasure ((ν ω).restrict t):=
   fun _ => ⟨by simpa using ht.measure_lt_top⟩
  exact Measurable.measure_of_isPiSystem
   (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed) isPiSystem_isClosed key
   (key _ isClosed_univ)
 refine Measure.measurable_measure.mpr fun s hs => ?_
 let K:=CompactExhaustion.choice X
 have eq (ω):ν ω s = ⨆ n,(ν ω).restrict (K n) s:=by
  simp_rw [Measure.restrict_apply hs]
  rw [← Monotone.measure_iUnion, ← inter_iUnion,K.iUnion_eq,inter_univ]
  exact fun _ _ hn => inter_subset_inter_right _ (K.subset hn)
 simp_rw [eq]
 exact Measurable.iSup fun n => Measure.measurable_measure.mp (loc (K.isCompact n)) _ hs
section
variable {Y:Type*} [MeasurableSpace Y] {ξ:Kernel Ω Y} {μ:Measure Ω} {f:Y → ℝ}
lemma expectation (hf:Integrable f (ξ ∘ₘ μ)):
  ∫ ω, ∫ y,f y ∂ξ ω ∂μ = ∫ y,f y ∂(ξ ∘ₘ μ):=by
 rw [Measure.comp_eq_comp_const_apply] at hf ⊢
 exact (Kernel.integral_comp hf).symm
lemma expectation_integrable (hf:Integrable f (ξ ∘ₘ μ)):
  Integrable (fun ω => ∫ y,f y ∂ξ ω) μ:=by
 rw [Measure.comp_eq_comp_const_apply] at hf
 exact hf.integral_comp
private def observe (f:Y → ℝ) (hf:Integrable f (ξ ∘ₘ μ)):Lp ℝ 1 μ:=
 (expectation_integrable hf).toL1 _
private lemma observe_ae (hf:Integrable f (ξ ∘ₘ μ)):
  (observe f hf:Ω → ℝ) =ᵐ[μ] (fun ω => ∫ y,f y ∂ξ ω):=
 (expectation_integrable hf).coeFn_toL1
private lemma contraction {g:Y → ℝ} (hf:Integrable f (ξ ∘ₘ μ)) (hg:Integrable g (ξ ∘ₘ μ)):
  dist (observe f hf) (observe g hg) ≤ ∫ y, ‖f y-g y‖ ∂(ξ ∘ₘ μ):=by
 rw [L1.dist_eq_integral_dist, ← expectation (f:=fun y => ‖f y-g y‖) (hf.sub hg).norm]
 simp_rw [dist_eq_norm]
 apply integral_mono_ae (((L1.integrable_coeFn _).sub (L1.integrable_coeFn _)).norm)
  (expectation_integrable (hf.sub hg).norm)
 filter_upwards [observe_ae hf,observe_ae hg,
  Measure.ae_integrable_of_integrable_comp hf,Measure.ae_integrable_of_integrable_comp hg]
  with ω e e' i i'
 rw [Pi.sub_apply,e,e', ← integral_sub i i']
 exact norm_integral_le_integral_norm _
end
variable (γ:Measure X) [IsLocallyFiniteMeasure γ]
private def test:C_c(X,ℝ) →ₚ[ℝ] Lp ℝ 1 γ where
 toFun f:=f.integrable.toL1 _
 map_add' f g:=Integrable.toL1_add _ _ f.integrable g.integrable
 map_smul' r f:=Integrable.toL1_smul _ f.integrable r
 monotone':=by
  intro f g h
  rw [← Lp.coeFn_le]
  filter_upwards [(f.integrable (μ:=γ)).coeFn_toL1,(g.integrable (μ:=γ)).coeFn_toL1] with x e e'
  exact e.trans_le ((h x).trans_eq e'.symm)
private lemma ae_test (f:C_c(X,ℝ)):(test γ f:X → ℝ) =ᵐ[γ] f:=f.integrable.coeFn_toL1
variable {γ} {μ:Measure Ω}
variable (D:Lp ℝ 1 γ →L[ℝ] Lp ℝ 1 μ)
variable (mass : ∀ f, ∫ ω,D f ω ∂μ = ∫ x,f x ∂γ)
private def OnTests (ξ:Kernel Ω X):Prop:=
 ∀ f:C_c(X,ℝ),(D (test γ f):Ω → ℝ) =ᵐ[μ] (fun ω => ∫ x,f x ∂ξ ω)
include mass in
private lemma mean {ξ:Kernel Ω X} (hlf : ∀ ω,IsLocallyFiniteMeasure (ξ ω)) (repr:OnTests D ξ):
  ξ ∘ₘ μ=γ:=by
 have:IsFiniteMeasureOnCompacts (ξ ∘ₘ μ):=by
  refine ⟨fun s hs => ?_⟩
  obtain ⟨f,hf,h⟩:=cutoff hs
  have i:Integrable f (ξ ∘ₘ μ):=by
   refine (Measure.integrable_comp_iff f.continuous.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall fun ω => f.integrable, ?_⟩
   have e (x) : ‖f x‖ = f x:=Real.norm_of_nonneg (hf x)
   change Integrable (fun ω => ∫ x, ‖f x‖ ∂ξ ω) μ
   simp_rw [e]
   exact (L1.integrable_coeFn _).congr (repr f)
  exact (measure_mono (fun x hx => show 1≤f x from (h x hx).ge)).trans_lt
   (i.measure_ge_lt_top one_pos)
 have:IsLocallyFiniteMeasure (ξ ∘ₘ μ):=isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
 refine Measure.ext_of_integral_eq_on_compactlySupported fun f => ?_
 rw [← expectation f.integrable, ← integral_congr_ae (repr f),mass]
 exact integral_congr_ae (ae_test γ f)
private lemma represent {ξ:Kernel Ω X} (repr:OnTests D ξ) (mean:ξ ∘ₘ μ=γ)
  (f:Lp ℝ 1 γ) (g:X → ℝ) (hg:(f:X → ℝ) =ᵐ[γ] g):
  (D f:Ω → ℝ) =ᵐ[μ] (fun ω => ∫ x,g x ∂ξ ω):=by
 have i:Integrable g γ:=(L1.integrable_coeFn f).congr hg
 have i':Integrable g (ξ ∘ₘ μ):=mean.symm ▸ i
 suffices D f=observe g i' by rw [this]; exact observe_ae i'
 apply dist_eq_zero.mp
 apply le_antisymm _ dist_nonneg
 refine (le_of_forall_pos_le_add fun ε hε => ?_)
 obtain ⟨δ,hδ,cont⟩:=Metric.continuous_iff.mp D.continuous f (ε/2) (by positivity)
 obtain ⟨a,ka,b,ca,_⟩:=i.exists_hasCompactSupport_integral_sub_le
  (by positivity : 0 < min (δ/2) (ε/2))
 let F:C_c(X,ℝ):=⟨⟨a,ca⟩,ka⟩
 have I:Integrable F (ξ ∘ₘ μ):=by rw [mean]; exact F.integrable
 have eq:D (test γ F)=observe F I:=Lp.ext ((repr F).trans (observe_ae I).symm)
 have d:dist f (test γ F)<δ:=by
  rw [L1.dist_eq_integral_dist]
  refine lt_of_eq_of_lt (integral_congr_ae ?_) (((le_min_iff.mp b).1).trans_lt (half_lt_self hδ))
  filter_upwards [hg,ae_test γ F] with x e e'
  rw [dist_eq_norm,e,e']
  rfl
 have d₁:=cont _ (by rwa [dist_comm]:dist (test γ F) f<δ)
 have d₂:dist (observe g i') (D (test γ F))≤ε/2:=by
  rw [eq]
  refine (contraction i' I).trans ?_
  rw [mean]
  exact (le_min_iff.mp b).2
 refine (dist_triangle _ (D (test γ F)) _).trans ?_
 rw [dist_comm (D f),dist_comm _ (observe g i')]
 exact (add_le_add d₁.le d₂).trans (by simp)
lemma kernel
  (mono:Monotone D) (cost : ∀ f, ∫ ω,D f ω ∂μ = ∫ x,f x ∂γ):
  ∃ ξ:Kernel Ω X,
   (∀ ω,IsLocallyFiniteMeasure (ξ ω))∧ξ ∘ₘ μ=γ ∧
   ∀ (f:Lp ℝ 1 γ) (g:X → ℝ),(f:X → ℝ) =ᵐ[γ] g →
    (D f:Ω → ℝ) =ᵐ[μ] (fun ω => ∫ x,g x ∂ξ ω):=by
 obtain ⟨B,hB⟩:=versions ((PositiveLinearMap.mk D.toLinearMap mono).comp (test γ))
 let ν (ω):=RealRMK.rieszMeasure (B ω)
 have lf : ∀ ω,IsLocallyFiniteMeasure (ν ω):=by unfold ν; infer_instance
 have e (ω) (f:C_c(X,ℝ)) : ∫ x,f x ∂ν ω=B ω f:=RealRMK.integral_rieszMeasure _ _
 have meas:=kernel_measurable ν (fun f => by simp_rw [e]; exact (hB f).1)
 let ξ:Kernel Ω X:=⟨ν,meas⟩
 have repr:OnTests D ξ:=fun f =>
  (hB f).2.trans (Eventually.of_forall fun ω => (e ω f).symm)
 have avg:=mean D cost lf repr
 exact ⟨ξ,lf,avg,represent D repr avg⟩
lemma kernelOn {ν:Measure X} {s:Set X} (hs:IsOpen s) (hne:s.Nonempty)
  (full:s∈ae ν) (lf : ∀ K,IsCompact K → K⊆s → ν K<⊤)
  (A:Lp ℝ 1 ν →L[ℝ] Lp ℝ 1 μ) (mono:Monotone A)
  (cost : ∀ f, ∫ ω,A f ω ∂μ = ∫ x,f x ∂ν):
  ∃ ξ:Kernel Ω X,
   (∀ ω K,IsCompact K → K⊆s → ξ ω K<⊤)∧(∀ ω,ξ ω sᶜ=0) ∧
   ξ ∘ₘ μ=ν ∧
   ∀ (f:Lp ℝ 1 ν) (g:X → ℝ),(f:X → ℝ) =ᵐ[ν] g →
    (A f:Ω → ℝ) =ᵐ[μ] (fun ω => ∫ x,g x ∂ξ ω):=by
 have:=hs.locallyCompactSpace
 let v:s → X:=Subtype.val
 have hv:MeasurableEmbedding v:=MeasurableEmbedding.subtype_coe hs.measurableSet
 obtain ⟨r,hr,e⟩:=hv.exists_measurable_extend measurable_id (fun _ => hne.coe_sort)
 have e':v∘r =ᵐ[ν] id:=by
  filter_upwards [full] with x hx
  exact congrArg v (congrFun e ⟨x,hx⟩)
 let m:=ν.map r
 have R:MeasurePreserving r ν m:=⟨hr,rfl⟩
 have V:MeasurePreserving v m ν:=by
  refine ⟨hv.measurable, ?_⟩
  unfold m
  rw [Measure.map_map hv.measurable hr,Measure.map_congr e',Measure.map_id]
 have:IsFiniteMeasureOnCompacts m:=by
  refine ⟨fun K hK => ?_⟩
  have c:=hK.image continuous_subtype_val
  have p:=V.measure_preimage c.measurableSet.nullMeasurableSet
  rw [preimage_image_eq _ hv.injective] at p
  exact p.trans_lt (lf _ c (by rintro _ ⟨x,_,rfl⟩; exact x.property))
 have:IsLocallyFiniteMeasure m:=isLocallyFiniteMeasure_of_isFiniteMeasureOnCompacts
 let pull:=(Lp.compMeasurePreservingₗᵢ (E:=ℝ) (p:=1) ℝ r R).toContinuousLinearMap
 have pull_ae (f):(pull f:X → ℝ) =ᵐ[ν] f∘r:=Lp.coeFn_compMeasurePreserving f R
 have mp:Monotone pull:=by
  intro f g hfg
  rw [← Lp.coeFn_le]
  filter_upwards [pull_ae f,pull_ae g,
   ae_of_ae_map hr.aemeasurable ((Lp.coeFn_le _ _).mpr hfg)] with x hx hy hxy
  rwa [hx,hy]
 have pCost (f) : ∫ ω,A (pull f) ω ∂μ = ∫ y,f y ∂m:=by
  rw [cost,integral_congr_ae (pull_ae f)]
  exact (integral_map hr.aemeasurable (Lp.stronglyMeasurable f).aestronglyMeasurable).symm
 obtain ⟨η,hlf,avg,repr⟩:=kernel (A.comp pull) (mono.comp mp) pCost
 refine ⟨η.map v, ?_, ?_, ?_, ?_⟩
 · intro ω K hK h
   rw [Kernel.map_apply' _ hv.measurable _ hK.measurableSet]
   apply IsCompact.measure_lt_top
   apply IsInducing.isCompact_iff (f:=v) .subtypeVal |>.mpr
   rwa [image_preimage_eq_of_subset (by simpa [v] using h)]
 · intro ω
   rw [Kernel.map_apply' _ hv.measurable _ hs.measurableSet.compl,
    show v ⁻¹' sᶜ = ∅ from eq_empty_iff_forall_notMem.mpr
     (fun x h => h x.property),measure_empty]
 · rw [← Measure.map_comp _ _ hv.measurable,avg,V.map_eq]
 · intro f g hg
   let F:=Lp.compMeasurePreserving v V f
   have hF:(F:s → ℝ) =ᵐ[m] f∘v:=Lp.coeFn_compMeasurePreserving f V
   have h:pull F=f:=by
    refine Lp.ext ((pull_ae _).trans ?_)
    filter_upwards [R.quasiMeasurePreserving.ae hF,e'] with x hx he
    exact hx.trans (congrArg f he)
   rw [← h]
   refine (repr F (g∘v) (hF.trans (V.quasiMeasurePreserving.ae hg))).trans ?_
   filter_upwards with ω
   rw [Kernel.map_apply _ hv.measurable,hv.integral_map]
   rfl
end CurveBSD.BSD.P2.Wild.Test
end
section
open Filter
namespace CurveBSD.BSD.H.SlopeLaw
open MeasureTheory Set Filter Topology
open scoped ENNReal
def root (x:ℝ):=Real.sqrt (1+x^2)
lemma root_sq (x:ℝ):root x^2=1+x^2:=Real.sq_sqrt (by positivity)
lemma root_pos (x:ℝ):0<root x:=Real.sqrt_pos.mpr (by positivity)
lemma root_ge (x:ℝ):1≤root x:=by nlinarith [root_sq x,root_pos x]
@[simp] lemma root_neg (x:ℝ):root (-x)=root x:=by simp [root]
@[simp] lemma root_zero:root 0=1:=by simp [root]
lemma abs_le_root (x:ℝ) : |x| ≤ root x:=by nlinarith [root_sq x,root_pos x,sq_abs x]
lemma root_cont:Continuous root:=by unfold root; fun_prop
lemma root_deriv (x:ℝ):HasDerivAt root (x/root x) x:=by
 convert! ((hasDerivAt_const x (1:ℝ)).fun_add (hasDerivAt_pow 2 x)).sqrt (by positivity) using 1
 simp [root]
 ring
def density (x:ℝ):=1/(2*root x^3)
lemma density_pos (x:ℝ):0<density x:=by have:=root_pos x; unfold density; positivity
lemma density_le (x:ℝ):density x≤1/2:=
 one_div_le_one_div_of_le (by norm_num) (le_mul_of_one_le_right (by norm_num)
  (one_le_pow₀ (root_ge x)))
@[simp] lemma density_neg (x:ℝ):density (-x)=density x:=by simp [density]
@[simp] lemma density_zero:density 0=1/2:=by simp [density]
lemma density_cont:Continuous density:=by
 unfold density
 exact (continuous_const (y:=(1:ℝ))).div
  ((continuous_const (y:=(2:ℝ))).mul (root_cont.pow 3))
  (fun x => (mul_pos (show (0:ℝ)<2 by norm_num) (pow_pos (root_pos x) 3)).ne')
def law:Measure ℝ:=volume.withDensity (fun x => ENNReal.ofReal (density x))
lemma root_density_le (x:ℝ):root x*density x≤(1+x^2)⁻¹:=by
 have:=root_pos x
 rw [density, ← root_sq]
 field_simp
 norm_num
lemma density_integrable:Integrable density:=
 integrable_inv_one_add_sq.mono' density_cont.aestronglyMeasurable
  (Eventually.of_forall fun x => by
   rw [Real.norm_of_nonneg (density_pos x).le]
   exact (le_mul_of_one_le_left (density_pos x).le (root_ge x)).trans (root_density_le x))
lemma density_mul_integrable:Integrable (fun x => density x*x):=
 integrable_inv_one_add_sq.mono' (density_cont.mul continuous_id').aestronglyMeasurable
  (Eventually.of_forall fun x => by
   rw [mul_comm,norm_mul,Real.norm_of_nonneg (density_pos x).le]
   exact (mul_le_mul_of_nonneg_right (abs_le_root x) (density_pos x).le).trans (root_density_le x))
lemma root_top:Tendsto root atTop atTop:=
 tendsto_atTop_mono (fun x => (le_abs_self x).trans (abs_le_root x)) tendsto_id
lemma ratio_top:Tendsto (fun x => x/root x) atTop (𝓝 1):=by
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g:=fun x => 1-(root x)⁻¹)
  (by simpa using (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_inv_atTop_zero.comp root_top))
  tendsto_const_nhds ?_ ?_
 · filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
   have:=root_pos x
   field_simp
   nlinarith [root_sq x]
 · exact Eventually.of_forall fun x => (div_le_one (root_pos x)).mpr ((le_abs_self x).trans (abs_le_root x))
lemma density_tail (a:ℝ):
  ∫ x in Ioi a,density x=1/2-a/root a/2:=by
 have d (x):HasDerivAt (fun x => x/root x/2) (density x) x:=by
  have:=root_pos x
  convert! ((hasDerivAt_id' x).div (root_deriv x) this.ne').div_const 2 using 1
  unfold density
  field_simp
  linarith [root_sq x]
 exact integral_Ioi_of_hasDerivAt_of_tendsto (d a).continuousAt.continuousWithinAt
  (fun x _ => d x) density_integrable.integrableOn (ratio_top.div_const 2)
lemma density_mul_tail (a:ℝ):
  ∫ x in Ioi a,density x*x=(root a)⁻¹/2:=by
 have d (x):HasDerivAt (fun x => -(root x)⁻¹/2) (density x*x) x:=by
  have:=root_pos x
  convert! ((root_deriv x).inv this.ne').neg.div_const 2 using 1
  unfold density
  ring
 simpa [neg_div] using integral_Ioi_of_hasDerivAt_of_tendsto (d a).continuousAt.continuousWithinAt
  (fun x _ => d x) density_mul_integrable.integrableOn ((tendsto_inv_atTop_zero.comp root_top).neg.div_const 2)
lemma d_meas:Measurable (fun x => ENNReal.ofReal (density x)):=
 density_cont.measurable.ennreal_ofReal
lemma setIntegral {s} (hs:MeasurableSet s) (g:ℝ → ℝ):
  ∫ x in s,g x ∂law = ∫ x in s,density x*g x:=by
 rw [law,setIntegral_withDensity_eq_setIntegral_toReal_smul d_meas
  (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hs]
 simp [ENNReal.toReal_ofReal (density_pos _).le]
lemma mass {s} (hs:MeasurableSet s):law.real s = ∫ x in s,density x:=by
 simpa using setIntegral hs (fun _ => 1)
lemma integrable:Integrable (fun x => x) law:=by
 rw [law,integrable_withDensity_iff_integrable_smul' d_meas
  (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
 simpa [ENNReal.toReal_ofReal (density_pos _).le] using density_mul_integrable
instance:NullSingletonClass law:=by unfold law; infer_instance
instance:IsProbabilityMeasure law where
 measure_univ:=by
  have hm:law.real univ=1:=by
   have h:=integral_comp_neg_Iic 0 density
   simp only [density_neg,neg_zero] at h
   rw [mass MeasurableSet.univ,setIntegral_univ, ← integral_add_compl
    (measurableSet_Ioi (a:=(0:ℝ))) density_integrable,compl_Ioi,h,density_tail]
   norm_num
  exact (ENNReal.toReal_eq_one_iff _).mp hm
instance:Measure.IsNegInvariant law:=by
 constructor
 change law.map Neg.neg=law
 ext s hs
 rw [Measure.map_apply measurable_neg hs,law,withDensity_apply _ (hs.preimage measurable_neg),
  withDensity_apply _ hs]
 have h:=setLIntegral_map hs d_meas measurable_neg (μ:=volume)
 simpa [Measure.map_neg_eq_self] using h.symm
lemma mass_le {a b:ℝ} (h:a≤b):law.real (Icc a b)≤(b-a)/2:=by
 rw [mass measurableSet_Icc]
 calc
  _ ≤ ∫ _ in Icc a b,(1:ℝ)/2:=integral_mono density_integrable.integrableOn
   (integrable_const _) density_le
  _=_:=by rw [setIntegral_const,Real.volume_real_Icc_of_le h,smul_eq_mul,mul_one_div]
lemma mass_Ioi (a):law.real (Ioi a)=1/2-a/root a/2:=by
 rw [mass measurableSet_Ioi,density_tail]
lemma mass_pos:law.real (Ioi 0)=1/2:=by simp [mass_Ioi]
lemma integral_Ioi (a) : ∫ x in Ioi a,x ∂law=(root a)⁻¹/2:=by
 rw [setIntegral measurableSet_Ioi,density_mul_tail]
lemma hinge {H:ℝ} (hH:0<H) (a b:ℝ):
  ∫ x,max a (b+H*x) ∂law =
   (a+b)/2+H*root ((a-b)/H)/2:=by
 let y:=(a-b)/H
 have eq (x:ℝ):max a (b+H*x) =
   a+(Ioi y).indicator (fun x => b-a+H*x) x:=by
  by_cases hx:x∈Ioi y
  · rw [indicator_of_mem hx]
    have h:a-b<x*H:=(div_lt_iff₀ hH).mp hx
    rw [max_eq_right (by linarith)]
    ring
  · rw [indicator_of_notMem hx,add_zero]
    have h:x*H≤a-b:=(le_div_iff₀ hH).mp (not_lt.mp hx)
    exact max_eq_left (by linarith)
 simp_rw [eq]
 have hi:Integrable (fun x => b-a+H*x) law:=(integrable_const (b-a)).add (integrable.const_mul H)
 rw [integral_add (integrable_const _) (hi.indicator measurableSet_Ioi),integral_const,
  probReal_univ,one_smul,integral_indicator measurableSet_Ioi,
  integral_add (integrable_const _) ((integrable.const_mul H).integrableOn),setIntegral_const,
  mass_Ioi,integral_const_mul,integral_Ioi,smul_eq_mul]
 change _=(a+b)/2+H*root y/2
 have hab:y*H=a-b:=div_mul_cancel₀ _ hH.ne'
 have:=root_pos y
 field_simp
 linear_combination -H*root_sq y-y*hab
end CurveBSD.BSD.H.SlopeLaw
end
section
open Filter
namespace CurveBSD.BSD.Cascade
open Real Set MeasureTheory Filter Topology
def decay (z:ℝ):=rexp (-z)
lemma decay_pos (z):0<decay z:=exp_pos _
lemma decay_nn (z):0≤decay z:=(decay_pos _).le
def B (f:ℝ → ℝ) (z:ℝ) := ∫ x in Ioi z,f x
def iter (n:ℕ):=B^[n]
variable {f g:ℝ → ℝ}
structure Fade (f:ℝ → ℝ):Prop where
 nn (z):0≤f z
 anti:Antitone f
 bound : ∃ c, ∀ z,f z≤c*decay z
lemma fade_decay:Fade decay:=
 ⟨decay_nn,fun _ _ h => exp_le_exp.mpr (neg_le_neg h),1,fun _ => (one_mul _).ge⟩
lemma Fade.mul (hf:Fade f) {c} (hc:0≤c):Fade (fun z => c*f z):=
 let ⟨d,hd⟩:=hf.bound
 ⟨fun _ => mul_nonneg hc (hf.nn _),fun _ _ h => mul_le_mul_of_nonneg_left (hf.anti h) hc,
  c*d,fun z => (mul_le_mul_of_nonneg_left (hd z) hc).trans (mul_assoc ..).ge⟩
lemma Fade.add (hf:Fade f) (hg:Fade g):Fade (fun z => f z+g z):=
 let ⟨c,hc⟩:=hf.bound
 let ⟨d,hd⟩:=hg.bound
 ⟨fun _ => add_nonneg (hf.nn _) (hg.nn _),hf.anti.add hg.anti,
  c+d,fun z => (add_le_add (hc z) (hd z)).trans (add_mul ..).ge⟩
lemma Fade.tails (hf:Fade f) (z):IntegrableOn f (Ioi z):=by
 obtain ⟨c,hc⟩:=hf.bound
 apply ((integrableOn_exp_neg_Ioi z).const_mul c).mono' hf.anti.measurable.aestronglyMeasurable
 exact .of_forall fun y => (Real.norm_of_nonneg (hf.nn y)).le.trans (hc y)
lemma B_decay:B decay=decay:=funext integral_exp_neg_Ioi
lemma B_le (hf:Fade f) (hg:Fade g) (h : ∀ z,f z≤g z) (z):B f z≤B g z:=
 integral_mono (hf.tails z) (hg.tails z) h
lemma B_mul (c:ℝ) (f):B (fun z => c*f z)=fun z => c*B f z:=
 funext fun _ => integral_const_mul c f
lemma fade_B (hf:Fade f):Fade (B f):=by
 obtain ⟨c,hc⟩:=hf.bound
 have hc':0≤c:=nonneg_of_mul_nonneg_left ((hf.nn _).trans (hc 0)) (decay_pos _)
 refine ⟨fun _ => integral_nonneg hf.nn,fun _ _ h => setIntegral_mono_set (hf.tails _)
  (.of_forall hf.nn) (.of_forall fun _ => lt_of_le_of_lt h),c, ?_⟩
 simpa only [B_mul,B_decay] using B_le hf (fade_decay.mul hc') hc
lemma iter_succ (n:ℕ) (f):iter (n+1) f=iter n (B f):=rfl
lemma iter_le (n) (hf:Fade f) (hg:Fade g) (h : ∀ z,f z≤g z):
  ∀ z, iter n f z ≤ iter n g z := by
 induction n generalizing f g with
 | zero => exact h
 | succ n ih => exact ih (fade_B hf) (fade_B hg) (B_le hf hg h)
lemma iter_decay (n):iter n decay=decay:=by
 induction n with
 | zero => rfl
 | succ n ih => rw [iter_succ,B_decay,ih]
lemma iter_mul (n) (c:ℝ) (f):
  iter n (fun z => c*f z)=fun z => c*iter n f z:=by
 induction n generalizing f with
 | zero => rfl
 | succ n ih => rw [iter_succ,iter_succ,B_mul,ih]
lemma iter_add (n) (hf:Fade f) (hg:Fade g):
  iter n (fun z => f z+g z)=fun z => iter n f z+iter n g z:=by
 induction n generalizing f g with
 | zero => rfl
 | succ n ih =>
   rw [iter_succ,iter_succ,iter_succ, ← ih (fade_B hf) (fade_B hg)]
   congr 1; exact funext fun z => integral_add (hf.tails z) (hg.tails z)
private lemma antitone_ends (hf:Antitone f) {x y:ℝ} (h:x≤y):
  (∫ z in x..y,f z)∈Icc ((y-x)*f y) ((y-x)*f x):=by
 simp only [← smul_eq_mul, ← intervalIntegral.integral_const]
 exact ⟨intervalIntegral.integral_mono_on h intervalIntegrable_const hf.intervalIntegrable
  (fun _ hz => hf hz.2),
  intervalIntegral.integral_mono_on h hf.intervalIntegrable intervalIntegrable_const
  (fun _ hz => hf hz.1)⟩
private lemma diff (hf:Fade f) {x y:ℝ} (h:x<y):
  B f x-B f y∈Icc ((y-x)*f y) ((y-x)*f x):=by
 rw [B,B, ← Ioc_union_Ioi_eq_Ioi h.le,setIntegral_union _
  measurableSet_Ioi ((hf.tails x).mono_set Ioc_subset_Ioi_self) (hf.tails y), add_sub_cancel_right, ← intervalIntegral.integral_of_le h.le]

 · exact antitone_ends hf.anti h.le
 · exact disjoint_left.mpr fun z hz hz' => not_lt_of_ge hz.2 hz'
lemma of_B_eq (hf:Fade f) (hg:Fade g) (c:Continuous g) (h:B f=B g):
  f=g:=by
 funext z
 apply le_antisymm
 · apply ge_of_tendsto (c.continuousWithinAt (x:=z) (s:=Iio z))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact le_of_mul_le_mul_left ((diff hf hx).1.trans (h ▸ (diff hg hx).2)) (sub_pos.mpr hx)
 · apply le_of_tendsto (c.continuousWithinAt (x:=z) (s:=Ioi z))
   filter_upwards [self_mem_nhdsWithin] with x hx
   exact le_of_mul_le_mul_left ((diff hg hx).1.trans (h ▸ (diff hf hx).2)) (sub_pos.mpr hx)
lemma of_iter_eq_decay (hf:Fade f) {n:ℕ} {c:ℝ} (hc:0≤c)
  (h:iter n f=fun z => c*decay z):
  f=fun z => c*decay z:=by
 induction n generalizing f with
 | zero => exact h
 | succ n ih =>
   apply of_B_eq hf (fade_decay.mul hc) (by unfold decay; fun_prop)
   rw [B_mul,B_decay]
   exact ih (fade_B hf) h
def right (a h:ℝ) (n:ℕ) (f:ℝ → ℝ):ℝ:=
 ∑ k∈Finset.range n,h*f (a+h*(k+1))
lemma right_le (a) {h} (hh:0≤h) (n) (hfg : ∀ z,f z≤g z):
  right a h n f≤right a h n g:=
 Finset.sum_le_sum fun _ _ => mul_le_mul_of_nonneg_left (hfg _) hh
lemma right_const (a h n c):right a h n (fun _ => c)=(h*n)*c:=by
 simp [right]; ring
lemma right_add (a h n f g):
  right a h n (fun z => f z+g z)=right a h n f+right a h n g:=by
 simp only [right,mul_add,Finset.sum_add_distrib]
lemma right_mul (a h n c f):
  right a h n (fun z => c*f z)=c*right a h n f:=by
 rw [right,right,Finset.mul_sum]
 exact Finset.sum_congr rfl fun _ _ => mul_left_comm ..
lemma right_succ (a h n f):
  right a h (n+1) f=right a h n f+h*f (a+h*(n+1)):=
 Finset.sum_range_succ _ n
lemma right_tendsto {ι:Type*} {l:Filter ι} {F:ι → ℝ → ℝ}
  (hF : ∀ x,Tendsto (fun i => F i x) l (𝓝 (f x))) (a h n):
  Tendsto (fun i => right a h n (F i)) l (𝓝 (right a h n f)):=
 tendsto_finsetSum _ (fun _ _ => (hF _).const_mul h)
lemma fade_zero:Fade (fun _ => 0):=by
 simpa using fade_decay.mul (c:=0) le_rfl
lemma iter_zero (n):iter n (fun _ => 0)=fun _ => 0:=by
 simpa using iter_mul n 0 decay
lemma fade_right (a) {h} (hh:0≤h) (n) {F:ℝ → ℝ → ℝ} (hF : ∀ t,Fade (F t)):
  Fade (fun z => right a h n (fun t => F t z)):=by
 induction n with
 | zero => simpa [right] using fade_zero
 | succ n ih => simp_rw [right_succ]; exact ih.add ((hF _).mul hh)
lemma iter_right (k a) {h} (hh:0≤h) (n) {F:ℝ → ℝ → ℝ} (hF : ∀ t,Fade (F t)):
  iter k (fun z => right a h n (fun t => F t z)) =
   fun z => right a h n (fun t => iter k (F t) z):=by
 induction n with
 | zero => simpa [right] using iter_zero k
 | succ n ih =>
   simp_rw [right_succ]
   rw [iter_add _ (fade_right a hh n hF) ((hF _).mul hh),ih,iter_mul]
lemma right_bounds (hf:Antitone f) (a) {h} (hh:0≤h) (n:ℕ):
  (∫ x in a..a+h*n,f x)-right a h n f∈Icc 0 (h*(f a-f (a+h*n))):=by
 induction n with
 | zero => simp [right]
 | succ n ih =>
   have span:a+h*(n+1)-(a+h*n)=h:=by ring
   have ends:=antitone_ends hf (sub_nonneg.mp (span.symm ▸ hh))
   rw [span] at ends
   rw [Nat.cast_succ,right_succ, ← intervalIntegral.integral_add_adjacent_intervals
    (b:=a+h*n) hf.intervalIntegrable hf.intervalIntegrable]
   constructor
   · linear_combination ih.1+ends.1
   · linear_combination ih.2+ends.2
lemma right_lower (hf:Antitone f) {a h:ℝ} (hh:0≤h) {b:ℝ} {n:ℕ} (span:h*n=b-a):
  right a h n f ≤ ∫ x in a..b,f x:=by
 simpa only [span,add_sub_cancel] using sub_nonneg.mp (right_bounds hf a hh n).1
lemma right_upper (hf:Monotone f) {a h:ℝ} (hh:0≤h) {b:ℝ} {n:ℕ} (span:h*n=b-a):
  (∫ x in a..b,f x)≤right a h n f:=by
 simpa [right] using right_lower (f:=fun x => -f x) hf.neg hh span
lemma integral_le_of_right (hf:Antitone f) {a b c:ℝ} (hab:a<b)
  (bound : ∀ h:ℝ,0<h → ∀ n:ℕ,h*n=b-a → right a h n f≤c):
  (∫ x in a..b,f x)≤c:=by
 have lim:Tendsto (fun n:ℕ => (b-a)/n) atTop (𝓝 0):=
  tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
 have lim':=(lim.mul_const (f a-f b)).const_add c
 rw [zero_mul,add_zero] at lim'
 apply ge_of_tendsto lim'
 filter_upwards [eventually_gt_atTop 0] with n hn
 have step:=div_pos (sub_pos.mpr hab) (Nat.cast_pos.mpr hn)
 have span:=div_mul_cancel₀ (b-a) (Nat.cast_pos.mpr hn).ne'
 have hi:=(right_bounds hf a step.le n).2
 rw [span,add_sub_cancel] at hi
 exact (sub_le_iff_le_add'.mp hi).trans (add_le_add (bound _ step n span) le_rfl)
lemma B_le_of_right (hf:Fade f) {z c:ℝ}
  (bound : ∀ h:ℝ,0<h → ∀ n:ℕ,right z h n f≤c):B f z≤c:=
 le_of_tendsto (intervalIntegral_tendsto_integral_Ioi z (hf.tails z) tendsto_id)
  ((eventually_gt_atTop z).mono fun _ h =>
   integral_le_of_right hf.anti h (fun _ hh _ _ => bound _ hh _))
end CurveBSD.BSD.Cascade
end
section
open Filter
namespace CurveBSD
open MeasureTheory Filter Topology
open Set
namespace BSD.H.Model
def Declines (m:ℝ) (f:ℝ → ℝ):=
 ∀ ⦃s t : ℝ⦄, 0 ≤ s → s ≤ t → f t ≤ f s ∧ f s ≤ f t + m*(t-s)
namespace Declines
variable {m:ℝ} {f:ℝ → ℝ}
lemma mono (h:Declines m f) {k} (hk:m≤k):Declines k f:=
 fun _ _ hs hst => ⟨(h hs hst).1,(h hs hst).2.trans
  (add_le_add le_rfl (mul_le_mul_of_nonneg_right hk (sub_nonneg.mpr hst)))⟩
lemma dist_le (h : Declines m f) {s t} (hs : 0 ≤ s) (ht : 0 ≤ t) :
  dist (f s) (f t) ≤ m * dist s t := by
 wlog g:s≤t generalizing s t
 · rw [dist_comm,dist_comm s]; exact this ht hs (le_of_not_ge g)
 rw [Real.dist_eq,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr (h hs g).1),
  abs_of_nonpos (sub_nonpos.mpr g),neg_sub]
 exact sub_le_iff_le_add'.mpr (h hs g).2
lemma continuousOn (h:Declines m f):ContinuousOn f (Ici 0):=
 (LipschitzOnWith.of_dist_le_mul (K:=m.toNNReal)
  (fun _ hs _ ht => (h.mono (Real.le_coe_toNNReal _)).dist_le hs ht)).continuousOn
section Limit
variable {I:Type*} {l:Filter I} [l.NeBot]
 {v:I → ℝ} {F:I → ℝ → ℝ}
lemma lim (hv:Tendsto v l (𝓝 m)) (d : ∀ᶠ i in l,Declines (v i) (F i))
  (h : ∀ t,0≤t → Tendsto (fun i => F i t) l (𝓝 (f t))):Declines m f:=by
 intro s t hs g
 exact ⟨le_of_tendsto_of_tendsto (h t (hs.trans g)) (h s hs) (d.mono fun _ a => (a hs g).1),
  le_of_tendsto_of_tendsto (h s hs) ((h t (hs.trans g)).add (hv.mul_const _))
   (d.mono fun _ a => (a hs g).2)⟩
lemma local_lim (hv:Tendsto v l (𝓝 m)) (d : ∀ᶠ i in l,Declines (v i) (F i))
  (h : ∀ t,0≤t → Tendsto (fun i => F i t) l (𝓝 (f t))):
  TendstoLocallyUniformlyOn F f l (Ici 0):=by
 rw [Metric.tendstoLocallyUniformlyOn_iff]
 intro ε hε x hx
 obtain ⟨k,hk⟩:=exists_gt m
 have e : ∀ᶠ y in 𝓝[Ici 0] x,k*dist x y<ε/3:=
  (continuous_const.mul (continuous_const.dist continuous_id')).continuousWithinAt.eventually
   (gt_mem_nhds (by simpa using hε))
 refine ⟨_,e.and self_mem_nhdsWithin, ?_⟩
 filter_upwards [d,hv.eventually (gt_mem_nhds hk),
  Metric.tendsto_nhds.mp (h x hx) (ε/3) (by positivity)] with i hi hk' he y
 rintro ⟨g,hy⟩
 rw [dist_comm]
 apply lt_of_le_of_lt (dist_triangle4 _ (F i x) (f x) _)
 rw [dist_comm (F i y)]
 have:=((hi.mono hk'.le).dist_le hx hy).trans_lt g
 have:=(((lim hv d h).mono hk.le).dist_le hx hy).trans_lt g
 linarith
end Limit
lemma int_box (h:Declines m f) (r:ℝ):IntegrableOn f (Icc 0 r):=
 (h.continuousOn.mono Icc_subset_Ici_self).integrableOn_Icc
lemma integrable (h:Declines m f) {r} (hr:0≤r) (hz : ∀ t,r≤t → f t=0):
  IntegrableOn f (Ici 0):=by
 rw [← Icc_union_Ioi_eq_Ici hr,integrableOn_union]
 refine ⟨h.int_box _,Integrable.congr integrableOn_zero ?_⟩
 filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
 exact (hz t (le_of_lt ht)).symm
lemma reduce {r} (hz : ∀ t,r≤t → f t=0):
  ∫ t in Ici 0,f t = ∫ t in Icc 0 r,f t:=by
 apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ici Icc_subset_Ici_self
 rintro t ⟨ht,g⟩
 exact hz t (le_of_not_ge fun a => g ⟨ht,a⟩)
lemma integral_lim {I:Type*} {l:Filter I} [l.NeBot]
  {v:I → ℝ} {F:I → ℝ → ℝ}
  (hv:Tendsto v l (𝓝 m)) (d : ∀ᶠ i in l,Declines (v i) (F i))
  (h : ∀ t,0≤t → Tendsto (fun i => F i t) l (𝓝 (f t)))
  {r:ℝ} (hr:0≤r) (hz : ∀ᶠ i in l, ∀ t,r≤t → F i t=0):
  Tendsto (fun i => ∫ t in Ici 0,F i t) l (𝓝 (∫ t in Ici 0,f t)):=by
 have hz' (t) (g:r≤t):f t=0:=
  tendsto_nhds_unique_of_eventuallyEq (h t (hr.trans g)) tendsto_const_nhds (hz.mono fun _ a => a t g)
 have u:TendstoUniformlyOn F f l (Icc 0 r):=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact isCompact_Icc).mp
   ((local_lim hv d h).mono Icc_subset_Ici_self)
 rw [Metric.tendstoUniformlyOn_iff] at u
 rw [Metric.tendsto_nhds]
 intro ε hε
 let δ:=ε/(r+1)
 have hδ:0<δ:=by unfold δ; positivity
 filter_upwards [u δ hδ,hz,d] with i hu hz hi
 rw [dist_comm,dist_eq_norm,reduce hz',reduce hz, ← integral_sub ((lim hv d h).int_box _) (hi.int_box _)]
 refine lt_of_le_of_lt (norm_setIntegral_le_of_norm_le_const (C:=δ)
  isCompact_Icc.measure_lt_top (fun t ht => by rw [← dist_eq_norm]; exact (hu t ht).le)) ?_
 rw [Real.volume_real_Icc_of_le hr,sub_zero]
 have:δ*(r+1)=ε:=div_mul_cancel₀ _ (by positivity)
 linarith
end Declines
def area (A B:ℝ → ℝ):ℝ:=
 2*((∫ t in Ici 0,A t) + ∫ t in Ici 0,B t)
private lemma area_tail {B D : ℝ → ℝ} (hB : IntegrableOn B (Ici 0)) {s} (hs : 0 ≤ s)
  (h : ∀ t,0≤t → B (s+t)=D t):
  ∫ t in Ici 0,B t=(∫ t in 0..s,B t) + ∫ t in Ici 0,D t:=by
 have H:=((measurePreserving_add_left volume s).restrict_preimage
  (measurableSet_Ioi (a:=s))).integral_comp
  (Homeomorph.addLeft s).measurableEmbedding B
 have e:(s+·) ⁻¹' Ioi s=Ioi 0:=by ext; simp
 rw [e] at H
 rw [integral_Ici_eq_integral_Ioi,integral_Ici_eq_integral_Ioi,
  ← intervalIntegral.integral_interval_add_Ioi (b:=s)
   (hB.mono_set Ioi_subset_Ici_self)
   (hB.mono_set (fun _ ht => hs.trans (le_of_lt ht))), ← H]
 refine congrArg ((∫ t in (0:ℝ)..s, B t) + ·) ?_
 exact setIntegral_congr_fun (measurableSet_Ioi (a := (0:ℝ))) (fun t ht => h t (le_of_lt ht))
lemma area_shift {A B C D:ℝ → ℝ} (hB:IntegrableOn B (Ici 0))
  (hC : IntegrableOn C (Ici 0)) {s v m} (hs : 0 ≤ s)
  (h₁ : ∀ t,0≤t → C (s+t)=A t)
  (h₂ : ∀ t,0≤t → B (s+t)=D t)
  (h₃ : ∀ t, 0 ≤ t → t ≤ s → C (s-t) = B t + (v+m*t)) :
  area C D=area A B+2*s*v+m*s^2:=by
 have i:IntervalIntegrable B volume 0 s:=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr
   (hB.mono_set (fun _ h => h.1.le))
 have e : ∫ t in 0..s,C (s-t) = ∫ t in 0..s,B t+(v+m*t):=
  intervalIntegral.integral_congr fun t ht => h₃ t
   ((uIcc_of_le hs ▸ ht:t∈Icc 0 s)).1 ((uIcc_of_le hs ▸ ht:t∈Icc 0 s)).2
 rw [intervalIntegral.integral_comp_sub_left,sub_self,sub_zero,
  intervalIntegral.integral_add i (Continuous.intervalIntegrable (by fun_prop) _ _),
  intervalIntegral.integral_add intervalIntegrable_const
   (Continuous.intervalIntegrable (by fun_prop) _ _),
  intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_id] at e
 rw [area,area,area_tail hB hs h₂,area_tail hC hs h₁,e,smul_eq_mul]
 ring
lemma area_rigid {A B C D:ℝ → ℝ} (hA:IntegrableOn A (Ici 0)) (hB:IntegrableOn B (Ici 0))
  (hC:IntegrableOn C (Ici 0)) (hD:IntegrableOn D (Ici 0))
  (ac:ContinuousOn A (Ici 0)) (cc:ContinuousOn C (Ici 0))
  (hle : ∀ t,0≤t → A t≤C t)
  (hle' : ∀ t,0≤t → B t≤D t)
  (h:area C D≤area A B):
  EqOn A C (Ici 0):=by
 have ae:A ≤ᵐ[volume.restrict (Ici 0)] C:=
  (ae_restrict_mem measurableSet_Ici).mono hle
 have ae':B ≤ᵐ[volume.restrict (Ici 0)] D:=
  (ae_restrict_mem measurableSet_Ici).mono hle'
 refine Measure.eqOn_of_ae_eq ((integral_eq_iff_of_ae_le hA hC ae).mp ?_) ac cc (by simp)
 apply (integral_mono_ae hA hC ae).antisymm
 unfold area at h
 linarith [integral_mono_ae hB hD ae']
end BSD.H.Model
end CurveBSD
end
end
section
open Filter
namespace CurveBSD
section
open Filter Real Topology Asymptotics
namespace BSD.Speed
structure Scale {ι:Type*} (l:Filter ι) where
 fast:ι → ℝ
 slow:ι → ℝ
 fast_top:Tendsto fast l atTop
 slow_top:Tendsto slow l atTop
 gap:Tendsto (fun i => log (slow i)/log (fast i)) l (𝓝 0)
variable {ι:Type*} {l:Filter ι}
noncomputable abbrev dyadic:Scale (atTop (α:=ℕ)) where
 fast n:=2^n
 slow n:=n
 fast_top:=tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
 slow_top:=tendsto_natCast_atTop_atTop
 gap:=by
  simp_rw [log_pow,div_mul_eq_div_div]
  simpa only [zero_div] using!
   (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop).div_const
    (log 2)
noncomputable abbrev polyScale {x:ι → ℝ} (h:Tendsto x l atTop):Scale l where
 fast:=x
 slow i:=log (x i)
 fast_top:=h
 slow_top:=tendsto_log_atTop.comp h
 gap:=isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp (tendsto_log_atTop.comp h)
noncomputable abbrev expScale {x:ι → ℝ} (h:Tendsto x l atTop):Scale l where
 fast i:=exp (x i)
 slow:=x
 fast_top:=tendsto_exp_atTop.comp h
 slow_top:=h
 gap:=by simp_rw [log_exp]; exact isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp h
noncomputable abbrev expℕ:=expScale tendsto_natCast_atTop_atTop
noncomputable abbrev polyℝ:=polyScale (x:=fun x => x) tendsto_id
def LexLT (a b c d:ℝ):=a<c∨a=c∧b<d
def LexLE (a b c d:ℝ):=a<c∨a=c∧b≤d
variable (S:Scale l) {f g:ι → ℝ} {a b c d:ℝ}
noncomputable def Scale.level (a b:ℝ) (i:ι):=
 a*log (S.fast i)+b*log (S.slow i)
def Rate (f:ι → ℝ) (a b:ℝ):=
 ∃ C:ℝ, ∀ᶠ i in l,0<f i ∧ |log (f i)-S.level a b i| ≤ C
lemma Scale.level_top (h:LexLT 0 0 a b):Tendsto (S.level a b) l atTop:=by
 unfold level
 rcases h with h | ⟨rfl,h⟩
 · have H:Tendsto (fun i => log (S.fast i)) l atTop:=tendsto_log_atTop.comp S.fast_top
   have h₁:=tendsto_const_nhds (x:=a) |>.add (S.gap.const_mul b)
   rw [mul_zero,add_zero] at h₁
   apply (h₁.pos_mul_atTop h H).congr'
   filter_upwards [H.eventually (eventually_gt_atTop 0)] with i hi
   rw [add_mul,mul_assoc,div_mul_cancel₀ _ hi.ne']
 · simp_rw [zero_mul,zero_add]
   exact tendsto_const_nhds.pos_mul_atTop h (tendsto_log_atTop.comp S.slow_top)
namespace Rate
lemma const {r:ℝ} (hr:0<r):Rate S (fun _ => r) 0 0:=
 ⟨|log r|, Eventually.of_forall fun _ => ⟨hr,by simp [Scale.level]⟩⟩
lemma fast:Rate S S.fast 1 0:=by
 use 0
 filter_upwards [S.fast_top.eventually (eventually_gt_atTop 0)] with i hi
 simp [hi,Scale.level]
lemma slow:Rate S S.slow 0 1:=by
 use 0
 filter_upwards [S.slow_top.eventually (eventually_gt_atTop 0)] with i hi
 simp [hi,Scale.level]
variable {S}
lemma mul (hf:Rate S f a b) (hg:Rate S g c d):
  Rate S (fun i => f i*g i) (a+c) (b+d):=by
 obtain ⟨C,hC⟩:=hf
 obtain ⟨D,hD⟩:=hg
 use C+D
 filter_upwards [hC,hD] with i hi hj
 refine ⟨mul_pos hi.1 hj.1, ?_⟩
 rw [log_mul hi.1.ne' hj.1.ne']
 convert! (abs_add_le _ _).trans (add_le_add hi.2 hj.2) using 2
 unfold Scale.level
 ring
lemma inv (hf:Rate S f a b):Rate S (fun i => (f i)⁻¹) (-a) (-b):=by
 obtain ⟨C,hC⟩:=hf
 use C
 filter_upwards [hC] with i hi
 refine ⟨inv_pos.mpr hi.1, ?_⟩
 rw [log_inv, ← abs_neg]
 convert hi.2 using 2
 unfold Scale.level
 ring
lemma div (hf:Rate S f a b) (hg:Rate S g c d):
  Rate S (fun i => f i/g i) (a-c) (b-d):=by
 simpa only [div_eq_mul_inv,sub_eq_add_neg] using hf.mul hg.inv
lemma rpow (hf:Rate S f a b) (c:ℝ):Rate S (fun i => f i^c) (c*a) (c*b):=by
 obtain ⟨C,hC⟩:=hf
 use |c| * C
 filter_upwards [hC] with i hi
 refine ⟨rpow_pos_of_pos hi.1 c, ?_⟩
 rw [log_rpow hi.1]
 apply le_trans _ (mul_le_mul_of_nonneg_left hi.2 (abs_nonneg c))
 rw [← abs_mul]; apply le_of_eq; congr 1
 unfold Scale.level
 ring
lemma pow (hf:Rate S f a b) (n:ℕ):Rate S (fun i => f i^n) (n*a) (n*b):=by
 simpa only [rpow_natCast] using hf.rpow n
lemma sqrt (hf:Rate S f a b):
  Rate S (fun i => √(f i)) (1/2*a) (1/2*b):=by
 simpa only [sqrt_eq_rpow] using hf.rpow (1/2)
variable (S)
lemma tendsto_top (hf:Rate S f a b) (h:LexLT 0 0 a b):Tendsto f l atTop:=by
 obtain ⟨C,hC⟩:=hf
 refine tendsto_atTop.2 fun r => ?_
 obtain ⟨x,hx⟩:=exists_gt (max r 0)
 filter_upwards [hC,(S.level_top h).eventually (eventually_ge_atTop (log x+C))]
  with i hi hx'
 rw [max_lt_iff] at hx
 apply le_trans hx.1.le
 rw [← log_le_log_iff hx.2 hi.1]
 linarith only [hx',(abs_le.mp hi.2).1]
lemma pos (hf:Rate S f a b) : ∀ᶠ i in l,0<f i:=hf.choose_spec.mono fun _ h => h.1
lemma little (hf:Rate S f a b) (hg:Rate S g c d) (h:LexLT a b c d):f =o[l] g:=by
 have hr:=(hg.div hf).tendsto_top S (by
  rw [LexLT,sub_pos,eq_comm (a:=(0:ℝ)),sub_eq_zero,eq_comm (a:=c),sub_pos]; exact h)
 rw [isLittleO_iff]
 intro r hr'
 filter_upwards [hr.eventually (eventually_ge_atTop (1/r)),hf.pos S,hg.pos S]
  with i hi h1 h2
 rw [norm_of_nonneg h1.le,norm_of_nonneg h2.le]
 rw [div_le_div_iff₀ hr' h1] at hi
 linarith
lemma tendsto_zero (hf:Rate S f a b) (h:LexLT a b 0 0):Tendsto f l (𝓝 0):=
 (isLittleO_one_iff ℝ).mp (hf.little S (const S one_pos) h)
lemma lt (hf:Rate S f a b) (hg:Rate S g c d) (h:LexLT a b c d):
  ∀ᶠ i in l,f i<g i:=by
 filter_upwards [(hf.little S hg h).def (show 0<(1/2:ℝ) by norm_num),hg.pos S] with i hi hj
 rw [norm_of_nonneg hj.le] at hi
 linarith only [hi,hj,le_norm_self (f i)]
lemma le (hf:Rate S f a b) (hg:Rate S g c d) (h:LexLT a b c d):
  ∀ᶠ i in l,f i≤g i:=(hf.lt S hg h).mono fun _ => le_of_lt
variable {S}
end Rate
end BSD.Speed
end
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.P2
namespace Count
variable {Z X T:Type*} [AddCommGroup Z] [AddCommGroup X] [AddCommGroup T]
structure Codec (t:Z →+ T) (D:Z → X) (H:AddSubgroup X)
  (B:X → Prop) (R:X → T):Prop where
 carry (a b):D (a+b)-(D a+D b)∈H
 ker (a):D a∈H ↔ t a=0
 read {x} (hx:B x) : ∃ a,x-D a∈H∧R x=t a
namespace Codec
variable {t:Z →+ T} {D:Z → X} {H:AddSubgroup X} {B:X → Prop} {R:X → T}
variable (c:Codec t D H B R)
private lemma mem_iff {x y} (h:x-y∈H):x∈H ↔ y∈H:=
 ⟨fun hx => by simpa using H.sub_mem hx h,fun hy => by simpa using H.add_mem h hy⟩
include c
private lemma decode_eq (a b:Z):D a-D b∈H ↔ t a=t b:=by
 have h:=c.carry (a-b) b
 rw [sub_add_cancel,add_comm (D _), ← sub_sub] at h
 rw [mem_iff h,c.ker,map_sub,sub_eq_zero]
variable {x y:X}
lemma read_test (hx:B x) (a:Z):R x=t a ↔ x-D a∈H:=by
 obtain ⟨b,hb,e⟩:=c.read hx
 rw [e, ← c.decode_eq]
 exact (mem_iff (by simpa using hb)).symm
lemma read_eq (hx:B x) (hy:B y):R x=R y ↔ x-y∈H:=by
 obtain ⟨b,hb,e⟩:=c.read hy
 rw [e,c.read_test hx]
 exact mem_iff (by simpa using hb)
lemma read_add (hx:B x) (hy:B y) (ha:B (x+y)):
  R (x+y)=R x+R y:=by
 obtain ⟨a,h₁,e₁⟩:=c.read hx
 obtain ⟨b,h₂,e₂⟩:=c.read hy
 rw [e₁,e₂, ← map_add,c.read_test ha]
 have h:=H.add_mem h₁ h₂
 rw [← add_sub_add_comm] at h
 simpa using H.sub_mem h (c.carry a b)
end CurveBSD.BSD.P2.Count.Codec
end
