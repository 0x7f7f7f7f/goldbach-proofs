import Conjectures.Goldbach.Bsd386Dispersion.Volume041
import Conjectures.Goldbach.Bsd386Dispersion.Volume044
import Conjectures.Goldbach.Bsd386Dispersion.Volume045
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Sequences
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Algebra.Group.Subgroup.Defs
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
open Arena
variable {ι K:Type} [NontriviallyNormedField K] {z:Zoom ι}
variable {A:Arena K z} {c c':ι → Base}
namespace Core
private def line (D:Core A c) (E:Core A c') (d:Base) (h:ℝ):Set (D.X×E.X):=
 {p | ∀ᶠ s in A.gen, ∃ u,D.Holds s p.1 u∧E.Holds s p.2 u ∧
  Weight s.w c default (Base.plane d) h u}
variable {D:Core A c} {E:Core A c'} {d:Base}
private lemma line_loss (eq : ∀ᶠ i in z.ul,c' i=c i+d)
  {p:D.X×E.X} {h b} (l:p∈closure (line D E d h)):
  Deep b p.1 → Deep (b-h) p.2:=by
 have le : ‖p.2‖ * Real.exp (-h) ≤ ‖p.1‖ := by
  apply closure_minimal
   (t:={q:D.X×E.X | ‖q.2‖ * Real.exp (-h) ≤ ‖q.1‖})
   _ (isClosed_le (by fun_prop) (by fun_prop)) l
  intro q m
  apply Filtration.via (norm_nonneg _)
  intro a n
  have r:Deep (a-h) q.2:=by
   apply E.reflect
   filter_upwards [m] with s ⟨u,x,y,w⟩ using ⟨u,y,w.base_loss eq (x.val n)⟩
  apply le_trans (mul_le_mul_of_nonneg_right r.norm_le (Real.exp_pos _).le)
  rw [←Real.exp_add,show -(a-h) + -h = -a by ring]
 intro dp
 unfold Deep
 rw [← mul_le_mul_iff_of_pos_right (Real.exp_pos (-h)),← Real.exp_add]
 convert le.trans dp.norm_le using 3
 ring
private lemma line_mul {a b:D.X×E.X} {h k}
  (l:a∈closure (line D E d h)) (m:b∈closure (line D E d k)):
  a*b∈closure (line D E d (h+k)):=by
 apply map_mem_closure₂ (f:=(· * ·)) continuous_mul l m
 intro _ l _ m
 simp only [line,Set.mem_ofPred]
 filter_upwards [l,m] with _ ⟨_,x,y,p⟩ ⟨_,g,j,q⟩
  using ⟨_,x.mul g,y.mul j,p.mul q⟩
private def lineShuttle (D:Core A c) (E:Core A c')
  (eq : ∀ᶠ i in z.ul,c' i=c i+d):
  Shuttle D.band E.band where
 Rel h x y:=(x,y)∈closure (line D E d h)
 closed _:=isClosed_closure
 mono l k:=by
  refine closure_mono ?_ l
  intro _ m
  unfold line; erw [Set.mem_ofPred]
  filter_upwards [m] with _ ⟨_,x,y,p⟩ using ⟨_,x,y,p.mono k⟩
 zero _:=subset_closure (by unfold line; erw [Set.mem_ofPred]; exact .of_forall fun s => ⟨_,D.zero s,E.zero s,.zero⟩)
 one:=subset_closure (by unfold line; erw [Set.mem_ofPred]; exact .of_forall fun s => ⟨_,D.holds_one s,E.holds_one s,.one⟩)
 add l m:=by
  refine map_mem_closure₂ (f:=((· + ·):D.X×E.X → _ → _)) continuous_add l m ?_
  intro _ l _ m
  simp only [line,Set.mem_ofPred]
  filter_upwards [l,m] with _ ⟨_,x,y,p⟩ ⟨_,g,j,q⟩
   using ⟨_,x.add g,y.add j,p.add q⟩
 mul l m:=line_mul l m
 loss l:=line_loss eq l
 smul k {h x y} l:=by
  rw [Algebra.smul_def,Algebra.smul_def]
  have m:(algebraMap K D.X k,algebraMap K E.X k)∈line D E d 0:=
   by simp only [line,Set.mem_ofPred]; exact .of_forall fun s => ⟨_,D.scalar s k,E.scalar s k,.scalar k⟩
  have:=line_mul (subset_closure m) l
  rw [zero_add] at this
  exact this
lemma shuttle (D:Core A c) (E:Core A c')
  (eq : ∀ᶠ i in z.ul,c' i=c i+d):
  ∃ g:Shuttle D.band E.band, ∀ {x:D.X} {y:E.X} (P:Page) (U:Cell) (h:ℝ),
   (∀ᶠ s in A.gen, ∃ u,D.Holds s x u∧E.Holds s y u) →
   (∀ q∈U,⟪Base.plane d,q⟫≤h) →
   g.Rel h (D.proj P U x) (E.proj P U y):=by
 refine ⟨D.lineShuttle E eq,?_⟩
 intro x y P U h common l
 change (_,_)∈closure (line D E d h)
 apply subset_closure
 intro s _ f
 obtain ⟨_,p,u,j,k⟩:=Arena.peel common s f
 obtain ⟨_,v,r,m⟩:=split P U f j.bounded
 refine ⟨_,p.trans r,?_⟩
 intro w a
 have hu:=D.more j (r.le.trans a)
 have hv:=E.more k (r.le.trans a)
 have pi:=m.mono a
 have dx:=hu.part pi.part
 exact ⟨v,dx,hv.part (pi.shift eq).part,(pi.weight dx.bounded l).base_page⟩
lemma with_eval {R:Type} [CommRing R] [Algebra K R]
  (f : ∀ j,R →ₐ[K] Run (A.view j))
  (bound : ∀ r, ∃ b, ∀ j,Val (A.seed j) c b (f j r)):
  ∃ (D:Core A c) (e:R →ₐ[K] D.band),
   ∀ s r,D.Holds s (e r) (f s.j r):=by
 let F:Focus A c R:=⟨fun j => f j,bound⟩
 obtain ⟨D,k⟩:=F.exists_core
 change ∀ r, ∃ x, ∀ s,D.Holds s x (f s.j r) at k
 choose e h using k
 refine ⟨D,{
  toFun:=e
  map_one':=eq (.of_forall fun s => ⟨_,h _ _,by rw [map_one]; exact D.holds_one s⟩)
  map_zero':=eq (.of_forall fun s => ⟨_,h _ _,by rw [map_zero]; exact D.zero s⟩)
  map_add':=fun a b => eq (.of_forall fun s =>
   ⟨_,h (a+b) s,by rw [map_add]; exact (h a s).add (h b s)⟩)
  map_mul':=fun a b => eq (.of_forall fun s =>
   ⟨_,h (a*b) s,by rw [map_mul]; exact (h a s).mul (h b s)⟩)
  commutes':=fun k => eq (.of_forall fun s =>
   ⟨_,h (algebraMap _ _ k) s,by rw [AlgHom.commutes]; exact D.scalar s k⟩) },fun s r => h r s⟩
lemma realize {α:Type} {s:A.State} {f:α → D.band} {u:α → s.R}
  (hu : ∀ i,D.Holds s (f i) (u i))
  {t:Word K α} {x} (h:Render s.w c u t x):
  D.Holds s (t.eval D.band f) x:=by
 induction t generalizing x with
 | atom =>
   rw [Render] at h; rw [Word.eval]; exact (hu _).like h.symm
 | const =>
   rw [Render] at h; rw [Word.eval]; exact (D.scalar ..).like h.symm
 | add _ _ a b =>
   rw [Render] at h; rw [Word.eval]
   rcases h with ⟨_,_,g,k,rfl⟩
   exact (a g).add (b k)
 | mul _ _ a b =>
   rw [Render] at h; rw [Word.eval]
   rcases h with ⟨_,_,g,k,rfl⟩
   exact (a g).mul (b k)
 | proj _ _ _ a =>
   rw [Render] at h; rw [Word.eval]
   rcases h with ⟨_,g,p⟩
   exact (a g).part p
lemma deep_iff {α:Type} {f:α → D.band}
  (u : ∀ j,α → Run (A.view j)) (hu : ∀ s i,D.Holds s (f i) (u s.j i))
  (t:Word K α) (b):
  Deep b (t.eval D.band f) ↔
   ∀ (s:A.State) x,Render s.w c (u s.j) t x → Val s.w c b x:=by
 refine ⟨fun h s x r => (realize (hu s) r).val h,fun k => D.reflect ?_⟩
 intro s _ g
 obtain ⟨w,p,x,h⟩:=Render.exists_peel g (fun i => (hu s i).bounded) t
 exact ⟨w,p,fun _ l =>
  ⟨x,realize (hu _) (h.mono l),k (s.up (p.le.trans l)) _ (h.mono l)⟩⟩
end Core
section Singleton
variable {v:View K z} {w:World v}
structure Theater (w:World v) where
 band:(ι → Base) → BandAlg K
 eval (c:ι → Base):bounded w c →ₐ[K] band c
 deep_iff (c:ι → Base) {α:Type} (u:α → bounded w c) (t:Word K α) b:
  Deep b (t.eval (band c) (fun i => eval c (u i))) ↔
   ∀ r x,w≤r → Render r c (fun i => (u i).val) t x → Val r c b x
 transport {c c':ι → Base} {d:Base} (eq : ∀ᶠ i in z.ul,c' i=c i+d):
  ∃ s:Shuttle (band c) (band c'),
   ∀ (x:bounded w c) (y:bounded w c') (_:x.val=y.val)
    (P:Page) (U:Cell) (h:ℝ) (_ : ∀ q∈U,⟪Base.plane d,q⟫≤h),
    s.Rel h
     ((band c).pr.proj P U (eval c x))
     ((band c').pr.proj P U (eval c' y))
lemma World.Sound.theater (ok:w.Sound):Nonempty (Theater w):=by
 let A:Arena K z:=⟨PUnit,fun _ => v,fun _ => w,⟨.unit,ok⟩⟩
 have ub (c) (x:bounded w c) : ∃ b, ∀ _:A.J,Val w c b x.val:=by
  obtain ⟨_,h⟩:=x.property
  exact ⟨_,fun _ => h⟩
 choose D e he using fun c => Core.with_eval (A:=A) (c:=c)
  (fun _ => (bounded w c).val) (ub c)
 refine ⟨⟨fun c => (D c).band,e,?_,?_⟩⟩
 · intro c α u t b
   rw [Core.deep_iff (fun _ i => (u i).val) (fun s i => he c s (u i))]
   exact ⟨fun h r x l => h ⟨.unit,r,l⟩ x,fun h s x => h _ x s.ok⟩
 · intro c c' d eq
   obtain ⟨s,h⟩:=(D c).shuttle (D c') eq
   refine ⟨s,fun x y l P U h' k => h P U h' (.of_forall fun r => ?_) k⟩
   exact ⟨_,he c r x,(he c' r y).congr (.of_forall fun i => congrFun l.symm i)⟩
namespace Theater
variable (T:Theater w) {x:bounded w c} {b:ℝ} {P:Page} {q:Plane}
lemma deep (v:Val w c b x.val):Deep b (T.eval c x):=by
 rw [← Word.eval_atom _ (T.eval c)]
 refine (T.deep_iff c id (.atom x) b).mpr ?_
 intro _ _ l h
 rw [Render] at h
 exact h.symm.val (v.mono l)
lemma germ
  (depth : ∀ e<b, ∃ V:Cell,q∈V ∧
   Deep e ((T.band c).pr.proj P V (T.eval c x))):OpenAt w c P x.val q b:=by
 intro d l
 obtain ⟨e,g,h⟩:=exists_between l
 obtain ⟨V,m,k⟩:=depth e h
 refine ⟨V,m,window_of_piece x.property g (fun _ _ l p => ?_)⟩
 exact (T.deep_iff c id (.proj P V (.atom x)) e).mp
  (by simpa) _ _ l ((Render.atom x).proj p.part)
end Theater
end Singleton
end BSD.H.BN
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD
open AlgebraicGeometry CategoryTheory Limits
namespace BSD.Common
variable {R S T U:Type} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
namespace Dimension
open Order
variable {A B:Scheme.{0}}
lemma points (A:Scheme):topologicalKrullDim A=krullDim A:=
 krullDim_eq_of_orderIso irreducibleSetEquivPoints
lemma mono (w:A ⟶ B):Monotone w:=by
 intro p q hp
 exact Specializes.map (show q ⤳ p from hp) w.continuous
lemma lt {p q:A} (h:p≤q) (ne:p≠q):p<q:=by
 refine lt_of_le_not_ge h (fun he => ne ?_)
 exact ((show p ⤳ q from he).antisymm h).eq
lemma strictMono (w:A ⟶ B) [LocallyQuasiFinite w]:StrictMono w:=by
 intro p q hp
 exact lt (mono w hp.le) fun e =>
  hp.ne' (Sch.lqf_incomparable w hp.le e.symm)
lemma le_lqf (w:A ⟶ B) [LocallyQuasiFinite w]:
  topologicalKrullDim A≤topologicalKrullDim B:=by
 rw [points,points]
 exact krullDim_le_of_strictMono _ (strictMono w)
lemma height_finite (w:A ⟶ B) [IsFinite w] (p:A):
  height p=height (w p):=by
 apply height_eq_of_strictMono _ (strictMono w)
 intro a b h
 obtain ⟨a',ha,rfl⟩:=w.isClosedMap.specializingMap (show w a ⤳ b from h.le)
 exact ⟨_,lt ha (fun e => h.ne (congrArg w e)),rfl⟩
lemma eq_finite (w:A ⟶ B) [IsFinite w] [Surjective w]:
  topologicalKrullDim A=topologicalKrullDim B:=by
 refine le_antisymm (le_lqf w) ?_
 rw [points,points,krullDim_eq_iSup_height]
 apply iSup_le
 intro b
 obtain ⟨a,rfl⟩:=w.surjective b
 rw [← height_finite]
 exact height_le_krullDim _
lemma coheight_flat (w:A ⟶ B) [LocallyQuasiFinite w] [Flat w] (p:A):
  coheight p=coheight (w p):=by
 apply coheight_eq_of_strictMono _ (strictMono w)
 intro a b h
 obtain ⟨a',ha,rfl⟩:=Flat.generalizingMap w (show b ⤳ w a from h.le)
 exact ⟨_,lt ha (fun e => h.ne (congrArg w e)),rfl⟩
lemma le_of_cov {d:WithBot ℕ∞}
  (h : ∀ p:A, ∃ (B:Scheme.{0}) (w:B ⟶ A),
   IsOpenImmersion w∧p∈Set.range w∧topologicalKrullDim B≤d):
  topologicalKrullDim A≤d:=by
 rw [points,krullDim_eq_iSup_coheight]
 apply iSup_le
 intro p
 obtain ⟨B,w,_,⟨q,rfl⟩,e⟩:=h p
 rw [← coheight_flat]
 rw [points] at e
 exact le_trans (coheight_le_krullDim q) e
lemma lt_of_not_dom (w:A ⟶ B) [LocallyQuasiFinite w] [IrreducibleSpace B]
  (hw : ¬ IsDominant w) {n:ℕ} (hn:topologicalKrullDim B≤n):
  topologicalKrullDim A<n:=by
 rw [points,krullDim_lt_coe_iff]
 intro l
 have e:w l.last<genericPoint B:=by
  refine lt (genericPoint_specializes _) (fun eq => hw ⟨?_⟩)
  have:Dense {genericPoint B}:=dense_iff_closure_eq.mpr (genericPoint_closure B)
  exact this.mono (Set.singleton_subset_iff.mpr ⟨_,eq⟩)
 rw [points, ← WithBot.coe_natCast] at hn
 have:(l.length:ℕ∞)+1≤n:=
  calc
   _≤height (w l.last)+1:=by
    gcongr
    exact length_le_height_last.trans (height_le_height_apply_of_strictMono _ (strictMono w) _)
   _≤_:=(height_add_one_le e).trans (WithBot.coe_le_coe.mp ((height_le_krullDim _).trans hn))
 exact Nat.lt_of_succ_le (by exact_mod_cast this)
lemma spec (S:Type) [CommRing S]:
  topologicalKrullDim (Spec (.of S))=ringKrullDim S:=
 PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim S
lemma ring_eq_finite (i:R →+* S) (hi:i.Finite) (inj:Function.Injective i):
  ringKrullDim S=ringKrullDim R:=by
 have:IsFinite (spMap i):=(IsFinite.SpecMap_iff _).mpr hi
 have:Surjective (spMap i):=⟨hi.to_isIntegral.comap_surjective inj⟩
 rw [← spec, ← spec]
 exact eq_finite (spMap i)
variable (k:Type) [Field k]
lemma trdeg_invariant (S T:Type) [CommRing S] [CommRing T] [Nontrivial S] [IsDomain T]
  [Algebra k S] [Algebra k T] [Algebra S T] [IsScalarTower k S T]
  [FaithfulSMul S T] [Algebra.IsAlgebraic S T]:
  Algebra.trdeg k T=Algebra.trdeg k S:=by
 rw [← trdeg_add_eq k S,trdeg_eq_zero (R:=S),add_zero]
lemma field:ringKrullDim k=0:=Order.krullDim_eq_zero (α:=PrimeSpectrum k)
lemma normalization (d:ℕ) (i:MvPolynomial (Fin d) k →+* S)
  (inj:Function.Injective i) (fin:i.Finite):ringKrullDim S=d:=by
 rw [ring_eq_finite i fin inj]
 simp [field]
lemma trdeg_dim_exists (S:Type) [CommRing S] [IsDomain S]
  [Algebra k S] [Algebra.FiniteType k S]:
  ∃ d:ℕ,Algebra.trdeg k S=d∧ringKrullDim S=d:=by
 obtain ⟨d,i,inj,fin⟩:=exists_finite_inj_algHom_of_fg k S
 let:=i.toRingHom.toAlgebra
 let P:=MvPolynomial (Fin d) k
 have:IsScalarTower k P S := .of_algebraMap_eq' i.comp_algebraMap.symm
 have:FaithfulSMul P S:=(faithfulSMul_iff_algebraMap_injective _ _).mpr inj
 have:Module.Finite P S:=fin
 refine ⟨d, ?_, ?_⟩
 · rw [trdeg_invariant k P]
   simp [P,MvPolynomial.trdeg_of_isDomain]
 · exact normalization k d i.toRingHom inj fin
end Dimension
namespace Sch
variable {k:Type} [Field k] {X Y:Sch k}
section
variable [AlgebraicGeometry.IsIntegral X.scheme.left] [LocallyOfFiniteType X.scheme.hom]
lemma AffChart.trdeg_dim (c:X.AffChart) [Nontrivial c.S]:
  ∃ d:ℕ,Algebra.trdeg k X.ff=d∧ringKrullDim c.S=d:=by
 let:=c.a.toAlgebra
 have:Algebra.FiniteType k c.S:=c.finiteType
 let:=c.toFF.toAlgebra
 have:=c.isFractionRing
 have:IsScalarTower k c.S X.ff := .of_algebraMap_eq' c.toFF_a.symm
 have:Algebra.IsAlgebraic c.S X.ff:=
  (IsFractionRing.comap_isAlgebraic_iff (K:=X.ff)).mpr inferInstance
 rw [Dimension.trdeg_invariant k c.S]
 exact Dimension.trdeg_dim_exists k c.S
lemma dim_eq_trdeg (X:Sch k) [AlgebraicGeometry.IsIntegral X.scheme.left]
  [LocallyOfFiniteType X.scheme.hom]:
  topologicalKrullDim X.scheme.left=X.dim∧Algebra.trdeg k X.ff=X.dim:=by
 obtain ⟨c,_⟩:=X.exists_affChart_nontrivial
 obtain ⟨d,e,h⟩:=c.trdeg_dim
 have eq:topologicalKrullDim X.scheme.left=d:=by
  apply le_antisymm
  · apply Dimension.le_of_cov
    intro p
    obtain ⟨b,hb⟩:=X.exists_affChart p
    have:=b.nontrivial hb
    obtain ⟨n,en,hn⟩:=b.trdeg_dim
    have nd:n=d:=by exact_mod_cast en.symm.trans e
    refine ⟨_,X.probe b.pt,inferInstance,hb, ?_⟩
    rw [Dimension.spec,hn,nd]
  · rw [← h, ← Dimension.spec]
    exact Dimension.le_lqf (X.probe c.pt)
 have:X.dim=d:=by simp [dim,eq]
 exact this.symm ▸ ⟨eq,e⟩
instance essFiniteType_ff:Algebra.EssFiniteType k X.ff:=by
 obtain ⟨c,_⟩:=X.exists_affChart_nontrivial
 let:=c.a.toAlgebra
 have:Algebra.FiniteType k c.S:=c.finiteType
 let:=c.toFF.toAlgebra
 have:=c.isFractionRing
 have:IsScalarTower k c.S X.ff := .of_algebraMap_eq' c.toFF_a.symm
 have:=Algebra.EssFiniteType.of_isLocalization X.ff (nonZeroDivisors c.S)
 exact Algebra.EssFiniteType.comp k c.S X.ff
variable [AlgebraicGeometry.IsIntegral Y.scheme.left] [LocallyOfFiniteType Y.scheme.hom]
namespace NatHom
variable (u:X ⟶ Y)
lemma dominant_of_dim [LocallyQuasiFinite u.scheme.left] (h:Y.dim≤X.dim):
  IsDominant u.scheme.left:=by
 by_contra hn
 have:=Dimension.lt_of_not_dom u.scheme.left hn Y.dim_eq_trdeg.1.le
 rw [X.dim_eq_trdeg.1] at this
 exact (not_lt_of_ge h) (by exact_mod_cast this)
lemma ffMap_trdeg [IsDominant u.scheme.left]:
  letI:=u.ffMap.toRingHom.toAlgebra
  Y.dim+Algebra.trdeg Y.ff X.ff=(X.dim:Cardinal):=by
 let:=u.ffMap.toRingHom.toAlgebra
 have:IsScalarTower k Y.ff X.ff := .of_algebraMap_eq' u.ffMap.comp_algebraMap.symm
 rw [← X.dim_eq_trdeg.2, ← Y.dim_eq_trdeg.2]
 exact trdeg_add_eq _ _
lemma ffMap_finite_of_dim [IsDominant u.scheme.left] (h:X.dim≤Y.dim):
  letI:=u.ffMap.toRingHom.toAlgebra
  Module.Finite Y.ff X.ff:=by
 let:=u.ffMap.toRingHom.toAlgebra
 have:IsScalarTower k Y.ff X.ff := .of_algebraMap_eq' u.ffMap.comp_algebraMap.symm
 have:=Algebra.EssFiniteType.of_comp k Y.ff X.ff
 have:Algebra.IsAlgebraic Y.ff X.ff:=by
  rw [← trdeg_eq_zero_iff]
  by_contra hn
  have:1≤Algebra.trdeg Y.ff X.ff:=Cardinal.one_le_iff_ne_zero.mpr hn
  have:(Y.dim:Cardinal.{0})+1≤X.dim:=by
   rw [← u.ffMap_trdeg]; gcongr
  exact (Nat.not_succ_le_self _) ((show Y.dim+1≤X.dim by exact_mod_cast this).trans h)
 exact Algebra.finite_of_essFiniteType_of_isAlgebraic
end NatHom
end
variable (X) [QuasiCompact X.scheme.hom] [LocallyOfFiniteType X.scheme.hom]
end Sch
end BSD.Common
end CurveBSD
end
end
namespace CurveBSD.BSD.P2.Profile
structure Phase (F:Level) (p:Profile):Prop where
 nonneg:0≤p
 compact:p.Compact
 level:p.AtLevel F
 bv:p.BV
namespace Phase
variable {F K:Level} {p q:Profile}
lemma mu_nonneg (hp:p.Phase F):0≤p.mu:=Profile.mu_nonneg hp.nonneg
lemma nu_nonneg (hp:p.Phase F):0≤p.nu:=Profile.nu_nonneg hp.nonneg
@[simp] theorem zero:Phase F 0:=⟨le_rfl, .zero, .zero, .zero⟩
lemma add (hp:p.Phase F) (hq:q.Phase F):
  (p+q).Phase F:=
 ⟨add_nonneg hp.nonneg hq.nonneg,hp.compact.add hq.compact,
  hp.level.add hq.level,hp.bv.add hq.bv⟩
lemma sup (hp:p.Phase F) (hq:q.Phase F):
  (p⊔q).Phase F:=
 ⟨hp.nonneg.trans le_sup_left,hp.compact.sup hq.compact,
  hp.level.sup hq.level,hp.bv.sup hq.bv⟩
lemma inf (hp:p.Phase F) (hq:q.Phase F):
  (p⊓q).Phase F:=
 ⟨le_inf hp.nonneg hq.nonneg,hp.compact.inf hq.compact,
  hp.level.inf hq.level,hp.bv.inf hq.bv⟩
lemma smul (hp:p.Phase F) {c:ℝ} (hc:0≤c):
  (c•p).Phase F:=
 ⟨smul_nonneg hc hp.nonneg,hp.compact.smul c,hp.level.smul c,hp.bv.smul c⟩
lemma sum {ι:Type*} {s:Finset ι} {f:ι → Profile} (h : ∀ i∈s,(f i).Phase F):
  (∑ i∈s,f i).Phase F:=
 Finset.sum_induction f (Phase F) (fun _ _ => add) zero h
lemma transpose (hp:p.Phase F):(p.transpose).Phase F:=
 ⟨(transpose_nonneg ..).mpr hp.nonneg,hp.compact.transpose,hp.level.transpose,hp.bv.transpose⟩
lemma left (hp:p.Phase F) (z):(p.left z).Phase F:=
 ⟨(left_nonneg ..).mpr hp.nonneg,hp.compact.left z,hp.level.left z,hp.bv.left z⟩
lemma right (hp:p.Phase F) (z):(p.right z).Phase F:=
 ⟨(right_nonneg ..).mpr hp.nonneg,hp.compact.right z,hp.level.right z,hp.bv.right z⟩
lemma U (hp:p.Phase F) (z):(p.U z).Phase F:=
 ⟨(U_nonneg ..).mpr hp.nonneg,hp.compact.U z,hp.level.U z,hp.bv.U z⟩
end Phase
end CurveBSD.BSD.P2.Profile
section
open Filter
namespace CurveBSD
open Filter Topology MeasureTheory
namespace BSD.P2.Profile
variable {F:Level} {p q:Profile}
lemma Phase.basic (hp:p.Phase F):p.Basic:=⟨hp.nonneg,hp.compact⟩
private lemma envelope_BX923a1df57340 {X:Type*} [TopologicalSpace X] (f:X → ℝ) (hf : ∀ x,0≤f x):
  ∃ g:X → ℝ,LowerSemicontinuous g∧(∀ x,0≤g x)∧(∀ x,g x≤f x) ∧
   ∀ x,ContinuousAt f x → g x=f x:=by
 let S (x:X):={r:ℝ | ∀ᶠ y in 𝓝 x,r≤f y}
 have hmem (x:X):0∈S x:=Eventually.of_forall hf
 have htop (x:X) {r} (hr:r∈S x):r≤f x:=(show ∀ᶠ y in 𝓝 x,r≤f y from hr).self_of_nhds
 let g (x:X):=sSup (S x)
 have hg (x:X):g x≤f x:=csSup_le ⟨_,hmem x⟩ (fun _ => htop x)
 have le_g (x:X) {r} (hr:r∈S x):r≤g x:=
  le_csSup (show BddAbove (S x) from ⟨_,fun _ => htop x⟩) hr
 refine ⟨g, ?_,fun x => le_g x (hmem x),hg, ?_⟩
 · intro x r hr
   obtain ⟨a,ha,h⟩:=exists_lt_of_lt_csSup (show (S x).Nonempty from ⟨_,hmem x⟩) hr
   filter_upwards [eventually_eventually_nhds.mpr ha] with y hy
   exact h.trans_le (le_g y hy)
 · intro x hx
   refine le_antisymm (hg x) <| le_of_forall_lt_imp_le_of_dense fun a ha => le_g x ?_
   exact hx.eventually (le_mem_nhds ha)
lemma Phase.exists_lower (hp:p.Phase F):
  ∃ q:Profile,q.Lsc∧q.AtLevel F∧q≤p∧q =ᵐ[volume] p:=by
 obtain ⟨f,hl,h0,hle,hc⟩:=envelope_BX923a1df57340 (p.down F) (fun z => hp.nonneg _)
 have hm (g):Measurable (fun t => f ⟨t,g⟩):=
  hl.measurable.comp (TimeType.continuous_mk continuous_id' continuous_const).measurable
 have ht:Tail f:=(p.tail_down F).mono fun z => by
  rw [abs_of_nonneg (h0 z)]
  exact (hle z).trans (le_abs_self _)
 let q:=ofLevel F f hm ht
 have hq:0≤q:=fun _ => h0 _
 have hqp:q≤p:=fun z => (hle _).trans_eq (hp.level.down_resTime z)
 have hqc:q.Compact:=
  hp.compact.mono fun z hz => le_antisymm ((hqp z).trans_eq hz) (hq z)
 refine ⟨q,⟨⟨hq,hqc⟩,hl.comp F.continuous_resTime⟩,atLevel_ofLevel .., hqp, ?_⟩
 have mp:MeasurePreserving F.resTime:=
  TimeType.measurePreserving_map F.res F.continuous_res F.surjective_res
 filter_upwards [mp.quasiMeasurePreserving.ae (hp.bv.ae_continuousAt_down F)] with z hz
 exact (hc _ hz).trans (hp.level.down_resTime z)
end BSD.P2.Profile
namespace BSD.P2.Edges
variable {p q:Profile}
lemma mu_congr (h:p =ᵐ[volume] q):p.mu=q.mu:=integral_congr_ae h
lemma nu_congr (h:p =ᵐ[volume] q):p.nu=q.nu:=by
 apply integral_congr_ae
 filter_upwards [h] with z hz
 rw [hz]
lemma transpose_congr (h:p =ᵐ[volume] q):
  p.transpose =ᵐ[volume] q.transpose:=by
 filter_upwards [(Measure.measurePreserving_inv volume).quasiMeasurePreserving.ae h] with z hz
 simp [hz]
end BSD.P2.Edges
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Amplification
open Filter MeasureTheory
open scoped Topology
abbrev Good:=Profile.Phase
def On (p:Profile) (s:Set ℝ):Prop:=
 ∀ z,p z≠0 → z.t∈s
def Relevant (P:ℝ) (s t:Set ℝ):Prop:=
 ∃ x∈s, ∃ y∈t, |x-y| = P ∨ |x-y| = 2*P
def DeckFree (P:ℝ) (s:Set ℝ):Prop:=
 ∀ x∈s, ∀ y∈s, ∀ n:ℤ,x-y=n*P → x=y
noncomputable def ξ (E:Profile → ℝ) (p:Profile):ℝ:=
 E p-p.mu*p.nu
structure Savings (F:Level) (primes:Set Nat.Primes) (E:Profile → ℝ):Prop where
 mixed {J M N} {s t u:Set ℝ} (hJ:Good F J) (hM:Good F M) (hN:Good F N)
  (hs:On J s) (ht:On M t) (hu:On N u)
  (hst:Disjoint s t) (hsu:Disjoint s u) (htu:Disjoint t u)
  (hfree : ∀ l∈primes,Relevant (Real.log l) t u →
   DeckFree (Real.log l) (s∪t)∧DeckFree (Real.log l) (s∪u)):
  E (J+M+N)+E J≤E (J+M)+E (J+N)+primePair F primes {1,2} M N
 extra {ι:Type} [Fintype ι] {J} {M:ι → Profile} {s} {t:ι → Set ℝ}
  (hJ:Good F J) (hM : ∀ i,Good F (M i))
  (hs:On J s) (ht : ∀ i,On (M i) (t i))
  (hst : ∀ i,Disjoint s (t i)) (htt:Pairwise (fun i j ↦ Disjoint (t i) (t j)))
  (hw : ∀ i, ∃ x,t i⊆Set.Icc x (x+1/2))
  {P} (hP:P⊆primes) (hd : ∀ l∈P,DeckFree (Real.log l) s):
  let Y := ∑ i,M i
  E (J+Y)≤E J+primePair F P Set.univ J Y +
   primePair F P Set.univ Y Y/2 + ∑ i,ξ E (M i)
structure Bounds (F:Level) (primes:Set Nat.Primes) (E:Profile → ℝ):Prop
  extends Savings F primes E where
 cofinite:primesᶜ.Finite
 nonneg {p}:Good F p → 0≤E p
 scale {p} {c:ℝ}:Good F p → 0≤c → E (c•p)=c^2*E p
 timeShift {p} (hp:Good F p) (t:ℝ):E (p.U ⟨t,1⟩)=E p
 transpose {p}:Good F p → E p.transpose=E p
 lsc {p} {q:ℕ → Profile} (hp:Good F p) (hq : ∀ n,Good F (q n))
  (hs : ∃ R, ∀ n z,q n z≠0 → |z.t| ≤ R)
  (ht:Tendsto (fun n ↦ ∫ z, |q n z-p z|) atTop (𝓝 0)):
  ∀ r<E p, ∀ᶠ n in atTop,r≤E (q n)
 restrict {f g k} (hf:Good F f) (hg:Good F g) (hk:Good F k):
  Integrable (fun z:TimeAxis ↦ k z*E (f+z.R•g.left z⁻¹)) ∧
  ∫ z:TimeAxis,k z*E (f+z.R•g.left z⁻¹) ≤
   k.mu*E f+k.nu*E g+2*Real.sqrt (E f*E g*E k)
end CurveBSD.BSD.P2.Amplification
end
noncomputable section
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry
variable {R:Type} [CommRing R] {X Y:Sch R}
namespace LineBundle
variable (L:LineBundle X)
lemma vector_properties:
  Smooth L.vectorProj.scheme.left ∧
  Surjective L.vectorProj.scheme.left ∧
  IsAffineHom L.vectorProj.scheme.left:=by
 exact Props.vector_properties L
instance:Smooth L.vectorProj.scheme.left:=L.vector_properties.1
instance:Surjective L.vectorProj.scheme.left:=L.vector_properties.2.1
instance:IsAffineHom L.vectorProj.scheme.left:=L.vector_properties.2.2
end LineBundle
end CurveBSD.BSD.Common
end
namespace CurveBSD
open scoped Classical
namespace BSD.P2.FreqBox
variable {F:Level} {P:Pole}
private lemma exists_tile (ha:P.IsAnchor) (c:Cell) (hc:c.F=F)
  (hp:0<P c.center) (hd:c.dur≤0.54):
  ∃ i:Tile F,i.cell=c∧i.slot.h=P c.center:=by
 cases c with
 | place =>
   exact False.elim (hp.ne' (ha _))
 | time t =>
   subst F
   exact ⟨⟨⟨t.a,t.b,_,t.lt,hd,hp⟩,t.g⟩,rfl,rfl⟩
private lemma ofPartition {s:Finset Cell} (hs:Cell.Partition s F)
  (hd : ∀ c∈s,c.dur≤0.54) (h0:0≤P) (ha:P.IsAnchor) (hp:P.Adapted s):
  ∃ t:Finset (Tile F),Tiling t P ∧ ∀ i∈t,i.cell∈s∧i.slot.h=P i.cell.center:=by
 let s':=s.filter (fun c => 0<P c.center)
 have ex (c:Cell) (hc:c∈s'):=exists_tile ha c (hs.level c (Finset.mem_filter.mp hc).1)
  (Finset.mem_filter.mp hc).2 (hd _ (Finset.mem_filter.mp hc).1)
 let:Nonempty (Tile F):=⟨⟨Classical.ofNonempty,1⟩⟩
 choose! i hic hih using ex
 refine ⟨s'.image i,⟨?_,?_⟩, ?_⟩
 · intro a ha b hb hne
   obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp ha
   obtain ⟨d,hd,rfl⟩:=Finset.mem_image.mp hb
   rw [Tile.apart_iff,hic c hc,hic d hd]
   exact hs.disjoint (Finset.mem_filter.mp hc).1 (Finset.mem_filter.mp hd).1
    (fun h => hne (congrArg i h))
 · rw [Finset.sum_image]
   swap
   · intro c hc d hd he
     exact (hic c hc).symm.trans ((congrArg Tile.cell he).trans (hic d hd))
   rw [show ∑ c∈s',(i c).pole = ∑ c∈s',P c.center•c.pole from
    Finset.sum_congr rfl fun c hc => by rw [Tile.pole_eq,hic c hc,hih c hc]]
   apply (hp.expand hs).trans
   symm
   apply Finset.sum_subset (Finset.filter_subset ..)
   intro c hc hc'
   have h:P c.center=0:=
    (not_lt.mp (fun h => hc' (Finset.mem_filter.mpr ⟨hc,h⟩))).antisymm (h0 _)
   rw [h,zero_smul]
 · intro a ha
   obtain ⟨c,hc,rfl⟩:=Finset.mem_image.mp ha
   rw [hic c hc]
   exact ⟨(Finset.mem_filter.mp hc).1,hih c hc⟩
lemma exists_tiling_small (h0:0≤P) (ha:P.IsAnchor) (hp:P.AtLevel F)
  {δ:ℝ} (hδ:0<δ):
  ∃ t:Finset (Tile F),Tiling t P ∧ ∀ i∈t,i.slot.μ≤δ:=by
 obtain ⟨r,hr,hb⟩:=P.exists_bound
 have hr':=add_pos_of_nonneg_of_pos hr zero_lt_one
 obtain ⟨s,hs,hp',hd⟩:=Pole.exists_partition_level {P} F (by simpa)
  (lt_min (show (0:ℝ)<0.54 by norm_num) (div_pos hδ hr'))
 obtain ⟨t,ht,ht'⟩:=ofPartition hs (fun c hc => (hd c hc).trans (min_le_left ..))
  h0 ha (hp' P (Finset.mem_singleton_self _))
 refine ⟨t,ht,fun i hi => ?_⟩
 have hlen:i.slot.len≤δ/(r+1):=(hd _ (ht' i hi).1).trans (min_le_right ..)
 have hh:i.slot.h≤r+1:=
  (ht' i hi).2.trans_le ((abs_le.mp (hb _)).2.trans (le_add_of_nonneg_right zero_le_one))
 exact (mul_le_mul_of_nonneg_right hh i.slot.len_pos.le).trans ((le_div_iff₀' hr').mp hlen)
lemma exists_tiling (h0:0≤P) (ha:P.IsAnchor) (hp:P.AtLevel F):
  ∃ t:Finset (Tile F),Tiling t P:=by
 obtain ⟨t,ht,-⟩:=exists_tiling_small h0 ha hp zero_lt_one
 exact ⟨t,ht⟩
lemma exists_tiling_under (h0:0≤P) (ha:P.IsAnchor) (hp:P.AtLevel F)
  (u:Finset Pole) (hu : ∀ Q∈u,0≤Q∧Q.AtLevel F)
  (cover : ∀ x,0<P x → ∃ Q∈u,P x≤Q x):
  ∃ t:Finset (Tile F),Tiling t P ∧ ∀ i∈t, ∃ Q∈u,i.pole≤Q:=by
 obtain ⟨s,hs,had,hd⟩:=Pole.exists_partition_level (insert P u) F
  ((Finset.forall_mem_insert _ _ _).mpr ⟨hp,fun Q h => (hu Q h).2⟩)
  (show (0:ℝ)<0.54 by norm_num)
 obtain ⟨t,ht,ht'⟩:=ofPartition hs hd h0 ha (had _ (Finset.mem_insert_self ..))
 refine ⟨t,ht,fun i hi => ?_⟩
 obtain ⟨hic,he⟩:=ht' i hi
 obtain ⟨Q,hQ,h⟩:=cover i.cell.center (he ▸ i.slot.pos)
 refine ⟨Q,hQ,fun x => ?_⟩
 by_cases hx:x∈i.cell.set
 · rw [Tile.pole_eq,Pole.smul_apply,Cell.pole_apply_mem _ hx,mul_one,he,
    (had _ (Finset.mem_insert_of_mem hQ)).constant _ hic _ hx]
   exact h
 · rw [i.pole_zero hx]
   exact (hu Q hQ).1 x
lemma Tile.split_sup (a:Tile F) {P Q:Pole}
  (hP:0≤P) (hPF:P.AtLevel F) (hQ:0≤Q) (hQF:Q.AtLevel F)
  (hle:a.pole≤P⊔Q):
  ∃ t:Finset (Tile F),Tiling t a.pole ∧ ∀ i∈t,i.pole≤P∨i.pole≤Q:=by
 simpa using exists_tiling_under a.pole_nonneg a.isAnchor_pole a.atLevel_pole {P,Q}
  (by simp [hP,hPF,hQ,hQF]) (fun x _ => by simpa using hle x)
lemma Tiling.refine {s:Finset (Tile F)} (hs:Tiling s P) (a:Tile F) (hle:a.pole≤P):
  ∃ t:Finset (Tile F),Tiling t a.pole ∧ ∀ i∈t, ∃ j∈s,i≤j:=by
 have cover (x) (hx:0<a.pole x) : ∃ Q∈s.image Tile.pole,a.pole x≤Q x:=by
  obtain ⟨j,hj,he⟩:=hs.at_point (hx.trans_le (hle x)).ne'
  exact ⟨_,Finset.mem_image_of_mem _ hj,(hle x).trans_eq he⟩
 have hu : ∀ Q∈s.image Tile.pole,0≤Q∧Q.AtLevel F:=by
  intro Q h
  obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
  exact ⟨j.pole_nonneg,j.atLevel_pole⟩
 simpa [Tile.pole_le_iff] using
  exists_tiling_under a.pole_nonneg a.isAnchor_pole a.atLevel_pole _ hu cover
end BSD.P2.FreqBox
end CurveBSD
end
namespace CurveBSD.BSD.P2.Score
section
open MeasureTheory SharedCat Set
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable (f g:Score L)
private lemma map_rect {α:Type*} [MeasurableSpace α] {μ:Measure α}
  {φ:α → ℝ×ℝ} (hφ:Measurable φ) (a b:ℝ):
  (μ.map φ).real (Ici a ×ˢ Ici b)=μ.real (φ ⁻¹' (Ici a ×ˢ Ici b)):=by
 rw [measureReal_def,Measure.map_apply hφ (measurableSet_Ici.prod measurableSet_Ici)]
 rfl
@[simp] theorem pair_swap:(f.pair g).map Prod.swap=g.pair f:=by
 refine ext_real_rect fun a b => ?_
 rw [map_rect (by fun_prop),show Prod.swap ⁻¹' _=Ici b ×ˢ Ici a by
  ext; exact and_comm,pair_rect,pair_rect,inf_comm]
@[simp] theorem pair_univ:(f.pair g).real univ=size (⊤:L):=by
 rw [← f.law_univ, ← f.pair_fst g]
 rw [measureReal_def,measureReal_def,Measure.map_apply measurable_fst MeasurableSet.univ,
  preimage_univ]
lemma pair_self:f.pair f=f.law.map (fun x => (x,x)):=by
 refine ext_real_rect fun a b => ?_
 rw [map_rect (by fun_prop),pair_rect,
  show (fun x => (x,x)) ⁻¹' (Ici a ×ˢ Ici b)=Ici (max a b) by ext; simp,
  law_Ici]
 rcases le_total a b with h | h
 · rw [max_eq_right h,inf_eq_right.mpr (f.antitone h)]
 · rw [max_eq_left h,inf_eq_left.mpr (f.antitone h)]
lemma pair_const (a):f.pair (const a)=f.law.map (fun x => (x,a)):=by
 refine ext_real_rect fun x y => ?_
 rw [map_rect (by fun_prop),pair_rect,level_const]
 split
 · rename_i h
   rw [show (fun x => (x,a)) ⁻¹' _=Ici x by ext; simp [h]]
   simp
 · rename_i h
   rw [show (fun x => (x,a)) ⁻¹' _ = ∅ by ext; simp [h]]
   simp
lemma law_const (a):
  (const a:Score L).law=ENNReal.ofReal (size (⊤:L))•Measure.dirac a:=by
 have:IsFiniteMeasure (ENNReal.ofReal (size (⊤:L))•Measure.dirac a):=
  ⟨by simp⟩
 refine ext_real_Ici fun x => ?_
 by_cases h:x≤a
 · rw [law_Ici]
   simp [measureReal_def,h,size_nonneg]
 · rw [law_Ici]
   simp [measureReal_def,h]
lemma law_op:f.op.law=f.law.map (fun x => -x):=by
 rw [← pair_fst _ f.op,pair_op, ← f.pair_fst f,
  Measure.map_map,Measure.map_map]
 · rfl
 all_goals fun_prop
lemma pair_shift (a):
  (f.shift a).pair g=(f.pair g).map (fun z => (z.1+a,z.2)):=by
 refine ext_real_rect fun x y => ?_
 rw [map_rect (by fun_prop),pair_rect,level_shift,
  show (fun z => (z.1+a,z.2)) ⁻¹' _=Ici (x-a) ×ˢ Ici y by ext; simp [Prod.le_def],
  pair_rect]
lemma law_shift (a):(f.shift a).law=f.law.map (fun x => x+a):=by
 rw [← add_const,law_add,pair_const,Measure.map_map]
 · rfl
 all_goals fun_prop
lemma pair_scale {a} (ha:0≤a):
  (f.scale a).pair g=(f.pair g).map (fun z => (a*z.1,z.2)):=by
 rcases ha.eq_or_lt with rfl | h
 · simp only [scale_zero,zero_mul]
   rw [zero_eq, ← pair_swap,pair_const, ← pair_snd f,Measure.map_map,Measure.map_map]
   · rfl
   all_goals fun_prop
 refine ext_real_rect fun x y => ?_
 rw [map_rect (by fun_prop),pair_rect,level_scale _ h,
  show (fun z => (a*z.1,z.2)) ⁻¹' _=Ici (x/a) ×ˢ Ici y by
   ext; simp [Prod.le_def,div_le_iff₀' h],
  pair_rect]
lemma law_scale {a} (ha:0≤a):(f.scale a).law=f.law.map (fun x => a*x):=by
 rw [← pair_fst _ f,pair_scale _ _ ha, ← f.pair_fst f,Measure.map_map,Measure.map_map]
 · rfl
 all_goals fun_prop
lemma law_inf_const (a):
  (f⊓const a).law=f.law.map (fun x => min x a):=by
 rw [law_inf,pair_const,Measure.map_map]
 · rfl
 all_goals fun_prop
lemma law_sup_const (a):
  (f⊔const a).law=f.law.map (fun x => max x a):=by
 rw [law_sup,pair_const,Measure.map_map]
 · rfl
 all_goals fun_prop
lemma const_le_iff_ae (a:ℝ):const a≤f ↔ ∀ᵐ x ∂f.law,a≤x:=by
 rw [const_le_iff,ae_iff, ← measureReal_eq_zero_iff]
 change _ ↔ f.law.real (Ici a)ᶜ=0
 rw [measureReal_compl measurableSet_Ici,law_Ici,law_univ,sub_eq_zero,eq_comm (a:=size _),
  size_eq_size_top]
lemma le_const_iff_ae (a:ℝ):f≤const a ↔ ∀ᵐ x ∂f.law,x≤a:=by
 rw [le_const_iff,ae_iff, ← measureReal_eq_zero_iff,
  show {x | ¬ x≤a}=Ioi a from Set.ext fun _ => not_le,law_Ioi,size_eq_zero]
lemma level_le_iff_pair (a b:ℝ):
  f.level a≤g.level b ↔ ∀ᵐ z ∂(f.pair g),a≤z.1 → b≤z.2:=by
 have h:(f.pair g).real (Prod.fst ⁻¹' Ici a)=size (f.level a):=by
  rw [measureReal_def, ← Measure.map_apply measurable_fst measurableSet_Ici,pair_fst,
   ← measureReal_def,law_Ici]
 rw [ae_iff, ← measureReal_eq_zero_iff,
  show {z:ℝ×ℝ | ¬ (a≤z.1 → b≤z.2)}=Prod.fst ⁻¹' Ici a \ (Ici a ×ˢ Ici b) by
   ext; simp only [Set.mem_ofPred,mem_sdiff,mem_preimage,mem_Ici,mem_prod_eq]; tauto,
  measureReal_sdiff (s₁:=Prod.fst ⁻¹' Ici a) (s₂:=Ici a ×ˢ Ici b) (fun _ hz => hz.1)
   (measurableSet_Ici.prod measurableSet_Ici),
  h,pair_rect,sub_eq_zero, ← inf_eq_left]
 exact ⟨fun e => by rw [e],fun e => eq_of_le_of_size_le inf_le_left e.le⟩
lemma le_iff_pair (f g:Score L):f≤g ↔ ∀ᵐ z ∂(f.pair g),z.1≤z.2:=by
 constructor
 · intro h
   filter_upwards [ae_all_iff.mpr fun q:ℚ => (level_le_iff_pair ..).mp (h ↑q)] with z hz
   by_contra! hh
   obtain ⟨q,hq,hq'⟩:=exists_rat_btwn hh
   exact hq.not_ge (hz q hq'.le)
 · exact fun h a => (level_le_iff_pair ..).mpr (h.mono fun _ h' ha => ha.trans h')
lemma law_grade (a b:L) [Fact (a≤b)]:
  (f.grade a b).law+(f.restrict a).law=(f.restrict b).law:=by
 refine ext_real_Ici fun x => ?_
 rw [measureReal_add_apply,law_Ici,law_Ici,law_Ici,size_Icc,size_Iic,size_Iic,
  level_grade,level_restrict,level_restrict,coe_gradeMap,coe_restrictMap,coe_restrictMap]
 have h:=size_inf_add_size_sup (f.level x⊓b) a
 rw [inf_assoc,inf_eq_right.mpr (Fact.out:a≤b)] at h
 linarith
@[simp] theorem law_restrict_top:(f.restrict ⊤).law=f.law:=by
 refine ext_real_Ici fun x => ?_
 simp [size_Iic]
@[simp] theorem law_restrict_bot:(f.restrict ⊥).law=0:=by
 refine ext_real_Ici fun x => ?_
 simp [size_Iic]
lemma law_restrict_mono:Monotone (fun a => (f.restrict a).law):=by
 intro a b hab
 have:Fact (a≤b):=⟨hab⟩
 dsimp only
 rw [← law_grade f a b]
 intro s; rw [Measure.add_apply]; exact le_add_self
lemma law_restrict_le (a:L):(f.restrict a).law≤f.law:=by
 rw [← f.law_restrict_top]
 exact f.law_restrict_mono le_top
lemma law_grade_le (a b:L) [Fact (a≤b)]:(f.grade a b).law≤f.law:=by
 apply le_trans _ (f.law_restrict_le b)
 rw [← f.law_grade a b]
 intro s; rw [Measure.add_apply]; exact le_self_add
variable {f g}
omit [CompleteSpace L] in
lemma L2.l1 [CompleteSpace L] {f:Score L} (h:f.L2):f.L1:=
 MemLp.integrable (by norm_num) h
lemma Bounded.l2 (h:f.Bounded):f.L2:=by
 obtain ⟨a,b,ha,hb⟩:=h
 refine MemLp.of_bound (by fun_prop) (max (-a) b) ?_
 filter_upwards [(f.const_le_iff_ae _).mp ha,(f.le_const_iff_ae _).mp hb] with x hx hx'
 rw [Real.norm_eq_abs]
 exact abs_le.mpr ⟨neg_le.mp ((neg_le_neg hx).trans (le_max_left ..)),hx'.trans (le_max_right ..)⟩
lemma Bounded.l1 (h:f.Bounded):f.L1:=h.l2.l1
namespace L1
@[simp] theorem const (a):(Score.const a:Score L).L1:=(Bounded.const a).l1
@[simp] theorem zero:(0:Score L).L1:=const 0
variable (hf:f.L1)
include hf
lemma fst (g):Integrable Prod.fst (f.pair g):=by
 rw [L1, ← f.pair_fst g,integrable_map_measure] at hf
 · exact hf
 all_goals fun_prop
lemma snd (g):Integrable Prod.snd ((g:Score L).pair f):=by
 rw [L1, ← g.pair_snd f,integrable_map_measure] at hf
 · exact hf
 all_goals fun_prop
lemma op:f.op.L1:=by
 rw [L1,law_op,integrable_map_measure]
 · exact Integrable.neg hf
 all_goals fun_prop
lemma add (hg:g.L1):(f+g).L1:=by
 rw [L1,law_add,integrable_map_measure]
 · exact (hf.fst g).add (hg.snd f)
 all_goals fun_prop
lemma shift (a):(f.shift a).L1:=by
 rw [← add_const]
 exact hf.add (const _)
lemma scale (a):(f.scale a).L1:=by
 rcases le_total a 0 with h | h
 · simp [scale_of_nonpos _ h]
 rw [L1,law_scale _ h,integrable_map_measure]
 · exact Integrable.const_mul hf _
 all_goals fun_prop
lemma sup (hg:g.L1):(f⊔g).L1:=by
 rw [L1,law_sup,integrable_map_measure]
 · exact (hf.fst g).sup (hg.snd f)
 all_goals fun_prop
lemma inf (hg:g.L1):(f⊓g).L1:=by
 rw [L1,law_inf,integrable_map_measure]
 · exact (hf.fst g).inf (hg.snd f)
 all_goals fun_prop
lemma restrict (a):(f.restrict a).L1:=
 Integrable.mono_measure hf (law_restrict_le f a)
lemma grade (a b:L) [Fact (a≤b)]:(f.grade a b).L1:=
 Integrable.mono_measure hf (law_grade_le f a b)
end L1
namespace L2
@[simp] theorem const (a):(Score.const a:Score L).L2:=(Bounded.const a).l2
@[simp] theorem zero:(0:Score L).L2:=const 0
variable (hf:f.L2)
include hf
lemma fst (g):MemLp Prod.fst 2 (f.pair g):=by
 rw [L2, ← f.pair_fst g,memLp_map_measure_iff] at hf
 · exact hf
 all_goals fun_prop
lemma snd (g):MemLp Prod.snd 2 ((g:Score L).pair f):=by
 rw [L2, ← g.pair_snd f,memLp_map_measure_iff] at hf
 · exact hf
 all_goals fun_prop
lemma op:f.op.L2:=by
 rw [L2,law_op,memLp_map_measure_iff]
 · exact MemLp.neg hf
 all_goals fun_prop
lemma add (hg:g.L2):(f+g).L2:=by
 rw [L2,law_add,memLp_map_measure_iff]
 · exact (hf.fst g).add (hg.snd f)
 all_goals fun_prop
lemma shift (a):(f.shift a).L2:=by
 rw [← add_const]
 exact hf.add (const _)
lemma scale (a):(f.scale a).L2:=by
 rcases le_total a 0 with h | h
 · simp [scale_of_nonpos _ h]
 rw [L2,law_scale _ h,memLp_map_measure_iff]
 · exact MemLp.const_mul hf _
 all_goals fun_prop
lemma sup (hg:g.L2):(f⊔g).L2:=by
 rw [L2,law_sup,memLp_map_measure_iff]
 · exact (hf.fst g).sup (hg.snd f)
 all_goals fun_prop
lemma inf (hg:g.L2):(f⊓g).L2:=by
 rw [L2,law_inf,memLp_map_measure_iff]
 · exact (hf.fst g).inf (hg.snd f)
 all_goals fun_prop
lemma restrict (a):(f.restrict a).L2:=
 MemLp.mono_measure (law_restrict_le f a) hf
end L2
end
section
open MeasureTheory SharedCat Set
variable {L:Type*} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
variable {f g:Score L}
@[simp] theorem trace_const (a):(const a:Score L).trace=a*size (⊤:L):=by
 rw [trace,law_const,integral_smul_measure]
 simp [size_nonneg,mul_comm]
@[simp] theorem trace_zero:(0:Score L).trace=0:=by
 simp [zero_eq]
@[simp] theorem trace_op (f:Score L):f.op.trace = - f.trace:=by
 unfold trace
 rw [law_op,integral_map,integral_neg]
 all_goals fun_prop
lemma trace_fst (f g:Score L):f.trace = ∫ z,z.1 ∂(f.pair g):=by
 rw [trace, ← f.pair_fst g,integral_map]
 all_goals fun_prop
lemma trace_snd (f g:Score L):g.trace = ∫ z,z.2 ∂(f.pair g):=by
 rw [trace, ← f.pair_snd g,integral_map]
 all_goals fun_prop
lemma trace_add (hf:f.L1) (hg:g.L1):(f+g).trace=f.trace+g.trace:=by
 rw [trace,law_add,integral_map,integral_add (hf.fst g) (hg.snd f),
  ← trace_fst, ← trace_snd]
 all_goals fun_prop
lemma trace_shift (hf:f.L1) (a):
  (f.shift a).trace=f.trace+a*size (⊤:L):=by
 rw [← add_const,trace_add hf (L1.const _),trace_const]
lemma trace_scale (f:Score L) {a} (ha:0≤a):
  (f.scale a).trace=a*f.trace:=by
 unfold trace
 rw [law_scale _ ha,integral_map,integral_const_mul]
 all_goals fun_prop
lemma trace_mono (hf:f.L1) (hg:g.L1) (h:f≤g):f.trace≤g.trace:=by
 rw [f.trace_fst g,f.trace_snd g]
 exact integral_mono_ae (hf.fst _) (hg.snd _) ((le_iff_pair ..).mp h)
lemma eq_of_le_of_trace (hf:f.L1) (hg:g.L1) (h:f≤g) (h':g.trace≤f.trace):
  f=g:=by
 apply le_antisymm h
 rw [le_iff_pair, ← pair_swap,ae_map_iff (by fun_prop)
  (measurableSet_le measurable_fst measurable_snd)]
 have he:(∫ z,z.2-z.1 ∂(f.pair g))=0:=by
  rw [integral_sub (hg.snd f) (hf.fst g), ← trace_fst, ← trace_snd,sub_eq_zero]
  exact h'.antisymm (trace_mono hf hg h)
 rw [integral_eq_zero_iff_of_nonneg_ae _ ((hg.snd f).sub' (hf.fst g))] at he
 · exact he.mono fun z hz => (sub_eq_zero.mp hz).le
 · exact ((le_iff_pair ..).mp h).mono fun _ hz => sub_nonneg.mpr hz
lemma trace_grade (hf:f.L1) (a b:L) [Fact (a≤b)]:
  (f.grade a b).trace=(f.restrict b).trace-(f.restrict a).trace:=by
 rw [eq_sub_iff_add_eq]
 unfold trace
 rw [← f.law_grade a b]
 exact (integral_add_measure (hf.grade a b) (hf.restrict a)).symm
lemma trace_layer (hf:f.L1):
  f.trace = ∫ a,size (f.level a)-if a≤0 then size (⊤:L) else 0:=by
 simpa [trace] using (Layer.layer_cake _ hf).2
lemma L1.integrable_layer (hf:f.L1):
  Integrable (fun a => size (f.level a)-if a≤0 then size (⊤:L) else 0):=by
 simpa using (Layer.layer_cake _ hf).1
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma level_top_of_le {a t:ℝ} (ha:const a≤f) (ht:t≤a):
  f.level t=⊤:=
 (const_le_iff _).mp ((const_mono ht).trans ha)
omit [MetricSpace L] [LengthLattice L] [CompleteSpace L] in
lemma level_bot_of_lt {a t:ℝ} (ha:f≤const a) (ht:a<t):
  f.level t=⊥:=by
 simpa [ht.not_ge] using ha t
lemma trace_interval {a b:ℝ} (hab:a≤b) (ha:const a≤f) (hb:f≤const b):
  f.trace=a*size (⊤:L) + ∫ t in a..b,size (f.level t):=by
 have hf:f.Bounded:=⟨a,b,ha,hb⟩
 rw [trace_layer hf.l1,add_comm]
 exact (Layer.on_interval _ _ hab
  (fun _ ht => by rw [level_top_of_le ha ht])
  (fun _ ht => by rw [level_bot_of_lt hb ht,size_bot])
  hf.l1.integrable_layer).2
lemma trace_sub (hf:f.L1) (hg:g.L1):
  f.trace-g.trace = ∫ a,size (f.level a)-size (g.level a):=by
 rw [trace_layer hf,trace_layer hg,
  ← integral_sub hf.integrable_layer hg.integrable_layer]
 simp
lemma integrable_level_sub (hf:f.L1) (hg:g.L1):
  Integrable (fun a => size (f.level a)-size (g.level a)):=by
 simpa using hf.integrable_layer.sub' hg.integrable_layer
lemma trace_sup_add_inf (hf:f.L1) (hg:g.L1):
  (f⊔g).trace+(f⊓g).trace=f.trace+g.trace:=by
 rw [trace_layer (hf.sup hg),trace_layer (hf.inf hg),trace_layer hf,trace_layer hg,
  ← integral_add (hf.sup hg).integrable_layer (hf.inf hg).integrable_layer,
  ← integral_add hf.integrable_layer hg.integrable_layer]
 refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
 dsimp only
 rw [level_sup,level_inf]
 linarith [size_inf_add_size_sup (f.level t) (g.level t)]
lemma d₁_trace (hf:f.L1) (hg:g.L1):
  f.d₁ g=(f⊔g).trace-(f⊓g).trace:=by
 rw [trace_sub (hf.sup hg) (hf.inf hg)]
 simp only [d₁,LengthLattice.dist_eq,level_sup,level_inf]
lemma d₁_of_le (hf:f.L1) (hg:g.L1) (h:f≤g):f.d₁ g=g.trace-f.trace:=by
 rw [d₁_trace hf hg,sup_eq_right.mpr h,inf_eq_left.mpr h]
lemma integrable_gap (hf:f.L1) (hg:g.L1):
  Integrable (fun a => dist (f.level a) (g.level a)):=by
 simpa only [LengthLattice.dist_eq,level_sup,level_inf] using
  integrable_level_sub (hf.sup hg) (hf.inf hg)
lemma d₁_pair (hf:f.L1) (hg:g.L1):
  f.d₁ g = ∫ z, |z.1-z.2| ∂(f.pair g):=by
 rw [d₁_trace hf hg,trace,trace,law_sup,law_inf,
  integral_map,integral_map, ← integral_sub]
 · simp [max_sub_min_eq_abs,abs_sub_comm]
 · exact (hf.fst g).sup (hg.snd f)
 · exact (hf.fst g).inf (hg.snd f)
 all_goals fun_prop
section
omit [LengthLattice L] [CompleteSpace L]
lemma d₁_comm [LengthLattice L] [CompleteSpace L] (f g:Score L):f.d₁ g=g.d₁ f:=by
 simp only [d₁,dist_comm]
lemma d₁_nonneg [LengthLattice L] [CompleteSpace L] (f g:Score L):0≤f.d₁ g:=by
 exact integral_nonneg (fun _ => dist_nonneg)
@[simp] theorem d₁_self [LengthLattice L] [CompleteSpace L] (f:Score L):f.d₁ f=0:=by
 simp [d₁]
end
lemma d₁_eq_zero (hf:f.L1) (hg:g.L1):f.d₁ g=0 ↔ f=g:=by
 refine ⟨?_,by rintro rfl; exact d₁_self _⟩
 rw [d₁_trace hf hg,sub_eq_zero]
 intro h
 have he:=eq_of_le_of_trace (hf.inf hg) (hf.sup hg)
  (inf_le_left.trans le_sup_left) h.le
 exact le_antisymm (le_sup_left.trans (he.ge.trans inf_le_right))
  (le_sup_right.trans (he.ge.trans inf_le_left))
variable {k:Score L}
lemma d₁_triangle (hf:f.L1) (hg:g.L1) (hk:k.L1):
  f.d₁ k≤f.d₁ g+g.d₁ k:=by
 unfold d₁
 rw [← integral_add (integrable_gap hf hg) (integrable_gap hg hk)]
 exact integral_mono (integrable_gap hf hk)
  ((integrable_gap hf hg).add (integrable_gap hg hk))
  fun _ => dist_triangle ..
lemma d₁_sup (hf:f.L1) (hg:g.L1) (hk:k.L1):(f⊔k).d₁ (g⊔k)≤f.d₁ g:=by
 exact integral_mono (integrable_gap (hf.sup hk) (hg.sup hk))
  (integrable_gap hf hg) fun _ => dist_sup_right_le ..
lemma d₁_inf (hf:f.L1) (hg:g.L1) (hk:k.L1):(f⊓k).d₁ (g⊓k)≤f.d₁ g:=by
 exact integral_mono (integrable_gap (hf.inf hk) (hg.inf hk))
  (integrable_gap hf hg) fun _ => dist_inf_right_le ..
lemma d₁_add (hf:f.L1) (hg:g.L1) (hk:k.L1):(f+k).d₁ (g+k)≤f.d₁ g:=by
 rw [d₁_trace (hf.add hk) (hg.add hk),d₁_trace hf hg]
 have h₁:=trace_mono ((hf.add hk).sup (hg.add hk)) ((hf.sup hg).add hk)
  (sup_le (add_mono le_sup_left le_rfl) (add_mono le_sup_right le_rfl))
 have h₂:=trace_mono ((hf.inf hg).add hk) ((hf.add hk).inf (hg.add hk))
  (le_inf (add_mono inf_le_left le_rfl) (add_mono inf_le_right le_rfl))
 rw [trace_add (hf.sup hg) hk] at h₁
 rw [trace_add (hf.inf hg) hk] at h₂
 linarith
lemma d₁_scale (hf:f.L1) (hg:g.L1) {a} (ha:0≤a):
  (f.scale a).d₁ (g.scale a)=a*f.d₁ g:=by
 rw [d₁_trace (hf.scale _) (hg.scale _), ← scale_sup, ← scale_inf,
  trace_scale _ ha,trace_scale _ ha,d₁_trace hf hg,mul_sub]
lemma d₁_shift (hf:f.L1) (hg:g.L1) (a):
  (f.shift a).d₁ (g.shift a)=f.d₁ g:=by
 rw [d₁_trace (hf.shift _) (hg.shift _), ← shift_sup, ← shift_inf,
  trace_shift (hf.sup hg),trace_shift (hf.inf hg),d₁_trace hf hg]
 ring
end
end CurveBSD.BSD.P2.Score
noncomputable section
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
open scoped PowerSeries
namespace BSD.Common
variable {K F:Type} [Field K] [Field F]
namespace Sch
variable (X:Sch K) (i:K →+* F)
abbrev bcPoint (x:X.pts K):(X.bc i).pts F:=X.map i rfl x
lemma power_triangle:(PowerSeries.map i).comp (algebraMap K K⟦X⟧) =
  (algebraMap F F⟦X⟧).comp i:=by ext; simp
abbrev bcArc (c:X.Arc):(X.bc i).Arc:=
 X.map (PowerSeries.map i) (power_triangle i) c
@[simp] theorem bcArc_constArc (x:X.pts K):
  X.bcArc i (X.constArc x)=(X.bc i).constArc (X.bcPoint i x):=by
 change X.map _ _ (X.map (algebraMap K K⟦X⟧) _ _) =
  X.map (algebraMap F F⟦X⟧) _ (X.map _ _ _)
 erw [X.map_map,X.map_map]
 exact X.map_congr (power_triangle i) _
@[simp] theorem center_constArc (x:X.pts K):X.center (X.constArc x)=x:=by
 change X.map _ _ (X.map (algebraMap K K⟦X⟧) _ _)=_
 exact (X.map_map_eq (ij:=RingHom.id _) (by ext; simp) _).trans (X.map_id _)
@[simp] theorem center_bcArc (c:X.Arc):
  (X.bc i).center (X.bcArc i c)=X.bcPoint i (X.center c):=by
 change X.map _ _ (X.map _ _ c)=X.map _ _ (X.map _ _ c)
 rw [X.map_map,X.map_map]
 apply X.map_congr
 ext a; simpa only [RingHom.comp_apply,PowerSeries.coeff_zero_eq_constantCoeff] using PowerSeries.coeff_map i 0 a
end Sch
variable {X:Sch K}
namespace LineBundle
variable {L M:LineBundle X}
def bcFrame (i:K →+* F) {c:X.Arc} (e:(L.fiber c).Frame):
  ((L.bc i).fiber (X.bcArc i c)).Frame:=
 (L.map _ (Sch.power_triangle i) rfl).frame e
lemma taylor_bc (i:K →+* F) (c:X.Arc) (e:(L.fiber c).Frame) (s:L.Section):
  (L.bc i).taylor (X.bcArc i c) (bcFrame i e) (s.bc i)=PowerSeries.map i (L.taylor c e s):=
 L.mapTotal_coord ⟨c,e⟩ _ (Sch.power_triangle i) _
private lemma center_triangle:
  PowerSeries.constantCoeff.comp (algebraMap K K⟦X⟧)=algebraMap K K:=by ext; simp
lemma one_le_order_taylor_iff (c:X.Arc) (e:(L.fiber c).Frame) (s:L.Section):
  1≤(L.taylor c e s).order ↔ s.app (X.center c)=0:=by
 rw [PowerSeries.one_le_order_iff_constCoeff_eq_zero]
 change PowerSeries.constantCoeff ((show L.Total _ from ⟨c,e⟩).coord s)=0 ↔ _
 rw [← mapTotal_coord _ _ center_triangle,Total.coord,EmbeddingLike.map_eq_zero_iff]
 rfl
lemma order_taylor_eq (c:X.Arc) (e d:(L.fiber c).Frame) (s:L.Section):
  (L.taylor c e s).order=(L.taylor c d s).order:=by
 change PowerSeries.order (e.coord _)=PowerSeries.order (d.coord _)
 rw [← e.ratio_smul d,LineMod.Frame.coord_smul,PowerSeries.order_mul,
   PowerSeries.order_zero_of_isUnit (Units.isUnit _),zero_add]
namespace Section
variable {s:L.Section} {x:X.pts K}
lemma le_order {m:ℕ∞}
  (h : ∀ (c:X.Arc),X.center c=x →
   ∀ e,m≤(L.taylor c e s).order):
  m ≤ s.order x :=
 le_iInf fun c => le_iInf fun hc => le_iInf (h c hc)
@[simp] theorem order_zero:(0:L.Section).order x=⊤:=
 top_unique (le_order fun _ _ _ => by simp)
theorem one_le_order_iff : 1 ≤ s.order x ↔ s.app x = 0 := by
 constructor
 · intro h
   let c:=X.constArc x
   have hc:X.center c=x:=X.center_constArc x
   have q:=(one_le_order_taylor_iff ..).mp
    (h.trans (s.order_le c hc Classical.ofNonempty))
   rwa [hc] at q
 · intro h; apply le_order; intro c hc e; rwa [one_le_order_taylor_iff,hc]
lemma order_eq_zero:s.order x=0 ↔ s.app x≠0:=by
 rw [Ne, ← one_le_order_iff,Order.one_le_iff_ne_zero,not_ne_iff]
end Section
lemma Iso.taylor_sections (f:Iso L M) (c:X.Arc) (e:(L.fiber c).Frame) (s:L.Section):
  M.taylor c (e.map (f.app c)) (f.sections s)=L.taylor c e s:=
 f.total_coord ⟨c,e⟩ _
lemma Iso.order_sections (f:Iso L M) (s:L.Section) (x:X.pts K):
  (f.sections s).order x=s.order x:=by
 apply le_antisymm
 · exact Section.le_order fun c hc e => by rw [← f.taylor_sections]; exact Section.order_le _ _ hc _
 · exact Section.le_order fun c hc e => by
    rw [← f.symm.taylor_sections,Iso.symm_sections,LinearEquiv.symm_apply_apply]
    exact s.order_le _ hc _
lemma Section.order_one (x:X.pts K):
  Section.one.order x=0:=Section.order_eq_zero.mpr (one_ne_zero (α:=K))
end LineBundle
end BSD.Common
end CurveBSD
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R S T ι:Type} [CommRing R] [CommRing S] [CommRing T]
namespace PS
abbrev ChartPt (i:ι) (S:Type) [CommRing S]:=
 {x:Point ι S // x.InChart i}
namespace ChartPt
variable {i:ι}
def z (x:ChartPt i S):ι → S:=x.property.normed
@[simp] theorem z_self (x:ChartPt i S):x.z i=1:=x.property.self
lemma coords (x:ChartPt i S):x.val.Coords x.z:=x.property.coords
def map (x:ChartPt i S) (f:S →+* T):ChartPt i T:=
 ⟨x.val.map f,x.property.map f⟩
@[simp] theorem z_map (x:ChartPt i S) (f:S →+* T) (j:ι):
  (x.map f).z j=f (x.z j):=x.property.map_normed f j
lemma ext {x y:ChartPt i S} (h : ∀ j,j≠i → x.z j=y.z j):x=y:=by
 have e:x.z=y.z:=funext fun j => by
  by_cases hj:j=i
  · subst j; simp
  exact h j hj
 exact Subtype.ext (x.coords.unique (by rw [e]; exact y.coords))
lemma exists_z (v:ι → S) (hi:v i=1) : ∃ x:ChartPt i S,x.z=v:=by
 have h:Ideal.span (Set.range v)=⊤:=
  (Ideal.eq_top_iff_one _).mpr (Ideal.subset_span ⟨i,hi⟩)
 have c:=Point.coords_mkPts v h
 have hi':=(c.inChart_iff i).mpr (by simp [hi])
 exact ⟨⟨_,hi'⟩,(hi'.coords_iff _ hi).mp c⟩
def of (v:ι → S) (hi:v i=1):ChartPt i S:=(exists_z v hi).choose
@[simp] theorem z_of (v:ι → S) (hi:v i=1):(of v hi).z=v:=(exists_z v hi).choose_spec
end ChartPt
abbrev Ring (R:Type) [CommRing R] (i:ι):=MvPolynomial {j // j≠i} R
open MvPolynomial
open Classical in
def taut (R:Type) [CommRing R] (i:ι):ChartPt i (Ring R i):=
 ChartPt.of (fun j => if h:j≠i then X ⟨j,h⟩ else 1) (by simp)
@[simp] theorem z_taut (R:Type) [CommRing R] {i:ι} (j:ι) (h:j≠i):
  (taut R i).z j=X ⟨j,h⟩:=by simp [taut,h]
def chartEquiv (i:ι) (f:R →+* S):
  ChartPt i S ≃ {g:Ring R i →+* S // g.comp C=f} where
 toFun x:=⟨eval₂Hom f (fun j => x.z j.val),by ext; simp⟩
 invFun g:=(taut R i).map g.val
 left_inv x:=ChartPt.ext fun j h => by simp [h]
 right_inv g:=by
  apply Subtype.ext
  apply MvPolynomial.ringHom_ext
  · intro a
    simpa using congr($g.property.symm a)
  · intro j
    simp [j.property]
def chartModel (R:Type) [CommRing R] (i:ι):
  SchemeModel (fun {S} _ (_:R →+* S) => ChartPt i S)
   (fun k _ x => ChartPt.map x k):=
 .affine C (chartEquiv i) (by
  intro S T _ _ f g k h x
  subst g
  apply MvPolynomial.ringHom_ext <;> simp [chartEquiv])
abbrev chart (R:Type) [CommRing R] (i:ι):Sch R where
 pt {S} _ _:=ChartPt i S
 map k _ x:=ChartPt.map x k
 representable:=⟨chartModel R i⟩
private abbrev basic (a:S):(Spec (.of S)).Opens:=PrimeSpectrum.basicOpen a
private lemma unit_iff_basicOpen (a:S) (k:S →+* T):
  IsUnit (k a) ↔ Set.range (spMap k)⊆basic a:=by
 rw [Set.range_subset_iff]
 change IsUnit (k a) ↔ ∀ p:PrimeSpectrum T,k a∉p.asIdeal
 constructor
 · intro h p hp
   exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hp h)
 · intro h
   rw [← Ideal.span_singleton_eq_top]
   by_contra hn
   obtain ⟨m,hm,e⟩:=Ideal.exists_le_maximal _ hn
   exact h ⟨m,hm.isPrime⟩ (e (Ideal.subset_span rfl))
private def atlas (R:Type) [CommRing R] (ι:Type):
  Sch.AtlasRel (chart R (ι:=ι)) where
 rel x y:=x.val=y.val
 same:=⟨Subtype.ext,congrArg Subtype.val⟩
 symm:=Eq.symm
 trans:=Eq.trans
 map e f _:=congrArg (fun a:Point _ _ => a.map f) e
 domain i j:=by
  apply Sch.DefinesOpen.of_affine
  intro S _ a x
  change ChartPt i S at x
  refine ⟨basic (x.z j), ?_⟩
  intro T _ k
  change (∃ y:ChartPt j T,(x.map k).val=y.val) ↔ _
  rw [← unit_iff_basicOpen, ← ChartPt.z_map, ← (x.map k).coords.inChart_iff]
  exact ⟨fun ⟨y,e⟩ => e.symm ▸ y.property,fun h => ⟨⟨_,h⟩,rfl⟩⟩
private lemma span_iff (s:Set S):
  Ideal.span s=⊤ ↔ ∀ p:Spec (.of S), ∃ r∈s,p∈basic r:=by
 change _ ↔ ∀ p:PrimeSpectrum S, ∃ r∈s,p∈PrimeSpectrum.basicOpen r
 rw [← PrimeSpectrum.iSup_basicOpen_eq_top_iff',eq_top_iff]
 change (∀ ⦃p:PrimeSpectrum S⦄,_ → p∈_) ↔ _
 simp
private lemma range_spMap (r:S):
  Set.range (spMap (algebraMap S (Localization.Away r)))=basic r:=
 PrimeSpectrum.localization_away_comap_range ..
private lemma around_away {A B:Test R} {i:A ⟶ B} {p:A.sp}
  (hi:i.Around p):
  ∃ r:A,p∈basic r ∧
   ∃ j:B ⟶ A.under (Test.of (algebraMap A (Localization.Away r))),
    i ≫ j=A.underHom _:=by
 have:=hi.1
 obtain ⟨_,⟨r,rfl⟩,hp,hr⟩:=
  PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hi.2
   i.sp.isOpenEmbedding.isOpen_range
 let f:=algebraMap A (Localization.Away r)
 have h:Set.range (spMap f)⊆Set.range i.sp:=by rw [range_spMap]; exact hr
 let g:=spPreimage (IsOpenImmersion.lift i.sp (spMap f) h)
 have e:g.comp i.φ=f:=spMap_injective (by
  rw [spMap_comp,spMap_spPreimage]
  exact IsOpenImmersion.lift_fac ..)
 exact ⟨r,hp,⟨g,by rw [← i.w]; exact congrArg (·.comp A.ι) e⟩,Test.hom_ext e⟩
private def test (R:Type) [CommRing R] (ι:Type):TestFun R where
 pt A:=Point ι A
 map i x:=x.map i.φ
 map_id:=Point.map_id
 map_map i j x:=x.map_map i.φ j.φ
private lemma test_sheaf (R:Type) [CommRing R] (ι:Type):(test R ι).IsSheaf where
 sep {A} {x y} h:=by
  let s:Set A:={r |
   let i:=A.underHom (Test.of (algebraMap A (Localization.Away r)))
   (test R ι).map i x=(test R ι).map i y}
  refine Point.eq_of_away (s:=s) ((span_iff _).mpr ?_) _ _ (fun r => r.2)
  intro p
  obtain ⟨_,i,hi,e⟩:=h p
  obtain ⟨r,hp,j,ej⟩:=around_away hi
  exact ⟨r,by simp only [s,Set.mem_ofPred, ← ej, ← TestFun.map_map,e],hp⟩
 glue {A} F:=by
  refine (Point.patch (R:=A) (ι:=ι)
   (fun i x => F.rel (A.underHom (Test.of i)) x) ?_ ?_).elim (fun x hx => ⟨x, ?_⟩)
  rotate_left 2
  · intro B i
    induction i using Test.under_induction with
    | _ B => intro y hy; exact hx (i:=B.ι) hy
  · intro S T B _ _ _ i j x y h k f g e
    let u:Test.of i ⟶ Test.of (g.comp j):=⟨f,e⟩
    let v:Test.of j ⟶ Test.of (g.comp j):=⟨g,rfl⟩
    have hu:=F.map h (A.underMap u)
    have hv:=F.map k (A.underMap v)
    rw [Test.to_underMap] at hu hv
    exact F.unique hu hv
  · apply (span_iff _).mpr
    intro p
    obtain ⟨_,i,h,x,e⟩:=F.cover p
    obtain ⟨r,hp,j,ej⟩:=around_away h
    have k:=F.map e j
    rw [ej] at k
    exact ⟨r,⟨_,k⟩,hp⟩
private lemma compare (R:Type) [CommRing R] (ι:Type):
  ∃ (X:Sch R) (u : ∀ i:ι,chart R i ⟶ X)
   (e : ∀ {S} [CommRing S] (f:R →+* S),Point ι S ≃ X.pt f),
  Sch.IsCover u ∧
  (∀ {S T} [CommRing S] [CommRing T] {f:R →+* S} {g:R →+* T}
   (k:S →+* T) (h:k.comp f=g) (x:Point ι S),
   e g (x.map k)=X.map k h (e f x)) ∧
  (∀ i {S} [CommRing S] (f:R →+* S) (x:ChartPt i S),
   e f x.val=(u i).app f x):=by
 obtain ⟨X,u,hu,h⟩:=(atlas R ι).exists_glue
 let l:(test R ι).LocalEquiv X.testFun:={
  rel {A} x y := ∃ (i:ι) (z:ChartPt i A),z.val=x∧(u i).app _ z=y
  map:=by
   rintro A B _ _ ⟨i,z,rfl,rfl⟩ k
   exact ⟨i,z.map k.φ,rfl,(u i).naturality k.φ k.w z⟩
  unique:=by
   rintro A _ _ _ ⟨i,z,hz,rfl⟩ ⟨j,w,hw,rfl⟩
   exact h.mp (hz.trans hw.symm)
  unique':=by
   rintro A _ _ _ ⟨i,z,rfl,hz⟩ ⟨j,w,rfl,hw⟩
   exact h.mpr (hz.trans hw.symm)
  cover {A} x p:=by
   obtain ⟨r,⟨i,hi⟩,hp⟩:=(span_iff _).mp (Point.span_chart x) p
   refine ⟨_,A.underHom (Test.of (algebraMap A (Localization.Away r))),⟨?_,?_⟩,_,i,⟨_,hi⟩,rfl,rfl⟩
   · change IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap A (Localization.Away r))))
     infer_instance
   · exact (range_spMap r).symm ▸ hp
  cover' {A} y p:=by
   obtain ⟨i,hi⟩:=hu.covers (X.probe y p)
   have:=hu.openImmersion i
   obtain ⟨_,k,hk,e⟩:=Sch.probe_around (V:=(u i).scheme.left.opensRange) hi
   obtain ⟨x,hx⟩:=((u i).range_app_of_open _).mpr e
   exact ⟨_,k,hk,_,i,x,rfl,hx⟩
 }
 exact ⟨X,u,(fun f => l.equiv X.testFun_isSheaf (test_sheaf ..) (Test.of f)),hu,
  (fun {S T} _ _ {f g} k h x =>
   l.naturality (S:=Test.of f) X.testFun_isSheaf x (show Test.of f ⟶ Test.of g from ⟨k,h⟩)),
  (fun i {_} _ f x => l.val_rel (S:=Test.of f) X.testFun_isSheaf ⟨i,x,rfl,rfl⟩)⟩
lemma representable (R:Type) [CommRing R] (ι:Type):
  Nonempty (SchemeModel (fun {S} _ (_:R →+* S) => Point ι S)
   (fun k _ x => x.map k)):=by
 obtain ⟨X,_,e,_,he,_⟩:=compare R ι
 refine ⟨⟨X.scheme,fun f => (e f).trans (X.model.equiv f), ?_⟩⟩
 intro S T _ _ f g k h x
 rw [Equiv.trans_apply,Equiv.trans_apply,he k h]
 exact X.model.naturality ..
end PS
abbrev PS (R:Type) [CommRing R] (ι:Type):Sch R where
 pt {S} _ _:=PS.Point ι S
 map k _ x:=x.map k
 representable:=PS.representable R ι
namespace PS
def incl (R:Type) [CommRing R] (i:ι):chart R i ⟶ PS R ι where
 app _ x:=x.val
 naturality _ _ _:=rfl
instance (R:Type) [CommRing R] (i:ι):IsOpenImmersion (incl R i).scheme.left:=by
 obtain ⟨X,u,e,hu,he,hw⟩:=compare R ι
 let g:PS R ι ⟶ X:=⟨fun f => e f,he⟩
 have hg:IsIso g:=(Sch.isIso_iff_app _).mpr (fun f => (e f).bijective)
 have hg':=(Sch.isIso_scheme_iff _).mpr hg
 have w:incl R i ≫ g=u i:=by apply Sch.hom_ext; intro S _ f x; exact hw i f x
 have:IsOpenImmersion ((incl R i).scheme.left ≫ g.scheme.left):=by
  rw [← Over.comp_left, ← Sch.scheme_comp,w]
  exact hu.openImmersion i
 exact IsOpenImmersion.of_comp _ g.scheme.left
variable (R) (i:ι)
open MvPolynomial
lemma range_incl (f:R →+* S) (x:(PS R ι).pt f):
  x∈Set.range ((incl R i).app f) ↔ Point.InChart x i:=
 ⟨by rintro ⟨y,rfl⟩; exact y.property,fun h => ⟨⟨x,h⟩,rfl⟩⟩
lemma probe_taut_isIso:
  IsIso ((chart R i).probe (f:=C) (taut R i)):=by
 have:IsIso ((chart R i).ofPt (a:=C) (taut R i)):=
  (Sch.isIso_iff_app _).mpr (fun f => (chartEquiv i f).symm.bijective)
 rw [← Sch.probe_ofPt]
 have:=(Sch.isIso_scheme_iff _).mpr this
 infer_instance
abbrev aff:(PS R ι).AffChart where
 S:=Ring R i
 a:=C
 pt:=(taut R i).val
 openImmersion:=by
  change IsOpenImmersion ((PS R ι).probe ((incl R i).app C (taut R i)))
  rw [Sch.probe_app]
  have:=probe_taut_isIso R i
  infer_instance
lemma aff_opens:(aff R i).opens=(incl R i).scheme.left.opensRange:=by
 apply SetLike.coe_injective
 change Set.range ((PS R ι).probe ((incl R i).app C (taut R i))) =
  Set.range (incl R i).scheme.left
 rw [Sch.probe_app]
 have:=probe_taut_isIso R i
 exact Scheme.Hom.surjective _ |>.range_comp _
lemma aff_contains {f:R →+* S} (x:(PS R ι).pt f):
  (aff R i).contains x ↔ Point.InChart x i:=by
 rw [Sch.AffChart.contains,aff_opens, ← range_incl,Sch.NatHom.range_app_of_open]; rfl
lemma isAtlas (R:Type) [CommRing R] (ι:Type):Sch.IsAtlas (aff R (ι:=ι)):=
 Sch.IsAtlas.of_exists_contains_field (fun x => by
  simp_rw [aff_contains]
  exact Point.exists_inChart x)
end PS
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open AlgebraicGeometry CategoryTheory
variable {R S T ι:Type} [CommRing R] [CommRing S] [CommRing T]
variable {f:R →+* S} {g:R →+* T}
namespace PS
abbrev hyperplane (R:Type) [CommRing R] (ι:Type):LineBundle (PS R ι) where
 fiber x:=Point.line x
 map _ _ e:=(Point.map_eq_iff.mp e).trans
 map_id x a:=by
  change Point ι _ at x
  induction a using x.ind with
  | coord i => simp
  | zero => simp
  | add _ _ a b => rw [map_add,a,b]
  | smul _ _ a => rw [LineMod.Trans.map_smul,a,RingHom.id_apply]
 map_map {_ _ _} _ _ _ {_ _ _} {x _ _} _ _ _ _ _ _ a:=by
  change Point ι _ at x
  induction a using x.ind with
  | coord i => simp
  | zero => simp
  | add _ _ a b => rw [map_add,map_add,map_add,a,b]
  | smul _ _ a =>
    rw [LineMod.Trans.map_smul,LineMod.Trans.map_smul,LineMod.Trans.map_smul,a]; rfl
def coord (R:Type) [CommRing R] (i:ι):(hyperplane R ι).Section where
 app x:=Point.coord x i
 naturality _ _ e:=(Point.map_eq_iff.mp e).trans_coord i
@[simp] theorem coord_app (i:ι) (x:(PS R ι).pt f):
  (coord R i).app x=Point.coord x i:=rfl
lemma generated (R:Type) [CommRing R] (ι:Type):
  LineBundle.Generated (coord R (ι:=ι)):=fun x => Point.span x
lemma spansAt (i:ι) (x:(PS R ι).pt f):
  (coord R i).SpansAt x ↔ Point.InChart x i:=Iff.rfl
lemma coords_total (u:(hyperplane R ι).Total f):
  Point.Coords u.point (fun i => u.coord (coord R i)):=
 Point.coords_frame _ u.frame
end PS
namespace LineBundle
variable {X:Sch R} {L:LineBundle X}
lemma Generated.total_ext {s:ι → L.Section} (h:Generated s)
  {u v:L.Total f} (e:u.point=v.point)
  (c : ∀ i,u.coord (s i)=v.coord (s i)):u=v:=by
 obtain ⟨x,a⟩:=u
 obtain ⟨y,b⟩:=v
 change x=y at e
 subst y
 have k:a.coord.toLinearMap=b.coord.toLinearMap:=by
  apply LinearMap.ext_on (h x)
  rintro _ ⟨i,rfl⟩
  exact c i
 refine congrArg (TotalRaw.mk x) (LineMod.Frame.ext (a.coord.injective ?_))
 simpa using (DFunLike.congr_fun k b.val).symm
end LineBundle
section
open CurveBSD.BSD.Common.LineBundle
variable {X:Sch R} {L:LineBundle X}
lemma PS.total_ext
  {u v:(PS.hyperplane R ι).Total f}
  (c : ∀ i,u.coord (PS.coord R i)=v.coord (PS.coord R i)):u=v:=
 Generated.total_ext (PS.generated R ι) ((PS.coords_total u).unique (by simp_rw [c]; exact PS.coords_total v)) c
end
namespace LineBundle
variable {X:Sch R} {L:LineBundle X}
end LineBundle
section
open CurveBSD.BSD.Common.LineBundle
variable {X:Sch R} {L:LineBundle X}
lemma PS.presents (R:Type) [CommRing R] (ι:Type):
  Presents (PS.coord R (ι:=ι)) ∅ where
 generated:=PS.generated R ι
 vanishes _ _ h:=h.elim
 lift v h _:=by
  have a:=PS.Point.coords_mkPts v h
  exact ⟨⟨_,a.frame⟩,funext a.frame_coord,
   fun w e => PS.total_ext (fun i => (congrFun e i).trans (a.frame_coord i).symm)⟩
end
namespace LineBundle
variable {X:Sch R} {L:LineBundle X}
namespace Generated
variable {s:ι → L.Section} (h:Generated s)
include h
def toPS:X ⟶ PS R ι where
 app _ x:=PS.Point.of _ _ (h x)
 naturality k hk x:=
  (PS.Point.map_eq_iff.mpr (PS.Point.maps_of_rep
   (PS.Point.rep_of _ _ (h x))
   (PS.Point.rep_of _ _ (h _)) (L.map k hk rfl).linear
   (fun i => (s i).naturality k hk rfl))).symm
lemma rep (x:X.pt f):
  PS.Point.Rep (h.toPS.app _ x) (L.fiber x) (fun i => (s i).app x):=
 PS.Point.rep_of _ _ (h x)
lemma coords_toPS (u:L.Total f):
  PS.Point.Coords (h.toPS.app _ u.point) (fun i => u.coord (s i)):=
 ⟨(h.rep _).equiv.trans u.frame.coord,
  fun i => congrArg u.frame.coord ((h.rep u.point).equiv_coord i)⟩
def iso:Iso ((PS.hyperplane R ι).pull h.toPS) L where
 app x:=(h.rep x).equiv
 naturality {_ _} _ _ {_ _} {x y} k hk e a:=by
  let p:PS.Point ι _:=h.toPS.app _ x
  let m:=PS.Point.map_eq_iff.mp (point_naturality h.toPS e)
  change _=(h.rep y).equiv (m.trans a)
  induction a using p.ind with
  | coord i =>
    erw [(h.rep x).equiv_coord i,m.trans_coord i,(h.rep y).equiv_coord i]
    exact (s i).naturality k hk e
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | smul _ _ a => simp only [LineMod.Trans.map_smul,map_smul,a]
lemma toPS_pull {Y:Sch R} (g:Y ⟶ X):
  toPS (h.pull g)=g ≫ h.toPS:=rfl
end Generated
end LineBundle
namespace PS
variable [Finite ι]
lemma valuation (K:Type) [Field K] [IsDomain R] [ValuationRing R]
  [Algebra R K] [IsFractionRing R K]:
  Function.Bijective (fun x:Point ι R => x.map (algebraMap R K)):=by
 have hinj:=IsFractionRing.injective R K
 refine ⟨fun x y e => Point.eq_of_detection x y (fun a h =>
  hinj ((h _ e).trans (map_zero _).symm)), ?_⟩
 intro x
 obtain ⟨j,hj⟩:=x.exists_inChart
 let:=Fintype.ofFinite ι
 let v:=ValuationRing.valuation R K
 obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ
  (fun i => v (hj.normed i)) ⟨j,Finset.mem_univ _⟩
 have hne:hj.normed i≠0:=fun e => by
  simpa [e] using hi j (Finset.mem_univ _)
 have hi':=(hj.coords.inChart_iff i).mpr (isUnit_iff_ne_zero.mpr hne)
 have h (k:ι) : ∃ c:R,algebraMap R K c=hi'.normed k:=by
  obtain ⟨c,hc⟩:=hi k (Finset.mem_univ _)
  refine ⟨c,mul_left_cancel₀ hne ?_⟩
  rw [hj.coords.cross hi'.coords i k,hi'.self,mul_one,mul_comm, ← Algebra.smul_def]
  exact hc
 choose c hc using h
 obtain ⟨y,hy⟩:=ChartPt.exists_z c (i:=i) (hinj (by simp [hc]))
 refine ⟨y.val,(y.coords.map _).unique ?_⟩
 simp_rw [hy,hc]
 exact hi'.coords
end PS
section
open CurveBSD.BSD.Common.PS
variable [Finite ι]
lemma Sch.valuativeCriterion (X:Sch R)
  (h : ∀ {A K:Type} [CommRing A] [Field K] [IsDomain A] [ValuationRing A]
   [Algebra A K] [IsFractionRing A K] (f:R →+* A),
   Function.Bijective (X.map (f:=f) (algebraMap A K) rfl)):
  ValuativeCriterion X.scheme.hom:=by
 intro D
 let k:=algebraMap D.R D.K
 let f:=spPreimage D.i₂
 have hf:spMap f=D.i₂:=spMap_spPreimage _
 have e:D.i₁ ≫ X.scheme.hom=spMap (k.comp f):=by
  rw [spMap_comp,hf]
  exact D.commSq.w
 obtain ⟨y,hy⟩:=X.exists_probe_of_over _ e
 obtain ⟨x,rfl⟩:=(h (K:=D.K) f).2 y
 let d:D.commSq.LiftStruct:=⟨X.probe x,(X.probe_map ..).symm.trans hy,
  (X.probe_over _).trans hf⟩
 refine ⟨⟨⟨d⟩,fun b => ?_⟩⟩
 obtain ⟨z,hz⟩:=X.exists_probe_of_over _ (b.fac_right.trans hf.symm)
 have:z=x:=(h (K:=D.K) f).1 (X.probe_injective (by
  rw [hy,X.probe_map,hz]
  exact b.fac_left))
 subst z
 exact CommSq.LiftStruct.ext hz.symm
end
namespace PS
variable [Finite ι]
variable (R ι)
open MvPolynomial in
lemma polynomial_smooth:
  Algebra.IsStandardSmoothOfRelativeDimension (Nat.card ι) R (MvPolynomial ι R):=by
 let P:Algebra.SubmersivePresentation R (MvPolynomial ι R) ι Empty:={
  val:=X
  σ':=id
  aeval_val_σ':=by simp
  algebra:=Algebra.id _
  algebraMap_eq:=by ext <;> simp
  relation:=Empty.elim
  span_range_relation_eq_ker:=by
   rw [Set.range_eq_empty,Ideal.span_empty]
   change ⊥=RingHom.ker (RingHom.id (MvPolynomial ι R))
   exact Ideal.ext (fun _ => Iff.rfl)
  map:=Empty.elim
  map_inj:=fun {_} => by contradiction
  jacobian_isUnit:=by
   rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det,Matrix.det_isEmpty]
   simp
 }
 exact P.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])
lemma smoothOfRelativeDimension:
  SmoothOfRelativeDimension (Nat.card ι-1) (PS R ι).scheme.hom:=by
 refine ((isAtlas R ι).ringProp_iff (@SmoothOfRelativeDimension _)).mpr (fun i => ?_)
 refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
 change RingHom.IsStandardSmoothOfRelativeDimension _ (algebraMap R (Ring R i))
 rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
 convert polynomial_smooth R {j // j≠i}
 let:=Fintype.ofFinite ι
 classical
 rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
 simp [Fintype.card_subtype_compl]
instance:Smooth (PS R ι).scheme.hom:=by
 have:=smoothOfRelativeDimension R ι
 exact SmoothOfRelativeDimension.smooth (Nat.card ι-1) _
private lemma proper_int:IsProper (PS ℤ ι).scheme.hom:=by
 have:QuasiCompact (PS ℤ ι).scheme.hom:=by
  rw [quasiCompact_iff_compactSpace]
  constructor
  rw [show Set.univ = ⋃ i:ι,((aff ℤ i).opens:Set _) from
   Set.univ_subset_iff.mp (fun p _ => Set.mem_iUnion.mpr (isAtlas ℤ ι p)) |>.symm]
  exact isCompact_iUnion fun i => (aff ℤ i).isAffineOpen.isCompact
 have:=LocallyOfFiniteType.isLocallyNoetherian (PS ℤ ι).scheme.hom
 exact IsProper.of_valuativeCriterion _
  (Sch.valuativeCriterion _ (by intros; exact valuation _))
instance:IsProper (PS R ι).scheme.hom:=
 MorphismProperty.of_isPullback (P := @IsProper)
  ((PS ℤ ι).isPullback_bc (Int.castRingHom R)) (proper_int ι)
variable (K:Type) [Field K] [Nonempty ι]
omit [Finite ι] in
lemma integral:AlgebraicGeometry.IsIntegral (PS K ι).scheme.left:=by
 have:AlgebraicGeometry.IsReduced (PS K ι).scheme.left:=by
  rw [IsReduced.iff_of_openCover _ (isAtlas K ι).cover]
  intro i
  change AlgebraicGeometry.IsReduced (Spec (.of (Ring K i)))
  infer_instance
 have hi (i:ι):IsPreirreducible ((aff K i).opens:Set (PS K ι).scheme.left):=by
  let g:=(PS K ι).probe (aff K i).pt
  change IsPreirreducible (Set.range g)
  rw [← Set.image_univ]
  apply IsPreirreducible.image _ _ g.continuous.continuousOn
  exact (preirreducibleSpace_iff (Spec (.of (Ring K i)))).mp inferInstance
 obtain ⟨i⟩ := ‹Nonempty ι›
 let a:=ChartPt.of (fun _ => (1:K)) (i:=i) rfl
 let p:=(PS K ι).support (f := .id K) a.val
 have hp (j:ι):p∈(aff K j).opens:=
  ((aff K j).contains_iff _).mp ((aff_contains ..).mpr
   ((a.coords.inChart_iff _).mpr (by simp [a])))
 have:IrreducibleSpace (PS K ι).scheme.left:=by
  rw [irreducibleSpace_def]
  refine ⟨⟨p,trivial⟩, ?_⟩
  rintro u v hu hv ⟨x, -, hx⟩ ⟨y, -, hy⟩
  obtain ⟨j,hj⟩:=isAtlas K ι x
  obtain ⟨k,hk⟩:=isAtlas K ι y
  obtain ⟨z, -, hu',hk'⟩:=hi j u _ hu (aff K k).opens.isOpen
   ⟨x,hj,hx⟩ ⟨p,hp j,hp k⟩
  obtain ⟨w, -, h⟩:=hi k u v hu hv ⟨z,hk',hu'⟩ ⟨y,hk,hy⟩
  exact ⟨w,trivial,h⟩
 exact isIntegral_of_irreducibleSpace_of_isReduced _
omit [Finite ι] in
instance instGeom:GeometricallyIntegral (PS R ι).scheme.hom:=by
 constructor
 have:ObjectProperty.IsClosedUnderIsomorphisms AlgebraicGeometry.IsIntegral.{0}:=
  ⟨fun e h => AlgebraicGeometry.IsIntegral.of_isIso e.hom⟩
 rw [geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
 intro K _ _
 exact ObjectProperty.prop_of_iso _
  ((PS R ι).isPullback_bc (algebraMap R K)).isoPullback (integral ι K)
end PS
end CurveBSD.BSD.Common
end
section
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry
variable {R S T ι:Type} [CommRing R] [CommRing S] [CommRing T]
variable {X Y:Sch R} {f:R →+* S}
namespace Sch
open Limits
lemma factor_mono_scheme {P Q Z:Scheme.{0}} (u:P ⟶ Z) (v:Q ⟶ Z) [Mono v]
  (h : ∀ {S:Type} [CommRing S] (x:Spec (.of S) ⟶ P),
   ∃ y,y ≫ v=x ≫ u):
  ∃ w,w ≫ v=u:=by
 let C:=P.affineCover
 have k (i:C.I₀) : ∃ y,y ≫ v=C.f i ≫ u:=h (C.f i)
 choose y hy using k
 refine ⟨C.glueMorphisms y (fun i j => by
  rw [← cancel_mono v,Category.assoc,Category.assoc,hy,hy,pullback.condition_assoc]), ?_⟩
 exact C.hom_ext _ _ fun i => by rw [← Category.assoc,C.ι_glueMorphisms,hy]
lemma closed_of_ideal_factor {P:Scheme} (u:P ⟶ Spec (.of S)) [Mono u] (I:Ideal S)
  (h : ∀ {T:Type} [CommRing T] (i:S →+* T),(∃ x,x ≫ u=spMap i) ↔ I≤RingHom.ker i):
  IsClosedImmersion u:=by
 let v:=spMap (Ideal.Quotient.mk I)
 have:IsClosedImmersion v:=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
 obtain ⟨a,ha⟩ : ∃ a,a ≫ u=v:=
  (h _).mpr Ideal.mk_ker.ge
 obtain ⟨b,hb⟩ : ∃ b,b ≫ v=u:=by
  refine factor_mono_scheme u v (fun x => ?_)
  have hi:=(h _).mp ⟨x,(spMap_spPreimage _).symm⟩
  exact ⟨spMap (Ideal.Quotient.lift I _ hi),(spMap_comp ..).symm.trans (spMap_spPreimage _)⟩
 have:IsIso b:=⟨a,
  (cancel_mono u).mp (by rw [Category.assoc,ha,hb,Category.id_comp]),
  (cancel_mono v).mp (by rw [Category.assoc,hb,ha,Category.id_comp])⟩
 rw [← hb]
 infer_instance
def NatHom.HasEquations (u:X ⟶ Y) (y:Y.pt f):Prop:=
 ∃ I:Ideal S, ∀ {T:Type} [CommRing T] {g:R →+* T} (i:S →+* T) (h:i.comp f=g),
  Y.map i h y∈Set.range (u.app g) ↔ I≤RingHom.ker i
lemma NatHom.closed_of_hasEquations (u:X ⟶ Y) (hm:Mono u)
  {ι:Type*} {c:ι → Y.AffChart} (hc:IsAtlas c) (h : ∀ i,u.HasEquations (c i).pt):
  IsClosedImmersion u.scheme.left:=by
 have:=(mono_scheme_iff u).mpr hm
 apply IsZariskiLocalAtTarget.of_openCover hc.cover
 intro i
 obtain ⟨I,hI⟩:=h i
 change IsClosedImmersion (pullback.snd u.scheme.left (Y.probe (c i).pt))
 refine closed_of_ideal_factor _ I (fun k => ?_)
 rw [← hI k rfl,u.mem_range_app,probe_map]
 constructor
 · rintro ⟨q,e⟩
   exact ⟨q ≫ pullback.fst _ _,by rw [Category.assoc,pullback.condition, ← e,Category.assoc]⟩
 · rintro ⟨p,e⟩
   exact ⟨pullback.lift _ _ e,pullback.lift_snd _ _ e⟩
end Sch
namespace LineBundle
variable {L:LineBundle X}
structure Separates {ι:Type*} (s:ι → L.Section):Prop where
 generated:Generated s
 separate {S:Type} [CommRing S] [IsLocalRing S] {f:R →+* S}
  (u v:L.Total f) (h : ∀ i,u.coord (s i)=v.coord (s i)):u.point=v.point
lemma Separates.point {ι:Type*} {s:ι → L.Section} (h:Separates s)
  (u v:L.Total f) (e : ∀ i,u.coord (s i)=v.coord (s i)):u.point=v.point:=
 Sch.pt_ext_local fun k => h.separate (L.mapTotal k rfl u) (L.mapTotal k rfl v) fun i => by
  simp [e]
variable {s:ι → L.Section} {E:Set (MvPolynomial ι R)}
lemma Separates.ext (h:Separates s) (u v:L.Total f)
  (e : ∀ i,u.coord (s i)=v.coord (s i)):u=v:=
 Generated.total_ext h.generated (h.point u v e) e
lemma Generated.exists_total (h:Generated s) (x:X.pt f) (v:ι → S)
  (hv:PS.Point.Coords (h.toPS.app _ x) v):
  ∃ u:L.Total f,u.point=x ∧ ∀ i,u.coord (s i)=v i:=by
 refine ⟨⟨x,hv.frame.map (h.rep x).equiv⟩,rfl,fun i => ?_⟩
 let e:=(h.rep x).equiv
 change (hv.frame.map e).coord ((s i).app x)=_
 rw [← (h.rep x).equiv_coord,show (h.rep x).equiv=e from rfl,
  LineMod.Frame.coord_map,hv.frame_coord]
lemma Generated.separates_iff_mono (h:Generated s):Separates s ↔ Mono h.toPS:=by
 rw [Sch.mono_iff_app]
 constructor
 · intro H S _ f x y e
   apply Sch.pt_ext_local
   intro T _ _ k
   have e':h.toPS.app _ (X.map k rfl x)=h.toPS.app _ (X.map k rfl y):=by
    rw [h.toPS.naturality,h.toPS.naturality,e]
   let u:L.Total (k.comp f):=⟨X.map k rfl x,Classical.ofNonempty⟩
   obtain ⟨v,ev,hv⟩:=h.exists_total _ _ (e' ▸ h.coords_toPS u)
   exact (H.separate u v fun i => (hv i).symm).trans ev
 · intro H
   refine ⟨h,fun u v e => H _ ((h.coords_toPS u).unique ?_)⟩
   simp_rw [e]
   exact h.coords_toPS v
lemma Presents.ext (h:Presents s E) (u v:L.Total f)
  (e : ∀ i,u.coord (s i)=v.coord (s i)):u=v:=
 (h.lift _ (Generated.coords h.generated v) (h.vanishes v)).unique (funext e) rfl
lemma Presents.separates (h:Presents s E):Separates s:=
 ⟨h.generated,fun u v e => congrArg TotalRaw.point (h.ext u v e)⟩
open MvPolynomial hiding X
lemma Generated.mem_range_of_coords (h:Generated s) {y:(PS R ι).pt f} {v:ι → S}
  (hv:PS.Point.Coords y v):
  y∈Set.range (h.toPS.app f) ↔ ∃ u:L.Total f,(fun i => u.coord (s i))=v:=by
 constructor
 · rintro ⟨x,rfl⟩
   obtain ⟨u,-,e⟩:=h.exists_total x v hv
   exact ⟨u,funext e⟩
 · rintro ⟨u,rfl⟩
   exact ⟨_,(h.coords_toPS u).unique hv⟩
lemma Presents.mem_range (h:Presents s E) {y:(PS R ι).pt f} {v:ι → S}
  (hv:PS.Point.Coords y v):
  y∈Set.range ((Generated.toPS h.generated).app f) ↔ ∀ p∈E,eval₂Hom f v p=0:=by
 refine (Generated.mem_range_of_coords h.generated hv).trans ?_
 constructor
 · rintro ⟨u,rfl⟩
   exact h.vanishes u
 · intro a; exact (h.lift v hv.span a).exists
lemma Presents.hasEquations (h:Presents s E) {y:(PS R ι).pt f} {v:ι → S}
  (hv:PS.Point.Coords y v):
  (Generated.toPS h.generated).HasEquations y:=by
 refine ⟨Ideal.span (eval₂Hom f v '' E), ?_⟩
 intro T _ g k e
 subst g
 rw [h.mem_range (y:=(PS R ι).map k rfl y) (hv.map k),Ideal.span_le,Set.image_subset_iff]
 simp only [Set.subset_def,Set.mem_preimage,SetLike.mem_coe,RingHom.mem_ker,map_eval₂Hom]
lemma Presents.closed (h:Presents s E):
  IsClosedImmersion (Generated.toPS h.generated).scheme.left:=
 Sch.NatHom.closed_of_hasEquations _ ((Generated.separates_iff_mono _).mp h.separates)
  (PS.isAtlas R ι) (fun i => h.hasEquations (PS.taut R i).coords)
def equations (s:ι → L.Section):Set (MvPolynomial ι R):=
 {p | ∀ {S:Type} [CommRing S] {f:R →+* S} (u:L.Total f),
  eval₂Hom f (fun i => u.coord (s i)) p=0}
namespace Generated
variable (h:Generated s) [IsClosedImmersion h.toPS.scheme.left]
include h
lemma equations_chart (i:ι):
  ∃ I:Ideal (MvPolynomial ι R),
  ∀ {S:Type} [CommRing S] {f:R →+* S} (y:(PS R ι).pt f) (v:ι → S),
   PS.Point.Coords y v → IsUnit (v i) →
   (y∈Set.range (h.toPS.app f) ↔ I≤RingHom.ker (eval₂Hom f v)):=by
 let r:MvPolynomial ι R:=MvPolynomial.X i
 let A:=Localization.Away r
 let a:=algebraMap (MvPolynomial ι R) A
 let w:ι → A:=fun j => a (MvPolynomial.X j)
 have hu:IsUnit (w i):=IsLocalization.Away.algebraMap_isUnit r
 have hw:Ideal.span (Set.range w)=⊤:=
  Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨i,rfl⟩) hu
 obtain ⟨J,hJ⟩:=h.toPS.exists_ideal (f:=a.comp C) (PS.Point.mkPts w hw)
 refine ⟨J.comap a, ?_⟩
 intro S _ f y v hv hi
 have hr:IsUnit (eval₂Hom f v r):=by simpa [r]
 let k:A →+* S:=IsLocalization.Away.lift r hr
 have hk:k.comp a=eval₂Hom f v:=IsLocalization.Away.lift_comp r hr
 have he:k.comp (a.comp C)=f:=by rw [← RingHom.comp_assoc,hk,eval₂Hom_comp_C]
 have hy:(PS R ι).map k he (PS.Point.mkPts w hw)=y:=by
  apply ((PS.Point.coords_mkPts w hw).map k).unique
  have e:(fun j => k (w j))=v:=funext fun j => by
   simpa [w] using RingHom.congr_fun hk (MvPolynomial.X j)
  rwa [e]
 rw [← hy,hJ, ← hk]
 change J≤_ ↔ J.comap a≤(RingHom.ker k).comap a
 rw [← Ideal.map_le_iff_le_comap,show (J.comap a).map a=J from
  IsLocalization.map_under (Submonoid.powers r) A J]
variable [Finite ι]
private lemma exists_pi_total {κ:Type} {A:κ → Type} [∀ j,CommRing (A j)]
  {f : ∀ j,R →+* A j} (u : ∀ j,L.Total (f j)):
  ∃ x:L.Total (RingHom.pi f), ∀ i j,x.coord (s i) j=(u j).coord (s i):=by
 let v:ι → (∀ j,A j):=fun i j => (u j).coord (s i)
 let:=Fintype.ofFinite ι
 have hv:Ideal.span (Set.range v)=⊤:=by
  have a:=fun j => h.coords (u j)
  simp only [Ideal.eq_top_iff_one,Ideal.mem_span_range_iff_exists_fun] at a ⊢
  choose c hc using a
  exact ⟨fun i j => c j i,funext fun j => by simpa [Finset.sum_apply,v] using hc j⟩
 let y:(PS R ι).pt (RingHom.pi f):=PS.Point.mkPts v hv
 have c:=PS.Point.coords_mkPts v hv
 have hy:y∈Set.range (h.toPS.app _):=by
  apply h.toPS.range_app_joint y (g:=f) (Pi.evalRingHom A) (fun j => rfl)
   (fun _ e => funext e)
  exact fun j => ⟨(u j).point,(h.coords_toPS (u j)).unique (c.map _)⟩
 obtain ⟨x,hx⟩:=(h.mem_range_of_coords c).mp hy
 exact ⟨x,fun i j => congrFun (congrFun hx i) j⟩
lemma exists_pow_equations (i:ι) (p:MvPolynomial ι R)
  (hp : ∀ {S:Type} [CommRing S] {f:R →+* S} (u:L.Total f),
   IsUnit (u.coord (s i)) → eval₂Hom f (fun j => u.coord (s j)) p=0):
  ∃ n:ℕ,MvPolynomial.X i^n*p∈equations s:=by
 simp only [equations,Set.mem_ofPred_eq,map_mul,map_pow,eval₂Hom_X']
 by_contra! hn
 choose A inst f u hu using hn
 obtain ⟨x,hx⟩:=exists_pi_total h u
 let r:=x.coord (s i)
 let k:=algebraMap (∀ n,A n) (Localization.Away r)
 have hv:=hp (L.mapTotal k rfl x) (by
  rw [mapTotal_coord]
  exact IsLocalization.Away.algebraMap_isUnit r)
 simp only [mapTotal_coord, ← map_eval₂Hom] at hv
 obtain ⟨n,en⟩:=IsLocalization.Away.exists_of_eq r (hv.trans (map_zero k).symm)
 have e:=congrArg (Pi.evalRingHom A n) en
 have e' (j:ι):Pi.evalRingHom A n (x.coord (s j))=(u n).coord (s j):=hx j n
 simp only [mul_zero,map_zero,map_mul,map_pow,map_eval₂Hom,r,e'] at e
 exact hu n e
private lemma of_equations_unit (i:ι)
  (y:(PS R ι).pt f) (v:ι → S) (hv:PS.Point.Coords y v) (hi:IsUnit (v i))
  (ev : ∀ p∈equations s,eval₂Hom f v p=0):
  y∈Set.range (h.toPS.app f):=by
 obtain ⟨I,hI⟩:=h.equations_chart i
 apply (hI _ _ hv hi).mpr
 intro p hp
 obtain ⟨n,hn⟩:=h.exists_pow_equations i p fun u hu =>
  ((hI _ _ (h.coords_toPS u) hu).mp ⟨_,rfl⟩) hp
 have e:=ev _ hn
 rw [map_mul,map_pow,eval₂Hom_X'] at e
 exact (hi.pow n).mul_right_eq_zero.mp e
lemma of_equations (y:(PS R ι).pt f) (v:ι → S) (hv:PS.Point.Coords y v)
  (ev : ∀ p∈equations s,eval₂Hom f v p=0):
  y∈Set.range (h.toPS.app f):=by
 refine h.toPS.range_app_joint y (fun i => algebraMap S (Localization.Away (v i)))
  (fun _ => rfl) ?_ (fun i => h.of_equations_unit i _ _ (hv.map _)
   (IsLocalization.Away.algebraMap_isUnit _) (fun p hp => ?_))
 · intro x e
   refine Module.eq_zero_of_isLocalized_span _ hv.span _
    (fun r => Algebra.linearMap S (Localization.Away r.1)) x ?_
   rintro ⟨_,i,rfl⟩
   exact e i
 · rw [← map_eval₂Hom,ev _ hp,map_zero]
omit [Finite ι] in
lemma separates_of_closed:Separates s:=
 h.separates_iff_mono.mpr ((Sch.mono_scheme_iff _).mp inferInstance)
lemma presents:Presents s (equations s) where
 generated:=h
 vanishes u _ hp:=hp u
 lift v hv ev:=by
  have c:=PS.Point.coords_mkPts v hv
  obtain ⟨x,hx⟩:=(h.mem_range_of_coords c).mp (h.of_equations _ _ c ev)
  exact ⟨x,hx,fun y hy => h.separates_of_closed.ext _ _ (congrFun (hy.trans hx.symm))⟩
end Generated
lemma Separates.closed [Finite ι] [hx:IsProper X.scheme.hom] (h:Separates s):
  IsClosedImmersion (Generated.toPS h.generated).scheme.left:=by
 let a:=(Generated.toPS h.generated).scheme
 have:IsProper (a.left ≫ (PS R ι).scheme.hom):=by rw [Over.w]; exact hx
 rw [IsClosedImmersion.iff_isProper_and_mono,Sch.mono_scheme_iff]
 exact ⟨IsProper.of_comp a.left (PS R ι).scheme.hom,
  (Generated.separates_iff_mono h.generated).mp h⟩
lemma Separates.presents [Finite ι] [IsProper X.scheme.hom] (h:Separates s):
  Presents s (equations s):=by
 have:=h.closed
 exact Generated.presents h.generated
lemma Presents.isProper [Finite ι] (h:Presents s E):
  IsProper X.scheme.hom:=by
 have:=h.closed
 rw [← Over.w (Generated.toPS h.generated).scheme]
 infer_instance
section
variable {ι κ:Type*} {s:ι → L.Section}
lemma Generated.of_subset (h:Generated s) (t:κ → L.Section)
  (ht : ∀ i, ∃ j,t j=s i):Generated t:=
 Generated.of_field t fun x => by
  obtain ⟨i,hi⟩:=h.field x
  obtain ⟨j,e⟩:=ht i
  exact ⟨j,e.symm ▸ hi⟩
lemma Separates.of_subset (h:Separates s) (t:κ → L.Section)
  (ht : ∀ i, ∃ j,t j=s i):Separates t where
 generated:=Generated.of_subset h.generated t ht
 separate u v e:=h.separate u v fun i => by
  obtain ⟨j,hj⟩:=ht i
  rw [← hj]
  exact e j
lemma Separates.isVeryAmpleClosed [Finite ι] [IsProper X.scheme.hom]
  (h:Separates s):L.IsVeryAmpleClosed:=by
 obtain ⟨n,⟨e⟩⟩:=Finite.exists_equiv_fin ι
 exact ⟨n,_,_,(h.of_subset (s∘e.symm) fun i => ⟨e i,by simp⟩).presents⟩
end
lemma Presents.isVeryAmpleClosed [Finite ι] (h:Presents s E):
  L.IsVeryAmpleClosed:=by
 have:=h.isProper
 exact h.separates.isVeryAmpleClosed
lemma Generated.isVeryAmpleClosed [Finite ι] (h:Generated s)
  (hc:IsClosedImmersion h.toPS.scheme.left):L.IsVeryAmpleClosed:=
 h.presents.isVeryAmpleClosed
lemma IsVeryAmpleClosed.isProper (h:L.IsVeryAmpleClosed):IsProper X.scheme.hom:=by
 obtain ⟨_,_,_,a⟩:=h
 exact a.isProper
lemma IsVeryAmpleClosed.exists_separates (h:L.IsVeryAmpleClosed):
  ∃ (n:ℕ) (s:Fin n → L.Section),Separates s:=by
 obtain ⟨n,s,_,a⟩:=h
 exact ⟨n,s,a.separates⟩
lemma IsVeryAmpleClosed.separates (h:L.IsVeryAmpleClosed):Separates (L:=L) id:=by
 obtain ⟨_,_,a⟩:=h.exists_separates
 exact a.of_subset id fun _ => ⟨_,rfl⟩
end LineBundle
end CurveBSD.BSD.Common
end
namespace CurveBSD.BSD.H.Bundles
open BSD.SharedCat Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
namespace Degree
structure Iso (D:Degree X) (E:Degree Y) (f:X ≃o Y):Prop where
 size_eq x:size (f x)=size x
 deg_eq x:E (f x)=D x
namespace Iso
variable {D:Degree X} {E:Degree Y} {f:X ≃o Y} (e:D.Iso E f)
include e
lemma symm:E.Iso D f.symm where
 size_eq y:=by rw [← e.size_eq,f.apply_symm_apply]
 deg_eq y:=by rw [← e.deg_eq,f.apply_symm_apply]
lemma trans {G:Degree Z} {g:Y ≃o Z} (e':E.Iso G g):
  D.Iso G (f.trans g) where
 size_eq x:=(e'.size_eq (f x)).trans (e.size_eq x)
 deg_eq x:=(e'.deg_eq (f x)).trans (e.deg_eq x)
omit e in
lemma refl (D:Degree X):D.Iso D (OrderIso.refl _):=
 ⟨fun _ ↦ rfl,fun _ ↦ rfl⟩
lemma rat (x:X):E.Rat (f x) ↔ D.Rat x:=by rw [Rat,e.deg_eq]; rfl
lemma val_eq (x:X):E.val (f x)=D.val x:=by rw [val,e.deg_eq]; rfl
lemma size_top:size (⊤:Y)=size (⊤:X):=by rw [← map_top f,e.size_eq]
lemma val_top:E.val ⊤=D.val ⊤:=by rw [← map_top f,e.val_eq]
private lemma call_le' (s:ℝ):D.call s≤E.call s:=by
 refine D.call_le fun x hx ↦ ?_
 rw [← e.size_eq, ← e.val_eq]
 exact le_call ((e.rat x).mpr hx) s
lemma call_eq (s:ℝ):E.call s=D.call s:=
 (e.symm.call_le' s).antisymm (e.call_le' s)
lemma score_eq (p:Tilt X) (x:X):
  (p.via f).score (f x)=p.score x:=by
 induction p with
 | nil => rfl
 | cons i p ih => rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,ih, ← map_inf,e.size_eq]
lemma tilt (p:Tilt X):
  (D.tilt p).Iso (E.tilt (p.via f)) f where
 size_eq:=e.size_eq
 deg_eq x:=by rw [tilt_apply,tilt_apply,e.deg_eq,e.score_eq]
lemma untilt (q:Tilt Y):
  (D.tilt (q.via f.symm)).Iso (E.tilt q) f:=
 (e.symm.tilt q).symm
lemma law_eq [CompleteSpace X] [CompleteSpace Y]:E.law=D.law:=
 E.law_eq D.integrable (by intro s; rw [integral_call,e.call_eq])
end Iso
end Degree
namespace Frame
variable {D:Degree X} {E:Degree Y} {P:Degree Z}
 {l:X → Z} {r:Y → Z}
lemma iso
  {X':Type*} [Lattice X'] [BoundedOrder X'] [MetricSpace X'] [LengthLattice X']
  {Y':Type*} [Lattice Y'] [BoundedOrder Y'] [MetricSpace Y'] [LengthLattice Y']
  {Z':Type*} [Lattice Z'] [BoundedOrder Z'] [MetricSpace Z'] [LengthLattice Z']
  [CompleteSpace Y] [CompleteSpace Y']
  {D':Degree X'} {E':Degree Y'} {P':Degree Z'}
  {l':X' → Z'} {r':Y' → Z'}
  {f:X ≃o X'} {g:Y ≃o Y'} {h:Z ≃o Z'}
  (F:Frame D E P l r)
  (ef:D.Iso D' f) (eg:E.Iso E' g) (eh:P.Iso P' h)
  (hl : ∀ x,h (l x)=l' (f x))
  (hr : ∀ y,h (r y)=r' (g y)):
  Frame D' E' P' l' r' where
 l_inf:=f.surjective.forall.mpr fun x ↦ f.surjective.forall.mpr fun y ↦ by
  rw [← map_inf, ← hl, ← hl, ← hl,F.l_inf,map_inf]
 l_sup:=f.surjective.forall.mpr fun x ↦ f.surjective.forall.mpr fun y ↦ by
  rw [← map_sup, ← hl, ← hl, ← hl,F.l_sup,map_sup]
 l_top:=by rw [← map_top f, ← hl,F.l_top,map_top]
 r_inf:=g.surjective.forall.mpr fun x ↦ g.surjective.forall.mpr fun y ↦ by
  rw [← map_inf, ← hr, ← hr, ← hr,F.r_inf,map_inf]
 r_sup:=g.surjective.forall.mpr fun x ↦ g.surjective.forall.mpr fun y ↦ by
  rw [← map_sup, ← hr, ← hr, ← hr,F.r_sup,map_sup]
 r_top:=by rw [← map_top g, ← hr,F.r_top,map_top]
 rect:=f.surjective.forall.mpr fun x ↦ g.surjective.forall.mpr fun y ↦ by
  rw [← hl, ← hr, ← map_inf,eh.size_eq,ef.size_eq,eg.size_eq,F.rect]
 lower_l:=f.surjective.forall.mpr fun x hx ↦ by
  rw [← hl,eh.deg_eq,ef.size_eq,eg.size_top,ef.val_eq,eg.val_top]
  exact F.lower_l _ ((ef.rat _).mp hx)
 lower_r:=g.surjective.forall.mpr fun y hy ↦ by
  rw [← hr,eh.deg_eq,eg.size_eq,ef.size_top,eg.val_eq,ef.val_top]
  exact F.lower_r _ ((eg.rat _).mp hy)
 upper p q s:=by
  have lh:h.symm∘l'=l∘f.symm:=by
   funext x
   obtain ⟨x,rfl⟩:=f.surjective x
   simp [← hl]
  have rh:h.symm∘r'=r∘g.symm:=by
   funext y
   obtain ⟨y,rfl⟩:=g.surjective y
   simp [← hr]
  rw [(eh.untilt _).call_eq,Tilt.via_append,Tilt.via_via,Tilt.via_via,lh,rh,
   ← Tilt.via_via, ← Tilt.via_via]
  simp only [Degree.conv,(ef.untilt p).call_eq,(eg.untilt q).law_eq]
  exact F.upper _ _ _
end Frame
end CurveBSD.BSD.H.Bundles
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.P2.H
universe u
variable {A:Arith.{u}}
namespace Depth
variable {X Y Z:A.C}
open BSD.SharedCat Subobject
variable (d:Depth A)
lemma redLeft_push (S:Subobject X) (T:Subobject Y):
  (((Subobject.tensor S T)).push (d.π _)).push (d.redLeft X Y).hom =
   (Subobject.tensor (S.push (d.π X)) T):=by
 rw [← push_comp,π_redLeft_hom,push_tensor_whiskerRight]
lemma redLeft_spec {U:Cut X} (hu:Rational U) (Y:A.C) [Bundle Y]:
  (d.spec ((tensorCut U (⊤:Cut Y)))).push (d.redLeft X Y).hom =
   (Subobject.tensor (d.spec U) ⊤):=by
 rw [spec,hu.sat_tensor_top,redLeft_push]
 rfl
lemma redRight_push (S:Subobject X) (T:Subobject Y):
  (((Subobject.tensor S T)).push (d.π _)).push (d.redRight X Y).hom =
   (Subobject.tensor S (T.push (d.π Y))):=by
 rw [← push_comp,π_redRight_hom,push_tensor_whiskerLeft]
lemma redRight_spec (X:A.C) [Bundle X] {V:Cut Y} (hv:Rational V):
  (d.spec ((tensorCut (⊤:Cut X) V))).push (d.redRight X Y).hom =
   (Subobject.tensor ⊤ (d.spec V)):=by
 rw [spec,hv.sat_top_tensor,redRight_push]
 rfl
lemma redTensorMap_id_left (X:A.C) (f:d.red Y ⟶ d.red Z):
  d.redTensorMap (𝟙 (d.red X)) f ≫ (d.redRight ..).hom =
   (d.redRight ..).hom ≫ (X ◁ f):=by
 have key (Y:A.C):
   (d.redRight X Y).hom ≫ (d.π X ▷ d.red Y)=(d.redTensor X Y).hom:=by
  rw [← cancel_epi (d.π _),π_redRight_hom_assoc,π_redTensor_hom,tensorHom_def']
 rw [← cancel_mono (d.π X ▷ d.red Z)]
 rw [Category.assoc,key,redTensorMap]
 simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]
 rw [← key,Category.assoc, ← tensorHom_def',id_tensorHom,tensorHom_def]
lemma redTensorMap_id_left_assoc (X:A.C) (f:d.red Y ⟶ d.red Z)
  {BXZ} (BXw:_ ⟶ BXZ):
  d.redTensorMap (𝟙 (d.red X)) f ≫ (d.redRight ..).hom ≫ BXw=(d.redRight ..).hom ≫ (X ◁ f) ≫ BXw:=by
 apply BX.Follow.two
 apply redTensorMap_id_left <;> assumption
lemma image_redTensorMap_id_right (f:d.red X ⟶ d.red Y) (Z:A.C):
  (imageSubobject (d.redTensorMap f (𝟙 (d.red Z)))).push (d.redLeft ..).hom =
   (Subobject.tensor (imageSubobject f) ⊤):=by
 rw [← image_comp,redTensorMap_id_right,image_comp_epi, ← push_top f,
  ← push_tensor_whiskerRight]
 simp [push_top]
end Depth
open BSD.SharedCat Subobject
variable {X Y:A.C}
lemma size_tensor_top [Torsion X] (S:Subobject X) (Y:A.C) [Bundle Y]:
  size ((Subobject.tensor S (⊤:Subobject Y)))=size S*mass Y:=by
 rw [size_eq_subdeg,size_eq_subdeg,subdeg_tensor_top,Torsion.mass_zero inferInstance]
 ring
lemma size_top_tensor (X:A.C) [Bundle X] [Torsion Y] (S:Subobject Y):
  size ((Subobject.tensor (⊤:Subobject X) S))=mass X*size S:=by
 rw [size_eq_subdeg,size_eq_subdeg,subdeg_top_tensor,
  show mass (S:A.C)=0 from Torsion.mass_zero inferInstance]
 ring
lemma dirDist_tensor_top [Torsion X] (S T:Subobject X) (Y:A.C) [Bundle Y]:
  dirDist ((Subobject.tensor S (⊤:Subobject Y))) ((Subobject.tensor T ⊤))=dirDist S T*mass Y:=by
 rw [dirDist_eq_size_sup_sub, ← sup_tensor,size_tensor_top,
  size_tensor_top,dirDist_eq_size_sup_sub,sub_mul]
lemma dirDist_top_tensor (X:A.C) [Bundle X] [Torsion Y] (S T:Subobject Y):
  dirDist ((Subobject.tensor (⊤:Subobject X) S)) ((Subobject.tensor ⊤ T))=mass X*dirDist S T:=by
 rw [dirDist_eq_size_sup_sub, ← tensor_sup,size_top_tensor,
  size_top_tensor,dirDist_eq_size_sup_sub,mul_sub]
private lemma size_push_mono [Torsion X] [Torsion Y] (f:X ⟶ Y) [Mono f]
  (S:Subobject X):size (S.push f)=size S:=by
 rw [size_eq_subdeg,subdeg_push_mono,size_eq_subdeg]
private lemma dirDist_push_mono [Torsion X] [Torsion Y] (f:X ⟶ Y) [Mono f]
  (S T:Subobject X):
  dirDist (S.push f) (T.push f)=dirDist S T:=by
 rw [dirDist_eq_size_sup_sub, ← push_sup,size_push_mono,size_push_mono,
   dirDist_eq_size_sup_sub]
namespace Depth
variable (d:Depth A)
lemma size_image_redTensorMap_id_right (f:d.red X ⟶ d.red Y) (Z:A.C) [Bundle Z]:
  size (imageSubobject (d.redTensorMap f (𝟙 (d.red Z)))) =
   size (imageSubobject f)*mass Z:=by
 rw [← size_push_mono (d.redLeft ..).hom,image_redTensorMap_id_right,size_tensor_top]
lemma gap_tensor_top (S T:Subobject X) (Y:A.C) [Bundle Y]:
  d.gap ((Subobject.tensor S (⊤:Subobject Y))) ((Subobject.tensor T ⊤))=d.gap S T*mass Y:=by
 rw [gap, ← dirDist_push_mono (d.redLeft ..).hom,
  redLeft_push,redLeft_push,dirDist_tensor_top]
 rfl
end Depth
end BSD.P2.H
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2
open CurveBSD
open CategoryTheory CategoryTheory MonoidalCategory Limits Filter Topology Set SharedCat H
variable {A:Arith} {X Y:A.C}
namespace Tape.K10.Far
abbrev box (U:Cut X) (V:Cut Y):Cut (X ⊗ Y):=(BSD.P2.H.tensorCut U ⊤)⊔(BSD.P2.H.tensorCut ⊤ V)
section
variable {U U':Cut X} {V V':Cut Y}
lemma box_rat (hu:Rational U) (hv:Rational V):Rational (box U V):=
 (hu.tensor (rational_top _)).sup ((rational_top _).tensor hv)
lemma box_mono (hu:U≤U') (hv:V≤V'):box U V≤box U' V':=
 sup_le_sup (tensorCut_mono hu le_rfl) (tensorCut_mono le_rfl hv)
end
variable (U U':Cut X) (V V':Cut Y)
lemma box_bot:box U (⊥:Cut Y)=(BSD.P2.H.tensorCut U ⊤):=by simp [box]
lemma bot_box:box (⊥:Cut X) V=(BSD.P2.H.tensorCut ⊤ V):=by simp [box]
lemma box_size:size (box U V) =
  P2.H.mass X*P2.H.mass Y-(P2.H.mass X-size U)*(P2.H.mass Y-size V):=by
 unfold box
 have h:=size_inf_add_size_sup ((BSD.P2.H.tensorCut U ⊤)) ((BSD.P2.H.tensorCut ⊤ V))
 rw [← tensorCut_eq_inf] at h
 simp at h
 linarith only [h]
lemma box_sup:box U V⊔box U' V'=box (U⊔U') (V⊔V'):=by
 simp only [box,tensorCut_sup,sup_tensorCut]
 ac_rfl
lemma dir_box_left:dirDist (box U V) (box U' V) =
  dirDist U U'*(P2.H.mass Y-size V):=by
 simp only [dirDist_eq_size_sup_sub,box_sup,sup_idem,box_size]
 ring
lemma dir_box_right:dirDist (box U V) (box U V') =
  (P2.H.mass X-size U)*dirDist V V':=by
 simp only [dirDist_eq_size_sup_sub,box_sup,sup_idem,box_size]
 ring
lemma dist_box_left:dist (box U V) (box U' V) =
  dist U U'*(P2.H.mass Y-size V):=by
 simp only [dist_eq_dirDist_add,dir_box_left,add_mul]
lemma dist_box_right:dist (box U V) (box U V') =
  (P2.H.mass X-size U)*dist V V':=by
 simp only [dist_eq_dirDist_add,dir_box_right,mul_add]
lemma inf_box:box (U⊓U') V=box U V⊓box U' V:=by
 refine eq_of_le_of_size_eq (le_inf (box_mono inf_le_left le_rfl)
  (box_mono inf_le_right le_rfl)) ?_
 rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup _ _).symm,box_sup,sup_idem]
 simp only [box_size]
 rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup U U').symm]
 ring
lemma box_inf:box U (V⊓V')=box U V⊓box U V':=by
 refine eq_of_le_of_size_eq (le_inf (box_mono le_rfl inf_le_left)
  (box_mono le_rfl inf_le_right)) ?_
 rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup _ _).symm,box_sup,sup_idem]
 simp only [box_size]
 rw [← sub_eq_iff_eq_add.mpr (size_inf_add_size_sup V V').symm]
 ring
lemma box_mask:
  ((BSD.P2.H.tensorCut U V))⊓box U' V'≤box (U⊓U') (V⊓V'):=by
 rw [inf_box,box_inf,box_inf]
 refine le_inf (le_inf ?_ ?_) (le_inf ?_ inf_le_right)
 · exact inf_le_left.trans ((tensorCut_mono le_rfl le_top).trans le_sup_left)
 · exact inf_le_left.trans ((tensorCut_mono le_rfl le_top).trans le_sup_left)
 · exact inf_le_left.trans ((tensorCut_mono le_top le_rfl).trans le_sup_right)
lemma box_swap:pushCut (β_ _ _).hom (box U V)=box V U:=by
 unfold box
 rw [pushCut_sup,pushCut_braiding,pushCut_braiding,sup_comm]
lemma box_proj {U:Cut X} (hu:Rational U):
  pullCut ((sat U).proj ▷ Y) ((BSD.P2.H.tensorCut ⊤ V))=box U V:=by
 rw [← tensorHom_id,pullCut_tensor,pullCut_tensor_bot]
 rw [pullCut_proj_bot,hu.liftCut_sat,pullCut_id,pullCut_id,pullCut_top,
   tensorCut_bot,sup_bot_eq]
section
variable (d:Depth A) {U U':Cut X} {V V':Cut Y}
lemma spec_dir_push (f:X ⟶ Y) [Mono f] (hs:Saturated (imageSubobject f))
  (hu:Rational U) (hu':Rational U'):
  dirDist (d.spec (pushCut f U)) (d.spec (pushCut f U')) =
   dirDist (d.spec U) (d.spec U'):=by
 have:=d.mono_redMap f hs
 rw [← d.spec_push_mono f hs hu, ← d.spec_push_mono f hs hu',Torsion.dirDist_push_mono]
lemma spec_dir_pull (f:Y ⟶ X) [Epi f] (hu:Rational U) (hu':Rational U'):
  dirDist (d.spec (pullCut f U)) (d.spec (pullCut f U')) =
   dirDist (d.spec U) (d.spec U'):=by
 rw [← d.spec_pull_epi f hu, ← d.spec_pull_epi f hu',Torsion.dirDist_pull_epi]
lemma spec_dir_cyl (X:A.C) [Bundle X] (hv:Rational V) (hv':Rational V'):
  dirDist (d.spec ((BSD.P2.H.tensorCut (⊤:Cut X) V))) (d.spec ((BSD.P2.H.tensorCut ⊤ V'))) =
   P2.H.mass X*dirDist (d.spec V) (d.spec V'):=by
 rw [← Torsion.dirDist_push_mono (d.redRight ..).hom,d.redRight_spec _ hv,
   d.redRight_spec _ hv',dirDist_top_tensor]
lemma spec_dir_box_right (hu:Rational U) (hv:Rational V) (hv':Rational V'):
  dirDist (d.spec (box U V)) (d.spec (box U V')) =
   (P2.H.mass X-size U)*dirDist (d.spec V) (d.spec V'):=by
 have:=hu.saturated.bundle
 rw [← box_proj V hu, ← box_proj V' hu,
   spec_dir_pull _ _ ((rational_top _).tensor hv) ((rational_top _).tensor hv'),
   spec_dir_cyl _ _ hv hv',mass_quot,hu.mass_sat]
lemma spec_dir_box_left (hu:Rational U) (hu':Rational U') (hv:Rational V):
  dirDist (d.spec (box U V)) (d.spec (box U' V)) =
   dirDist (d.spec U) (d.spec U')*(P2.H.mass Y-size V):=by
 have hs:Saturated (imageSubobject (β_ X Y).hom):=by
  rw [Subobject.image_eq_top_iff.mpr (by infer_instance)]
  exact saturated_top _
 rw [← spec_dir_push d _ hs (box_rat hu hv) (box_rat hu' hv),
   box_swap,box_swap,spec_dir_box_right d hv hu hu',mul_comm]
end
lemma box_degree [Neutral X] [Neutral Y]
  {U:Cut X} {V:Cut Y} (hu:Rational U) (hv:Rational V):
  cutDeg (box U V) =
   cutDeg U*(P2.H.mass Y-size V)+(P2.H.mass X-size U)*cutDeg V:=by
 rw [box,hu.cutDeg_sup_tensor hv,hu.cutDeg_tensor_top,
   hv.cutDeg_top_tensor,hu.cutDeg_tensor hv,deg_eq_zero X,deg_eq_zero Y]
 ring
lemma box_continuous:Continuous (fun p:Cut X×Cut Y => box p.1 p.2):=by
 unfold box
 exact ((continuous_tensorCut (X:=X) (Y:=Y)).comp (continuous_fst.prodMk (continuous_const (y:=(⊤:Cut Y))))).sup ((continuous_tensorCut (X:=X) (Y:=Y)).comp ((continuous_const (y:=(⊤:Cut X))).prodMk continuous_snd))
lemma binary_tendsto {ι α β γ:Type*} [TopologicalSpace α] [TopologicalSpace β]
  [TopologicalSpace γ] (op:α → β → γ) (hc:Continuous (fun p:α×β => op p.1 p.2))
  {l:Filter ι} {U:α} {V:β} {u:ι → α} {v:ι → β}
  (hu:Tendsto u l (𝓝 U)) (hv:Tendsto v l (𝓝 V)):
  Tendsto (fun i => op (u i) (v i)) l (𝓝 (op U V)):=
 (hc.tendsto (U,V)).comp (hu.prodMk_nhds hv)
lemma box_tendsto {ι:Type*} {l:Filter ι} {U:Cut X} {V:Cut Y}
  {u:ι → Cut X} {v:ι → Cut Y}
  (hu:Tendsto u l (𝓝 U)) (hv:Tendsto v l (𝓝 V)):
  Tendsto (fun i => box (u i) (v i)) l (𝓝 (box U V)):=
 binary_tendsto box box_continuous hu hv
structure Free (u:ℝ → Cut X):Prop where
 rat : ∀ n,Rational (u n)
 cheap:Tendsto (fun n => cutDeg (u n)) atTop (𝓝 0)
namespace Free
variable {u v:ℝ → Cut X}
lemma const {U:Cut X} (hu:Clear U):Free (fun _ => U):=
 ⟨fun _ => hu.1,by rw [hu.2]; exact tendsto_const_nhds⟩
lemma of_lb [Neutral X] (ru : ∀ n,Rational (u n))
  {b:ℝ → ℝ} (hb:Tendsto b atTop (𝓝 0)) (h : ∀ n,b n≤cutDeg (u n)):
  Free u:=
 ⟨ru,tendsto_of_tendsto_of_tendsto_of_le_of_le hb tendsto_const_nhds h
  (fun _ => cutDeg_nonpos _)⟩
variable [Neutral X] [Neutral Y]
lemma push (hu:Free u) (f:X ⟶ Y):
  Free (fun n => pushCut f (u n)):=
 of_lb (fun n => (hu.rat n).push f) hu.cheap (fun n => (hu.rat n).cutDeg_le_push f)
lemma pull (hu:Free u) (f:Y ⟶ X):
  Free (fun n => pullCut f (u n)):=
 of_lb (fun n => (hu.rat n).pull f) hu.cheap (fun n => (hu.rat n).cutDeg_le_pull f)
lemma inf (hu:Free u) (hv:Free v):Free (fun n => u n⊓v n):=by
 have h:=hu.cheap.add hv.cheap
 rw [add_zero] at h
 refine of_lb (fun n => (hu.rat n).inf (hv.rat n)) h (fun n => ?_)
 exact ((hu.rat n).supermodular (hv.rat n)).trans
  (add_le_of_nonpos_left (cutDeg_nonpos _))
lemma sup (hu:Free u) (hv:Free v):Free (fun n => u n⊔v n):=by
 have h:=hu.cheap.add hv.cheap
 rw [add_zero] at h
 refine of_lb (fun n => (hu.rat n).sup (hv.rat n)) h (fun n => ?_)
 exact ((hu.rat n).supermodular (hv.rat n)).trans
  (add_le_of_nonpos_right (cutDeg_nonpos _))
lemma box {v:ℝ → Cut Y} (hu:Free u) (hv:Free v):
  Free (fun n => Far.box (u n) (v n)):=by
 have h:=(hu.cheap.mul_const (P2.H.mass Y)).add (hv.cheap.const_mul (P2.H.mass X))
 rw [zero_mul,mul_zero,add_zero] at h
 refine of_lb (fun n => box_rat (hu.rat n) (hv.rat n)) h (fun n => ?_)
 rw [box_degree (hu.rat n) (hv.rat n)]
 exact add_le_add
  (mul_le_mul_of_nonpos_left (sub_le_self _ (size_nonneg _)) (cutDeg_nonpos _))
  (mul_le_mul_of_nonpos_right (sub_le_self _ (size_nonneg _)) (cutDeg_nonpos _))
end Free
end Tape.K10.Far
open Tape.K10.Far
namespace H
def Visible (U:Cut X):=U∈closure {u | Rational u}
variable {U V:Cut X}
lemma isClosed_visible:IsClosed {u:Cut X | Visible u}:=isClosed_closure
lemma Rational.visible (h:Rational U):Visible U:=subset_closure h
lemma visible_top (X:A.C):Visible (⊤:Cut X):=(rational_top _).visible
lemma visible_bot (X:A.C):Visible (⊥:Cut X):=(rational_bot _).visible
namespace Visible
lemma approx (h:Visible U):
  ∃ u:ℕ → Cut X,(∀ n,Rational (u n))∧Tendsto u atTop (𝓝 U):=
 mem_closure_iff_seq_limit.mp h
lemma push (h:Visible U) (f:X ⟶ Y):Visible (pushCut f U):=
 (show MapsTo (pushCut f) {u | Rational u} {v | Rational v} from
  fun _ hu => Rational.push hu f).closure (continuous_pushCut f) h
lemma pull (h:Visible U) (f:Y ⟶ X):Visible (pullCut f U):=
 (show MapsTo (pullCut f) {u | Rational u} {v | Rational v} from
  fun _ hu => Rational.pull hu f).closure (continuous_pullCut f) h
lemma inf (h:Visible U) (h':Visible V):Visible (U⊓V):=
 map_mem_closure₂ (f:=(· ⊓ ·)) (by unfold Function.uncurry; fun_prop) h h'
  (fun _ hu _ hv => Rational.inf hu hv)
lemma sup (h:Visible U) (h':Visible V):Visible (U⊔V):=
 map_mem_closure₂ (f:=(· ⊔ ·)) (by unfold Function.uncurry; fun_prop) h h'
  (fun _ hu _ hv => Rational.sup hu hv)
lemma tensor {V:Cut Y} (h:Visible U) (h':Visible V):Visible ((BSD.P2.H.tensorCut U V)):=
 map_mem_closure₂ (f:=((BSD.P2.H.tensorCut · ·))) (by unfold Function.uncurry; exact continuous_tensorCut) h h'
  (fun _ hu _ hv => Rational.tensor hu hv)
lemma box {V:Cut Y} (h:Visible U) (h':Visible V):Visible (box U V):=
 (h.tensor (visible_top _)).sup ((visible_top _).tensor h')
end Visible
end H
namespace Tape.K10.Far
structure Cheap (u:ℝ → Cut X):Prop where
 visible : ∀ n,Visible (u n)
 approx : ∃ v:ℝ → Cut X,Free v∧Tendsto (fun n => dist (u n) (v n)) atTop (𝓝 0)
variable {u v:ℝ → Cut X}
lemma Free.toCheap (h:Free u):Cheap u:=
 ⟨fun n => (h.rat n).visible,u,h,by simp⟩
namespace Cheap
lemma const {U:Cut X} (hu:Clear U):Cheap (fun _ => U):=
 (Free.const hu).toCheap
lemma bot [Neutral X]:Cheap (fun _ => (⊥:Cut X)):=
 const (clear_bot X)
lemma point (h:Cheap u) {ε:ℝ} (hε:0<ε):
  ∀ᶠ n in atTop, ∃ U,Rational U∧dist (u n) U≤ε ∧ |cutDeg U| ≤ ε:=by
 obtain ⟨v,hv,h⟩:=h.approx
 filter_upwards [h.eventually_le_const hε,(hv.cheap.abs).eventually_le_const
  (show |(0:ℝ)| < ε by simpa)] with n h₁ h₂
 exact ⟨_,hv.rat n,h₁,h₂⟩
lemma of_point (hu : ∀ n,Visible (u n))
  (h : ∀ ε>(0:ℝ), ∀ᶠ n in atTop, ∃ U,Rational U∧dist (u n) U≤ε ∧ |cutDeg U| ≤ ε):
  Cheap u:=by
 let S:={U:Cut X // Rational U}
 have:Nonempty S:=⟨⟨⊤,rational_top X⟩⟩
 let f (n:ℝ) (s:S):=max (dist (u n) s.val) |cutDeg s.val|
 have hf n:BddBelow (range (f n)):=
  ⟨0,by rintro _ ⟨s,rfl⟩; exact dist_nonneg.trans (le_max_left ..)⟩
 choose v hv using fun n => exists_lt_of_ciInf_lt (show ⨅ s,f n s<(⨅ s,f n s)+Real.exp (-n)
  from lt_add_of_pos_right _ (Real.exp_pos _))
 have lim (ε:ℝ) (hε:0<ε) : ∀ᶠ n in atTop,f n (v n)<ε:=by
  filter_upwards [h _ (half_pos hε),
   Real.tendsto_exp_neg_atTop_nhds_zero.eventually_le_const (half_pos hε)]
   with n ⟨U,r,d,m⟩ e
  exact (hv n).trans_le ((add_le_add
   ((ciInf_le (hf n) (⟨U,r⟩:S)).trans (max_le d m)) e).trans_eq (add_halves ε))
 refine ⟨hu,fun n => (v n).1,⟨fun n => (v n).2,?_⟩,?_⟩ <;>
  apply Metric.tendsto_nhds.mpr <;> intro ε hε <;>
  filter_upwards [lim ε hε] with n hn <;> rw [Real.dist_eq,sub_zero]
 · exact (max_lt_iff.mp hn).2
 · simpa using (max_lt_iff.mp hn).1
lemma close (h : ∀ ε>(0:ℝ), ∃ v,Cheap v ∧ ∀ n,dist (u n) (v n)≤ε):
  Cheap u:=by
 apply of_point
 · intro n
   rw [show Visible (u n) ↔ u n∈closure {U | Visible U} by
    rw [isClosed_visible.closure_eq]; rfl]
   apply Metric.mem_closure_iff.mpr
   intro ε hε
   obtain ⟨v,hv,hd⟩:=h _ (half_pos hε)
   exact ⟨_,hv.visible n,(hd n).trans_lt (half_lt_self hε)⟩
 · intro ε hε
   obtain ⟨v,hv,hd⟩:=h _ (half_pos hε)
   filter_upwards [hv.point (half_pos hε)] with n ⟨U,r,d,m⟩
   exact ⟨U,r,(dist_triangle ..).trans ((add_le_add (hd n) d).trans_eq (add_halves ε)),
    m.trans (half_lt_self hε).le⟩
variable [Neutral X] [Neutral Y]
lemma push (h:Cheap u) (f:X ⟶ Y):Cheap (fun n => pushCut f (u n)):=by
 obtain ⟨w,hw,t⟩:=h.approx
 refine ⟨fun n => (h.visible n).push _,_,hw.push f, ?_⟩
 exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_pushCut_le ..) t
lemma pull (h:Cheap u) (f:Y ⟶ X):Cheap (fun n => pullCut f (u n)):=by
 obtain ⟨w,hw,t⟩:=h.approx
 refine ⟨fun n => (h.visible n).pull _,_,hw.pull f, ?_⟩
 exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_pullCut_le ..) t
lemma inf (h:Cheap u) (k:Cheap v):Cheap (fun n => u n⊓v n):=by
 obtain ⟨x,hx,t⟩:=h.approx
 obtain ⟨y,hy,s⟩:=k.approx
 refine ⟨fun n => (h.visible n).inf (k.visible n),_,hx.inf hy, ?_⟩
 have g:=t.add s
 rw [add_zero] at g
 exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_inf_le_add ..) g
lemma sup (h:Cheap u) (k:Cheap v):Cheap (fun n => u n⊔v n):=by
 obtain ⟨x,hx,t⟩:=h.approx
 obtain ⟨y,hy,s⟩:=k.approx
 refine ⟨fun n => (h.visible n).sup (k.visible n),_,hx.sup hy, ?_⟩
 have g:=t.add s
 rw [add_zero] at g
 exact squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_sup_le_add ..) g
lemma box (h:Cheap u) {v:ℝ → Cut Y} (k:Cheap v):
  Cheap (fun n => box (u n) (v n)):=by
 obtain ⟨x,hx,t⟩:=h.approx
 obtain ⟨y,hy,s⟩:=k.approx
 refine ⟨fun n => (h.visible n).box (k.visible n),_,hx.box hy, ?_⟩
 have g:=(t.mul_const (P2.H.mass Y)).add (s.const_mul (P2.H.mass X))
 rw [zero_mul,mul_zero,add_zero] at g
 refine squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (Far.box (x n) (v n)) _).trans ?_)
  g
 rw [dist_box_left,dist_box_right]
 exact add_le_add
  (mul_le_mul_of_nonneg_left (sub_le_self _ (size_nonneg _)) dist_nonneg)
  (mul_le_mul_of_nonneg_right (sub_le_self _ (size_nonneg _)) dist_nonneg)
end Cheap
end Tape.K10.Far
end CurveBSD.BSD.P2
end
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits Filter
open scoped Topology
namespace BSD.P2.H
open SharedCat
variable {A:Arith}
section
variable {X:A.C}
private lemma mass_full_BXf314bffe69de {S:Subobject X} (h:liftCut S=⊤):mass (S:A.C)=mass X:=by
 rw [← size_liftCut,h, ← liftCut_top,size_liftCut,mass_top]
private lemma full_of_mass {S:Subobject X} (h:mass (S:A.C)=mass X):liftCut S=⊤:=
 eq_of_le_of_size_eq le_top (by rw [← liftCut_top,size_liftCut,size_liftCut,mass_top,h])
private lemma iso_of_full {S T:Subobject X} (hs:liftCut S=⊤) (ht:liftCut T=⊤)
  (h:S≤T):IsIso (A.η.map (S.ofLE T h)):=
 isIso_of_mono_of_len_le _ ((mass_full_BXf314bffe69de ht).trans (mass_full_BXf314bffe69de hs).symm).le
private lemma endpoint [Bundle X] [ChainComplete A] (S:ℕ → Subobject X)
  (hs : ∀ n,liftCut (S n)=⊤) (h:Monotone S∨Antitone S)
  {d} (hd:Tendsto (fun n => subdeg (S n)) atTop (𝓝 d)):
  ∃ U:Subobject X,liftCut U=⊤∧subdeg U=d ∧ ∀ n,U≤S n∨S n≤U:=by
 rcases h with h|h
 · obtain ⟨c⟩:=exists_canopy (fun n => (S n:A.C))
    (fun n => (S n).ofLE _ (h (Nat.le_succ n)))
    (Eventually.of_forall (fun n => iso_of_full (hs n) (hs _) _)) hd
   obtain ⟨t,ht⟩:=c.exists_desc (fun n => (S n).arrow) (fun _ => Subobject.ofLE_arrow _)
   obtain ⟨n,hn⟩:=c.large.exists
   have:Mono (A.η.map t):=by
    rw [← IsIso.inv_hom_id_assoc (A.η.map (c.ι n)) (A.η.map t), ← Functor.map_comp,ht]
    infer_instance
   have:Mono t:=Bundle.mono_of_map inferInstance inferInstance
   refine ⟨Subobject.mk t,full_of_mass ?_, ?_,fun n => Or.inr ?_⟩
   · exact (mass_mk t).trans ((len_iso (asIso (A.η.map (c.ι n)))).symm.trans (mass_full_BXf314bffe69de (hs n)))
   · exact (subdeg_mk t).trans (tendsto_nhds_unique c.tight hd)
   · exact Subobject.le_mk_of_comm _ (ht n)
 · obtain ⟨Y,hY,e,g,hg,hf⟩:=ChainComplete.decreasing (fun n => (S n:A.C))
    (fun n => (S (n+1)).ofLE _ (h (Nat.le_succ n)))
    (fun n => iso_of_full (hs _) (hs _) _) hd
   have:=hf 0
   have:Mono (g 0):=Bundle.mono_of_map inferInstance inferInstance
   refine ⟨Subobject.mk (g 0 ≫ (S 0).arrow),
    full_of_mass ?_, ?_,fun n => Or.inl (Subobject.mk_le_of_comm (g n) ?_)⟩
   · rw [mass_mk]
     exact (len_iso (asIso (A.η.map (g 0)))).trans (mass_full_BXf314bffe69de (hs _))
   · rw [subdeg_mk,e]
   · induction n with
     | zero => rfl
     | succ n ih =>
       rw [← ih]
       conv_rhs => rw [← hg,Category.assoc,Subobject.ofLE_arrow]
end
private lemma converges [ChainComplete A] {Y:A.C} [Torsion Y] {S:ℕ → Subobject Y}
  (h:Monotone S∨Antitone S):
  ∃ U,Tendsto S atTop (𝓝 U):=by
 obtain ⟨d,hd⟩ : ∃ d,Tendsto (fun n => size (S n)) atTop (𝓝 d):=by
  rcases h with h|h
  · exact ⟨_,tendsto_atTop_ciSup (size_mono.comp h) ⟨_,Set.forall_mem_range.mpr
     (fun _ => size_mono le_top)⟩⟩
  · exact ⟨_,tendsto_atTop_ciInf (fun _ _ hh => size_mono (h hh))
     ⟨_,Set.forall_mem_range.mpr (fun _ => size_nonneg _)⟩⟩
 obtain ⟨X,hX,f,hf⟩:=exists_bundle_epi Y
 let R n:=(S n).pull f
 have hr (n):liftCut (R n)=⊤:=by
  have:liftCut (S n)=⊤:=by
   apply eq_of_le_of_size_le le_top
   rw [← liftCut_top,size_liftCut,mass_top,Torsion.mass_zero]
   exact size_nonneg _
   infer_instance
  rw [liftCut_pull,this,pullCut_top]
 have h':Tendsto (fun n => subdeg (R n)) atTop (𝓝 (d+subdeg ((⊥:Subobject Y).pull f))):=by
  refine (hd.add_const _).congr (fun n => ?_)
  symm
  rw [← sub_eq_iff_eq_add, ← dgap_of_le (Subobject.pull_mono _ bot_le),dgap_pull_epi,
   dgap_bot_right,size_eq_subdeg]
 obtain ⟨U,u,e,b⟩:=endpoint R hr
  (h.imp (fun g _ _ hij => Subobject.pull_mono _ (g hij))
   (fun g _ _ hij => Subobject.pull_mono _ (g hij))) h'
 rw [← e] at h'
 have a:=(h'.sub_const (subdeg U)).abs
 rw [sub_self,abs_zero] at a
 refine ⟨U.push f,tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ a)⟩
 intro n
 have p:(R n).push f=S n:=by
  rw [Subobject.push_pull,Subobject.image_eq_top_iff.mpr hf,top_inf_eq]
 rw [← p,dist_eq_dirDist_add, ← dgap_eq_dirDist, ← dgap_eq_dirDist]
 refine (add_le_add (dgap_push_le f (by rw [u]; exact le_top))
  (dgap_push_le f (by rw [hr]; exact le_top))).trans ?_
 rcases b n with k|k
 · rw [dgap_of_le k,dgap_zero k,add_zero]
   exact le_abs_self _
 · rw [dgap_of_le k,dgap_zero k,zero_add,abs_sub_comm]
   exact le_abs_self _
private lemma complete {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
  (h : ∀ s:ℕ → X,Monotone s∨Antitone s → ∃ U,Tendsto s atTop (𝓝 U)):
  CompleteSpace X:=by
 refine Metric.complete_of_convergent_controlled_sequences (fun i => (1/2)^i)
  (by intro; positivity) ?_
 intro s hs
 let v (i n:ℕ):X:=Nat.rec (motive:=fun _ => ℕ → X) s
  (fun _ f i => f (i+1)⊔s i) n i
 have vm (i):Monotone (v i):=monotone_nat_of_le_succ fun n => by
  induction n generalizing i with
  | zero => exact le_sup_right
  | succ _ ih => exact sup_le_sup (ih (i+1)) le_rfl
 have close (i n):dist (v i n) (s i)≤2*(1/2)^i:=by
  induction n generalizing i with
  | zero =>
    change dist (s i) (s i)≤_
    rw [dist_self]
    positivity
  | succ n ih =>
    have b:=dist_sup_right_le (v (i+1) n) (s i) (s i)
    rw [sup_idem] at b
    refine b.trans ((dist_triangle _ (s (i+1)) _).trans
     ((add_le_add (ih _) (hs i _ _ i.le_succ le_rfl).le).trans_eq ?_))
    rw [pow_succ]
    ring
 choose u hu using fun i => h (v i) (.inl (vm i))
 have a:Antitone u:=antitone_nat_of_succ_le fun i =>
  le_of_tendsto_of_tendsto' (hu _) ((tendsto_add_atTop_iff_nat 1).mpr (hu i)) fun _ => le_sup_left
 obtain ⟨x,hx⟩:=h u (.inr a)
 have t:Tendsto (fun i:ℕ => 2*(1/2:ℝ)^i) atTop (𝓝 0):=by
  rw [← mul_zero (2:ℝ)]
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _
 exact ⟨_,hx.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun i =>
  le_of_tendsto' ((hu i).dist tendsto_const_nhds) (close i)) t)⟩
lemma torsion_complete [ChainComplete A] (X:A.C) [Torsion X]:
  CompleteSpace (Subobject X):=
 complete fun _ => converges
end BSD.P2.H
end CurveBSD
end
noncomputable section
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
open SharedCat P2.H
variable (G:Type u)
structure FiberObj (Fiber:G → Type u) where
 point:G
 data:Fiber point
structure FiberCat [SmallCategory G] where
 Fiber:G → Type u
 [cat:SmallCategory (FiberObj G Fiber)]
 [abelian:Abelian (FiberObj G Fiber)]
 map {X Y:FiberObj G Fiber}:(X ⟶ Y) → (X.point ⟶ Y.point)
 id (X):map (𝟙 X)=𝟙 _
 comp {X Y Z} (f:X ⟶ Y) (g:Y ⟶ Z):map (f ≫ g)=map f ≫ map g
namespace FiberCat
variable {G} [SmallCategory G]
def C (A:FiberCat G):=FiberObj G A.Fiber
instance (A:FiberCat G):SmallCategory A.C:=A.cat
instance (A:FiberCat G):Abelian A.C:=A.abelian
abbrev η (A:FiberCat G):A.C ⥤ G where
 obj:=FiberObj.point
 map:=A.map
 map_id:=A.id
 map_comp:=A.comp
end FiberCat
variable {G} [SmallCategory G] [Abelian G] [MonoidalCategory G] [SymmetricCategory G]
  [TensorExact G] [Length G] [Length.Complete G] [Length.Multiplicative G] [Linear ℚ G]
variable (A:FiberCat G)
open ArithAux
structure OverArith where
 [iLinearC:Linear ℚ (A.C)]
 [iMonoidalCategoryC:MonoidalCategory (A.C)]
 [iSymmetricCategoryC:SymmetricCategory (A.C)]
 [iBraided:A.η.Braided]
 [iηLim:PreservesFiniteLimits (A.η)]
 [iηColim:PreservesFiniteColimits (A.η)]
 [iTensorC:TensorRightExact (A.C)]
 degFn:(A.C) → ℝ
 deg_shortExact {s:ShortComplex (A.C)} (h:s.ShortExact):
  degFn s.X₂=degFn s.X₁+degFn s.X₃
 deg_pos_torsion (X:(A.C)) (h:IsZero (A.η.obj X)) (hne : ¬ IsZero X):0<degFn X
 largest_torsion (X:(A.C)):
  ∃ T,IsGreatest {S:Subobject X | IsZero (A.η.obj S)} T
 bundle_cover (X:(A.C)):
  ∃ (B:(A.C)) (_:bundle (A.η) B) (f:B ⟶ X),Epi f
 tensor_bundle (X Y:(A.C)):bundle (A.η) X → bundle (A.η) Y → bundle (A.η) (X ⊗ Y)
 bundle_left (X:(A.C)):bundle (A.η) X → PreservesFiniteLimits (tensorLeft X)
 bundle_right (X:(A.C)):bundle (A.η) X → PreservesFiniteLimits (tensorRight X)
 deg_tensor (X Y:(A.C)) (h:bundle (A.η) X):
  degFn (X ⊗ Y)=len (A.η.obj X)*degFn Y+degFn X*len (A.η.obj Y)
 deg_bounded (X:(A.C)) (h:bundle (A.η) X) : ∃ r, ∀ S:Subobject X,degFn S≤r
 degree_usc (X:(A.C)) (h:bundle (A.η) X) (r:ℝ):
  IsClosed {S:Subobject (A.η.obj X) |
   ∃ T:Subobject X,T.fmap (A.η)=S∧r≤degFn T}
 tensor_neutral (X Y:(A.C)):
  neutral (A.η) degFn X → neutral (A.η) degFn Y → neutral (A.η) degFn (X ⊗ Y)
 neutral_unit:neutral (A.η) degFn (𝟙_ (A.C))
 torsionSize (X:(A.C)) (h:IsZero (A.η.obj X)):
  IsSize (fun S:Subobject X => degFn S)
variable {A}
abbrev OverArith.arith (t:OverArith A):Arith:=
 { t with
   C:=(A.C)
   G:=G
   η:=(A.η) }
end BSD.H.Bundles
end CurveBSD
end
section
universe w v u k
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H2
open CurveBSD
open CategoryTheory CategoryTheory Limits
open SharedCat
open scoped ENNReal
structure Cabinet (L:Type u) [Category.{v} L] [Preadditive L] where
 C:Type w
 [cat:SmallCategory C]
 [ab:Abelian C]
 [length:Length C]
 [complete:Length.Complete C]
 inc:L ⥤ C
 [additive:inc.Additive]
variable {L:Type u} [Category.{v} L] [Preadditive L]
variable {L':Type*} [Category* L'] [Preadditive L']
namespace Cabinet
noncomputable instance projection2199L52p1:BsdAux.TypeOf (@cat) := @cat
noncomputable instance projection2199L52p2:BsdAux.TypeOf (@ab) := @ab
noncomputable instance projection2199L52p3:BsdAux.TypeOf (@length) := @length
noncomputable instance projection2199L52p4:BsdAux.TypeOf (@complete) := @complete
noncomputable instance projection2199L52p5:BsdAux.TypeOf (@additive) := @additive
abbrev Cut (c:Cabinet L) (A:L):=Subobject (c.inc.obj A)
abbrev push (c:Cabinet L) {A B:L} (f:A ⟶ B) (x:c.Cut A):c.Cut B:=
 x.push (c.inc.map f)
abbrev pull (c:Cabinet L) {A B:L} (f:A ⟶ B) (y:c.Cut B):c.Cut A:=
 y.pull (c.inc.map f)
def precomp (c:Cabinet L) (F:L' ⥤ L) [F.Additive]:Cabinet L' where
 C:=c.C
 inc:=F ⋙ c.inc
end Cabinet
structure Atlas (L:Type u) [Category.{v} L] [Preadditive L]
  {V:Type k} (wt:V → ℝ) where
 gen:Cabinet.{w} L
 loc:V → ℝ → Cabinet.{w} L
 ht {A:L}:gen.Cut A → ℝ≥0∞
 red (v:V) (t:ℝ) {A:L}:gen.Cut A → (loc v t).Cut A
 ht_lsc (A:L):LowerSemicontinuous (ht (A:=A))
 ht_top (A:L):ht (⊤:gen.Cut A)=0
 ht_bot (A:L):ht (⊥:gen.Cut A)=0
 red_top (v:V) {t:ℝ} (h:0≤t) (A:L):
  red v t (⊤:gen.Cut A)=⊤
 size_red (v:V) {t:ℝ} (h:0≤t) {A:L} (x:gen.Cut A):
  size (red v t x)=t*size x
 red_pull (v:V) {t:ℝ} (h:0≤t) {A B:L} (f:A ⟶ B)
   {x:gen.Cut A} {y:gen.Cut B}:
  x≤gen.pull f y → red v t x≤(loc v t).pull f (red v t y)
 wt_nonneg (v):0≤wt v
 excess {A B:L} (f:A ⟶ B) (x:gen.Cut A) (y:gen.Cut B)
   (S:Finset V) (t:V → ℝ) (h : ∀ v,0≤t v):
  ht (x⊓gen.pull f y)+ht (gen.push f x⊔y) +
   ∑ v∈S,ENNReal.ofReal (wt v *
    (size (red v (t v) x⊓(loc v (t v)).pull f (red v (t v) y)) -
     t v*size (x⊓gen.pull f y)))≤ht x+ht y
namespace Atlas
variable {V:Type k} {wt:V → ℝ} (M:Atlas L wt)
def precomp (F:L' ⥤ L) [F.Additive]:Atlas L' wt where
 gen:=M.gen.precomp F
 loc v t:=(M.loc v t).precomp F
 ht:=M.ht
 red v t:=M.red v t
 ht_lsc A:=M.ht_lsc (F.obj A)
 ht_top A:=M.ht_top (F.obj A)
 ht_bot A:=M.ht_bot (F.obj A)
 red_top v _ h A:=M.red_top v h (F.obj A)
 size_red v _ h _ x:=M.size_red v h x
 red_pull v _ h _ _ f:=M.red_pull v h (F.map f)
 wt_nonneg:=M.wt_nonneg
 excess f:=M.excess (F.map f)
end Atlas
end CurveBSD.BSD.H2
end
section
open CategoryTheory
open CurveBSD CategoryTheory CategoryTheory.Functor
namespace CurveBSD.CategoryTheory.Functor
open CurveBSD
open CategoryTheory CategoryTheory.Functor
open Limits BSD.SharedCat
variable {C D E:Type*} [Category* C] [Abelian C] [Length C]
 [Category* D] [Abelian D] [Length D] [Category* E] [Abelian E] [Length E]
def LenPres (F:C ⥤ D):Prop := ∀ X,len (F.obj X)=len X
namespace LenPres
lemma id:(𝟭 C).LenPres:=fun _ => rfl
variable {F:C ⥤ D} (h:F.LenPres)
include h
variable [PreservesFiniteLimits F] {X Y:C}
lemma size_fmap (S:Subobject X):
  size (S.fmap F)=size S:=by
 rw [Subobject.fmap_eq_mk,size_mk,h]
 rfl
variable [PreservesFiniteColimits F]
lemma rk_map (f:X ⟶ Y):
  rk (F.map f)=rk f:=by
 simpa only [Subobject.fmap_image,size_imageSubobject] using h.size_fmap (imageSubobject f)
lemma faithful:F.Faithful where
 map_injective:=by
  intro X Y f g e
  have:=F.additive_of_preserves_binary_products
  rw [← sub_eq_zero, ← rk_eq_zero, ← h.rk_map,F.map_sub,e,sub_self,rk_zero]
lemma isometry_fmap:Isometry (Subobject.fmap F (X:=X)):=by
 have:=F.additive_of_preserves_binary_products
 refine Isometry.of_dist_eq (fun S T => ?_)
 rw [LengthLattice.dist_eq,LengthLattice.dist_eq,
  ← Subobject.fmap_inf, ← Subobject.fmap_sup,h.size_fmap,h.size_fmap]
variable [Length.Complete C]
variable [Length.Complete D]
end LenPres
end CurveBSD.CategoryTheory.Functor
end
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory
namespace BSD.H2
variable {I:Type}
structure MatrixRows (G:I → Rig) where
 obj : ∀ i,G i
 const : ∀ i j,cnt (obj i)=cnt (obj j)
namespace MatrixRows
variable {G:I → Rig}
instance:CoeFun (MatrixRows G) (fun _ => ∀ i,G i) where coe:=obj
def count [Nonempty I] (A:MatrixRows G):ℕ:=cnt (A (Classical.arbitrary I))
lemma prop [Nonempty I] (A:MatrixRows G) (i:I):cnt (A i)=A.count:=A.const i _
def Rel (A B:MatrixRows G):Prop := ∀ i,Gd (A i) (B i)
def homSubgroup (A B:MatrixRows G):AddSubgroup (∀ i,A i ⟶ B i) :=
 { carrier:={ f | Rel A B∨f=0 }
 , zero_mem' := .inr rfl
 , add_mem':=by rintro _ _ (h | rfl); exact fun _ => .inl h; rw [zero_add]; exact id
 , neg_mem':=by rintro _ (h | rfl); exact .inl h; exact .inr neg_zero }
instance:Category (MatrixRows G) where
 Hom A B:=homSubgroup A B
 id A:=⟨fun _ => 𝟙 _, .inl (fun _ => .refl _)⟩
 comp f g:=⟨fun i => f.1 i ≫ g.1 i,by
  rcases f.2 with h | h
  · rcases g.2 with k | k
    · exact .inl (fun i => (h i).trans (k i))
    · rw [k]
      right; funext; simp
  · rw [h]
    right; funext; simp⟩
 id_comp _:=Subtype.ext (funext fun _ => Category.id_comp _)
 comp_id _:=Subtype.ext (funext fun _ => Category.comp_id _)
 assoc _ _ _:=Subtype.ext (funext fun _ => Category.assoc ..)
variable {A B C D:MatrixRows G}
lemma ext {f g:A ⟶ B} (h : ∀ i,f.1 i=g.1 i):f=g:=Subtype.ext (funext h)
instance:Preadditive (MatrixRows G) :=
 { homGroup A B:=inferInstanceAs (AddCommGroup (homSubgroup A B))
 , add_comp:=by intros; exact ext fun _ => Preadditive.add_comp ..
 , comp_add:=by intros; exact ext fun _ => Preadditive.comp_add .. }
abbrev mkIso (e : ∀ i,A i ≅ B i):A ≅ B where
 hom:=⟨fun i => (e i).hom, .inl (fun i => gd_iso (e i))⟩
 inv:=⟨fun i => (e i).inv, .inl (fun i => (gd_iso (e i)).symm)⟩
 hom_inv_id:=ext fun i => (e i).hom_inv_id
 inv_hom_id:=ext fun i => (e i).inv_hom_id
abbrev eval (G:I → Rig) (i:I):MatrixRows G ⥤ G i where
 obj A:=A i
 map f:=f.1 i
abbrev tensor (A B:MatrixRows G):MatrixRows G:=
 ⟨fun i => A i ⊗ B i,by intro i j; rw [cnt_tensor,cnt_tensor,A.const i j,B.const i j]⟩
instance:MonoidalCategory (MatrixRows G) where
 tensorObj:=tensor
 tensorUnit:=⟨fun i => 𝟙_ (G i),by simp⟩
 whiskerLeft A _ _ f:=⟨fun i => A i ◁ f.1 i,by
  rcases f.2 with h | h
  · exact .inl (fun i => (h i).left _)
  · rw [h]; right; funext; simp⟩
 whiskerRight f C:=⟨fun i => f.1 i ▷ C i,by
  rcases f.2 with h | h
  · exact .inl (fun i => (h i).right _)
  · rw [h]; right; funext; simp⟩
 tensorHom f g:=⟨fun i => f.1 i ⊗ₘ g.1 i,by
  rcases f.2 with h | h
  · rcases g.2 with k | k
    · exact .inl (fun i => (h i).tensor (k i))
    · rw [k]; right; funext; simp [tensorHom_def]
  · rw [h]; right; funext; simp [tensorHom_def]⟩
 associator _ _ _:=mkIso (fun _ => α_ _ _ _)
 leftUnitor _:=mkIso (fun _ => λ_ _)
 rightUnitor _:=mkIso (fun _ => ρ_ _)
 tensorHom_def:=by intros; exact ext (fun _ => tensorHom_def ..)
 id_tensorHom_id:=by intros; exact ext (fun _ => id_tensorHom_id ..)
 tensorHom_comp_tensorHom:=by intros; exact ext (fun _ => tensorHom_comp_tensorHom ..)
 whiskerLeft_id:=by intros; exact ext (fun _ => whiskerLeft_id ..)
 id_whiskerRight:=by intros; exact ext (fun _ => id_whiskerRight ..)
 associator_naturality:=by intros; exact ext (fun _ => associator_naturality ..)
 leftUnitor_naturality:=by intros; exact ext (fun _ => leftUnitor_naturality ..)
 rightUnitor_naturality:=by intros; exact ext (fun _ => rightUnitor_naturality ..)
 pentagon:=by intros; exact ext (fun _ => pentagon ..)
 triangle:=by intros; exact ext (fun _ => triangle ..)
open BraidedCategory SymmetricCategory in
instance:SymmetricCategory (MatrixRows G) where
 braiding _ _:=mkIso (fun _ => β_ _ _)
 braiding_naturality_right:=by intros; exact ext (fun _ => braiding_naturality_right ..)
 braiding_naturality_left:=by intros; exact ext (fun _ => braiding_naturality_left ..)
 hexagon_forward:=by intros; exact ext (fun _ => hexagon_forward ..)
 hexagon_reverse:=by intros; exact ext (fun _ => hexagon_reverse ..)
 symmetry:=by intros; exact ext (fun _ => symmetry ..)
open MonoidalPreadditive in
instance:MonoidalPreadditive (MatrixRows G) :=
 { whiskerLeft_zero:=by intros; exact ext (fun _ => whiskerLeft_zero ..)
 , whiskerLeft_add:=by intros; exact ext (fun _ => whiskerLeft_add ..)
 , zero_whiskerRight:=by intros; exact ext (fun _ => zero_whiskerRight ..)
 , add_whiskerRight:=by intros; exact ext (fun _ => add_whiskerRight ..) }
abbrev frame (s : ∀ i,SumFrame (A i) (B i) (C i)):SumFrame A B C where
 inl:=⟨fun i => (s i).inl, .inl (fun i => (s i).gd₁)⟩
 inr:=⟨fun i => (s i).inr, .inl (fun i => (s i).gd₂)⟩
 fst:=⟨fun i => (s i).fst, .inl (fun i => (s i).gd₁.symm)⟩
 snd:=⟨fun i => (s i).snd, .inl (fun i => (s i).gd₂.symm)⟩
 inl_fst:=ext fun i => (s i).inl_fst
 inl_snd:=ext fun i => (s i).inl_snd
 inr_fst:=ext fun i => (s i).inr_fst
 inr_snd:=ext fun i => (s i).inr_snd
 total:=ext fun i => (s i).total
end MatrixRows
variable [Nonempty I]
open MatrixRows in
abbrev piRig (G:I → Rig):Rig where
 Ob:=MatrixRows G
 count:=count
 pos' A:=by rw [← A.prop (Classical.arbitrary _)]; exact cnt_pos _
 mul' A B:=cnt_tensor (A _) (B _)
 unit':=cnt_unit _
 iso' {A B} e:=by
  let i:=Classical.arbitrary I
  rw [← A.prop i, ← B.prop i]
  exact cnt_iso ((eval G i).mapIso e)
 rel:=Rel
 equiv':=⟨fun _ _ => .refl _,fun h i => (h i).symm,fun h k i => (h i).trans (k i)⟩
 single' A:=by
  choose B g c using fun i => gd_bare (A i)
  exact ⟨⟨B,by simp [c]⟩,g,c _⟩
 sum' {A B} g:=by
  choose C h using fun i => (g i).sum
  let s:=fun i => (h i).some
  have hc (i):cnt (C i)=A.count+B.count:=by rw [(s i).cnt_eq,A.prop,B.prop]
  exact ⟨⟨C,by simp [hc]⟩,hc _,⟨frame s⟩⟩
 has_iso' g h:=⟨mkIso fun i => ((g i).iso (by rw [prop,prop,h])).some⟩
 nz' A h:=
  rig_id_ne_zero (A (Classical.arbitrary _)) (congrArg (fun f => f.1 (Classical.arbitrary _)) h)
 sparse' f hf:=f.2.resolve_right (fun h => hf (Subtype.ext h))
variable {G:I → Rig} {A B C:piRig G}
instance:CoeFun (piRig G) (fun _ => ∀ i,G i) where coe:=MatrixRows.obj
abbrev piObj (a : ∀ i,G i) (n:ℕ) (h : ∀ i,cnt (a i)=n):piRig G:=
 ⟨a,by simp [h]⟩
@[simp] theorem piObj_apply (a : ∀ i,G i) (n h i):piObj a n h i=a i:=rfl
@[simp] theorem cnt_piObj (a : ∀ i,G i) (n h):cnt (piObj a n h)=n:=h _
@[simp] theorem piRig_cnt (A:piRig G) (i):cnt (A i)=cnt A:=MatrixRows.prop A i
@[simp] theorem piRig_tensor (A B:piRig G) (i):(A ⊗ B) i=A i ⊗ B i:=rfl
@[simp] theorem piRig_unit (G:I → Rig) (i):(𝟙_ (piRig G)) i=𝟙_ (G i):=rfl
abbrev piEval (G:I → Rig) (i:I):piRig G ⥤ G i:=MatrixRows.eval G i
@[simp] theorem piEval_obj (A:piRig G) (i):(piEval G i).obj A=A i:=rfl
instance (G:I → Rig) (i):(piEval G i).Additive where map_add:=by intros; rfl
instance (G:I → Rig) (i):(piEval G i).Monoidal:=
 Functor.CoreMonoidal.toMonoidal
  { εIso:=Iso.refl _
    μIso:=fun _ _ => Iso.refl _ }
instance (G:I → Rig) (i):(piEval G i).Braided where
 braided A B:=by
  change 𝟙 _ ≫ (β_ (A i) (B i)).hom=(β_ (A i) (B i)).hom ≫ 𝟙 _
  simp
open Functor.Monoidal
lemma piRig_ext {f g:A ⟶ B} (h : ∀ i,(piEval G i).map f=(piEval G i).map g):
  f=g:=MatrixRows.ext h
abbrev piIso (e : ∀ i,A i ≅ B i):A ≅ B:=MatrixRows.mkIso e
abbrev piFrame (s : ∀ i,SumFrame (A i) (B i) (C i)):SumFrame A B C:=
 MatrixRows.frame s
variable {D:Type*}
structure PiLift [Category D] (F : ∀ i,D ⥤ G i) where
 count:D → ℕ
 prop (i A):cnt ((F i).obj A)=count A
 sparse {A B:D} (f:A ⟶ B):
  (∀ i,Gd ((F i).obj A) ((F i).obj B)) ∨ ∀ i,(F i).map f=0
namespace PiLift
variable [Category D] {F : ∀ i,D ⥤ G i} (L:PiLift F)
abbrev lift:D ⥤ piRig G where
 obj A:=piObj _ (L.count A) (fun i => L.prop i A)
 map f:=⟨fun i => (F i).map f,(L.sparse f).imp_right fun h => funext h⟩
 map_id _:=piRig_ext (fun i => (F i).map_id _)
 map_comp _ _:=piRig_ext (fun i => (F i).map_comp ..)
instance [Preadditive D] [∀ i,(F i).Additive]:L.lift.Additive where
 map_add:=by intros; exact piRig_ext fun i => (F i).map_add ..
variable [MonoidalCategory D]
open Functor.LaxMonoidal
instance [∀ i,(F i).Monoidal]:L.lift.Monoidal:=
 Functor.CoreMonoidal.toMonoidal
  { εIso:=piIso fun i => εIso (F i)
    μIso:=fun A B => piIso fun i => μIso (F i) A B
    μIso_hom_natural_left:=by intros; exact piRig_ext fun i => μ_natural_left (F i) ..
    μIso_hom_natural_right:=by intros; exact piRig_ext fun i => μ_natural_right (F i) ..
    associativity:=by intros; exact piRig_ext fun i => associativity (F i) ..
    left_unitality:=by intros; exact piRig_ext fun i => left_unitality (F i) ..
    right_unitality:=by intros; exact piRig_ext fun i => right_unitality (F i) .. }
instance [BraidedCategory D] [∀ i,(F i).Braided]:L.lift.Braided where
 braided _ _:=piRig_ext fun i => Functor.LaxBraided.braided (F:=F i) ..
end PiLift
abbrev piLabel [Groupoid D] (F : ∀ i,D ⥤ G i)
  (h : ∀ i A,cnt ((F i).obj A)=1):D ⥤ piRig G:=
 PiLift.lift (F:=F) {
  count:=fun _ => 1
  prop:=h
  sparse:=fun f => .inl fun i => gd_iso ((F i).mapIso (asIso f)) }
abbrev piLift {H:Rig} (F : ∀ i,H ⥤ G i) [∀ i,(F i).Additive]
  (h : ∀ i A,cnt ((F i).obj A)=cnt A):H ⥤ piRig G:=
 PiLift.lift (F:=F) {
  count:=cnt
  prop:=h
  sparse:=fun f => by
   by_cases hf:f=0
   · subst f
     exact .inr fun i => (F i).map_zero ..
   exact .inl fun i => (gd_of_ne_zero hf).map (F i) }
end BSD.H2
end CurveBSD
end
end
