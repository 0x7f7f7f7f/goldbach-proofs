import Conjectures.Goldbach.Bsd386Dispersion.Volume042
import Conjectures.Goldbach.Bsd386Dispersion.Volume044
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Liouville
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Data.Fintype.WithTopBot
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Algebra.Polynomial.Taylor
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.H.Model.Shade
open P2
variable {F:Level} (s:Shade F) (v:FPlace F)
def branch:s.K →+* CPlus v.p:=
 (CPlus.embed v).comp s.τ.toRingHom
lemma norm_branch (x:s.K):
  ‖s.branch v x‖ = v.abs (s.τ x):=CPlus.norm_embed v _
def beta (j:ℤ):Twist (Ink v.p) F:=
 Twist.raise (Ink v.p) s.incl.toRingHom (Ink.beta j (s.branch v))
end CurveBSD.BSD.H.Model.Shade
section
open CategoryTheory
namespace CurveBSD
open CategoryTheory
namespace BSD.Common
variable {k L:Type} [Field k] [Finite k] [Field L]
open Polynomial
lemma qfrob_fixed_mem_range (f:k →+* L) (x:L) (hx:qfrob f x=x):x∈f.range:=by
 let:=Fintype.ofFinite k
 have pos:1<Fintype.card k:=Fintype.one_lt_card
 rw [qfrob_apply,Nat.card_eq_fintype_card] at hx
 have split:(X^Fintype.card k-X:k[X]).Splits:=by
  rw [splits_iff_card_roots,FiniteField.roots_X_pow_card_sub_X,
   natDegree_X_pow_sub_X pos]
  simp
 have mem:x∈((X^Fintype.card k-X:k[X]).map f).roots:=by
  simp only [Polynomial.map_sub,Polynomial.map_pow,map_X]
  rw [mem_roots (X_pow_sub_X_ne_zero pos)]
  simpa [IsRoot,sub_eq_zero] using hx
 rw [split.roots_map,Multiset.mem_map] at mem
 obtain ⟨y,-,rfl⟩:=mem
 exact ⟨y,rfl⟩
lemma Sch.frob_fixed_iff (Y:Sch k) (f:k →+* L) (x:Y.pt f):
  Y.frob.app f x=x ↔ ∃ y:Y.pts k,Y.map f rfl y=x:=by
 rw [Y.frob_app]
 constructor
 · intro hx
   obtain ⟨c,hc⟩:=Y.exists_affChart_contains x
   obtain ⟨i,hi,rfl⟩:=c.exists_lift hc
   rw [Y.map_map] at hx
   have h (a:c.S):i a∈f.range:=
    qfrob_fixed_mem_range f (i a) (DFunLike.congr_fun (c.map_inj hx) a)
   let e:=RingEquiv.ofLeftInverse (Function.leftInverse_invFun f.injective)
   let j:=e.symm.toRingHom.comp (i.codRestrict _ h)
   have hj (a):f (j a)=i a:=
    congrArg Subtype.val (e.apply_symm_apply (i.codRestrict _ h a))
   have w:j.comp c.a=algebraMap k k:=by
    ext a
    apply f.injective
    exact (hj _).trans (DFunLike.congr_fun hi a)
   refine ⟨Y.map j w c.pt, ?_⟩
   rw [Y.map_map]
   exact Y.map_congr (RingHom.ext hj) _
 · rintro ⟨y,rfl⟩
   rw [Y.map_map]
   exact Y.map_congr (qfrob_comp f) _
lemma GS.frob_fixed_iff (G:GS k) (f:k →+* L) (x:G.pt f):
  G.frob.app f x=x ↔ ∃ y:G.pts k,G.map f rfl y=x:=
 G.space.frob_fixed_iff f x
lemma GS.ker_lang [Algebra k L] (G:GS k):
  ((G.frob-(𝟙 G:G ⟶ G)).onPts L).ker=(G.extend k L).range:=by
 ext x
 change G.frob.onPts L x-x=0 ↔ ∃ y,G.extend k L y=x
 rw [sub_eq_zero]
 exact G.frob_fixed_iff _ _
variable (k)
lemma card_algHom_of_qpow (A:Type) [CommRing A] [Algebra k A] [Module.Finite k A]
  (h : ∀ a:A,a^Nat.card k=a):
  Nat.card (A →ₐ[k] k)=Module.finrank k A:=by
 refine le_antisymm (card_algHom_le_finrank k A k) ?_
 let ev:A →ₗ[k] ((A →ₐ[k] k) → k):=LinearMap.pi fun f => f.toLinearMap
 suffices Function.Injective ev by
  simpa using LinearMap.finrank_le_finrank_of_injective this
 rw [injective_iff_map_eq_zero]
 intro x hx
 have all (f:A →ₐ[k] k):f x=0:=congrFun hx f
 by_contra hn
 obtain ⟨n,he⟩ : ∃ n,Nat.card k=n+1+1:=
  ⟨Nat.card k-2,(Nat.sub_add_cancel (Finite.one_lt_card (α:=k))).symm⟩
 let b:=1-x^(n+1)
 have annih:b*x=0:=by
  unfold b
  rw [sub_mul,one_mul, ← pow_succ, ← he,h,sub_self]
 obtain ⟨I,hI,hle⟩:=Ideal.exists_le_maximal (Ideal.span {b})
  (fun he => hn ((Ideal.span_singleton_eq_top.mp he).mul_right_eq_zero.mp annih))
 let:=Ideal.Quotient.field I
 let f:=Ideal.Quotient.mkₐ k I
 have hfb:f b=0:=Ideal.Quotient.eq_zero_iff_mem.mpr
  (hle (Ideal.subset_span rfl))
 have surj:Function.Surjective (algebraMap k (A ⧸ I)):=by
  intro y
  obtain ⟨a,rfl:f a=y⟩:=Ideal.Quotient.mkₐ_surjective k I y
  apply qfrob_fixed_mem_range
  rw [qfrob_apply, ← map_pow,h]
 let e:=AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ I)) ⟨(algebraMap k (A ⧸ I)).injective,surj⟩
 have hx0:f x=0:=e.symm.injective <| (all (e.symm.toAlgHom.comp f)).trans (map_zero _).symm
 simp [b,hx0] at hfb
variable {k}
lemma Sch.frob_pullFun (X:Sch k) (v:X.Func):
  X.frob.pullFun v=v^Nat.card k:=by
 apply Sch.func_ext
 intros
 rw [Sch.eval_pullFun,Sch.frob_app,X.eval_map_apply,qfrob_apply,map_pow]
lemma Sch.card_of_frob_id (X:Sch k) [X.Aff] [Module.Finite k X.Func] (h:X.frob=𝟙 X):
  Module.finrank k X.Func=Nat.card (X.pts k):=by
 rw [Nat.card_congr (X.ptsEquiv k)]
 symm
 apply card_algHom_of_qpow
 intro a
 rw [← X.frob_pullFun,h,X.pullFun_id]
namespace GS
variable (G:GS k)
def lang:G ⟶ G:=G.frob-𝟙 G
lemma lang_naturality {G H:GS k} (u:G ⟶ H):
  G.lang ≫ u=u ≫ H.lang:=by
 simp [lang,frob_naturality,Preadditive.sub_comp,Preadditive.comp_sub]
lemma frob_ker_lang:(ker G.lang).frob=𝟙 _:=by
 apply sub_eq_zero.mp
 change (ker G.lang).lang=0
 rw [← cancel_mono (kerι G.lang),lang_naturality,kerι_comp]
 simp
lemma frob_base_fixed (x:G.pts k):
  G.frob.onPts k x=x:=
 (G.frob_fixed_iff _ x).mpr ⟨x,G.map_id x⟩
lemma finrank_ker_lang [(ker G.lang).Aff] [Module.Finite k (ker G.lang).Func]:
  Module.finrank k (ker G.lang).Func=Nat.card (G.pts k):=by
 let e:G.pts k ≃ (ker G.lang).pts k:=
  { toFun:=fun x => ⟨x,sub_eq_zero.mpr (G.frob_base_fixed x)⟩
    invFun:=Subtype.val
    left_inv:=fun _ => rfl
    right_inv:=fun _ => rfl }
 rw [Nat.card_congr e]
 apply (ker G.lang).space.card_of_frob_id
 exact congrArg NatHom.space G.frob_ker_lang
end GS
end BSD.Common
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P1
namespace Interpolation
open Filter Topology Metric Set Complex
private lemma compact_boundary (a b c d:ℝ):IsCompact (rectBoundary a b c d):=
 (isCompact_uIcc.reProdIm ((finite_singleton _).insert _).isCompact).union
  (((finite_singleton _).insert _).isCompact.reProdIm isCompact_uIcc)
open MeasureTheory in
private lemma analyticAt_rect {F:ℂ → ℂ → ℂ}
  {z:ℂ} {a b c d K:ℝ} {S:Set ℂ} (hab:a≤b) (hcd:c≤d) (hz:S∈𝓝 z)
  (ha : ∀ w∈rectBoundary a b c d,AnalyticOnNhd ℂ (F · w) S)
  (hc : ∀ u∈S,ContinuousOn (F u) (rectBoundary a b c d))
  (hb : ∀ u∈S, ∀ w∈rectBoundary a b c d, ‖F u w‖ ≤ K):
  AnalyticAt ℂ (fun u => rectIntegral a b c d (F u)) z:=by
 have aux {p:ℝ → ℂ} {i j:ℝ} (h:i≤j) (hp:Continuous p)
   (hm:MapsTo p (uIcc i j) (rectBoundary a b c d)):
   AnalyticAt ℂ (fun u => ∫ x in i..j,F u (p x)) z:=by
  have hmem : ∀ᵐ x ∂(volume.restrict (Ioc i j)),p x∈rectBoundary a b c d:=by
   filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
   exact hm (Icc_subset_uIcc (Ioc_subset_Icc_self hx))
  simp only [intervalIntegral.integral_of_le h]
  refine HolomorphicIntegralAt.analyticAt
   ⟨S,hz,fun u hu => ?_,hmem.mono fun x hx => ha _ hx,_,integrable_const K,
    hmem.mono fun x hx u hu => hb u hu _ hx⟩
  exact (((hc _ hu).comp hp.continuousOn hm).mono
   (Ioc_subset_Icc_self.trans Icc_subset_uIcc)).aestronglyMeasurable measurableSet_Ioc
 have hor y (hy:y=c∨y=d):=aux (p:=fun x => x+I*y)
  hab (by fun_prop) (fun _ hx => mem_rectBoundary_horiz hx hy)
 have vert x (hx:x=a∨x=b):=analyticAt_const (v:=I) |>.mul
  (aux (p:=fun y => x+I*y) hcd (by fun_prop) (fun _ hy => mem_rectBoundary_vert hx hy))
 exact (((hor c (.inl rfl)).sub (hor d (.inr rfl))).add (vert b (.inr rfl))).sub (vert a (.inl rfl))
private lemma analyticAt_rect' {F:ℂ → ℂ → ℂ}
  {z:ℂ} {a b c d:ℝ} {S:Set ℂ} (hab:a≤b) (hcd:c≤d) (hz:S∈𝓝 z)
  (ha : ∀ w∈rectBoundary a b c d,AnalyticOnNhd ℂ (F · w) S)
  (hc:ContinuousOn (fun p => F p.1 p.2) (S ×ˢ rectBoundary a b c d)):
  AnalyticAt ℂ (fun u => rectIntegral a b c d (F u)) z:=by
 obtain ⟨ε,hε,hs⟩:=nhds_basis_closedBall.mem_iff.mp hz
 obtain ⟨K,hK⟩:=((isCompact_closedBall z ε).prod (compact_boundary a b c d))
  |>.exists_bound_of_continuousOn (hc.mono (Set.prod_mono hs Set.Subset.rfl))
 exact analyticAt_rect hab hcd (closedBall_mem_nhds _ hε)
  (fun w hw => (ha w hw).mono hs)
  (fun u hu => hc.comp (continuousOn_const.prodMk continuousOn_id)
   (fun _ hw => ⟨hs hu,hw⟩))
  (fun u hu w hw => hK (u,w) ⟨hu,hw⟩)
private def strip (b:ℝ):={z:ℂ | |z.re| < b}
private lemma strip_open (b:ℝ):IsOpen (strip b):=
 isOpen_lt Complex.continuous_re.abs continuous_const
private lemma strip_convex (b:ℝ):Convex ℝ (strip b):=by
 have he:strip b=Complex.reCLM ⁻¹' Set.Ioo (-b) b:=
  Set.ext (fun x => (show |x.re| < b ↔ _ from abs_lt))
 rw [he]
 exact (convex_Ioo ..).linear_preimage _
private lemma dsym (f:ℂ → ℂ) (z w:ℂ):dslope f z w=dslope f w z:=by
 by_cases h:z=w
 · rw [h]
 · rw [dslope_of_ne f h,dslope_of_ne f (Ne.symm h),slope_comm]
variable {a b D:ℝ} {m:ℝ → ℕ} {M:ℕ}
namespace Blaschke
variable (hm:LogSparse m D) (hb:0<b) {z w:ℂ}
include hm hb
private lemma ana (hz:z∈strip (b+1)):AnalyticAt ℂ (blaschke m b) z:=
 analytic hm hb.le ((show |z.re| < b+1 from hz).trans (by linarith))
private lemma ana_dslope (hz:z∈strip (b+1)) (hw:w∈strip (b+1)):
  AnalyticAt ℂ (dslope (blaschke m b) z) w:=
 ((Complex.differentiableOn_dslope ((strip_open _).mem_nhds hz)).mpr
  (fun _ hw => (ana hm hb hw).differentiableAt.differentiableWithinAt))
  |>.analyticAt ((strip_open _).mem_nhds hw)
private lemma norm_deriv (hz:z∈strip (b+1)):
  ‖deriv (blaschke m b) z‖ ≤ 1:=by
 change |z.re| < b+1 at hz
 have hs (x:ℂ) (hx:x∈closedBall z 1) : |x.re| < b+2:=by
  have:=Complex.abs_re_le_norm (x-z)
  rw [Complex.sub_re, ← dist_eq_norm] at this
  linarith [mem_closedBall.mp hx,abs_sub_abs_le_abs_sub x.re z.re]
 have ha:DifferentiableOn ℂ (blaschke m b) (closedBall z 1):=fun x hx =>
  (analytic hm hb.le (hs x hx)).differentiableAt.differentiableWithinAt
 simpa using Complex.norm_deriv_le_of_forall_mem_sphere_norm_le zero_lt_one
  (ha.diffContOnCl_ball Set.Subset.rfl)
  (fun x hx => norm_le hm hb.le (hs x (sphere_subset_closedBall hx)).le)
private lemma norm_dslope (hz:z∈strip (b+1)) (hw:w∈strip (b+1)):
  ‖dslope (blaschke m b) z w‖ ≤ 1:=by
 rcases eq_or_ne w z with rfl|h
 · rw [dslope_same]
   exact norm_deriv hm hb hz
 apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr (sub_ne_zero.mpr h))
 rw [mul_comm, ← norm_smul,sub_smul_dslope]
 exact (strip_convex _).norm_image_sub_le_of_norm_deriv_le
  (fun _ hx => (ana hm hb hx).differentiableAt) (fun _ hx => norm_deriv hm hb hx) hz hw
end Blaschke
namespace Boxes
variable (c:Boxes a b m M) (n:ℤ) {w z:ℂ}
def box:Set ℂ:=Icc (-(a/2)) (a/2) ×ℂ Icc (c.h n) (c.h (n+1))
def edge:Set ℂ:=rectBoundary (-(a/2)) (a/2) (c.h n) (c.h (n+1))
def inside:Set ℂ:=Ioo (-(a/2)) (a/2) ×ℂ Ioo (c.h n) (c.h (n+1))
include c in
private lemma lr : -(a/2)≤a/2:=by linarith [c.pos]
private lemma bt:c.h n≤c.h (n+1):=by
 have:=(c.bound (n+1)).1
 push_cast at this
 linarith [(c.bound n).2]
private lemma edge_subset:c.edge n⊆c.box n:=rectBoundary_subset c.lr (c.bt n)
lemma re_box (hw:w∈c.box n) : |w.re| ≤ a/2:=abs_le.mpr hw.1
private lemma inside_iy {y:ℝ}:iy y∈c.inside n ↔ y∈Ioo (c.h n) (c.h (n+1)):=by
 simp [inside,mem_reProdIm,half_pos c.pos]
lemma unique_inside (y:ℝ) (hy:m y≠0) : ∃! n,iy y∈c.inside n:=by
 simp_rw [inside_iy]
 exact c.unique y hy
lemma re_edge (hw:w∈c.edge n) : |w.re| ≤ a/2:=
 c.re_box n (c.edge_subset n hw)
lemma im_edge (hw:w∈c.edge n) : |w.im-n| ≤ 2:=by
 have:=(c.bound (n+1)).2
 push_cast at this
 obtain ⟨h₁,h₂⟩:=(c.edge_subset n hw).2
 exact abs_le.mpr ⟨by linarith [(c.bound n).1],by linarith⟩
include c in
lemma b_pos:0<b:=c.pos.trans_le c.le
private lemma strip_edge (hw:w∈c.edge n):w∈strip (b+1):=by
 exact (c.re_edge n hw).trans_lt (show a/2<b+1 by linarith [c.le,c.pos])
private lemma b_ne (hw:w∈c.edge n):blaschke m b w≠0:=
 norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (c.lower n w hw))
private def gauss (F:ℂ → ℂ) (z w:ℂ):=Complex.exp ((w-z)^2)*F w
private def kernel (B F:ℂ → ℂ) (z w:ℂ):=
 dslope B z w*gauss F z w/B w
private def remainder (B F:ℂ → ℂ) (z w:ℂ):=
 (w-z)⁻¹*gauss F z w/B w
private lemma kernel_id (B F:ℂ → ℂ) (h:w≠z) (hb:B w≠0):
  kernel B F z w=(w-z)⁻¹*gauss F z w-B z*remainder B F z w:=by
 rw [kernel,dslope_of_ne _ h,slope_def_field,remainder]
 have:=sub_ne_zero.mpr h
 field_simp
open scoped Real
private def circ (f:ℂ → ℂ):=
 (2 * ↑π*Complex.I)⁻¹*rectIntegral (-(a/2)) (a/2) (c.h n) (c.h (n+1)) f
def cluster (F:ℂ → ℂ) (z:ℂ):=
 c.circ n (kernel (blaschke m b) F z)
private def rem (F:ℂ → ℂ) (z:ℂ):=
 c.circ n (remainder (blaschke m b) F z)
def gaussianCost (b:ℝ):=Real.exp ((2*(b+1))^2+4)
lemma gaussianCost_pos:0<gaussianCost b:=Real.exp_pos _
variable {F:ℂ → ℂ} {L:ℝ}
variable (hm:LogSparse m D)
private lemma norm_gaussian (hz:z∈strip (b+1)) (hw:w∈c.edge n):
  ‖Complex.exp ((w-z)^2)‖ ≤
   gaussianCost b*Real.exp (-((z.im-n)^2)/2):=by
 rw [Complex.norm_exp,gaussianCost, ← Real.exp_add,Real.exp_le_exp,sq,
  Complex.mul_re,Complex.sub_re,Complex.sub_im]
 have h₁:(w.re-z.re)*(w.re-z.re)≤(2*(b+1))^2:=by
  obtain ⟨hw₁,hw₂⟩:=abs_lt.mp (show |w.re| < b+1 from c.strip_edge n hw)
  obtain ⟨hz₁,hz₂⟩:=abs_lt.mp (show |z.re| < b+1 from hz)
  rw [← sq]
  exact sq_le_sq' (by linarith) (by linarith)
 have h₂:(w.im-n)^2≤4:=by
  obtain ⟨h₁,h₂⟩:=abs_le.mp (c.im_edge n hw)
  nlinarith
 linarith [sq_nonneg ((w.im-n)+(w.im-z.im))]
include hm
private lemma norm_kernel (hz:z∈strip (b+1)) (hw:w∈c.edge n) (hL : ‖F w‖ ≤ L):
  ‖kernel (blaschke m b) F z w‖ ≤
   gaussianCost b*W n^M*L*Real.exp (-((z.im-n)^2)/2):=by
 rw [kernel,gauss,norm_div,norm_mul,norm_mul,div_eq_mul_inv]
 have hi : ‖blaschke m b w‖⁻¹≤W n^M:=
  (inv_le_comm₀ (norm_pos_iff.mpr (c.b_ne n hw)) (by positivity)).mpr (c.lower n w hw)
 have hL':=(norm_nonneg _).trans hL
 have hpos:=gaussianCost_pos (b:=b)
 exact (mul_le_mul
  (mul_le_mul (Blaschke.norm_dslope hm c.b_pos hz (c.strip_edge n hw))
   (mul_le_mul (c.norm_gaussian n hz hw) hL (by positivity) (by positivity))
   (by positivity) (by positivity)) hi (by positivity) (by positivity)).trans_eq (by ring)
def clusterCost (b:ℝ):=gaussianCost b*(2*(|b| + 2))
omit hm in
lemma clusterCost_pos:0<clusterCost b:=
 mul_pos gaussianCost_pos (by positivity)
lemma norm_cluster (hz : |z.re| ≤ b)
  (hL : ∀ w∈c.edge n, ‖F w‖ ≤ L):
  ‖c.cluster n F z‖ ≤
   clusterCost b*W n^M*L*Real.exp (-((z.im-n)^2)/2):=by
 have hz':z∈strip (b+1):=hz.trans_lt (show b<b+1 by linarith)
 have hw:(c.edge n).Nonempty:=
  ⟨_,mem_rectBoundary_horiz left_mem_uIcc (.inl rfl)⟩
 have hL':=(norm_nonneg _).trans (hL hw.choose hw.choose_spec)
 have hpos:=gaussianCost_pos (b:=b)
 rw [cluster,circ,norm_mul]
 have ht:=(c.bound (n+1)).2
 push_cast at ht
 have hp:2*(|(a/2)-(-(a/2))| + |c.h (n+1)-c.h n|)≤2*(|b| + 2):=by
  rw [abs_of_nonneg (sub_nonneg.mpr c.lr),abs_of_nonneg (sub_nonneg.mpr (c.bt n)),
   abs_of_pos c.b_pos]
  linarith [(c.bound n).1,c.le]
 refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans
  ((norm_rectIntegral_le (fun w hw => c.norm_kernel n hm hz' hw (hL w hw))).trans
   ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (by unfold clusterCost; ring)))
 rw [norm_inv,norm_mul,norm_mul,norm_I,norm_real,Real.norm_of_nonneg Real.pi_pos.le]
 norm_num only [norm_ofNat,mul_one]
 exact inv_le_one_of_one_le₀ (by linarith [Real.two_le_pi])
private lemma b_cont:ContinuousOn (blaschke m b) (c.edge n):=
 fun _ hw => (Blaschke.ana hm c.b_pos (c.strip_edge n hw)).continuousAt.continuousWithinAt
omit hm in
private lemma edge_cont (hf:AnalyticOnNhd ℂ F (c.box n)):ContinuousOn F (c.edge n):=
 hf.continuousOn.mono (c.edge_subset n)
lemma cluster_analytic (hf:AnalyticOnNhd ℂ F (c.box n)) (hz : |z.re| < b+1):
  AnalyticAt ℂ (c.cluster n F) z:=by
 have hz':z∈strip (b+1):=hz
 obtain ⟨L,hL⟩:=(compact_boundary ..).exists_bound_of_continuousOn (c.edge_cont n hf)
 unfold cluster circ
 refine analyticAt_const.mul (analyticAt_rect (K:=gaussianCost b*W n^M*L)
  c.lr (c.bt n) ((strip_open _).mem_nhds hz') ?_ ?_ ?_)
 · intro w hw z hz
   simp only [kernel,dsym _ _ w,gauss]
   exact ((Blaschke.ana_dslope hm c.b_pos (c.strip_edge n hw) hz).mul
    (((analyticAt_const.sub analyticAt_id).pow _).cexp.mul analyticAt_const))
     |>.div analyticAt_const (c.b_ne n hw)
 · intro z hz
   have hs:ContinuousOn (dslope (blaschke m b) z) (c.edge n):=
    fun _ hw => (Blaschke.ana_dslope hm c.b_pos hz
     (c.strip_edge n hw)).continuousAt.continuousWithinAt
   exact (hs.mul (((continuousOn_id.sub continuousOn_const).pow _).cexp.mul
    (c.edge_cont n hf))).div (c.b_cont n hm) (fun _ hw => c.b_ne n hw)
 · intro z hz w hw
   have hL':=(norm_nonneg _).trans (hL w hw)
   have hpos:=gaussianCost_pos (b:=b)
   exact (c.norm_kernel n hm hz hw (hL w hw)).trans (mul_le_of_le_one_right
    (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith)))
private lemma rem_analytic (hf:AnalyticOnNhd ℂ F (c.box n)) (hz:z∉c.edge n):
  AnalyticAt ℂ (c.rem n F) z:=by
 have ho:IsOpen (c.edge n)ᶜ:=(compact_boundary ..).isClosed.isOpen_compl
 have hne {z w} (hz:z∈(c.edge n)ᶜ) (hw:w∈c.edge n):w-z≠0:=
  sub_ne_zero.mpr (by rintro rfl; exact hz hw)
 unfold rem circ
 refine analyticAt_const.mul (analyticAt_rect' c.lr (c.bt n) (ho.mem_nhds hz) ?_ ?_)
 · intro w hw z hz
   exact (((analyticAt_const.sub analyticAt_id).inv (hne hz hw)).mul
    (((analyticAt_const.sub analyticAt_id).pow _).cexp.mul analyticAt_const))
     |>.div analyticAt_const (c.b_ne n hw)
 · have snd:ContinuousOn (@Prod.snd ℂ ℂ) ((c.edge n)ᶜ ×ˢ c.edge n):=continuousOn_snd
   have fst:ContinuousOn (@Prod.fst ℂ ℂ) ((c.edge n)ᶜ ×ˢ c.edge n):=continuousOn_fst
   exact (((snd.sub fst).inv₀ (fun _ h => hne h.1 h.2)).mul
    (((snd.sub fst).pow _).cexp.mul
     ((c.edge_cont n hf).comp snd (fun _ h => h.2)))).div
    ((c.b_cont n hm).comp snd (fun _ h => h.2))
    (fun _ h => c.b_ne n h.2)
private lemma split (hf:AnalyticOnNhd ℂ F (c.box n)) (hz:z∉c.edge n):
  c.cluster n F z=c.circ n (fun w => (w-z)⁻¹*gauss F z w) -
   blaschke m b z*c.rem n F z:=by
 have hne {w} (hw:w∈c.edge n):w≠z:=by rintro rfl; exact hz hw
 have h₁:ContinuousOn (fun w => (w-z)⁻¹*gauss F z w) (c.edge n):=
  ((continuousOn_id.sub continuousOn_const).inv₀ (fun _ hw => sub_ne_zero.mpr (hne hw))).mul
   (((continuousOn_id.sub continuousOn_const).pow _).cexp.mul (c.edge_cont n hf))
 have h₂:ContinuousOn (fun w => -blaschke m b z*remainder (blaschke m b) F z w)
   (c.edge n):=
  continuousOn_const.mul (h₁.div (c.b_cont n hm) (fun _ hw => c.b_ne n hw))
 unfold cluster rem circ
 have e:EqOn (kernel (blaschke m b) F z)
   (fun w => (w-z)⁻¹*gauss F z w + -blaschke m b z*remainder (blaschke m b) F z w)
   (c.edge n):=by
  intro w hw
  dsimp
  rw [kernel_id _ _ (hne hw) (c.b_ne n hw),neg_mul,sub_eq_add_neg]
 rw [rectIntegral_congr e,rectIntegral_add h₁ h₂,rectIntegral_const_mul (-_)]
 ring
omit hm in
private lemma gauss_diff (hf:AnalyticOnNhd ℂ F (c.box n)) (z:ℂ):
  DifferentiableOn ℂ (gauss F z) (c.box n):=
 ((differentiableOn_id.sub_const _).pow _).cexp.mul hf.differentiableOn
private lemma inside_eq (hf:AnalyticOnNhd ℂ F (c.box n)) (hz:z∈c.inside n):
  c.cluster n F z=F z-blaschke m b z*c.rem n F z:=by
 rw [c.split n hm hf (notMem_rectBoundary hz.1 hz.2)]
 congr 1
 have e:=rectIntegral_cauchy hz.1 hz.2 (c.gauss_diff n hf z)
 simp_rw [div_eq_inv_mul (_:ℂ)] at e
 rw [circ,e,inv_mul_cancel_left₀
  (mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero)]
 simp [gauss]
private lemma outside_eq (hf:AnalyticOnNhd ℂ F (c.box n)) (hz:z∉c.box n):
  c.cluster n F z = -(blaschke m b z*c.rem n F z):=by
 rw [c.split n hm hf (fun h => hz (c.edge_subset n h))]
 have hd:DifferentiableOn ℂ (fun w => (w-z)⁻¹*gauss F z w) (c.box n):=
  by
   have t:DifferentiableOn ℂ (fun w:ℂ => w-z) (c.box n):=differentiableOn_id.sub_const z
   have nh : ∀ w∈c.box n,w-z≠0:=fun w hw => sub_ne_zero.mpr (fun e => hz (e ▸ hw))
   exact (t.inv nh).mul (c.gauss_diff n hf z)
 rw [circ,rectIntegral_zero,mul_zero,zero_sub]
 rw [uIcc_of_le c.lr,uIcc_of_le (c.bt n)]
 exact hd
private lemma order_rem (hf:AnalyticOnNhd ℂ F (c.box n)) {y:ℝ} (hy:iy y∉c.edge n):
  m y≤analyticOrderAt (blaschke m b*(-c.rem n F)) (iy y):=by
 rw [analyticOrderAt_mul
  (Blaschke.analytic hm c.b_pos.le (by rw [iy_re,abs_zero]; linarith [c.b_pos]))
  ((c.rem_analytic n hm hf hy).neg)]
 exact le_add_right (Blaschke.order hm c.b_pos.le y).ge
lemma cluster_inside (hf:AnalyticOnNhd ℂ F (c.box n)) {y:ℝ} (hy:iy y∈c.inside n):
  m y≤analyticOrderAt (c.cluster n F-F) (iy y):=by
 have he:c.cluster n F-F =ᶠ[𝓝 (iy y)] blaschke m b*(-c.rem n F):=by
  have ho:IsOpen (c.inside n):=isOpen_Ioo.reProdIm isOpen_Ioo
  filter_upwards [ho.mem_nhds hy] with z hz
  simp only [Pi.sub_apply,Pi.mul_apply,Pi.neg_apply,c.inside_eq n hm hf hz]
  ring
 rw [analyticOrderAt_congr he]
 exact c.order_rem n hm hf (notMem_rectBoundary hy.1 hy.2)
lemma cluster_outside (hf:AnalyticOnNhd ℂ F (c.box n)) {y:ℝ} (hy:iy y∉c.inside n):
  m y≤analyticOrderAt (c.cluster n F) (iy y):=by
 by_cases h:m y=0
 · simp [h]
 have hne:iy y∉c.edge n:=fun h' => c.b_ne n h' (Blaschke.zero hm c.b_pos.le h)
 have hd:iy y∉c.box n:=by
  intro h'
  obtain ⟨hl,hr⟩:y∈Icc (c.h n) (c.h (n+1)):=by simpa using h'.2
  have he (j:ℤ):y≠c.h j:=by rintro rfl; exact h (c.free j)
  exact hy ((c.inside_iy n).mpr ⟨hl.lt_of_ne (he _).symm,hr.lt_of_ne (he _)⟩)
 have he:c.cluster n F =ᶠ[𝓝 (iy y)] blaschke m b*(-c.rem n F):=by
  have hc:IsClosed (c.box n):=isClosed_Icc.reProdIm isClosed_Icc
  filter_upwards [hc.isOpen_compl.mem_nhds hd] with z hz
  rw [c.outside_eq n hm hf hz,Pi.mul_apply,Pi.neg_apply,mul_neg]
 rw [analyticOrderAt_congr he]
 exact c.order_rem n hm hf hne
end Boxes
end Interpolation
end CurveBSD.BSD.P1
end
section
open Filter
namespace CurveBSD
namespace BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
namespace Degree
def piece (a b:X) [Fact (a≤b)] (x:X):Icc a b:=
 ⟨a⊔b⊓x,le_sup_left,sup_le Fact.out inf_le_left⟩
variable (a b:X) [Fact (a≤b)]
omit [BoundedOrder X] [MetricSpace X] [LengthLattice X] in
@[simp] theorem piece_coe (x:Icc a b):piece a b x=x:=by
 ext
 change a⊔b⊓x.val=x.val
 rw [inf_eq_right.mpr x.property.2,sup_eq_right.mpr x.property.1]
lemma size_inf_piece (x:Icc a b) (y:X):
  size (x⊓piece a b y)=size (x.val⊓y)-size (a⊓y):=by
 change size (x.val⊓(a⊔b⊓y))-size a=_
 rw [sup_comm, ← inf_sup_assoc_of_le _ x.property.1, ← inf_assoc,inf_eq_left.mpr x.property.2]
 have h:=size_inf_add_size_sup (x.val⊓y) a
 rw [inf_comm _ a, ← inf_assoc,inf_eq_left.mpr x.property.1] at h
 linarith only [h]
lemma score_piece (x:Icc a b) (p:Tilt X):
  (p.via (piece a b)).score x=p.score x.val-p.score a:=by
 induction p with
 | nil => simp
 | cons i p ih => rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,Tilt.score_cons,
    ih,size_inf_piece]; ring
variable {a b}
lemma tilt_interval (D:Degree X) (p:Tilt X) (ha:D.Rat a) (hb:D.Rat b):
  (D.tilt p).interval (ha.tilt p) (hb.tilt p)=(D.interval ha hb).tilt (p.via (piece a b)):=by
 apply Degree.ext; funext x
 rw [interval_apply,tilt_apply,tilt_apply,interval_apply,score_piece,
  tilt_val D p ha,add_assoc,add_assoc, ← WithBot.coe_add, ← WithBot.coe_add]
 congr 2
 ring
lemma tilt_interval' (D:Degree X) (p:Tilt (Icc a b)) (ha:D.Rat a) (hb:D.Rat b):
  (D.tilt (p.via Subtype.val)).interval (ha.tilt _) (hb.tilt _)=(D.interval ha hb).tilt p:=by
 rw [tilt_interval,Tilt.via_via,show piece a b∘Subtype.val=id from funext (piece_coe a b),Tilt.via_id]
end Degree
variable {l:X → Z} {r:Y → Z}
namespace FrameOps
variable (F:FrameOps l r)
include F
lemma score_left (p:Tilt X) (x:X) (y:Y):
  (p.via l).score (l x⊓r y)=p.score x*size y:=by
 induction p with
 | nil => simp
 | cons i p ih =>
   rw [Tilt.via_cons,Tilt.score_cons,Tilt.score_cons,ih,
    inf_right_comm, ← F.l_inf,F.rect]; ring
lemma score (p:Tilt X) (q:Tilt Y) (x:X) (y:Y):
  Tilt.score (p.via l ++ q.via r) (l x⊓r y)=p.score x*size y+size x*q.score y:=by
 rw [Tilt.score_append,F.score_left,inf_comm,F.swap.score_left,mul_comm (q.score y)]
end FrameOps
private lemma tilt_splice (P:Degree Z) (a b c d:Tilt Z):
  (P.tilt (a++b)).tilt (c++d)=P.tilt ((a++c)++(b++d)):=by
 apply Degree.ext; funext x
 simp only [Degree.tilt_apply,Tilt.score_append,add_assoc, ← WithBot.coe_add]
 rw [add_left_comm (b.score _)]
namespace Frame
variable {D:Degree X} {E:Degree Y} {P:Degree Z} (F:Frame D E P l r)
include F
lemma tilt (p:Tilt X) (q:Tilt Y):
  Frame (D.tilt p) (E.tilt q) (P.tilt (p.via l ++ q.via r)) l r where
 toFrameOps:=F.toFrameOps
 lower_l x hx:=by
  replace hx:=(D.tilt_rat p x).mp hx
  have s:=F.toFrameOps.score p q x ⊤
  rw [F.r_top,inf_top_eq] at s
  rw [((F.l_rat hx).tilt _).le_iff,
   D.tilt_val p hx,E.tilt_val q E.rat_top,P.tilt_val _ (F.l_rat hx),s]
  linarith only [(F.l_rat hx).le_iff.mp (F.lower_l x hx)]
 lower_r y hy:=by
  replace hy:=(E.tilt_rat q y).mp hy
  have s:=F.toFrameOps.score p q ⊤ y
  rw [F.l_top,top_inf_eq] at s
  rw [((F.r_rat hy).tilt _).le_iff,
   D.tilt_val p D.rat_top,E.tilt_val q hy,P.tilt_val _ (F.r_rat hy),s]
  linarith only [(F.r_rat hy).le_iff.mp (F.lower_r y hy)]
 upper p' q' s:=by
  rw [tilt_splice, ← Tilt.via_append, ← Tilt.via_append,D.tilt_tilt,E.tilt_tilt]
  exact F.upper _ _ s
end Frame
end BSD.H.Bundles
namespace BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
namespace Degree
variable {D:Degree X} {a b:X} [Fact (a≤b)] (ha:D.Rat a) (hb:D.Rat b)
lemma le_interval_call {x:X} (h:a≤x) (k:x≤b) (hx:D.Rat x) (s:ℝ):
  (D.val x-D.val a)-s*(size x-size a)≤(D.interval ha hb).call s:=by
 let x':Icc a b:=⟨x,h,k⟩
 have w:=Degree.le_call ((D.interval_rat ha hb x').mpr hx) s
 rw [interval_val _ _ _ hx] at w
 exact w
lemma interval_call_le {s v:ℝ}
  (h : ∀ x,a≤x → x≤b → D.Rat x →
   (D.val x-D.val a)-s*(size x-size a)≤v):
  (D.interval ha hb).call s≤v:=by
 apply call_le
 intro x hx
 replace hx:=(D.interval_rat ..).mp hx
 rw [interval_val _ _ _ hx]
 exact h x x.property.1 x.property.2 hx
lemma charge {z:X} (hz:D.Rat z) (h:z≤b) (s:ℝ):
  (D.val z-D.val (z⊓a))-s*(size z-size (z⊓a))≤(D.interval ha hb).call s:=by
 have w:=le_interval_call ha hb le_sup_right
  (sup_le h Fact.out) (hz.sup ha) s
 linarith only [w,val_super hz ha,congrArg (s * ·) (size_inf_add_size_sup z a)]
def gate {α:Type*} (a b:α) (n:ℝ≥0):Tilt α:=[(a,n),(b,n)]
omit [Fact (a≤b)] in
lemma gate_score (n:ℝ≥0) (x:X):
  (gate a b n).score x=n*size (x⊓a)+n*size (x⊓b):=by
 simp [gate]
variable [Fact (⊥≤a)] [Fact (b≤⊤)] in
private lemma gate_upper (n:ℝ≥0) (s:ℝ):
  (D.tilt (gate a b n)).call (s+n) ≤
  (D.interval ha hb).call s+(D.val a-s*size a)+n*size a +
  ((D.interval D.rat_bot ha).put (s-n)+(D.interval hb D.rat_top).call (s+n)):=by
 apply call_le
 intro x hx
 replace hx:=(D.tilt_rat ..).mp hx
 have u:=charge hb D.rat_top hx le_top (s+n)
 have m:=charge ha hb (hx.inf hb) inf_le_right s
 have d:=le_interval_call D.rat_bot ha bot_le inf_le_right (hx.inf ha) (s-n)
 rw [inf_assoc,inf_eq_right.mpr (Fact.out:a≤b)] at m
 rw [val_bot,size_bot] at d
 rw [tilt_val _ _ hx,gate_score,put,interval_top,val_bot,size_Icc,size_bot]
 change _≤_+(( _-(_-(s-n)*(size a-0)))+_)
 linarith only [u,m,d]
lemma gate_lower (n:ℝ≥0) (s:ℝ):
  (D.interval ha hb).call s+(D.val a-s*size a)+n*size a ≤
  (D.tilt (gate a b n)).call (s+n):=by
 rw [← le_sub_iff_add_le, ← le_sub_iff_add_le]
 apply interval_call_le
 intro x h k hx
 have w:=le_call (hx.tilt (gate a b n)) (s+n)
 rw [tilt_val _ _ hx,gate_score,inf_eq_right.mpr h,inf_eq_left.mpr k] at w
 linarith only [w]
omit [Fact (a≤b)] in
private lemma gate_le (n:ℝ≥0) (s:ℝ):
  (D.tilt (gate a b n)).call (s+n)-n*size a≤D.call s:=by
 rw [sub_le_iff_le_add]
 apply call_le
 intro x hx
 replace hx:=(D.tilt_rat ..).mp hx
 rw [tilt_val _ _ hx,gate_score]
 linarith only [le_call hx s,
  mul_le_mul_of_nonneg_left (size_mono (inf_le_right:x⊓a≤a)) n.coe_nonneg,
  mul_le_mul_of_nonneg_left (size_mono (inf_le_left:x⊓b≤x)) n.coe_nonneg]
variable [CompleteSpace X]
lemma gate_limit (s:ℝ):
  Tendsto (fun n:ℕ ↦ (D.tilt (gate a b n)).call (s+n)-n*size a) atTop
   (𝓝 ((D.interval ha hb).call s+(D.val a-s*size a))):=by
 have:Fact (⊥≤a):=⟨bot_le⟩
 have:Fact (b≤⊤):=⟨le_top⟩
 let A:=D.interval D.rat_bot ha
 let B:=D.interval hb D.rat_top
 let v:=(D.interval ha hb).call s+(D.val a-s*size a)
 have p:Tendsto (fun n:ℕ ↦ s-n) atTop atBot:=
  tendsto_atBot_add_const_left _ s (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
 have q:Tendsto (fun n:ℕ ↦ s+n) atTop atTop:=
  tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
 have u:Tendsto (fun n:ℕ ↦ v+(A.put (s-n)+B.call (s+n))) atTop (𝓝 v):=by
  simpa using! ((A.lim_put.comp p).add (B.lim_call.comp q)).const_add v
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds u ?_ ?_
 · intro n
   simpa using le_sub_iff_add_le.mpr (gate_lower ha hb n s)
 · intro n
   have h:=gate_upper ha hb n s
   rw [NNReal.coe_natCast] at h
   unfold A B v
   linarith only [h]
open MeasureTheory
variable [CompleteSpace Y]
lemma gate_conv_limit (E:Degree Y) (s:ℝ):
  Tendsto (fun n:ℕ ↦
   (D.tilt (gate a b n)).conv E (s+n)-n*size a*size (⊤:Y)) atTop
   (𝓝 ((D.interval ha hb).conv E s +
    ((D.val a-s*size a)*size (⊤:Y)+size a*E.val ⊤))):=by
 let k (t:ℝ):=D.val a-s*size a+size a*t
 let F (n:ℕ) (t:ℝ):=(D.tilt (gate a b n)).call (s+n-t)-n*size a
 let f (t:ℝ):=(D.interval ha hb).call (s-t)+k t
 have ki:Integrable k E.law:=(integrable_const _).add (E.integrable.const_mul _)
 have eq (t:ℝ):k t=D.val a-(s-t)*size a:=by unfold k; ring
 have h:Tendsto (fun n ↦ ∫ t,F n t ∂E.law) atTop (𝓝 (∫ t,f t ∂E.law)):=by
  refine tendsto_integral_of_dominated_convergence (fun t ↦ D.call (s-t) + |k t|)
   (fun n ↦ (((D.tilt _).conv_integrable E _).sub (integrable_const _)).aestronglyMeasurable)
   ((D.conv_integrable E s).add ki.abs)
   (fun n ↦ Eventually.of_forall fun t ↦ ?_)
   (Eventually.of_forall fun t ↦ ?_)
  · have hu:=gate_le (D:=D) (a:=a) (b:=b) n (s-t)
    have hl:=gate_lower ha hb n (s-t)
    rw [NNReal.coe_natCast,show s-t+n=s+n-t from by ring] at hu hl
    unfold F
    rw [Real.norm_eq_abs,abs_le]
    constructor
    · linarith only [hl,eq t,neg_abs_le (k t),D.call_nonneg (s-t),
       (D.interval ha hb).call_nonneg (s-t)]
    · exact hu.trans (le_add_of_nonneg_right (abs_nonneg _))
  · unfold F f
    rw [eq]
    refine (gate_limit ha hb (s-t)).congr fun n ↦ ?_
    rw [show s-t+n=s+n-t from by ring]
 unfold f at h
 rw [integral_add ((D.interval ha hb).conv_integrable E _) ki] at h
 unfold k at h
 rw [integral_add (integrable_const _) (E.integrable.const_mul _),integral_const_mul,
  Degree.integral,integral_const,E.law_univ,smul_eq_mul,mul_comm (size (⊤:Y))] at h
 unfold F at h
 refine h.congr fun n ↦ ?_
 rw [integral_sub ((D.tilt _).conv_integrable E _) (integrable_const _),
  integral_const,E.law_univ,smul_eq_mul,mul_comm (size (⊤:Y))]
 rfl
end Degree
open Degree
namespace Separation
variable [CompleteSpace X] [CompleteSpace Y]
 {D:Degree X} {E:Degree Y} {P:Degree Z} {l:X → Z}
 (size_l : ∀ x,size (l x)=size x*size (⊤:Y))
 (upper : ∀ (p:Tilt X) s,(P.tilt (p.via l)).call s≤(D.tilt p).conv E s)
include size_l upper
lemma isolate {a b:X} [Fact (a≤b)] (ha:D.Rat a) (hb:D.Rat b)
  {z:Z} (hz:P.Rat z) (al:l a≤z) (bl:z≤l b) (s:ℝ):
  P.val z-s*size z≤(D.interval ha hb).conv E s +
   ((D.val a-s*size a)*size (⊤:Y)+size a*E.val ⊤):=by
 refine ge_of_tendsto' (gate_conv_limit ha hb E s) fun n ↦ ?_
 have h:=(le_call (hz.tilt ((gate a b n).via l)) (s+n)).trans (upper _ _)
 have g:(gate a b n).via l=gate (l a) (l b) n:=rfl
 rw [tilt_val _ _ hz,g,gate_score,inf_eq_right.mpr al,inf_eq_left.mpr bl,
  size_l,NNReal.coe_natCast] at h
 linarith only [h]
lemma cylinder {x:X} (hx:D.Rat x) (hl:P.Rat (l x)):
  P.val (l x)≤D.val x*size (⊤:Y)+size x*E.val ⊤:=by
 have:Fact (x≤x):=⟨le_rfl⟩
 have h:=isolate size_l upper hx hx hl le_rfl le_rfl 0
 have e s:(D.interval hx hx).call s=0:=by
  refine le_antisymm (interval_call_le hx hx ?_) ((D.interval hx hx).call_nonneg _)
  rintro y h k hy
  simp [k.antisymm h]
 simpa [conv,e] using h
end Separation
namespace Frame
variable [CompleteSpace X] [CompleteSpace Y]
 {D:Degree X} {E:Degree Y} {P:Degree Z}
 {l:X → Z} {r:Y → Z}
 (F:Frame D E P l r)
include F
omit [CompleteSpace X] [CompleteSpace Y] in
private lemma upper_l (p:Tilt X) (s:ℝ):
  (P.tilt (p.via l)).call s≤(D.tilt p).conv E s:=by
 simpa using F.upper p [] s
lemma val_l {x:X} (hx:D.Rat x):
  P.val (l x)=D.val x*size (⊤:Y)+size x*E.val ⊤:=
 (Separation.cylinder F.toFrameOps.size_l F.upper_l hx (F.l_rat hx)).antisymm
  ((F.l_rat hx).le_iff.mp (F.lower_l x hx))
lemma val_r {y:Y} (hy:E.Rat y):
  P.val (r y)=D.val ⊤*size y+size (⊤:X)*E.val y:=by
 rw [F.swap.val_l hy]
 ring
lemma left_call {a b:X} [Fact (a≤b)] [Fact (l a≤l b)]
  (ha:D.Rat a) (hb:D.Rat b) (s:ℝ):
  (P.interval (F.l_rat ha) (F.l_rat hb)).call s≤(D.interval ha hb).conv E s:=by
 refine interval_call_le _ _ fun z al bl hz ↦ ?_
 rw [F.val_l ha,F.toFrameOps.size_l]
 linarith only [Separation.isolate F.toFrameOps.size_l F.upper_l ha hb hz al bl s]
end Frame
end BSD.H.Bundles
namespace BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
open Degree
variable {D:Degree X} {E:Degree Y} {P:Degree Z}
 {l:X → Z} {r:Y → Z}
namespace FrameOps
variable (F:FrameOps l r) {a b:X} [Fact (a≤b)] [Fact (l a≤l b)]
def left (x:Icc a b):Icc (l a) (l b):=
 ⟨l x,F.l_mono x.property.1,F.l_mono x.property.2⟩
def right (_F:FrameOps l r) (a b:X) [Fact (l a≤l b)] (y:Y):Icc (l a) (l b):=
 piece (l a) (l b) (r y)
private lemma left_rect (x:Icc a b) (y:Y):
  size (F.left x⊓F.right a b y)=size x*size y:=by
 rw [right,size_inf_piece]
 change size (l x⊓r y)-_=_
 rw [F.rect,F.rect,size_Icc]
 ring
private lemma left_top:
  F.left (⊤:Icc a b)=⊤:=rfl
private lemma right_size (y:Y):
  size (F.right a b y)=size (⊤:Icc a b)*size y:=by
 rw [← F.left_rect,F.left_top,top_inf_eq]
omit [Fact (a≤b)] in
private lemma right_sup (y y':Y):
  F.right a b (y⊔y')=F.right a b y⊔F.right a b y':=by
 have e:(l b⊓r y)⊔(l b⊓r y')=l b⊓r (y⊔y'):=by
  apply eq_of_le_of_size_eq <| sup_le (inf_le_inf le_rfl (F.r_mono le_sup_left))
   (inf_le_inf le_rfl (F.r_mono le_sup_right))
  have s:=size_inf_add_size_sup (l b⊓r y) (l b⊓r y')
  rw [inf_inf_inf_comm,inf_idem, ← F.r_inf,F.rect,F.rect,F.rect] at s
  rw [F.rect]
  linarith only [s,congrArg (size b * ·) (size_inf_add_size_sup y y')]
 ext
 change l a⊔l b⊓r (y⊔y')=(l a⊔l b⊓r y)⊔(l a⊔l b⊓r y')
 rw [sup_sup_sup_comm,sup_idem,e]
lemma restrict:FrameOps (F.left (a:=a) (b:=b)) (F.right a b) where
 l_inf x x':=Subtype.ext (F.l_inf _ _)
 l_sup x x':=Subtype.ext (F.l_sup _ _)
 l_top:=F.left_top
 r_inf y y':=by
  have mono:Monotone (F.right a b):=by
   intro y y' h
   rw [← sup_eq_right, ← F.right_sup,sup_eq_right.mpr h]
  apply eq_of_le_of_size_eq (le_inf (mono inf_le_left) (mono inf_le_right))
  have h:=size_inf_add_size_sup (F.right a b y) (F.right a b y')
  rw [← F.right_sup,F.right_size,F.right_size,F.right_size] at h
  rw [F.right_size]
  linarith only [h,congrArg (size (⊤:Icc a b) * ·) (size_inf_add_size_sup y y')]
 r_sup:=F.right_sup
 r_top:=by
  ext
  change l a⊔l b⊓r ⊤=l b
  rw [F.r_top,inf_top_eq,sup_eq_right.mpr Fact.out]
 rect:=F.left_rect
omit [Fact (a≤b)] in
lemma via_piece (p:Tilt (Icc a b)) (q:Tilt Y):
  Tilt.via ((p.via Subtype.val).via l ++ q.via r) (piece (l a) (l b))
   = p.via F.left ++ q.via (F.right a b):=by
 rw [Tilt.via_append,Tilt.via_via,Tilt.via_via,Tilt.via_via]
 have:(piece (l a) (l b)∘l)∘Subtype.val=F.left:=by
  funext x; exact piece_coe _ _ (F.left x)
 rw [this]; rfl
end FrameOps
namespace Frame
variable [CompleteSpace X] [CompleteSpace Y]
 (F:Frame D E P l r)
 {a b:X} [Fact (a≤b)] [Fact (l a≤l b)] (ha:D.Rat a) (hb:D.Rat b)
omit [CompleteSpace X] [CompleteSpace Y] [Fact (a≤b)] in
private lemma right_rat {y:Y} (hy:E.Rat y):
  (P.interval (F.l_rat ha) (F.l_rat hb)).Rat (F.right a b y):=
 (P.interval_rat ..).mpr <| (F.l_rat ha).sup ((F.l_rat hb).inf (F.r_rat hy))
private lemma restrict_upper (p:Tilt (Icc a b)) (q:Tilt Y) (s:ℝ):
  ((P.interval (F.l_rat ha) (F.l_rat hb)).tilt
   (p.via F.left ++ q.via (F.right a b))).call s ≤
   ((D.interval ha hb).tilt p).conv (E.tilt q) s:=by
 rw [← F.via_piece, ← P.tilt_interval, ← D.tilt_interval']
 exact (F.tilt (p.via Subtype.val) q).left_call _ _ _
include F ha hb
omit [Fact (l a≤l b)] in
private lemma right_upper {y:Y} (hy:E.Rat y):
  P.val (l a⊔(l b⊓r y))-P.val (l a) ≤
  (D.val b-D.val a)*size y+(size b-size a)*E.val y:=by
 have:Fact (l a≤l b):=⟨F.l_mono Fact.out⟩
 have h:
   (P.interval (F.l_rat ha) (F.l_rat hb)).val (F.right a b y) ≤
   E.val y*size (⊤:Icc a b)+size y*(D.interval ha hb).val ⊤:=by
  refine Separation.cylinder F.toFrameOps.restrict.swap.size_l ?_ hy (F.right_rat ha hb hy)
  intro q s
  rw [Degree.conv_comm]
  simpa using F.restrict_upper ha hb [] q s
 rw [interval_top,interval_val _ _ _ ((P.interval_rat ..).mp (F.right_rat ha hb hy))] at h
 rw [add_comm,mul_comm _ (E.val y),mul_comm _ (size y)]
 exact h
omit ha hb
lemma val_rect {x:X} {y:Y} (hx:D.Rat x) (hy:E.Rat y):
  P.val (l x⊓r y)=D.val x*size y+size x*E.val y:=by
 have:Fact (⊥≤x):=⟨bot_le⟩
 have:Fact (x≤⊤):=⟨le_top⟩
 have h:=F.right_upper D.rat_bot hx hy
 have k:=F.right_upper hx D.rat_top hy
 rw [F.l_bot,bot_sup_eq,val_bot,val_bot,size_bot] at h
 rw [F.l_top,top_inf_eq] at k
 linarith only [h,k,val_super (F.l_rat hx) (F.r_rat hy),F.val_r hy]
include ha hb
omit [Fact (l a≤l b)] in
lemma right_eq {y:Y} (hy:E.Rat y):
  P.val (l a⊔(l b⊓r y))-P.val (l a) =
  (D.val b-D.val a)*size y+(size b-size a)*E.val y:=by
 refine le_antisymm (F.right_upper ha hb hy) ?_
 have h:=val_super (F.l_rat ha) ((F.l_rat hb).inf (F.r_rat hy))
 rw [← inf_assoc,inf_eq_left.mpr (F.l_mono (Fact.out:a≤b)),
  F.val_rect ha hy,F.val_rect hb hy] at h
 linarith only [h]
lemma restrict:
  Frame (D.interval ha hb) E (P.interval (F.l_rat ha) (F.l_rat hb))
   F.left (F.right a b) where
 toFrameOps:=F.toFrameOps.restrict
 lower_l x hx:=by
  replace hx:=(D.interval_rat ..).mp hx
  rw [interval_val _ _ _ hx,interval_apply,size_Icc]
  change _≤P (l x) + ↑(-P.val (l a))
  rw [← (F.l_rat hx).coe, ← WithBot.coe_add,WithBot.coe_le_coe,
   F.val_l hx,F.val_l ha]
  exact le_of_eq (by ring)
 lower_r y hy:=by
  rw [(F.right_rat ha hb hy).le_iff,
   interval_val _ _ _ ((P.interval_rat ..).mp (F.right_rat ha hb hy)),interval_top]
  exact (F.right_eq ha hb hy).ge
 upper:=F.restrict_upper ha hb
end Frame
end BSD.H.Bundles
namespace BSD.H.Bundles
open BSD.SharedCat Filter Topology Set
open scoped NNReal
variable {X:Type*} [Lattice X] [BoundedOrder X] [MetricSpace X] [LengthLattice X]
 {Y:Type*} [Lattice Y] [BoundedOrder Y] [MetricSpace Y] [LengthLattice Y]
 {Z:Type*} [Lattice Z] [BoundedOrder Z] [MetricSpace Z] [LengthLattice Z]
open Degree MeasureTheory
namespace Frame
variable [CompleteSpace X] [CompleteSpace Y]
 {D:Degree X} {E:Degree Y} {P:Degree Z}
 {l:X → Z} {r:Y → Z} (F:Frame D E P l r)
private def window (_F:Frame D E P l r) (s t:ℝ):=
 {z | P.Rat z∧l (D.level t)⊓r (E.level (s-t))≤z∧z≤l (D.level t)}
private def budget (s t:ℝ):=
 sSup ((fun z ↦ P.val z-s*size z) '' F.window s t)
private lemma rect_mem (s t:ℝ):
  l (D.level t)⊓r (E.level (s-t))∈F.window s t:=
 ⟨(F.l_rat (D.rat_level _)).inf (F.r_rat (E.rat_level _)),le_rfl,inf_le_left⟩
omit [CompleteSpace X] [CompleteSpace Y] in
private lemma budget_ge {s t:ℝ} {z:Z} (hz:z∈F.window s t):
  P.val z-s*size z≤F.budget s t:=
 le_csSup ⟨P.call s,by rintro _ ⟨z',h,rfl⟩; exact le_call h.1 s⟩ ⟨z,hz,rfl⟩
private lemma budget_le {s t u:ℝ}
  (h : ∀ z∈F.window s t,P.val z-s*size z≤u):
  F.budget s t≤u:=
 csSup_le ⟨_,_,F.rect_mem s t,rfl⟩ (by rintro _ ⟨z,hz,rfl⟩; exact h z hz)
private lemma budget_nonneg (s t:ℝ):0≤F.budget s t:=by
 apply le_trans _ (F.budget_ge (F.rect_mem s t))
 rw [F.val_rect (D.rat_level _) (E.rat_level _),F.rect]
 have a:=((D.call_nonneg t).trans_eq (D.wins_level t).2.symm)
 have b:=((E.call_nonneg (s-t)).trans_eq (E.wins_level (s-t)).2.symm)
 linarith only [mul_nonneg a (size_nonneg (E.level (s-t))),
  mul_nonneg (size_nonneg (D.level t)) b]
private lemma budget_diff (s:ℝ) {x y:ℝ} (h:x≤y):
  F.budget s y+(size (D.level x)-size (D.level y))*E.call (s-x)≤F.budget s x:=by
 rw [← le_sub_iff_add_le]
 refine F.budget_le fun z hz ↦ ?_
 let W:=l (D.level x)⊓r (E.level (s-x))
 have hw:W∈F.window s x:=F.rect_mem s x
 have k:=F.l_mono (D.level_anti h)
 have k':=F.r_mono (E.level_anti (sub_le_sub_left h s))
 have m:z⊔W∈F.window s x:=
  ⟨hz.1.sup hw.1,le_sup_right,sup_le (hz.2.2.trans k) hw.2.2⟩
 have e:z⊓W=l (D.level y)⊓r (E.level (s-x)):=
  le_antisymm (inf_le_inf hz.2.2 inf_le_right)
   (le_inf ((inf_le_inf le_rfl k').trans hz.2.1) (inf_le_inf k le_rfl))
 have d:=val_super hz.1 hw.1
 rw [e,F.val_rect (D.rat_level _) (E.rat_level _)] at d
 unfold W at d
 rw [F.val_rect (D.rat_level _) (E.rat_level _)] at d
 have t:=size_inf_add_size_sup z W
 rw [e,F.rect] at t
 unfold W at t; rw [F.rect] at t
 have g:=(le_call (D.rat_level y) x).trans_eq (D.wins_level x).2.symm
 rw [← (E.wins_level (s-x)).2]
 unfold W at m
 linarith only [F.budget_ge m,d,congrArg (s * ·) t,
  mul_le_mul_of_nonneg_right g (size_nonneg (E.level (s-x)))]
include F
private lemma compact (s:ℝ) {a b:ℝ} (h:a≤b):
  ∫ t in Ici a \ Ici b,E.call (s-t) ∂D.law≤P.call s:=by
 let f:=F.budget s
 let g (t:ℝ) := ∫ z in Ici t,E.call (s-z) ∂D.law
 let d (t:ℝ) := -(size (D.level t)*size (⊤:Y))
 have u:=E.conv_integrable D s
 have e {x y:ℝ} (k:x≤y):
   (∫ t in Ici x \ Ici y,E.call (s-t) ∂D.law)=g x-g y:=
  setIntegral_sdiff measurableSet_Ici u.integrableOn (Ici_subset_Ici.mpr k)
 rw [e h]
 suffices f b-f a≤g b-g a by
  have l:f a≤P.call s:=F.budget_le fun _ hz ↦ le_call hz.1 s
  have m:0≤f b:=F.budget_nonneg s b
  linarith only [l,m,this]
 apply P2.incr_le_incr f g d h
 intro x y _ k _
 have i:g x-g y≤(size (D.level x)-size (D.level y))*E.call (s-y):=by
  rw [← e k.le, ← law_Ici, ← law_Ici,
   ← measureReal_sdiff (Ici_subset_Ici.mpr k.le) measurableSet_Ici,
   ← smul_eq_mul, ← setIntegral_const]
  exact setIntegral_mono_on u.integrableOn (integrable_const _).integrableOn
   (measurableSet_Ici.diff measurableSet_Ici) fun t ht ↦
   E.call_anti (sub_le_sub_left (not_le.mp ht.2).le s)
 have j:=mul_le_mul_of_nonneg_left (E.call_sub_le (sub_le_sub_left k.le s))
  (sub_nonneg.mpr (size_mono (D.level_anti k.le)))
 unfold f d
 linarith only [i,j,F.budget_diff s k.le]
lemma call_eq (s:ℝ):P.call s=D.conv E s:=by
 refine le_antisymm (F.call_le s) ?_
 rw [conv_comm]
 let B (t:ℝ):=Ici (-t) \ Ici t
 have h : ⋃ t,B t=univ:=by
  ext x; rw [mem_iUnion,iff_true_intro (mem_univ x),iff_true]
  use |x| + 1
  constructor
  · change -(|x|+1)≤x; linarith [neg_abs_le x]
  · change ¬ |x| + 1≤x; linarith [le_abs_self x]
 have m:Monotone B:=fun _ _ k ↦
  sdiff_subset_sdiff (Ici_subset_Ici.mpr (neg_le_neg k)) (Ici_subset_Ici.mpr k)
 have t:=tendsto_setIntegral_of_monotone (fun _ ↦ measurableSet_Ici.diff measurableSet_Ici)
  m (E.conv_integrable D s).integrableOn
 rw [h,setIntegral_univ] at t
 apply le_of_tendsto t
 filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht
 exact F.compact s ((neg_nonpos.mpr ht).trans ht)
lemma law_eq [CompleteSpace Z]:P.law=D.law∗E.law:=
 P.law_eq (D.law_conv_integrable E) fun _ ↦ by rw [F.call_eq,law_conv]
end Frame
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
namespace BSD.H.Bundles
open SharedCat
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  (D:Decoration R) (F:R ⥤ G)
def sumCut {X Y:R} (a:Subobject (F.obj X)) (b:Subobject (F.obj Y)):
  Subobject (F.obj (X ⊞ Y)):=
 a.push (F.map biprod.inl)⊔b.push (F.map biprod.inr)
def graphCut {X Y:R} (f:F.obj X ⟶ F.obj Y):Subobject (F.obj (X ⊞ Y)):=
 imageSubobject (F.map biprod.inl+f ≫ F.map biprod.inr)
structure Scheme [F.Additive] where
 degree {X:R} (x:D.Mark X):Degree (Subobject (F.obj X))
 sum {X Y:R} (x:D.Mark X) (y:D.Mark Y) (a b):
  degree (D.add x y) (sumCut F a b)=degree x a+degree y b
 invariant {X Y:R} {x:D.Mark X} {y:D.Mark Y} {i:X ≅ Y}:
  D.Structural x y i → ∀ a,degree y (a.push (F.map i.hom))=degree x a
variable [MonoidalCategory G] [F.LaxMonoidal]
open Functor.LaxMonoidal
def leftCut {X:R} (Y:R) (a:Subobject (F.obj X)):
  Subobject (F.obj (X ⊗ Y)):=
 imageSubobject (a.arrow ▷ F.obj Y ≫ μ F X Y)
def rightCut (X:R) {Y:R} (b:Subobject (F.obj Y)):
  Subobject (F.obj (X ⊗ Y)):=
 imageSubobject (F.obj X ◁ b.arrow ≫ μ F X Y)
end BSD.H.Bundles
end CurveBSD
end
section
universe u
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Filter Topology
namespace BSD.H.Bundles
open SharedCat
structure Degree.CostLe {L:Type*} [Lattice L] [BoundedOrder L] [MetricSpace L]
  [LengthLattice L] (d e:Degree L) (c:ℝ):Prop where
 rat (a:L):d.Rat a ↔ e.Rat a
 bound {a b:L} (le:a≤b) (ha:d.Rat a) (hb:d.Rat b):
  |(d.val b-d.val a)-(e.val b-e.val a)| ≤ c*(size b-size a)
variable {R G:Type u}
  [SmallCategory R] [Preadditive R] [HasBinaryBiproducts R]
  [MonoidalCategory R] [SymmetricCategory R] [MonoidalPreadditive R]
  [SmallCategory G] [Abelian G] [Length G]
  {D:Decoration R} {F:R ⥤ G} [F.Additive]
  (s:Scheme D F)
noncomputable local instance projection2501L38p1:BsdAux.TypeOf (@preservesBinaryBiproduct_of_preservesBiproduct) := @preservesBinaryBiproduct_of_preservesBiproduct
variable [MonoidalCategory G] [F.LaxMonoidal]
structure Ready where
 mul_left {H X Y} (h:D.Mark H) {x:D.Mark X} {y:D.Mark Y} {i:X ≅ Y}:
  D.Structural x y i → D.Structural (D.mul h x) (D.mul h y) (whiskerLeftIso H i)
 distrib_left {H X Y} (h:D.Mark H) (x:D.Mark X) (y:D.Mark Y):
  D.Structural (D.mul h (D.add x y)) (D.add (D.mul h x) (D.mul h y))
   ((tensorLeft H).mapBiprod X Y)
 base (X:R):D.Mark X
 base_top (X:R):s.degree (base X) ⊤=0
 base_nonpos (X:R) (a):s.degree (base X) a≤0
 rat_iff {X} (x y:D.Mark X) (a):(s.degree x).Rat a ↔ (s.degree y).Rat a
 graph {X Y} (f:X ⟶ Y):
  (s.degree (base _)).Rat (graphCut F (F.map f))
 rect {X Y} (x:D.Mark X) (y:D.Mark Y) {a b} (ha:(s.degree x).Rat a)
   (hb:(s.degree y).Rat b):
  s.degree (D.mul x y) (leftCut F Y a⊓rightCut F X b) =
   ↑((s.degree x).val a*size b+size a*(s.degree y).val b)
 join {X Y} (x:D.Mark X) (y:D.Mark Y) {a b} (ha:(s.degree x).Rat a)
   (hb:(s.degree y).Rat b):
  s.degree (D.mul x y) (leftCut F Y a⊓rightCut F X b) +
  s.degree (D.mul x y) (leftCut F Y a⊔rightCut F X b) =
   s.degree (D.mul x y) (leftCut F Y a)+s.degree (D.mul x y) (rightCut F X b)
 stable {X} (x:D.Mark X) (Y:R) (p:Tilt (Subobject (F.obj X))) (v:ℝ):
  ((s.degree (D.mul x (base Y))).tilt (p.via (leftCut F Y))).call v ≤
   ((s.degree x).tilt p).call v*len (F.obj Y)
 variation {X} (x y:D.Mark X) : ∃ c,0≤c ∧ ∀ H (h:D.Mark H),
  (s.degree (D.mul h x)).CostLe (s.degree (D.mul h y)) c
end BSD.H.Bundles
end CurveBSD
end
end
section
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory CategoryTheory Limits BSD.SharedCat
universe t v u w
namespace BSD.H2.Pred
noncomputable section
variable {L:Type u} [Category.{v} L] [Preadditive L]
 {X:L → Type w} [∀ A,PartialOrder (X A)]
 (P:Pred X)
structure Chart {C:Type*} [Category C] [Abelian C] (F:L ⥤ C) where
 sub {A}:X A ≃o Subobject (F.obj A)
 carry_iff {A B} {x:X A} {f:A ⟶ B} {y:X B}:
  P.carry x f y ↔ (sub x).push (F.map f) ≤ sub y
structure Model (l : ∀ {A},X A → ℝ) where
 C:Type t
 [cat:SmallCategory C]
 [ab:Abelian C]
 [length:Length C]
 F:L ⥤ C
 [additive:F.Additive]
 chart:P.Chart F
 size_sub {A} (x:X A):size (chart.sub x)=l x
 generates (Y:C):
  ∃ (A:L) (Z:C) (i:Z ⟶ F.obj A) (p:Z ⟶ Y),Mono i∧Epi p
noncomputable instance projection2280L54p1:BsdAux.TypeOf (@Model.cat) := @Model.cat
noncomputable instance projection2280L54p2:BsdAux.TypeOf (@Model.ab) := @Model.ab
noncomputable instance projection2280L54p3:BsdAux.TypeOf (@Model.length) := @Model.length
noncomputable instance projection2280L54p4:BsdAux.TypeOf (@Model.additive) := @Model.additive
variable [∀ A,BoundedOrder (X A)]
structure Ranked (l : ∀ {A},X A → ℝ):Prop extends P.Bounded where
 strictMono {A}:StrictMono (l (A:=A))
 len_bot (A):l (⊥:X A)=0
 sorts {A B} (x:X A) (f:A ⟶ B) (y:X B):
  ∃ k i,P.Sorts x f y k i∧l k+l i=l x+l y
end
end BSD.H2.Pred
end CurveBSD
end
noncomputable section
namespace CurveBSD.BSD.P2.Tape
open H
variable {A:Arith} [Shifts A]
class Good (T:Tape A):Prop extends T.Base where
 periods : ∃ r, ∀ w>0,Period r Set.univ w (cutTests _) (T.cut w)
variable (T:Tape A) [T.Good]
def rates:Option Level → ℝ:=Classical.choose (Good.periods (T:=T))
lemma period {w:ℝ} (hw:0<w):
  Period T.rates Set.univ w (cutTests _) (T.cut w):=
 (Good.periods (T:=T)).choose_spec _ hw
private lemma allowed (t:Tint):t.Allowed Set.univ:=by cases t <;> trivial
lemma cost_bound (B:FreqBox) (t:Tint) {w} (hw:B.μ≤w):
  -cutDeg (T.cut w (B.pole t))≤B.bound t T.rates w:=
 ((T.period (B.μ_pos.trans_le hw)).cost B t hw (allowed t)).2
end CurveBSD.BSD.P2.Tape
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory CategoryTheory Limits MonoidalCategory
namespace BSD.H.Bundles.Joint
open H2 Classical
structure Slot (C:Type) where
 has:Prop
 obj:PLift has → C
namespace Slot
variable {C:Type}
lemma ext {X Y:Slot C} (h:X.has ↔ Y.has)
  (k : ∀ a b,X.obj a=Y.obj b):X=Y:=by
 cases X
 cases Y
 cases propext h
 exact congrArg _ (funext fun _ => k ..)
instance:Zero (Slot C):=⟨⟨False,fun a => False.elim a.down⟩⟩
def put (A:C):Slot C:=⟨True,fun _ => A⟩
@[simp] lemma not_zero : ¬ (0:Slot C).has:=id
@[simp] lemma has_put (A:C):(put A).has:=trivial
def cases {motive:Slot C → Sort*} (X:Slot C) (zero:motive 0)
  (put : ∀ A,motive (put A)):motive X:=by
 by_cases h:X.has
 · have:X=Slot.put (X.obj ⟨h⟩):=ext (by simp [h]) (by intros; rfl)
   rw [this]; exact put _
 · have:X=0:=ext (by simp [h]) (fun a => (h a.down).elim)
   rw [this]; exact zero
variable [SmallCategory C] [Preadditive C] {X Y Z:Slot C}
instance:SmallCategory (Slot C) where
 Hom X Y := ∀ a b,X.obj a ⟶ Y.obj b
 id X a b:=𝟙 (X.obj ⟨a.down⟩)
 comp {X Y Z} f g a c:=if b:Y.has then f a ⟨b⟩ ≫ g ⟨b⟩ c else 0
 id_comp f:=by funext a b; simp [a.down]
 comp_id f:=by funext a b; simp [b.down]
 assoc {W X Y Z} f g h:=by
  funext a b; by_cases x:X.has <;> by_cases y:Y.has <;> simp [x,y]
lemma comp_def (f:X ⟶ Y) (g:Y ⟶ Z) (a c):
  (f ≫ g) a c=if b:Y.has then f a ⟨b⟩ ≫ g ⟨b⟩ c else 0:=rfl
instance:Preadditive (Slot C) :=
 { homGroup X Y:=Pi.addCommGroup
 , add_comp X Y Z f g h:=by
    funext a b
    change _=(f ≫ h) a b+(g ≫ h) a b
    rw [comp_def,comp_def,comp_def]
    split
    · exact Preadditive.add_comp ..
    · exact (zero_add _).symm
 , comp_add X Y Z f g h:=by
    funext a b
    change _=(f ≫ g) a b+(f ≫ h) a b
    rw [comp_def,comp_def,comp_def]
    split
    · exact Preadditive.comp_add ..
    · exact (zero_add _).symm }
lemma comp_has (f:X ⟶ Y) (g:Y ⟶ Z) (a b c):
  (f ≫ g) a c=f a b ≫ g b c:=dite_eq_left b.down
lemma hom_ext {f g:X ⟶ Y} (h : ∀ a b,f a b=g a b):f=g:=
 funext fun a => funext (h a)
variable {A B T:C}
def incl (C:Type) [SmallCategory C] [Preadditive C]:C ⥤ Slot C where
 obj:=put
 map f _ _:=f
 map_comp _ _:=hom_ext (by intros; symm; exact comp_has _ _ _ ⟨trivial⟩ _)
instance:(incl C).Additive where map_add:=by intros; rfl
lemma empty (h : ¬ X.has):IsZero X:=
 (IsZero.iff_id_eq_zero _).mpr (hom_ext fun a => (h a.down).elim)
variable (n : ∀ A:C,𝟙 A≠0) in
include n in
lemma has_mono (f:X ⟶ Y) [Mono f] (x:X.has):Y.has:=by
 by_contra y
 exact n _ (congrArg (fun g:X ⟶ X => g ⟨x⟩ ⟨x⟩)
  ((IsZero.iff_id_eq_zero _).mp (IsZero.of_mono f (empty y))))
def collapse (s:SumFrame X Y Z) (h : ¬ Y.has):X ≅ Z:=
 ⟨s.inl,s.fst,s.inl_fst,s.fst_inl (empty h)⟩
def iso (e:X ≅ Y) (a b):X.obj a ≅ Y.obj b where
 hom:=e.hom a b
 inv:=e.inv b a
 hom_inv_id:=by rw [← comp_has,Iso.hom_inv_id]; rfl
 inv_hom_id:=by rw [← comp_has,Iso.inv_hom_id]; rfl
def frame (s:SumFrame X Y Z) (a b c):
  SumFrame (X.obj a) (Y.obj b) (Z.obj c) where
 fst:=s.fst c a
 snd:=s.snd c b
 inl:=s.inl a c
 inr:=s.inr b c
 inl_fst:=by rw [← comp_has,s.inl_fst]; rfl
 inl_snd:=by rw [← comp_has,s.inl_snd]; rfl
 inr_fst:=by rw [← comp_has,s.inr_fst]; rfl
 inr_snd:=by rw [← comp_has,s.inr_snd]; rfl
 total:=by
  rw [← comp_has, ← comp_has]
  exact congrArg (fun f:Z ⟶ Z => f c c) s.total
omit [SmallCategory C] [Preadditive C] in
abbrev data (V:C → Type) (X:Slot C) := ∀ a,V (X.obj a)
variable {V:C → Type} [∀ A,PartialOrder (V A)] (P:Pred V)
def pred:Pred (data V) where
 carry x f y := ∀ a b,P.carry (x a) (f a b) (y b)
 carry_id {X x y}:=
  ⟨fun h a => P.carry_id.mp (h a a),fun h => by
   rintro ⟨a⟩ ⟨_⟩
   exact P.carry_id.mpr (h ⟨a⟩)⟩
 comp h k a b:=by
  rw [comp_def]; split
  · exact P.comp (h ..) (k ..)
  · exact P.zero ..
 zero _ _ _ _:=P.zero ..
 add h k _ _:=P.add (h ..) (k ..)
 neg h _ _:=P.neg (h ..)
lemma trans_iff {e:X ≅ Y} {x:data V X} {y} (a b):
  (pred P).Trans x e y ↔ P.Trans (x a) (iso e a b) (y b):=by
 cases a; cases b
 exact ⟨fun h => ⟨h.hom _ _,h.inv _ _⟩,fun h =>
  ⟨fun ⟨_⟩ ⟨_⟩ => h.hom,fun ⟨_⟩ ⟨_⟩ => h.inv⟩⟩
lemma split_iff {s:SumFrame X Y Z} {x:data V X} {y z} (a b c):
  (pred P).Split s x y z ↔ P.Split (frame s a b c) (x a) (y b) (z c):=by
 cases a; cases b; cases c
 exact ⟨fun h => ⟨h.fst _ _,h.snd _ _,h.inl _ _,h.inr _ _⟩,
  fun h => ⟨fun ⟨_⟩ ⟨_⟩ => h.fst,fun ⟨_⟩ ⟨_⟩ => h.snd,
   fun ⟨_⟩ ⟨_⟩ => h.inl,fun ⟨_⟩ ⟨_⟩ => h.inr⟩⟩
lemma split_collapsed {s:SumFrame X Y Z} {x:data V X} {y z} (h : ¬ Y.has):
  (pred P).Split s x y z ↔ (pred P).Trans x (collapse s h) z:=
 ⟨fun k => ⟨k.inl,k.fst⟩,fun k =>
  ⟨k.inv,fun _ b => (h b.down).elim,k.hom,fun b => (h b.down).elim⟩⟩
variable (n : ∀ A:C,𝟙 A≠0)
include n in
lemma flexible (p:P.Flexible):(pred P).Flexible:=by
 have tr {X Y} (e:X ≅ Y) (x:data V X) : ∃ y,(pred P).Trans x e y:=by
  by_cases b:Y.has
  · have a:=has_mono n e.inv b
    obtain ⟨y,h⟩:=p.trans (iso e ⟨a⟩ ⟨b⟩) (x ⟨a⟩)
    exact ⟨fun ⟨_⟩ => y,(trans_iff P ⟨a⟩ ⟨b⟩).mpr h⟩
  · exact ⟨fun d => (b d.down).elim,
     fun _ d => (b d.down).elim,fun d => (b d.down).elim⟩
 refine ⟨tr, ?_⟩
 intro X Y Z s x y
 by_cases a:X.has
 · by_cases b:Y.has
   · have c:=has_mono n s.inl a
     obtain ⟨z,h⟩:=p.split (frame s ⟨a⟩ ⟨b⟩ ⟨c⟩) (x _) (y _)
     exact ⟨fun ⟨_⟩ => z,(split_iff P ⟨a⟩ ⟨b⟩ ⟨c⟩).mpr h⟩
   · obtain ⟨_,h⟩:=tr (collapse s b) x
     exact ⟨_,(split_collapsed P b).mpr h⟩
 · obtain ⟨_,h⟩:=tr (collapse s.swap a) y
   exact ⟨_,((split_collapsed P a).mpr h).swap⟩
include n in
lemma clear (p:P.Flexible) (s:SumFrame X Y Z) (h : ¬ X.has ∨ ¬ Y.has):
  (pred P).Clear s:=by
 intro z
 rcases h with h|h
 · obtain ⟨_,k⟩:=(flexible P n p).trans (collapse s.swap h).symm z
   exact ⟨fun d => (h d.down).elim,_,((split_collapsed P h).mpr k.symm).swap⟩
 · obtain ⟨_,k⟩:=(flexible P n p).trans (collapse s h).symm z
   exact ⟨_,fun d => (h d.down).elim,(split_collapsed P h).mpr k.symm⟩
lemma sorts_of_has {x:data V X} {y:data V Y} {f:X ⟶ Y} {k i} (a b)
  (h:P.Sorts (x a) (f a b) (y b) (k a) (i b)):
  (pred P).Sorts x f y k i:=by
 cases a; cases b
 rename_i a b
 constructor
 · intro _ _ _
   constructor
   · intro hc
     constructor
     · rintro c ⟨_⟩
       exact (h.ker.mp (hc c _)).1
     · rintro c ⟨_⟩
       rw [comp_has _ _ _ ⟨a⟩]
       exact (h.ker.mp (hc c _)).2
   · rintro ⟨u,v⟩ c ⟨_⟩
     exact h.ker.mpr ⟨u c _,by rw [← comp_has]; exact v c _⟩
 · intro _ _ _
   constructor
   · intro hc
     constructor
     · rintro ⟨_⟩ c
       exact (h.im.mp (hc _ c)).1
     · rintro ⟨_⟩ c
       rw [comp_has _ _ _ ⟨b⟩]
       exact (h.im.mp (hc _ c)).2
   · rintro ⟨u,v⟩ ⟨_⟩ c
     exact h.im.mpr ⟨u _ c,by rw [← comp_has]; exact v _ c⟩
omit [SmallCategory C] [Preadditive C] [∀ A,PartialOrder (V A)] in
def mass (l : ∀ {A},V A → ℝ) {X} (x:data V X):ℝ:=
 if a:X.has then l (x ⟨a⟩) else 0
lemma ranked [∀ A,BoundedOrder (V A)] {l : ∀ {A},V A → ℝ} (h:P.Ranked l):
  (pred P).Ranked (mass l) where
 bot _ _ _ _:=h.bot ..
 top _ _ _ _:=h.top ..
 strictMono {X} x y lt:=by
  rw [Pi.lt_def] at lt
  obtain ⟨_,⟨a⟩,k⟩:=lt
  simpa [mass,a] using h.strictMono k
 len_bot X:=by unfold mass; split; exact h.len_bot _; rfl
 sorts {X Y} x f y:=by
  by_cases hf:f=0
  · subst f; exact ⟨x,y,⟨by simp,by simp⟩,rfl⟩
  have a:X.has:=not_not.mp fun h => hf ((empty h).eq_of_src ..)
  have b:Y.has:=not_not.mp fun h => hf ((empty h).eq_of_tgt ..)
  obtain ⟨k,i,hk,e⟩:=h.sorts (x _) (f ⟨a⟩ ⟨b⟩) (y _)
  exact ⟨fun ⟨_⟩ => k,fun ⟨_⟩ => i,
   sorts_of_has P ⟨a⟩ ⟨b⟩ hk,by simpa [mass,a,b]⟩
end Slot
variable {C:Type} [SmallCategory C] [Preadditive C]
 {V W:C → Type} [∀ A,PartialOrder (V A)] [∀ A,PartialOrder (W A)]
 (P:Pred V) (Q:Pred W)
structure Weight (R:Type) [AddCommMonoid R] where
 w {A}:V A → W A → R
 trans {A B:C} {x x' y y'} {e:A ≅ B}:
  P.Trans x e x' → Q.Trans y e y' → w x' y'=w x y
 split {A B T:C} {x x' x'' y y' y''} {s:SumFrame A B T}:
  P.Split s x x' x'' → Q.Split s y y' y'' → w x'' y''=w x y+w x' y'
variable {P Q} {R:Type} [AddCommMonoid R]
namespace Slot
def pay (d:Weight P Q R) {X} (x:data V X) (y:data W X):R:=
 if a:X.has then d.w (x ⟨a⟩) (y ⟨a⟩) else 0
variable (n : ∀ A:C,𝟙 A≠0)
include n
lemma pay_trans (d:Weight P Q R) {X Y} {x x' y y'} {e:X ≅ Y}
  (h:(pred P).Trans x e x') (k:(pred Q).Trans y e y'):
  pay d x' y'=pay d x y:=by
 by_cases a:X.has
 · have b:=has_mono n e.hom a
   simpa only [pay,dite_eq_left a,dite_eq_left b] using
    d.trans ((trans_iff P ⟨a⟩ ⟨b⟩).mp h) ((trans_iff ..).mp k)
 · have b : ¬ Y.has:=mt (has_mono n e.inv) a
   simp [pay,a,b]
def weight (d:Weight P Q R):Weight (pred P) (pred Q) R where
 w:=pay d
 trans:=pay_trans n d
 split {X Y Z} _ _ _ _ _ _ {s} h k:=by
  by_cases a:X.has
  · by_cases b:Y.has
    · have c:=has_mono n s.inl a
      simpa only [pay,dite_eq_left a,dite_eq_left b,dite_eq_left c] using
       d.split ((split_iff P ⟨a⟩ ⟨b⟩ ⟨c⟩).mp h) ((split_iff ..).mp k)
    · rw [pay_trans n d ((split_collapsed P b).mp h) ((split_collapsed Q b).mp k)]
      simp [pay,b]
  · rw [pay_trans n d ((split_collapsed P a).mp h.swap) ((split_collapsed Q a).mp k.swap)]
    simp [pay,a]
end Slot
end BSD.H.Bundles.Joint
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.H
open Filter Row
open scoped NumberField Topology
namespace Row.Mat
variable {I S:Type} [CommRing S] {A B C D:Shape I}
def Retracts (g:Mat A B S) := ∃ f:Mat B A S,(BSD.H.Row.Mat.mm f g)=1
lemma Retracts.mm {f:Mat A B S} {g:Mat B C S} (hf:Retracts f) (hg:Retracts g):
  Retracts ((BSD.H.Row.Mat.mm f g)):=by
 obtain ⟨r,hr⟩:=hf
 obtain ⟨s,hs⟩:=hg
 refine ⟨(BSD.H.Row.Mat.mm s r), ?_⟩
 rw [mm_assoc, ← mm_assoc r,hr,one_mm,hs]
lemma Retracts.kron {f:Mat A B S} {g:Mat C D S} (hf:Retracts f) (hg:Retracts g):
  Retracts ((BSD.H.Row.Mat.kron f g)):=by
 obtain ⟨r,hr⟩:=hf
 obtain ⟨s,hs⟩:=hg
 exact ⟨(BSD.H.Row.Mat.kron r s),by rw [kron_mm,hr,hs,kron_one]⟩
lemma Retracts.reindex (e:Reindex A B):Retracts (e.mat S):=
 ⟨_,e.sx⟩
lemma Retracts.card_le [Nontrivial S] {g:Mat A B S} (hg:Retracts g) (i):
  B.card i≤A.card i:=by
 classical
 obtain ⟨f,h⟩:=hg
 have e:f i*g i=1:=congrFun h i
 have l:Function.LeftInverse (f i).mulVecLin (g i).mulVecLin:=by
  intro x
  rw [← LinearMap.comp_apply, ← Matrix.mulVecLin_mul,e,Matrix.mulVecLin_one]; rfl
 simpa [Shape.card] using LinearMap.finrank_le_finrank_of_injective l.injective
def blank (g:Mat A B S):Mat A (Shape.const Unit*B) S:=
 fun i => Matrix.of fun r c => g i r c.2
omit [CommRing S] in
@[simp] lemma blank_apply (g:Mat A B S) (i r c):
  g.blank i r c=g i r c.2:=rfl
lemma Retracts.blank {g:Mat A B S} (h:Retracts g):Retracts g.blank:=by
 rw [show g.blank=(BSD.H.Row.Mat.mm g ((Reindex.unitL B).mat _)) by
  apply Mat.ext; intro j a b; rw [mm_apply,Reindex.mm_mat_apply]; rfl]
 exact h.mm (.reindex _)
end Row.Mat
variable (F:Type) [Field F] [NumberField F] [Places F]
structure CapBlock (U J:ℝ) (Λ:Type) [Fintype Λ] (R:Shape Temp) where
 C:Shape Temp
 [nonempty (t):Nonempty (C t)]
 g:Mat R (Shape.const Λ*C) (𝓞 F)
 p : ∀ t,C t → ℝ
 z:ℝ
 split:g.Retracts
 gauge:GCap U J g p z
noncomputable instance projection2401L88p1:BsdAux.TypeOf (@CapBlock.nonempty) := @CapBlock.nonempty
namespace CapBlock
variable {F} {U J:ℝ} {Λ Λ':Type} [Fintype Λ] [Fintype Λ']
variable {R R' C:Shape Temp}
variable (A:CapBlock F U J Λ R) (B:CapBlock F U J Λ' R')
def cheap (U J:ℝ) [∀ t,Nonempty (C t)]
  (g:Mat R (Shape.const Λ*C) (𝓞 F)) (p : ∀ t,C t → ℝ)
  (hs:g.Retracts) (hb : ∃ K, ∀ t r i (σ:IPlace F),σ.abs (g t r i)≤K):
  CapBlock F U J Λ R where
 C:=C
 g:=g
 p:=p
 z:=0
 split:=hs
 gauge:=GCap.cheap _ _ _ hb
def blank [∀ t,Nonempty (C t)] {g:Mat R C (𝓞 F)} {p : ∀ t,C t → ℝ} {z}
  (hs:g.Retracts) (h:GCap U J g.blank p z):
  CapBlock F U J Unit R where
 C:=C
 g:=g.blank
 p:=p
 z:=z
 split:=hs.blank
 gauge:=h
def wire (F:Type) [Field F] [NumberField F] [Places F] (U J:ℝ)
  (e:Reindex (Shape.const Λ) R):CapBlock F U J Λ R:=
 cheap (C:=1) U J (((Reindex.unitR _).trans e).mat _) 0 (.reindex _) (by
  refine ⟨1,fun t r i σ => ?_⟩
  rw [Reindex.mat_apply]
  split <;> simp)
def post (f:Mat R' R (𝓞 F)) (hs:f.Retracts)
  (hb : ∃ K, ∀ t s (σ:IPlace F), ∑ r,σ.abs (f t s r)≤K):
  CapBlock F U J Λ R' where
 C:=A.C
 g:=(BSD.H.Row.Mat.mm f A.g)
 p:=A.p
 z:=A.z
 split:=hs.mm A.split
 gauge:=A.gauge.post hb
def shuffle:Reindex (Shape.const (Λ×Λ')*(A.C*B.C))
  ((Shape.const Λ*A.C)*(Shape.const Λ'*B.C)):=
 fun _ => Equiv.prodProdProdComm ..
def tensor:CapBlock F U J (Λ×Λ') (R*R') where
 C:=A.C*B.C
 nonempty t:=inferInstanceAs (Nonempty (A.C t×B.C t))
 g:=(BSD.H.Row.Mat.mm (BSD.H.Row.Mat.kron A.g B.g) ((A.shuffle B).mat _))
 p t i:=A.p t i.1+B.p t i.2
 z:=A.z+B.z
 split:=(A.split.kron B.split).mm (.reindex _)
 gauge:=A.gauge.tensor B.gauge (by
  intro t r a i
  rw [Mat.mm_apply,Reindex.mm_mat_apply]
  rfl)
lemma tensor_g (t) (r:R t×R' t) (a:Λ×Λ') (i:A.C t×B.C t):
  (A.tensor B).g t r (a,i)=A.g t r.1 (a.1,i.1)*B.g t r.2 (a.2,i.2):=by
 unfold tensor
 dsimp only
 rw [Mat.mm_apply,Reindex.mm_mat_apply]
 rfl
variable (m : ∀ t,R t → ℝ)
def device (t:Temp):Table.Device F Λ where
 Col:=A.C t
 Row:=R t
 value a i r:=A.g t r (a,i)
 integral _ _ _ v:=by exact FPlace.abs_le_one v _
 split:=by
  classical
  obtain ⟨f,h⟩:=A.split
  intro a i
  have e (a' i'):=congrFun (congrFun (congrFun h t) (a,i)) (a',i')
  refine ⟨fun r => f t (a,i) r,fun _ v => FPlace.abs_le_one v _, ?_, ?_⟩
  · simpa [Matrix.mul_apply] using congrArg (fun x:𝓞 F => (x:F)) (e a i)
  · intro a' i' h
    have he:=e a' i'
    simp only [Mat.one_apply,Matrix.one_apply] at he
    split_ifs at he with e
    · exact (h (Prod.mk.inj e.symm)).elim
    · simpa [Matrix.mul_apply] using congrArg (fun x:𝓞 F => (x:F)) he
 p i:=U*J^3*A.p t i
 m:=m t
variable [Nonempty Λ]
lemma small
  (hR:Tendsto (fun t:Temp => Real.log (R.card t)/t) uTemp (𝓝 0)):
  Tendsto (fun t => (A.device m t).size/t) uTemp (𝓝 0):=by
 have pos (t):(1:ℝ)≤A.C.card t:=by
  exact_mod_cast Fintype.card_pos (α:=A.C t)
 have hC:Tendsto (fun t:Temp => Real.log (A.C.card t)/t) uTemp (𝓝 0):=by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hR
   (fun t => div_nonneg (Real.log_nonneg (pos t)) (by positivity)) ?_
  intro t
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (pos t))
  norm_cast
  refine (A.split.card_le t).trans' ?_
  rw [Shape.card_mul]
  exact Nat.le_mul_of_pos_left _ (Fintype.card_pos (α:=Λ))
 change Tendsto (fun t:Temp => (Real.log (A.C.card t)+Real.log (R.card t))/t) _ _
 simp_rw [add_div]
 simpa using hC.add hR
def table
  (hU:0<U) (hJ:0<J)
  {side:Base} (hs : ‖side‖ = U*J^4)
  (hR:Tendsto (fun t:Temp => Real.log (R.card t)/t) uTemp (𝓝 0))
  (hb : ∃ B, ∀ᶠ t in (uTemp:Filter Temp), ∀ r, |m t r| ≤ B)
  {Δ:ℝ} (hm : ∀ᶠ t in (uTemp:Filter Temp), ∀ r r',m t r-m t r'≤Δ):
  Table F Λ where
 side:=side
 pos:=by rw [hs]; positivity
 data:=A.device m
 bounded:=hb
 small:=A.small _ hR
 charge:=A.z+Δ/J^2
 certified ε he:=by
  obtain ⟨K,h⟩:=A.gauge _ he
  refine ⟨K,?_⟩
  filter_upwards [h,hm] with t ht hm
  rw [hs,add_right_comm]
  exact Gauge.test (A.device m t) (by positivity) (by positivity) ht hm
end CapBlock
end CurveBSD.BSD.H
end
section
open Filter
namespace CurveBSD.BSD.P2
open Filter Topology Count
namespace Factorial
instance:Inhabited Factorial:=⟨⟨Ultrafilter.of atTop,Ultrafilter.of_le _⟩⟩
abbrev f (u:Factorial):Filter ℕ:=u.u.toFilter
lemma tendsto_factorial (u:Factorial):Tendsto Nat.factorial u.f atTop:=
 (tendsto_atTop_mono Nat.self_le_factorial tendsto_id).mono_left u.toFilter_le
lemma tendsto_factorial_real (u:Factorial):
  Tendsto (fun n => (n.factorial:ℝ)) u.f atTop:=
 tendsto_natCast_atTop_atTop.comp u.tendsto_factorial
def normalizer (c:ℝ):ℝ:=if 0<c then c else 1
lemma normalizer_pos (c:ℝ):0<normalizer c:=by
 unfold normalizer
 split <;> positivity
def scale (u:Factorial) (r:ℕ) (c:ℝ):Scale where
 u:=u.u
 k:=Nat.factorial
 s n:=(n.factorial:ℝ)^(r+1)*normalizer c
 k_pos:=Nat.factorial_pos
 k_top:=tendsto_factorial _
 s_pos n:=mul_pos (pow_pos (by exact_mod_cast Nat.factorial_pos n) _) (normalizer_pos _)
 s_top:=((tendsto_pow_atTop (by omega:r+1≠0)).comp
  u.tendsto_factorial_real).atTop_mul_const' (normalizer_pos _)
 slow:=by
  have h:=((Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
   u.tendsto_factorial_real).const_mul ((r+1:ℕ):ℝ)).add
   ((tendsto_const_nhds (x:=Real.log (normalizer c))).div_atTop u.tendsto_factorial_real)
  rw [mul_zero,add_zero] at h
  apply h.congr
  intro n
  rw [Real.log_mul _ (normalizer_pos _).ne',Real.log_pow,add_div,mul_div_assoc]
  · rfl
  · exact pow_ne_zero _ (by exact_mod_cast (Nat.factorial_pos n).ne')
lemma scale_s (u:Factorial) (r:ℕ) {c:ℝ} (h:0<c) (n:ℕ):
  (u.scale r c).s n=(n.factorial:ℝ)^(r+1)*c:=by
 simp [scale,normalizer,h]
lemma eventually_nat {q:ℚ} (h:0≤q):
  ∀ᶠ n:ℕ in atTop, ∃ m:ℕ,(m:ℚ)=q*n.factorial:=by
 filter_upwards [eventually_ge_atTop q.den] with n hn
 obtain ⟨m,hm⟩:=Nat.dvd_factorial q.den_pos hn
 refine ⟨q.num.toNat*m, ?_⟩
 rw [hm,Nat.cast_mul,Nat.cast_mul, ← mul_assoc,Rat.mul_den_eq_num]
 congr 1
 exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr h)
lemma eventually_floor {q:ℚ} (h:0≤q):
  ∀ᶠ n:ℕ in atTop,(⌊q*n.factorial⌋₊ : ℚ)=q*n.factorial:=by
 filter_upwards [eventually_nat h] with n hn
 obtain ⟨m,hm⟩:=hn
 rw [← hm,Nat.floor_natCast]
end CurveBSD.BSD.P2.Factorial
end
end
namespace CurveBSD
noncomputable section
namespace BSD.P2.Iris
open PowerSeries Real
variable (v:AbsPlace)
structure Best (l:ℝ) (f:PowerSeries Qbar) (h:ℝ) (i:ℕ):Prop where
 bound (n:ℕ):v.abs (coeff n f)≤exp (n*l-h)
 strict (n : ℕ) : n < i → v.abs (coeff n f) < exp (n*l-h)
 eq:v.abs (coeff i f)=exp (i*l-h)
variable {v} (hv : ¬ v.IsArch)
include hv
lemma bound_sum {ι:Type*} (S:Finset ι) {f:ι → Qbar} {r:ℝ} (hr:0≤r)
  (h : ∀ i∈S,v.abs (f i)≤r):v.abs (∑ i∈S,f i)≤r:=
 Finset.sum_induction f (fun x => v.abs x≤r) (fun _ _ hx hy => (AbsPlace.nonarch hv ..).trans (max_le hx hy))
  (by simpa) h
lemma lt_sum {ι:Type*} (S:Finset ι) {f:ι → Qbar} {r:ℝ} (hr:0<r)
  (h : ∀ i∈S,v.abs (f i)<r):v.abs (∑ i∈S,f i)<r:=
 Finset.sum_induction f (fun x => v.abs x<r) (fun _ _ hx hy =>
  (AbsPlace.nonarch hv ..).trans_lt (max_lt hx hy)) (by simpa) h
variable {l:ℝ} {f g:PowerSeries Qbar} {h k:ℝ} {i j:ℕ}
omit hv in
private lemma exp_pair (a b n:ℕ) (e:a+b=n):
  exp (a*l-h)*exp (b*l-k)=exp (n*l-(h+k)):=by
 rw [← exp_add,← e,Nat.cast_add]
 ring_nf
lemma Best.mul (F:Best v l f h i) (G:Best v l g k j):
  Best v l (f*g) (h+k) (i+j):=by
 have strict (n) (hn : n ≤ i+j) (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal n)
   (ne:p≠(i,j)):v.abs (coeff p.1 f*coeff p.2 g)<exp (n*l-(h+k)):=by
  rw [Finset.mem_antidiagonal] at hp
  rw [map_mul,← exp_pair _ _ _ hp]
  rw [Ne,Prod.ext_iff] at ne
  rcases show p.1 < i ∨ p.2 < j by omega with e | e
  · exact mul_lt_mul_of_nonneg_of_pos (F.strict _ e) (G.bound _) (v.abs.nonneg _) (exp_pos _)
  · exact mul_lt_mul' (F.bound _) (G.strict _ e) (v.abs.nonneg _) (exp_pos _)
 constructor
 · intro n
   rw [coeff_mul]
   apply bound_sum hv _ (exp_pos _).le
   intro p hp
   rw [map_mul,← exp_pair _ _ _ (Finset.mem_antidiagonal.mp hp)]
   exact mul_le_mul (F.bound _) (G.bound _) (v.abs.nonneg _) (exp_pos _).le
 · intro n hn
   rw [coeff_mul]
   refine lt_sum hv _ (exp_pos _) fun p hp => strict n hn.le p hp ?_
   rintro rfl
   exact hn.ne (Finset.mem_antidiagonal.mp hp).symm
 · have e:(i,j)∈Finset.antidiagonal (i+j):=Finset.mem_antidiagonal.mpr rfl
   rw [coeff_mul,← Finset.sum_erase_add _ _ e,
    (AbsPlace.nonarch hv).add_eq_right_of_lt v.abs.map_neg]
   · rw [map_mul,F.eq,G.eq,exp_pair _ _ _ rfl]
   · rw [map_mul,F.eq,G.eq,exp_pair _ _ _ rfl]
     exact lt_sum hv _ (exp_pos _) fun p hp =>
      strict _ le_rfl p (Finset.mem_erase.mp hp).2 (Finset.mem_erase.mp hp).1
omit hv
structure Air (v:AbsPlace) (f:PowerSeries Qbar):Prop where
 bound (n:ℕ):v.abs (coeff n f)≤1
 zero:v.abs (constantCoeff f)=1
lemma Air.best (F:Air v f) (hl:0≤l):Best v l f 0 0 where
 bound n:=(F.bound n).trans (one_le_exp_iff.mpr (by rw [sub_zero]; positivity))
 strict:=by simp
 eq:=by simp [F.zero]
lemma Air.one:Air v 1 where
 bound n:=by by_cases h:n=0 <;> simp [coeff_one,h]
 zero:=by simp
lemma Air.ne (F:Air v f):constantCoeff f≠0:=by
 intro e
 simpa [e] using F.zero
include hv
lemma Air.mul (F:Air v f) (G:Air v g):Air v (f*g) where
 bound n:=by simpa using ((F.best le_rfl).mul hv (G.best le_rfl)).bound n
 zero:=by rw [map_mul,map_mul,F.zero,G.zero,mul_one]
lemma Air.inv (F:Air v f):Air v (f⁻¹) where
 zero:=by rw [constantCoeff_inv,map_inv₀,F.zero,inv_one]
 bound n:=by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [coeff_inv]
    split
    · rw [map_inv₀,F.zero,inv_one]
    rw [map_mul,AbsoluteValue.map_neg,map_inv₀,F.zero,inv_one,one_mul]
    apply bound_sum hv _ zero_le_one
    intro p _
    split
    · rw [map_mul]
      exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (F.bound _)) (ih _ ‹_›)
    · simp
omit hv
lemma Best.smul (F:Best v l f h i) {a:Qbar} (ha:a≠0):
  Best v l (a•f) (h-log (v.abs a)) i:=by
 have e (n:ℕ):exp (n*l-(h-log (v.abs a)))=v.abs a*exp (n*l-h):=by
  rw [sub_sub_eq_add_sub,add_sub_right_comm,exp_add,exp_log (v.abs.pos ha),mul_comm]
 constructor
 · intro n
   rw [map_smul,smul_eq_mul,map_mul,e]
   exact mul_le_mul_of_nonneg_left (F.bound n) (v.abs.nonneg _)
 · intro n hn
   rw [map_smul,smul_eq_mul,map_mul,e]
   exact mul_lt_mul_of_pos_left (F.strict n hn) (v.abs.pos ha)
 · rw [map_smul,smul_eq_mul,map_mul,e,F.eq]
lemma best_linear {t:Qbar} (hh:max (v.abs t) (exp (-l))=exp (-h)):
  Best v l (X-C t) h (if v.abs t<exp (-l) then 1 else 0):=by
 have u:v.abs t≤exp (-h):=hh ▸ le_max_left ..
 have e:1≤exp (l-h):=
  one_le_exp_iff.mpr (sub_nonneg.mpr
   (neg_le_neg_iff.mp (exp_le_exp.mp (hh ▸ le_max_right ..))))
 constructor
 · rintro (_ | _ | n)
   · simpa
   · simpa using e
   · simp [coeff_X,(exp_pos _).le]
 · intro n hn
   have hlt:v.abs t<exp (-l):=by split at hn; assumption; omega
   have:n=0:=by simpa [hlt] using hn
   simpa [this] using (show v.abs t<exp (-h) from
    hlt.trans_le (hh ▸ le_max_right ..))
 · split
   · rename_i lt
     rw [max_eq_right lt.le,exp_eq_exp,neg_inj] at hh
     simp [hh]
   · rename_i lt
     simpa using ((max_eq_left (not_lt.mp lt)).symm.trans hh)
end BSD.P2.Iris
end
noncomputable section
namespace BSD.P2.Pencil
open Real Iris PowerSeries
variable {P:Pencil} {v:AbsPlace} {x:P.Point} {n:ℕ} {s:P.USec}
namespace Disk
open Reduce
variable (d:P.Disk v x) (g:P.Sound v) {y:P.Point}
def loc (y:P.Point):Qbar:=P.nVal v P.very y d.T
lemma loc_self:d.loc x=0:=by
 rw [loc,← d.constant,d.expansion_T]
 simp
lemma abs_loc (hy:P.chord v x y<1):v.abs (d.loc y)=P.chord v x y:=by
 rw [← d.isometry (show P.chord v x x<1 by simp) hy,← loc,d.loc_self,
  zero_sub,AbsoluteValue.map_neg]
 rfl
def line (y:P.Point):PowerSeries Qbar:=
 if P.chord v x y<1 then X-C (d.loc y) else 1
def factors (D:P.Point →₀ ℕ):=
 D.prod fun y i => d.line y^i
@[simp] lemma factors_zero:d.factors 0=1:=by simp [factors]
lemma factors_pt (y):d.factors (pt y)=d.line y:=by
 rw [factors,pt,Finsupp.prod_single_index (by simp),pow_one]
lemma factors_add (D E:P.Point →₀ ℕ):
  d.factors (D+E)=d.factors D*d.factors E:=
 Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ => pow_add _)
lemma primitive_coeff (p:P.At n s) (w:P.WholeAt v s) (i)
  (e:v.abs (coeff i (d.expansion n s))=1):P.Primitive v n s:=by
 obtain ⟨m,t,h,_,_,eq⟩:=factor_primitive v p (by rintro rfl; simp at e)
 rw [eq,map_smul,map_smul,smul_eq_mul,map_mul] at e
 rw [eq,h.scalar_iff]
 exact le_antisymm (w m) (e.ge.trans (mul_le_of_le_one_right
  (v.abs.nonneg _) (d.integral h.pure h.wholeAt i)))
def ray (a:Qbar):P.USec:=d.T-a•d.E^P.very
lemma stamp_pow (j):
  P.At j (d.E^j)∧d.expansion j (d.E^j)=1 ∧
   ∀ y,P.chord v x y<1 → P.nVal v j y (d.E^j)=1:=by
 induction j with
 | zero =>
   rw [pow_zero]
   exact ⟨Sec.pure_one _,d.one,fun y _ => by simp [nVal_eq]⟩
 | succ j ih =>
   rw [pow_succ,d.mul,ih.2.1,d.expansion_E,one_mul]
   exact ⟨ih.1.mul d.at_E,rfl,fun y hy => by rw [nVal_mul,ih.2.2 _ hy,d.val_E _ hy,one_mul]⟩
lemma ray_expansion (a):
  d.expansion P.very (d.ray a)=X-C a:=by
 rw [ray,map_sub,d.expansion_T,map_smul,(d.stamp_pow _).2.1]
 simp [Algebra.smul_def]
lemma ray_value (a) (hy:P.chord v x y<1):
  P.nVal v P.very y (d.ray a)=d.loc y-a:=by
 rw [ray,map_sub,map_smul,(d.stamp_pow _).2.2 _ hy,smul_eq_mul,mul_one,loc]
include g in
lemma ray_primitive {a} (ha:v.abs a≤1):P.Primitive v P.very (d.ray a):=by
 apply d.primitive_coeff (d.at_T.sub ((d.stamp_pow _).1.smul _))
  (d.whole_T.sub g.nonarch ((d.whole_E.pow g.nonarch _).smul ha)) 1
 rw [← ray,ray_expansion]
 simp
private structure Ribbon (D:P.Point →₀ ℕ) (n:ℕ) (s:P.USec):Prop where
 prim:P.Primitive v n s
 incl : D ≤ s.zeros
 near (y:P.Point):P.chord v x y<1 → s.zeros y=D y
 law : ∃ u,Air v u∧d.expansion n s=d.factors D*u
lemma factors_far (D:P.Point →₀ ℕ)
  (h : ∀ y,P.chord v x y<1 → D y=0):d.factors D=1:=by
 unfold factors
 apply Finset.prod_eq_one
 intro y hy
 change d.line y^D y=1
 rw [line,ite_eq_right (fun lt => Finsupp.mem_support_iff.mp hy (h y lt)),one_pow]
lemma mem_zero (p:P.Primitive v n s) (y):
  s.zeros y≠0 ↔ P.nVal v n y s=0:=by
 rw [← Finsupp.mem_support_iff,p.pure.mem_zeros p.ne,order_ne_zero_iff,nVal_eq_zero]
include g
private lemma pad {D:P.Point →₀ ℕ} (p:P.At n s) (w:P.WholeAt v s)
  (e:v.abs (P.nVal v n x s)=1)
  (incl : P.Primitive v n s → D ≤ s.zeros) : d.Ribbon D n s := by
 have h:=g.metric.primitive_val p w x e
 have sz (y) (lt:P.chord v x y<1):s.zeros y=0:=by
  by_contra ne
  apply lt.not_ge
  simpa only [(mem_zero h y).mp ne,sub_zero,e] using g.metric.lip p w x y
 have dz (y) (lt:P.chord v x y<1):D y=0:=
  Nat.eq_zero_of_le_zero ((incl h y).trans_eq (sz y lt))
 rw [← d.constant] at e
 exact ⟨h,incl h,fun y lt => by rw [sz y lt,dz y lt],_,⟨d.integral p w,e⟩,
  by rw [d.factors_far D dz,one_mul]⟩
private lemma strand (y:P.Point) : ∃ s,d.Ribbon (pt y) P.very s:=by
 rcases (P.chord_le_one v x y).eq_or_lt with e|e
 · obtain ⟨s,p,w,z,h⟩:=g.metric.separate y x
   rw [g.metric.chord_comm,e] at h
   exact ⟨s,d.pad g p w h (fun k =>
    (pt_le_iff ..).mpr (by rwa [p.mem_zeros k.ne,order_ne_zero_iff]))⟩
 have h:=d.ray_primitive g ((d.abs_loc e).trans_le e.le)
 have one:(d.ray (d.loc y)).zeros y=1:=by
  rw [← ENat.natCast_inj,h.pure.zeros_eq h.ne,Nat.cast_one]
  exact d.simple e
 refine ⟨_,h,Finsupp.single_le_iff.mpr one.ge,?_,_,Air.one,
  by rw [ray_expansion,factors_pt,line,ite_eq_left e,mul_one]⟩
 intro z hz
 by_cases eq:y=z
 · subst z
   simpa only [pt,Finsupp.single_eq_same]
 rw [pt,Finsupp.single_eq_of_ne (Ne.symm eq)]
 by_contra ne
 rw [← Ne.eq_def,mem_zero h,ray_value _ _ hz,sub_eq_zero] at ne
 have hp:=P.chord_pos v (Ne.symm eq)
 rw [← d.isometry hz e,← loc,ne,loc,sub_self,map_zero] at hp
 exact lt_irrefl _ hp
private lemma cover (D:P.Point →₀ ℕ) (n:ℕ):
  ∃ m s,d.Ribbon D (m+n) s:=by
 induction D using divisor_induction with
 | zero =>
   obtain ⟨s,p,w,h⟩:=g.metric.pad x (0+n)
   exact ⟨0,s,d.pad g p w (by rw [h,map_one]) (fun _ => fun _ => Nat.zero_le _)⟩
 | step y D ih =>
   obtain ⟨m,t,q⟩:=ih
   obtain ⟨s,p⟩:=d.strand g y
   obtain ⟨u,U,f⟩:=p.law
   obtain ⟨w,W,k⟩:=q.law
   have z:=p.prim.pure.zeros_mul p.prim.ne q.prim.pure q.prim.ne
   refine ⟨P.very+m,s*t,?_⟩
   rw [add_assoc]
   exact ⟨g.prod p.prim q.prim,(add_le_add p.incl q.incl).trans_eq z.symm,
    fun y lt => by rw [z,Finsupp.add_apply,Finsupp.add_apply,p.near y lt,q.near y lt],
    _,U.mul g.nonarch W,
    by rw [d.mul,f,k,factors_add]; ring⟩
private lemma ratio (p:P.Primitive v n s):
  ∃ m t u,P.Primitive v m t ∧
   (∀ y,P.chord v x y<1 → (t:P.USec).zeros y=0) ∧
   Air v u∧d.expansion m t*d.expansion n s=d.factors s.zeros*u:=by
 obtain ⟨m,r,c⟩:=d.cover g s.zeros n
 obtain ⟨t,a,rfl⟩:=g.full m n _ _ p.pure c.prim.pure p.ne (fun y => by
  rw [← order_unit,← order_unit,← p.pure.zeros_eq p.ne,← c.prim.pure.zeros_eq c.prim.ne]
  exact_mod_cast c.incl y)
 obtain ⟨u,U,e⟩:=c.law
 have ne:=left_ne_zero_of_mul c.prim.ne
 refine ⟨m,t,u,?_,?_,U,(d.mul _ _ _ _).symm.trans e⟩
 · obtain ⟨_,_,q,_,_,eq⟩:=factor_primitive v a ne
   have h:=c.prim
   rw [eq,smul_mul_assoc,(g.prod q p).scalar_iff] at h
   rwa [eq,q.scalar_iff]
 · intro y lt
   simpa [a.zeros_mul ne p.pure p.ne] using c.near y lt
private lemma empty (p:P.Primitive v n s) (h : ∀ y,P.chord v x y<1 → s.zeros y=0):
  Air v (d.expansion n s):=by
 obtain ⟨m,t,u,q,_,U,e⟩:=d.ratio g p
 refine ⟨d.integral p.pure p.wholeAt,le_antisymm
  (by simpa using d.integral p.pure p.wholeAt 0) ?_⟩
 rw [factors_far _ _ h,one_mul] at e
 rw [← U.zero,← e,map_mul,map_mul]
 exact mul_le_of_le_one_left (v.abs.nonneg _) (by simpa using d.integral q.pure q.wholeAt 0)
lemma factor (p:P.Primitive v n s):
  ∃ u,Air v u∧d.expansion n s=d.factors s.zeros*u:=by
 obtain ⟨m,t,u,q,h,U,e⟩:=d.ratio g p
 have T:=d.empty g q h
 refine ⟨_,U.mul g.nonarch (T.inv g.nonarch),?_⟩
 rw [← mul_assoc,← e,mul_comm (d.expansion m t),mul_assoc,
  PowerSeries.mul_inv_cancel _ T.ne,mul_one]
end Disk
end BSD.P2.Pencil
end
end CurveBSD
noncomputable section
namespace CurveBSD.BSD.P2.Pencil
open Real
variable {P:Pencil}
def HighRoot (v:AbsPlace) (s:P.USec) (h:ℝ):=
 s≠0 → h≤P.root v s
def GaussLB (v:AbsPlace) (s:P.USec) (x:P.Point) (l h:ℝ):=
 s≠0 → h≤P.gauss v s x l
variable {v:AbsPlace} {x:P.Point} {l h:ℝ} {s:P.USec}
def nearCount (v:AbsPlace) (s:P.USec) (x:P.Point):ℕ:=
 s.zeros.sum fun y i => if P.chord v x y<1 then i else 0
variable {n:ℕ}
namespace Sound
open PowerSeries Iris Reduce
lemma endpoint (g:P.Sound v):P.Endpoint v:=by
 intro n s p x
 let d:=g.disk x
 obtain ⟨u,U,e⟩:=d.factor g p
 rw [← d.constant,e,map_mul,map_mul,U.zero,mul_one,Disk.factors,Finsupp.prod,map_prod,
  map_prod,rootProd,Finsupp.prod]
 refine Finset.prod_congr rfl fun y _ => ?_
 rw [map_pow,map_pow,g.metric.chord_comm]
 congr 1
 rcases (P.chord_le_one v x y).eq_or_lt with h | h
 · rw [Disk.line,ite_eq_right (not_lt.mpr h.ge),map_one,map_one,h]
 · simpa [Disk.line,h] using d.abs_loc h
def count (v:AbsPlace) (x:P.Point) (l:ℝ) (D:P.Point →₀ ℕ):ℕ:=
 D.sum fun y j => if P.chord v x y<exp (-l) then j else 0
private lemma cap_exp (y:P.Point):
  max (P.chord v x y) (exp (-l))=exp (-P.cap v x y l):=by
 by_cases h:x=y
 · simp [cap,h,(exp_pos _).le]
 rw [cap,chord,ite_eq_right h,ite_eq_right h,neg_inf,exp_monotone.map_max,max_comm]
private lemma best_line (d:P.Disk v x) (hl:0≤l) (y:P.Point):
  Best v l (d.line y) (P.cap v x y l)
   (if P.chord v x y<exp (-l) then 1 else 0):=by
 have cap:=cap_exp (l:=l) (v:=v) (x:=x) y
 rcases (P.chord_le_one v x y).eq_or_lt with h | h
 · have le:exp (-l)≤1:=by simpa
   rw [h,max_eq_left le,eq_comm,exp_eq_one_iff,neg_eq_zero] at cap
   rw [Disk.line,ite_eq_right (not_lt.mpr h.ge),cap,h,ite_eq_right le.not_gt]
   exact Air.one.best hl
 · rw [Disk.line,ite_eq_left h,← d.abs_loc h]
   exact best_linear (by rwa [d.abs_loc h])
private lemma best_factors (g:P.Sound v) (d:P.Disk v x) (hl:0≤l) (D:P.Point →₀ ℕ):
  Best v l (d.factors D) (D.sum fun y n => n*P.cap v x y l) (count v x l D):=by
 induction D using divisor_induction with
 | zero =>
   rw [Disk.factors_zero,Finsupp.sum_zero_index,count,Finsupp.sum_zero_index]
   exact Air.one.best hl
 | step y D ih =>
   have z:count v x l (pt y+D) =
     (if P.chord v x y<exp (-l) then 1 else 0)+count v x l D:=by
    rw [count,Finsupp.sum_add_index' (by simp) (by intros; split <;> simp),
     pt,Finsupp.sum_single_index (by simp)]
    rfl
   rw [Disk.factors_add,Disk.factors_pt,z,Finsupp.sum_add_index'
    (by simp) (by simp [add_mul]),pt,Finsupp.sum_single_index (by simp),Nat.cast_one,one_mul]
   exact (best_line d hl y).mul g.nonarch ih
private lemma best_primitive (g:P.Sound v) (d:P.Disk v x) (hl:0≤l)
  (p:P.Primitive v n s):
  Best v l (d.expansion n s) (P.gauss v s x l) (count v x l s.zeros):=by
 obtain ⟨u,U,e⟩:=d.factor g p
 rw [gauss,p.root_eq,zero_add,e]
 simpa using (g.best_factors d hl s.zeros).mul g.nonarch (U.best hl)
lemma best (g:P.Sound v) (d:P.Disk v x) (hl:0≤l) (hs:P.At n s) (ne:s≠0):
  Best v l (d.expansion n s) (P.gauss v s x l) (count v x l s.zeros):=by
 obtain ⟨_,t,p,_,na,e⟩:=factor_primitive v hs ne
 rw [e,map_smul,P.gauss_smul v p.pure p.ne na,p.pure.zeros_smul p.ne na]
 exact (g.best_primitive d hl p).smul na
lemma value (g:P.Sound v) (d:P.Disk v x) (hs:P.At n s) (hl:0≤l):
  GaussLB v s x l h ↔
   ∀ i,v.abs (PowerSeries.coeff i (d.expansion n s))≤exp (i*l-h):=by
 constructor
 · intro lb i
   by_cases e:s=0
   · simpa [e] using (exp_pos _).le
   exact ((g.best d hl hs e).bound i).trans (exp_le_exp.mpr (sub_le_sub_left (lb e) _))
 · intro H ne
   specialize H (count v x l s.zeros)
   rwa [(g.best d hl hs ne).eq,exp_le_exp,sub_le_sub_iff_left] at H
lemma near (g:P.Sound v) (d:P.Disk v x) (hs:P.Primitive v n s):
  v.abs (PowerSeries.coeff (nearCount v s x) (d.expansion n s))=1 ∧
   ∀ i<nearCount v s x,v.abs (PowerSeries.coeff i (d.expansion n s))<1:=by
 have B:=g.best d (show (0:ℝ)≤0 from le_rfl) hs.pure hs.ne
 have e:count v x 0 s.zeros=nearCount v s x:=by simp [count,nearCount]
 rw [gauss_zero,hs.root_eq,e] at B
 constructor
 · simpa using B.eq
 · simpa using B.strict
end Sound
open scoped Classical
section Generic
open Polynomial
end Generic
namespace Sound
end Sound
end CurveBSD.BSD.P2.Pencil
section
open Filter
namespace CurveBSD.BSD.P2.Primary.Adapt
open Filter Matrix Real
open scoped Classical
variable {P:Pencil} {x:P.Point} {d:ℕ}
open Pencil Grid
abbrev Square (P:Pencil) (d:ℕ):=Matrix (P.HMon d) (P.HMon d) Qbar
abbrev Row (P:Pencil) (d:ℕ):=P.HMon d → Qbar
def index (i:P.HMon d):ℕ:=Fintype.equivFin _ i
lemma index_lt (i:P.HMon d):index i<Fintype.card (P.HMon d):=
 (Fintype.equivFin _ i).isLt
def van (x:P.Point) (r:ℕ) (c:Row P d):Prop:=
 ↑r≤(assemble P d c).order () x
lemma van_iff {r} {c:Row P d}:
  van x r c ↔ ∀ i<r,P.uJet x i (assemble P d c)=0:=P.le_order_iff ..
def throughRows (P:Pencil) (d:ℕ):=d*P.deg-P.jetCost
def Hit (x:P.Point) (d:ℕ) (r:ℕ):Prop:=
 ∃ c:Row P d,(assemble P d c).order () x = ↑r
def hits (x:P.Point) (d:ℕ):Finset ℕ:=
 (Finset.range (d*P.deg+1)).filter (Hit x d)
lemma Hit.le {r} (h:Hit x d r):r≤d*P.deg:=by
 obtain ⟨c,hc⟩:=h
 have ne:assemble P d c≠0:=by
  intro hh; rw [P.order_unit,hh,map_zero,PowerSeries.order_zero] at hc
  exact (ENat.natCast_lt_top _).ne hc.symm
 exact Nat.cast_le.mp (hc ▸ (pure_assemble c).order_le ne () x)
lemma mem_hits {r}:r∈hits x d ↔ Hit x d r:=by
 rw [hits,Finset.mem_filter,Finset.mem_range,Nat.lt_succ_iff]
 exact and_iff_right_iff_imp.mpr fun h ↦ h.le
lemma hit_early (h:P.IsFull) (x:P.Point) {r:ℕ} (hr:r<throughRows P d):
  Hit x d r:=by
 obtain ⟨s,hs,hj⟩:=h.interpolate d (Finsupp.single x (r+1))
  (by rw [Finsupp.sum_single_index rfl]; unfold throughRows at hr; omega)
  (fun _ i ↦ if i=r then 1 else 0)
 specialize hj x
 rw [Finsupp.single_eq_same] at hj
 refine ⟨row P d s, ?_⟩
 rw [assemble_row hs,P.order_unit,PowerSeries.order_eq_nat]
 constructor
 · change P.uJet x r s≠0; rw [hj r (by omega),ite_eq_left rfl]; exact one_ne_zero
 · intro i hi
   change P.uJet x i s=0
   simpa [hi.ne] using hj i (by omega)
lemma has_hit {c:Row P d} (hc:c≠0):
  ∃ r∈hits x d,(assemble P d c).order () x = ↑r:=by
 have ne:assemble P d c≠0:=fun h ↦ hc (by rw [← row_assemble c,h,map_zero])
 have q:=((pure_assemble c).order_le ne () x).trans_lt (ENat.natCast_lt_top _)
 have e:=(ENat.natCast_toNat q.ne).symm
 exact ⟨_,mem_hits.mpr ⟨c,e⟩,e⟩
lemma card_hits:(hits x d).card=Fintype.card (P.HMon d):=by
 rw [← Module.finrank_pi (R:=Qbar)]
 let p:=(P.uExpansion x).toLinearMap ∘ₗ assemble P d
 refine Nat.le_antisymm (FiberJets.many_orders p _ (fun i hi ↦ ?_))
  (FiberJets.bounded_orders p _ (fun c hc ↦ ?_))
 · obtain ⟨c,e⟩:=mem_hits.mp hi
   exact ⟨c,(P.order_unit ..).symm.trans e⟩
 · obtain ⟨i,hi,e⟩:=has_hit (x:=x) hc
   exact ⟨i,hi,(P.order_unit ..).symm.trans e⟩
def rung (x:P.Point) (i:P.HMon d):ℕ:=
 (hits x d).orderEmbOfFin card_hits (Fintype.equivFin _ i)
lemma rung_lt {i j : P.HMon d} : rung x i < rung x j ↔ index i < index j :=
 OrderEmbedding.lt_iff_lt _
lemma hit_rung (x:P.Point) (i:P.HMon d):Hit x d (rung x i):=
 mem_hits.mp (Finset.orderEmbOfFin_mem ..)
lemma Hit.exists_rung {r} (h:Hit x d r) : ∃ i:P.HMon d,rung x i=r:=by
 have:r∈((hits x d:Finset ℕ):Set ℕ):=mem_hits.mpr h
 rw [← Finset.range_orderEmbOfFin _ card_hits] at this
 obtain ⟨i,hi⟩:=this
 exact ⟨(Fintype.equivFin _).symm i,by rw [rung,Equiv.apply_symm_apply,hi]⟩
lemma index_le_rung (x:P.Point) (i:P.HMon d):index i≤rung x i:=by
 by_contra! lt
 let j:=(Fintype.equivFin _).symm ⟨rung x i,lt.trans (index_lt i)⟩
 have e:index j=rung x i:=by simp [j,index]
 have g : index j < index i := e.trans_lt lt
 exact (rung_lt.mpr g).not_ge (e.symm.trans_le (index_le_rung x j))
termination_by index i
lemma rung_eq (h:P.IsFull) (x:P.Point) (i:P.HMon d) (hi:index i<throughRows P d):
  rung x i=index i:=by
 refine le_antisymm ?_ (index_le_rung ..)
 by_contra! gt
 obtain ⟨j,e⟩:=(hit_early h x hi).exists_rung
 have g : index j < index i := rung_lt.mp (e.trans_lt gt)
 exact g.ne ((rung_eq h x j (g.trans hi)).symm.trans e)
termination_by index i
structure Flag (x:P.Point) (J:Square P d):Prop where
 ker (r c):van x r c ↔ ∀ i,rung x i<r → (J *ᵥ c) i=0
variable {J:Square P d}
lemma Flag.ne (hf:Flag x J):J.det≠0:=by
 intro e
 obtain ⟨c,hc,eq⟩:=exists_mulVec_eq_zero_iff.mpr e
 obtain ⟨r,_,he⟩:=has_hit (x:=x) hc
 have:=(hf.ker (r+1) c).mpr (fun i _ ↦ congrFun eq i)
 rw [van,he,Nat.cast_le] at this
 omega
lemma Flag.van_iff_rows (hf:Flag x J) (h:P.IsFull)
  {r} (hr:r≤throughRows P d) (c):
  van x r c ↔ ∀ i,index i<r → (J *ᵥ c) i=0:=by
 rw [hf.ker]
 refine forall_congr' fun i ↦ imp_congr ?_ Iff.rfl
 exact ⟨lt_of_le_of_lt (index_le_rung ..),fun hi ↦
  (rung_eq h x i (hi.trans_le hr)).trans_lt hi⟩
lemma rung_injective (x:P.Point):Function.Injective (rung x (d:=d)):=
 ((hits x d).orderEmbOfFin card_hits).injective.comp (Fintype.equivFin _).injective
lemma Flag.change (hf:Flag x J) {T} (hl:Lower (rung x) T) (hn:(T*J).det≠0):
  Flag x (T*J):=by
 rw [det_mul] at hn
 have dT:=isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hn)
 let:=((isUnit_iff_isUnit_det T).mpr dT).invertible
 have bl:T.BlockTriangular (OrderDual.toDual∘rung x):=fun i j ↦ hl i j
 have li:Lower (rung x) T⁻¹:=fun _ _ g ↦ blockTriangular_inv_of_blockTriangular bl g
 refine ⟨fun r c ↦ ?_⟩
 have aux {M:Square P d} (lm:Lower (rung x) M) (z)
   (h : ∀ i,rung x i<r → z i=0) (i) (hi:rung x i<r):
   (M *ᵥ z) i=0:=by
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  change M i j*z j=0
  rcases le_or_gt (rung x j) (rung x i) with le | gt
  · rw [h j (le.trans_lt hi),mul_zero]
  · rw [lm i j gt,zero_mul]
 rw [hf.ker, ← mulVec_mulVec]
 refine ⟨aux hl _,fun h i hi ↦ ?_⟩
 have e:=aux li _ h i hi
 rwa [mulVec_mulVec,nonsing_inv_mul _ dT,one_mulVec] at e
lemma interpolate (h:P.IsFull) {T:Type} [Fintype T]
  {x:T → P.Point} (hx:Function.Injective x)
  {J:T → Square P d} (hf : ∀ i,Flag (x i) (J i)) (r:T → ℕ)
  (hc : ∑ i,r i+P.jetCost≤d*P.deg)
  (z:T → Row P d):
  ∃ b, ∀ i j,index j<r i → (J i *ᵥ b) j=z i j:=by
 let w (i):=(J i)⁻¹ *ᵥ z i
 have hw (i):J i *ᵥ w i=z i:=by
  rw [show w i=_ from rfl,mulVec_mulVec,
   mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hf i).ne),one_mulVec]
 let D:=(Finsupp.equivFunOnFinite.symm r).embDomain ⟨x,hx⟩
 obtain ⟨s,hs,hj⟩:=h.interpolate d D (by
  unfold D
  rw [Finsupp.sum_embDomain,Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
  simpa) (Function.extend x (fun i k ↦ P.uJet (x i) k (assemble P d (w i))) 0)
 let b:=row P d s
 refine ⟨b,fun i j hij ↦ ?_⟩
 have v:van (x i) (r i) (b-w i):=by
  rw [van_iff]
  intro k hk
  rw [map_sub,map_sub,assemble_row hs,hj,hx.extend_apply,sub_self]
  change k<D ((⟨x,hx⟩:T ↪ P.Point) i)
  rw [show D=_ from rfl,Finsupp.embDomain_apply_self]
  simpa
 have hr:r i≤throughRows P d:=
  (Finset.single_le_sum (f:=r) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans
   (Nat.le_sub_of_add_le hc)
 have eq:=((hf i).van_iff_rows h hr _).mp v j hij
 simpa [mulVec_sub,hw,sub_eq_zero] using eq
end CurveBSD.BSD.P2.Primary.Adapt
end
namespace CurveBSD
section
open Finset
open scoped Classical
namespace BSD.P2.Primary
open SharedCat
variable {ι:Type}
section
variable {α:Sort*} {X:Type*} [CompleteLattice X]
 (s:α → X) (v:α → ℝ)
def openLevel (t:ℝ):X:=
 if t < 0 then ⊤ else ⨆ i, ⨆ (_ : t < min 1 (v i)), s i
lemma openLevel_one:openLevel s v 1=⊥:=by simp [openLevel]
def emit:Score X where
 level a := ⨅ b<a,openLevel s v b
 left _:=le_antisymm
  (le_iInf₂ fun _ h ↦ le_iInf₂ fun b hb ↦ iInf₂_le_of_le b (hb.trans h) le_rfl)
  (le_iInf₂ fun b h ↦
   let ⟨c,hbc,hca⟩:=exists_between h
   iInf₂_le_of_le c hca (iInf₂_le_of_le b hbc le_rfl))
 exhaustive:=top_unique <| le_iSup_of_le 0 (le_iInf₂ fun b h ↦ by simp [openLevel,h])
 separates:=bot_unique <| iInf_le_of_le 2 (iInf₂_le_of_le 1 (by norm_num) (openLevel_one s v).le)
lemma emit_nonneg:0≤emit s v:=by
 apply (Score.const_le_iff _).mpr
 exact top_unique (le_iInf₂ fun b h ↦ by simp [openLevel,h])
lemma emit_le_one:emit s v≤Score.const 1:=by
 apply (Score.le_const_iff _).mpr
 exact bot_unique <| iSup₂_le fun t h ↦ iInf₂_le_of_le 1 h (openLevel_one s v).le
lemma le_level_emit {i t} (h : t ≤ min 1 (v i)) :
  s i≤(emit s v).level t:=by
 apply le_iInf₂
 intro b hb
 rw [openLevel]
 split
 · exact le_top
 · exact le_iSup₂_of_le i (hb.trans_le h) le_rfl
lemma emit_strict {t:ℝ} (ht:0≤t):
  (emit s v).strict t = ⨆ i, ⨆ (_ : t < min 1 (v i)), s i := by
 apply le_antisymm
 · exact iSup₂_le fun b hb ↦ iInf₂_le_of_le t hb (by simp [openLevel,not_lt.mpr ht])
 · exact iSup₂_le fun i h ↦ (le_level_emit s v le_rfl).trans ((emit s v).level_le_strict h)
end
structure Ink (ι:Type) where
 Color:Type
 [colors:Fintype Color]
 [ne:Nonempty Color]
 Label:ι → Type
 [many (i:ι):Nontrivial (Label i)]
noncomputable instance projection1919L89p1:BsdAux.TypeOf (@Ink.colors) := @Ink.colors
noncomputable instance projection1919L89p2:BsdAux.TypeOf (@Ink.ne) := @Ink.ne
noncomputable instance projection1919L89p3:BsdAux.TypeOf (@Ink.many) := @Ink.many
variable {I:Ink ι}
namespace Ink
abbrev Paint (I:Ink ι) (i:ι):=I.Color → I.Label i
abbrev Labels (I:Ink ι) := ∀ i,I.Label i
def cnt (I:Ink ι):ℝ:=Fintype.card I.Color
def frac (I:Ink ι) (s:Finset I.Color):ℝ:=s.card/I.cnt
lemma cnt_pos (I:Ink ι):0<I.cnt:=Nat.cast_pos.mpr Fintype.card_pos
lemma frac_univ (I:Ink ι):I.frac univ=1:=by
 rw [frac,card_univ]
 exact div_self I.cnt_pos.ne'
end Ink
structure Layout (I:Ink ι) (X:Type*) where
 rect:I.Color → FreqBox → I.Labels → (ι → ℝ) → X
structure Blob (I:Ink ι) where
 B:FreqBox
 tint:Finset I.Color
 paint : ∀ i,I.Paint i
 k:ι → ℝ
lemma Blob.ext {I:Ink ι} {a₁ a₂:Blob I}
  (h1:a₁.B=a₂.B) (h2:a₁.tint=a₂.tint) (h3:a₁.paint=a₂.paint) (h4:a₁.k=a₂.k):a₁=a₂:=by
 cases a₁
 cases a₂
 simp only [Blob.mk.injEq]
 exact ⟨h1,h2,h3,h4⟩
abbrev Cube (y:ι → ℝ):Prop:=y∈Set.Icc (0:ι → ℝ) 1
lemma cube_one:Cube (1:ι → ℝ):=⟨fun _ ↦ zero_le_one,le_rfl⟩
namespace Blob
def labels (a:Blob I) (c:I.Color):I.Labels:=fun i ↦ a.paint i c
structure OK (W:ℝ) (a:Blob I):Prop where
 usable:a.B.μ≤W
 nn:0≤a.k
structure Piece (a:Blob I) where
 c:I.Color
 B:FreqBox
 y:ι → ℝ
 mem:c∈a.tint
 sub:B≤a.B
 cube:Cube y
def value [Fintype ι] (a:Blob I) (h:ℝ) (y:ι → ℝ):ℝ:=
 1-h/a.B.h - ∑ i,a.k i*y i
abbrev Piece.val [Fintype ι] {a:Blob I} (p:a.Piece):ℝ:=a.value p.B.h p.y
variable {W:ℝ} {a:Blob I}
lemma Piece.val_lt_one [Fintype ι] (p:a.Piece) (ha:a.OK W):p.val<1:=
 lt_of_le_of_lt (sub_le_self _ (sum_nonneg (fun i _ ↦ mul_nonneg (ha.nn i) (p.cube.1 i))))
  (sub_lt_self _ (div_pos p.B.pos a.B.pos))
lemma Piece.usable (p:a.Piece) (ha:a.OK W):p.B.μ≤W:=
 (FreqBox.μ_mono p.sub).trans ha.usable
end Blob
namespace Layout
variable {X:Type*} (g:Layout I X)
def piece {a:Blob I} (p:a.Piece):X:=
 g.rect p.c p.B (a.labels p.c) p.y
def col (c:I.Color) (B:FreqBox):X:=
 g.rect c B (fun _ ↦ Classical.ofNonempty) 1
variable [Fintype ι] [CompleteLattice X]
def simplex (a:Blob I):Score X:=emit g.piece (fun p:a.Piece ↦ p.val)
lemma simplex_nonneg (a:Blob I):0≤g.simplex a:=emit_nonneg _ _
lemma simplex_le_one (a:Blob I):g.simplex a≤Score.const 1:=emit_le_one _ _
variable {W:ℝ} {a:Blob I}
lemma simplex_strict (ha:a.OK W) {t:ℝ} (ht:0≤t):
  (g.simplex a).strict t = ⨆ p:a.Piece, ⨆ (_:t<p.val),g.piece p:=by
 rw [simplex,emit_strict _ _ ht]
 apply iSup_congr
 intro p
 rw [min_eq_right (p.val_lt_one ha).le]
lemma piece_le (ha:a.OK W) (p:a.Piece) {t:ℝ} (ht:t≤p.val):
  g.piece p≤(g.simplex a).level t:=
 le_level_emit _ _ (le_min (ht.trans (p.val_lt_one ha).le) ht)
variable [MetricSpace X] [LengthLattice X]
structure Good (W:ℝ):Prop where
 pos:0<W
 mass:0<size (⊤:X)
 rect_size (c:I.Color) {B:FreqBox} (hB:B.μ≤W) (P:I.Labels) {y} (hy:Cube y):
  size (g.rect c B P y) =
   B.μ/I.cnt*(∏ i,y i)*(size (⊤:X)/W)
 rect_le (c:I.Color) {B B':FreqBox} {P P':I.Labels} {y y':ι → ℝ}
   (hB:B≤B') (hB':B'.μ≤W)
   (hy:0≤y) (hle:y≤y') (hy':y'≤1)
   (hp : ∀ i,y' i<1 → P i=P' i):
  g.rect c B P y≤g.rect c B' P' y'
 col_comp (c:I.Color) {B:FreqBox} (hB:B.μ≤W):IsComplemented (g.col c B)
 col_indep {J:Type} (s:Finset J) (c:J → I.Color) (B:J → FreqBox)
   (hB : ∀ j∈s,(B j).μ≤W)
   (hd:(s:Set J).Pairwise (fun i j ↦ c i=c j → Disjoint (B i).band (B j).band))
   (hs : ∑ j∈s,(B j).μ/I.cnt≤W):
  size (⨆ j∈s,g.col (c j) (B j)) = ∑ j∈s,size (g.col (c j) (B j))
 axis_indep (c:I.Color) {B:FreqBox} (hB:B.μ≤W)
   (i:ι) {J:Type} (s:Finset J) (P:J → I.Labels) (y:J → ι → ℝ)
   (hy : ∀ j∈s,Cube (y j))
   (full : ∀ j∈s, ∀ i',i'≠i → y j i'=1)
   (hd:Set.InjOn (fun j ↦ P j i) s)
   (hs : ∑ j∈s,y j i≤1):
  size (⨆ j∈s,g.rect c B (P j) (y j)) =
   ∑ j∈s,size (g.rect c B (P j) (y j))
omit [MetricSpace X] [LengthLattice X] in
lemma simplex_le (ha:a.OK W) {f:Score X} (hf:0≤f)
  (h : ∀ p:a.Piece,g.piece p≤f.level p.val):g.simplex a≤f:=by
 intro t
 rw [f.left t]
 apply le_iInf₂; intro s hs
 obtain hs0|hs0:=le_total 0 s
 · refine ((g.simplex a).level_le_strict hs).trans ?_
   rw [g.simplex_strict ha hs0]
   exact iSup₂_le fun p hp ↦ (h p).trans (f.antitone hp.le)
 · apply le_trans _ (hf s)
   simp [hs0]
namespace Good
variable {g} (hg:g.Good W) (c:I.Color)
include hg
lemma rect_le_col {B B':FreqBox} (h:B≤B') (hB:B'.μ≤W) (P:I.Labels) {y} (hy:Cube y):
  g.rect c B P y≤g.col c B':=
 hg.rect_le c h hB hy.1 hy.2 le_rfl (by simp)
lemma rect_one {B:FreqBox} (hB:B.μ≤W) (P:I.Labels):
  g.rect c B P 1=g.col c B:=
 le_antisymm (hg.rect_le_col c le_rfl hB P cube_one)
  (hg.rect_le c le_rfl hB cube_one.1 le_rfl le_rfl (by simp))
lemma col_le {B B':FreqBox} (h:B≤B') (hB:B'.μ≤W):g.col c B≤g.col c B':=
 hg.rect_le_col c h hB _ cube_one
lemma col_size {B:FreqBox} (hB:B.μ≤W):
  size (g.col c B)=B.μ/I.cnt*(size (⊤:X)/W):=by
 rw [col,hg.rect_size c hB _ cube_one]; simp
lemma simplex_mono {b:Blob I} (ha:a.OK W) (hb:b.OK W)
  (ht:a.tint⊆b.tint) (hB:a.B≤b.B) (hk:b.k≤a.k)
  (hp : ∀ c∈a.tint, ∀ i,0<b.k i → a.paint i c=b.paint i c):
  g.simplex a≤g.simplex b:=by
 apply g.simplex_le ha (g.simplex_nonneg b)
 intro p
 let z (i:ι):=if 0<b.k i then p.y i else 1
 have hz:p.y≤z:=fun i ↦ by unfold z; split; exact le_rfl; exact p.cube.2 i
 have hz':z≤1:=fun i ↦ by unfold z; split; exact p.cube.2 i; exact le_rfl
 let q:b.Piece:=⟨p.c,p.B,z,ht p.mem,p.sub.trans hB,⟨p.cube.1.trans hz,hz'⟩⟩
 have h:g.piece p≤g.piece q:=by
  apply hg.rect_le p.c le_rfl (p.usable ha) p.cube.1 hz hz'
  intro i hi
  exact hp _ p.mem i (by by_contra h; simp [z,h] at hi)
 refine h.trans (g.piece_le hb q ?_)
 apply sub_le_sub (sub_le_sub_left
  (div_le_div_of_nonneg_left p.B.pos.le a.B.pos hB.2) _)
 apply sum_le_sum; intro i _
 change b.k i*z i≤_
 unfold z
 split
 · exact mul_le_mul_of_nonneg_right (hk i) (p.cube.1 i)
 · rw [mul_one]
   exact (not_lt.mp ‹_›).trans (mul_nonneg (ha.nn i) (p.cube.1 i))
end Good
end Layout
end BSD.P2.Primary
end
section
open Finset
open scoped Classical
namespace BSD.P2.Primary
open SharedCat
variable {ι:Type}
abbrev Axis (ι:Type):=WithBot ι
abbrev Ink.Pattern (I:Ink ι) := ∀ i,I.Paint i
lemma Ink.frac_nonneg (I:Ink ι) (t:Finset I.Color):0≤I.frac t:=
 div_nonneg (by positivity) I.cnt_pos.le
lemma Ink.frac_le_one (I:Ink ι) (t:Finset I.Color):I.frac t≤1:=
 (div_le_one I.cnt_pos).mpr (by unfold Ink.cnt; exact_mod_cast card_le_univ t)
variable {I:Ink ι} {X:Type*} [CompleteLattice X]
namespace Layout
variable (g:Layout I X)
def pad (t:Finset I.Color) (B:FreqBox):X:=
 ⨆ c∈t,g.col c B
def patch (t:Finset I.Color) (B:FreqBox) (P:I.Pattern) (y:ι → ℝ):X:=
 ⨆ c∈t,g.rect c B (fun i ↦ P i c) y
def jacket (t:Finset I.Color) (B:FreqBox) (P:I.Pattern) (y:Axis ι → ℝ):X:=
 if h:0<y ⊥ then
  g.patch t (B.resize (B.h*y ⊥) (mul_pos B.pos h)) P (fun i ↦ y i)
 else ⊥
lemma jacket_of_pos (t:Finset I.Color) (B:FreqBox) (P:I.Pattern)
  {y:Axis ι → ℝ} (h:0<y ⊥):
  g.jacket t B P y =
   g.patch t (B.resize (B.h*y ⊥) (mul_pos B.pos h)) P (fun i ↦ y i):=
 dite_eq_left h
lemma jacket_of_one (t:Finset I.Color) (B:FreqBox) (P:I.Pattern)
  {y:Axis ι → ℝ} (h:y ⊥=1):
  g.jacket t B P y=g.patch t B P (fun i ↦ y i):=by
 rw [jacket_of_pos _ _ _ _ (by rw [h]; exact zero_lt_one)]
 congr 1
 apply FreqBox.ext <;> simp [h]
end Layout
lemma prod_axis [Fintype ι] {M:Type*} [CommMonoid M] (f:Axis ι → M):
  ∏ i,f i=f ⊥ * ∏ i:ι,f i:=
 Fintype.prod_option f
lemma sum_axis [Fintype ι] {M:Type*} [AddCommMonoid M] (f:Axis ι → M):
  ∑ i,f i=f ⊥ + ∑ i:ι,f i:=
 Fintype.sum_option f
variable [MetricSpace X] [LengthLattice X]
lemma size_indep_smaller {J:Type*} {s:Finset J} {x y:J → X}
  (hx:size (⨆ j∈s,x j) = ∑ j∈s,size (x j))
  (h : ∀ j∈s,y j≤x j):
  size (⨆ j∈s,y j) = ∑ j∈s,size (y j):=by
 rw [← Finset.sup_eq_iSup] at hx ⊢
 refine le_antisymm (size_finset_sup_le ..) ?_
 have hd:size (s.sup x)-size (s.sup y) ≤ ∑ j∈s,dist (x j) (y j):=
  (size_sub_le_dist ..).trans (dist_finset_sup_le ..)
 rw [sum_congr rfl (fun j hj ↦ dist_eq_size_sub (h j hj)),
   sum_sub_distrib,hx,sub_le_sub_iff_left] at hd
 exact hd
namespace Layout.Good
variable [Fintype ι] {g:Layout I X} {W:ℝ}
variable (hg:g.Good W) {t t':Finset I.Color} {B B':FreqBox} {P P':I.Pattern}
include hg
lemma patch_le {y y':ι → ℝ}
  (ht:t⊆t') (hb:B≤B') (hu:B'.μ≤W)
  (hy:0≤y) (hle:y≤y') (hy':y'≤1)
  (hp : ∀ c∈t, ∀ i,y' i<1 → P i c=P' i c):
  g.patch t B P y≤g.patch t' B' P' y':=
 iSup₂_le fun c hc ↦ le_iSup₂_of_le c (ht hc) (hg.rect_le c hb hu hy hle hy' (hp c hc))
lemma pad_le (ht:t⊆t') (hb:B≤B') (hu:B'.μ≤W):
  g.pad t B≤g.pad t' B':=
 iSup₂_le fun c hc ↦ le_iSup₂_of_le c (ht hc) (hg.col_le c hb hu)
lemma patch_one (t:Finset I.Color) (hu:B.μ≤W) (P:I.Pattern):
  g.patch t B P 1=g.pad t B:=
 iSup_congr fun c ↦ iSup_congr fun _ ↦ hg.rect_one c hu _
lemma onebox_indep (t:Finset I.Color) (hu:B.μ≤W):
  size (⨆ c∈t,g.col c B) = ∑ c∈t,size (g.col c B):=by
 refine hg.col_indep t id (fun _ ↦ B) (fun _ _ ↦ hu)
  (fun _ _ _ _ h e ↦ (h e).elim) ?_
 rw [sum_const,nsmul_eq_mul]
 apply le_trans _ hu
 calc
  _=B.μ*I.frac t:=by unfold Ink.frac; ring
  _≤_:=mul_le_of_le_one_right B.μ_pos.le (I.frac_le_one t)
lemma patch_size_sum (t:Finset I.Color) (hu:B.μ≤W) (P:I.Pattern)
  {y} (hy:Cube y):
  size (g.patch t B P y) =
   ∑ c∈t,size (g.rect c B (fun i ↦ P i c) y):=
 size_indep_smaller (hg.onebox_indep t hu)
  (fun c _ ↦ hg.rect_le_col c le_rfl hu _ hy)
lemma pad_size (t:Finset I.Color) (hu:B.μ≤W):
  size (g.pad t B)=B.μ*I.frac t*(size (⊤:X)/W):=by
 rw [pad,hg.onebox_indep t hu,
  sum_congr rfl (fun c _ ↦ hg.col_size c hu),sum_const,nsmul_eq_mul]
 unfold Ink.frac; ring
lemma patch_size (t:Finset I.Color) (hu:B.μ≤W) (P:I.Pattern)
  {y} (hy:Cube y):
  size (g.patch t B P y)=size (g.pad t B) * ∏ i,y i:=by
 rw [hg.pad_size t hu,hg.patch_size_sum t hu P hy]
 simp_rw [hg.rect_size _ hu _ hy,sum_const,nsmul_eq_mul]
 unfold Ink.frac; ring
lemma patch_axis_indep (t:Finset I.Color) (hu:B.μ≤W)
  (i:ι) {J:Type} (s:Finset J) (P:J → I.Pattern) (y:J → ι → ℝ)
  (hy : ∀ j∈s,Cube (y j))
  (full : ∀ j∈s, ∀ i',i'≠i → y j i'=1)
  (hd : ∀ c∈t,Set.InjOn (fun j ↦ P j i c) s)
  (hs : ∑ j∈s,y j i≤1):
  size (⨆ j∈s,g.patch t B (P j) (y j)) = ∑ j∈s,size (g.patch t B (P j) (y j)):=by
 let z j c:=g.rect c B (fun k ↦ P j k c) (y j)
 let Z c := ⨆ j∈s,z j c
 calc
  _=size (⨆ c∈t,Z c):=congrArg size <| le_antisymm
   (iSup₂_le fun j hj ↦ iSup₂_le fun c hc ↦ le_iSup₂_of_le c hc (le_iSup₂_of_le j hj le_rfl))
   (iSup₂_le fun c hc ↦ iSup₂_le fun j hj ↦ le_iSup₂_of_le j hj (le_iSup₂_of_le c hc le_rfl))
  _ = ∑ c∈t,size (Z c):=size_indep_smaller (hg.onebox_indep t hu)
   (fun c _ ↦ iSup₂_le fun j hj ↦ hg.rect_le_col c le_rfl hu _ (hy j hj))
  _ = ∑ c∈t, ∑ j∈s,size (z j c):=sum_congr rfl fun c hc ↦
    hg.axis_indep c hu i s (fun j k ↦ P j k c) y hy full (hd c hc) hs
  _=_:=sum_comm.trans (sum_congr rfl fun j hj ↦ (hg.patch_size_sum _ hu _ (hy j hj)).symm)
lemma pad_indep {J:Type} (s:Finset J) (t:J → Finset I.Color) (B:J → FreqBox)
  (hB : ∀ j∈s,(B j).μ≤W)
  (hd:(s:Set J).Pairwise (fun i j ↦ Disjoint (B i).band (B j).band))
  (hs : ∑ j∈s,(B j).μ*I.frac (t j)≤W):
  size (⨆ j∈s,g.pad (t j) (B j)) = ∑ j∈s,size (g.pad (t j) (B j)):=by
 let z j c:=g.col c (B j)
 calc
  _=size (⨆ x∈s.sigma t,z x.1 x.2):=congrArg size <| le_antisymm
   (iSup₂_le fun j hj ↦ iSup₂_le fun c hc ↦
    le_iSup₂_of_le ⟨j,c⟩ (mem_sigma.mpr ⟨hj,hc⟩) le_rfl)
   (iSup₂_le fun ⟨j,c⟩ hjc ↦
    let ⟨hj,hc⟩:=mem_sigma.mp hjc
    le_iSup₂_of_le j hj (le_iSup₂_of_le c hc le_rfl))
  _ = ∑ x∈s.sigma t,size (z x.1 x.2):=by
   refine hg.col_indep (s.sigma t) Sigma.snd (fun x ↦ B x.1) (fun x hx ↦ hB _ (mem_sigma.mp hx).1) ?_ ?_
   · intro ⟨i,c⟩ hi ⟨j,d⟩ hj h e
     change c=d at e
     exact hd (mem_sigma.mp hi).1 (mem_sigma.mp hj).1 (by rintro rfl; exact h (by rw [e]))
   · rw [sum_sigma]
     apply le_trans _ hs
     apply le_of_eq (sum_congr rfl fun j _ ↦ ?_)
     dsimp only; rw [sum_const,nsmul_eq_mul]; unfold Ink.frac; ring
  _=_:=(sum_sigma ..).trans
   (sum_congr rfl fun j hj ↦ (hg.onebox_indep (t j) (hB j hj)).symm)
omit [Fintype ι] hg in
lemma disjoint_of_bool (f:Bool → X)
  (h:size (⨆ b∈univ,f b) = ∑ b,size (f b)):Disjoint (f true) (f false):=by
 have e:(⨆ b∈univ,f b)=f true⊔f false:=le_antisymm
  (iSup₂_le fun b _ ↦ by cases b; exact le_sup_right; exact le_sup_left)
  (sup_le (le_iSup₂_of_le true (mem_univ _) le_rfl)
   (le_iSup₂_of_le false (mem_univ _) le_rfl))
 rw [e,Fintype.sum_bool] at h
 apply disjoint_iff.mpr; apply size_eq_zero.mp
 linarith [size_inf_add_size_sup (f true) (f false)]
lemma pad_disjoint (hu:B.μ≤W) (hu':B'.μ≤W) (hd:Disjoint B.band B'.band)
  (hs:B.μ*I.frac t+B'.μ*I.frac t'≤W):
  Disjoint (g.pad t B) (g.pad t' B'):=by
 let T b:=bif b then t else t'
 let A b:=bif b then B else B'
 apply disjoint_of_bool (fun b ↦ g.pad (T b) (A b))
 apply hg.pad_indep univ T A (by rintro (_ | _) _; exact hu'; exact hu)
 · rintro (_|_) _ (_|_) _ ne
   · exact (ne rfl).elim
   · exact hd.symm
   · exact hd
   · exact (ne rfl).elim
 · rw [Fintype.sum_bool]; exact hs
omit [Fintype ι] hg in
lemma size_sup_disjoint {x y:X} (h:Disjoint x y):
  size (x⊔y)=size x+size y:=by
 simpa [h.eq_bot] using size_inf_add_size_sup x y
lemma pad_comp (t:Finset I.Color) (hu:B.μ≤W):IsComplemented (g.pad t B):=by
 have h:=(mul_le_of_le_one_right B.μ_pos.le (I.frac_le_one t)).trans hu
 obtain he|hlt:=h.eq_or_lt
 · have:g.pad t B=⊤:=by
    apply size_eq_size_top.mp
    rw [hg.pad_size t hu,he,mul_div_cancel₀ _ hg.pos.ne']
   rw [this]; exact ⟨⊥,isCompl_top_bot⟩
 let C:=FreqBox.ofLen B.y B.len ((W-B.μ*I.frac t)/B.len)
  B.len_pos B.len_le (div_pos (sub_pos.mpr hlt) B.len_pos)
 have hC:C.μ=W-B.μ*I.frac t:=by
  erw [FreqBox.μ,FreqBox.ofLen_len,FreqBox.ofLen_h,div_mul_cancel₀ _ B.len_pos.ne']
 have hu':C.μ≤W:=by
  rw [hC]; exact sub_le_self _ (mul_nonneg B.μ_pos.le (I.frac_nonneg _))
 have hd:Disjoint (g.pad t B) (g.pad univ C):=
  hg.pad_disjoint hu hu' (FreqBox.band_disjoint.mpr (.inl le_rfl))
   (by rw [hC,I.frac_univ,mul_one,add_sub_cancel])
 refine ⟨_,hd,codisjoint_iff.mpr (size_eq_size_top.mp ?_)⟩
 rw [size_sup_disjoint hd,hg.pad_size _ hu,hg.pad_size _ hu', ← add_mul,hC,
  I.frac_univ,mul_one,add_sub_cancel,mul_div_cancel₀ _ hg.pos.ne']
lemma jacket_le {y y':Axis ι → ℝ}
  (ht:t⊆t') (hb:B≤B') (hu:B'.μ≤W)
  (hy:0≤y) (hle:y≤y') (hy':y'≤1)
  (hp : ∀ c∈t, ∀ i:ι,y' i<1 → P i c=P' i c):
  g.jacket t B P y≤g.jacket t' B' P' y':=by
 rw [jacket]; split
 case isFalse => exact bot_le
 case isTrue h =>
  rw [jacket_of_pos _ _ _ _ (h.trans_le (hle _))]
  exact hg.patch_le ht ⟨hb.1,mul_le_mul hb.2 (hle _) h.le B'.pos.le⟩
   ((FreqBox.μ_mono ((B'.resize_le_self _).mpr
    (mul_le_of_le_one_right B'.pos.le (hy' _)))).trans hu)
   (fun i ↦ hy _) (fun i ↦ hle _) (fun i ↦ hy' _) hp
lemma jacket_one (t:Finset I.Color) (hu:B.μ≤W) (P:I.Pattern):
  g.jacket t B P 1=g.pad t B:=by
 rw [g.jacket_of_one _ _ _ rfl]; exact hg.patch_one t hu P
lemma jacket_le_pad (t:Finset I.Color) (hu:B.μ≤W) (P:I.Pattern)
  {y} (hy:Cube y):
  g.jacket t B P y≤g.pad t B:=by
 rw [← hg.jacket_one t hu P]
 exact hg.jacket_le (by rfl) le_rfl hu hy.1 hy.2 le_rfl (by simp)
lemma jacket_size (t:Finset I.Color) (hu:B.μ≤W) (P:I.Pattern)
  {y} (hy:Cube y):
  size (g.jacket t B P y)=size (g.pad t B) * ∏ i,y i:=by
 rw [prod_axis,jacket]
 split
 case isFalse h =>
  have:y ⊥=0:=le_antisymm (not_lt.mp h) (hy.1 _)
  simp [this]
 case isTrue h =>
  let A:=B.resize (B.h*y ⊥) (mul_pos B.pos h)
  have hu':A.μ≤W:=
   (FreqBox.μ_mono ((B.resize_le_self _).mpr
    (mul_le_of_le_one_right B.pos.le (hy.2 _)))).trans hu
  have hy':Cube (fun i:ι ↦ y i):=⟨fun _ ↦ hy.1 _,fun _ ↦ hy.2 _⟩
  rw [hg.patch_size t hu' P hy',hg.pad_size t hu',hg.pad_size t hu]
  simp only [A,FreqBox.μ,FreqBox.resize_h,FreqBox.resize_len]
  ring
lemma jacket_axis_indep (t:Finset I.Color) (hu:B.μ≤W)
  (i:ι) {J:Type} (s:Finset J) (P:J → I.Pattern) (y:J → Axis ι → ℝ)
  (hy : ∀ j∈s,Cube (y j))
  (hd : ∀ c∈t,Set.InjOn (fun j ↦ P j i c) s)
  (hs : ∑ j∈s,y j i≤1):
  size (⨆ j∈s,g.jacket t B (P j) (y j)) = ∑ j∈s,size (g.jacket t B (P j) (y j)):=by
 let z j (i':ι):=if i'=i then y j i' else 1
 have hz j (hj:j∈s) (i':ι):y j i'≤z j i':=by
  unfold z; split; exact le_rfl; exact (hy j hj).2 _
 have hc j (hj:j∈s):Cube (z j):=by
  constructor
  · exact fun i' ↦ ((hy j hj).1 _).trans (hz j hj i')
  · intro i'; unfold z; split; exact (hy j hj).2 _; exact le_rfl
 refine size_indep_smaller (hg.patch_axis_indep t hu i s P z hc
  (fun _ _ _ h ↦ ite_eq_right h) hd (by simpa [z])) ?_
 intro j hj
 rw [jacket]
 split
 · exact hg.patch_le (by rfl)
    ((B.resize_le_self _).mpr (mul_le_of_le_one_right B.pos.le ((hy j hj).2 _))) hu
    (fun _ ↦ (hy j hj).1 _) (hz j hj) (hc j hj).2 (by simp)
 · exact bot_le
end Layout.Good
end BSD.P2.Primary
end
end CurveBSD
section
open Filter
namespace CurveBSD
open MeasureTheory Set Filter
open scoped Classical
namespace BSD.P2.Primary
open SharedCat
variable {ι:Type}
variable [Fintype ι] {I:Ink ι}
variable {X:Type*} [CompleteLattice X] [MetricSpace X] [LengthLattice X]
structure Chart (g:Layout I X) (W:ℝ) (tint:Finset I.Color) (B:FreqBox) where
 good:g.Good W
 usable:B.μ≤W
 P:I.Pattern
 Q:I.Pattern
 sep : ∀ c∈tint, ∀ i,P i c≠Q i c
namespace Chart
variable {g:Layout I X} {W:ℝ} {tint:Finset I.Color} {B:FreqBox}
def plain (hg:g.Good W) (hu:B.μ≤W) (tint:Finset I.Color) (P:I.Pattern):
  Chart g W tint B where
 good:=hg
 usable:=hu
 P:=P
 Q i c:=(exists_ne (P i c)).choose
 sep c _ i:=(exists_ne (P i c)).choose_spec.symm
abbrev Ω (ι:Type):=ℝ×(Axis ι → ℝ)
def μ:Measure (Ω ι):=
 (volume.restrict (Ico 0 1)).prod (volume.restrict (Icc 0 1))
instance:IsProbabilityMeasure (μ (ι:=ι)):=by
 constructor
 rw [μ, ← univ_prod_univ,Measure.prod_prod]
 simp [Real.volume_Icc_pi]
lemma ae_box : ∀ᵐ p:Ω ι ∂μ,p.1∈Ico 0 1∧Cube p.2:=by
 unfold μ
 rw [Measure.prod_restrict]
 exact ae_restrict_mem (measurableSet_Ico.prod measurableSet_Icc)
def band (B:FreqBox) (p:Ω ι):ℝ:=B.x+B.len*p.1
lemma ae_band (B:FreqBox) : ∀ᵐ p:Ω ι ∂μ,band B p∈B.band:=by
 filter_upwards [ae_box] with p hp
 constructor
 · exact le_add_of_nonneg_right (mul_nonneg B.len_pos.le hp.1.1)
 · have h:=mul_lt_of_lt_one_right B.len_pos hp.1.2
   unfold band; unfold FreqBox.len at *; linarith
def ages (B A:FreqBox) (d:ι → Bool) (p:Ω ι):Axis ι → ℝ:=
 WithBot.recBotCoe (B.h*p.2 ⊥/A.h)
  (fun i ↦ bif d i then 1-p.2 i else p.2 i)
omit [Fintype ι] in
lemma continuous_band (B:FreqBox):Continuous (band (ι:=ι) B):=by
 unfold band; fun_prop
section
omit [Fintype ι]
@[simp] lemma ages_bot (B A:FreqBox) (d:ι → Bool) (p:Ω ι):
  ages B A d p ⊥=B.h*p.2 ⊥/A.h:=rfl
@[simp] lemma ages_coe (B A:FreqBox) (d:ι → Bool) (p:Ω ι) (i:ι):
  ages B A d p i=bif d i then 1-p.2 i else p.2 i:=rfl
@[simp] lemma ages_same (B:FreqBox) (p:Ω ι):
  ages B B (fun _ ↦ false) p=p.2:=by
 ext i; induction i using WithBot.recBotCoe <;> simp [B.pos.ne']
lemma continuous_ages (B A:FreqBox) (d:ι → Bool):
  Continuous (ages B A d):=by
 apply continuous_pi; intro i
 induction i using WithBot.recBotCoe
 · simp only [ages_bot]; fun_prop
 · rename_i i
   cases h:d i <;> simp [h] <;> fun_prop
end
lemma ae_ages (B A:FreqBox) (d:ι → Bool):
  ∀ᵐ p ∂μ,0≤ages B A d p ∧ ∀ i:ι,ages B A d p i≤1:=by
 filter_upwards [ae_box] with p hp
 constructor
 · intro i
   induction i using WithBot.recBotCoe
   · exact div_nonneg (mul_nonneg B.pos.le (hp.2.1 _)) A.pos.le
   · rename_i i
     rw [ages_coe]
     cases d i
     · exact hp.2.1 _
     · exact sub_nonneg.mpr (hp.2.2 _)
 · intro i; rw [ages_coe]
   cases d i
   · exact hp.2.2 _
   · exact sub_le_self _ (hp.2.1 _)
variable (C:Chart g W tint B)
def paint (d:ι → Bool):I.Pattern:=
 fun i ↦ bif d i then C.Q i else C.P i
@[simp] lemma paint_false:C.paint (fun _ ↦ false)=C.P:=rfl
inductive R (C:Chart g W tint B):X → Set (Ω ι) → Prop
 | bot:R C ⊥ ∅
 | jacket {A:FreqBox} (h:A≤B) (d:ι → Bool) {y} (hy:Cube y):
    R C (g.jacket tint A (C.paint d) y)
     {p | band B p∈A.band∧ages B A d p≤y}
 | iSup {J:Type} [Countable J] {x:J → X} {s:J → Set (Ω ι)}
    (h : ∀ i,R C (x i) (s i)):R C (⨆ i,x i) (⋃ i,s i)
 | iInf {J:Type} [Countable J] [Nonempty J] {x:J → X} {s:J → Set (Ω ι)}
    (h : ∀ i,R C (x i) (s i)):R C (⨅ i,x i) (⋂ i,s i)
 | congr {x s t} (h:R C x s) (e:s =ᵐ[μ] t):R C x t
lemma R_jacket {A:FreqBox} (h:A≤B) (d:ι → Bool) {y} (hy:Cube y):
  C.R (g.jacket tint A (C.paint d) y)
   {p | band B p∈A.band∧ages B A d p≤y}:=
 .jacket h d hy
lemma R_here {y} (hy:Cube y):
  C.R (g.jacket tint B C.P y) {p | p.2≤y}:=by
 apply (C.R_jacket le_rfl (fun _ ↦ false) hy).congr
 filter_upwards [ae_band B] with p hp
 simp [hp]
variable {C} {x y:X} {s t:Set (Ω ι)}
lemma R.sup (h:C.R x s) (k:C.R y t):C.R (x⊔y) (s∪t):=by
 change C.R _ (s⊔t)
 rw [sup_eq_iSup,sup_eq_iSup]
 apply R.iSup
 rintro (_|_)
 · exact k
 · exact h
lemma R.inf (h:C.R x s) (k:C.R y t):C.R (x⊓y) (s∩t):=by
 change C.R _ (s⊓t)
 rw [inf_eq_iInf,inf_eq_iInf]
 apply R.iInf
 rintro (_|_)
 · exact k
 · exact h
lemma R.le_pad (h:C.R x s):x≤g.pad tint B:=by
 induction h with
 | bot => exact bot_le
 | jacket h d hy =>
    exact (C.good.jacket_le_pad tint ((FreqBox.μ_mono h).trans C.usable) _ hy).trans
     (C.good.pad_le (by rfl) h C.usable)
 | iSup _ ih => exact iSup_le ih
 | iInf _ ih => exact iInf_le_of_le _ (ih Classical.ofNonempty)
 | congr _ _ ih => exact ih
lemma R.ae (h:C.R x s) (e : ∀ᵐ p ∂μ,p∈s ↔ p∈t):C.R x t:=
 h.congr e
end Chart
open Finset (sum_le_sum)
open scoped Topology
def simplexValue (k:ι → ℝ) (y:Axis ι → ℝ):ℝ:=
 1-y ⊥ - ∑ i,k i*y i
def simplexVol (k:ι → ℝ) (t:ℝ):ℝ:=
 volume.real {y | Cube y∧t<simplexValue k y}
lemma continuous_simplexValue (k:ι → ℝ):Continuous (simplexValue k):=by
 unfold simplexValue; fun_prop
lemma antitone_simplexValue {k:ι → ℝ} (hk:0≤k):Antitone (simplexValue k):=
 fun _ _ h ↦ sub_le_sub (sub_le_sub_left (h _) _)
  (sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (h _) (hk i))
namespace Steps
abbrev vec (y:Axis ι → ℚ):Axis ι → ℝ:=fun i ↦ y i
abbrev Index (k:ι → ℝ) (t:ℝ):=
 {y:Axis ι → ℚ // Cube (vec y)∧t<simplexValue k (vec y)}
abbrev pt {k:ι → ℝ} {t:ℝ} (y:Index k t):=vec y.val
lemma cofinal {k:ι → ℝ} {t:ℝ} {y} (hy:Cube y) (h:t<simplexValue k y):
  ∃ z:Index k t,y≤pt z:=by
 obtain ⟨ε,hε,hb⟩:=Metric.mem_nhds_iff.mp
  ((isOpen_lt continuous_const (continuous_simplexValue k)).mem_nhds h)
 have aux (i:Axis ι) : ∃ q:ℚ,y i≤q∧(q:ℝ)≤1∧dist (q:ℝ) (y i)<ε:=by
  obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (lt_add_of_pos_right (y i) hε)
  refine ⟨min q 1, ?_⟩; push_cast
  have l:=le_min hq.le (show y i≤1 from hy.2 i)
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr l)]
  exact ⟨l,min_le_right .., by linarith [min_le_left (q:ℝ) 1]⟩
 choose z hz hz' hd using aux
 exact ⟨⟨z,⟨fun i ↦ (hy.1 i).trans (hz i),hz'⟩,
  hb ((dist_pi_lt_iff hε).mpr hd)⟩,hz⟩
end Steps
variable {g:Layout I X} {W:ℝ} {a:Blob I}
omit [MetricSpace X] [LengthLattice X] in
lemma Layout.jacket_le_level (g:Layout I X) (ha:a.OK W) {y} (hy:Cube y):
  g.jacket a.tint a.B a.paint y≤(g.simplex a).level (simplexValue a.k y):=by
 rw [Layout.jacket]
 split
 case isFalse => exact bot_le
 case isTrue h =>
  apply iSup₂_le; intro c hc
  let p:a.Piece:=
   ⟨c,a.B.resize _ (mul_pos a.B.pos h),fun i ↦ y i,hc,
    (a.B.resize_le_self _).mpr (mul_le_of_le_one_right a.B.pos.le (hy.2 _)),
    fun _ ↦ hy.1 _,fun _ ↦ hy.2 _⟩
  apply g.piece_le ha p
  simp [p,simplexValue,Blob.Piece.val,Blob.value,a.B.pos.ne']
lemma Layout.Good.strict_eq (hg:g.Good W) (ha:a.OK W) {t:ℝ} (ht:0≤t):
  (g.simplex a).strict t =
   ⨆ z:Steps.Index a.k t,g.jacket a.tint a.B a.paint (Steps.pt z):=by
 apply le_antisymm _ (iSup_le fun z ↦
  (g.jacket_le_level ha z.property.1).trans ((g.simplex a).level_le_strict z.property.2))
 rw [g.simplex_strict ha ht]
 apply iSup₂_le; intro p hp
 let y:Axis ι → ℝ:=WithBot.recBotCoe (p.B.h/a.B.h) p.y
 have h:0<y ⊥:=div_pos p.B.pos a.B.pos
 have hy:Cube y:=by
  constructor
  · intro i; induction i using WithBot.recBotCoe; exact h.le; exact p.cube.1 _
  · intro i; induction i using WithBot.recBotCoe
    · exact (div_le_one a.B.pos).mpr p.sub.2
    · exact p.cube.2 _
 obtain ⟨z,hz⟩:=Steps.cofinal hy (show t<simplexValue a.k y from hp)
 refine le_iSup_of_le z (le_trans ?_
  (hg.jacket_le (show a.tint⊆a.tint by rfl) le_rfl ha.usable hy.1 hz z.property.1.2
   (P:=a.paint) (by simp)))
 rw [g.jacket_of_pos _ _ _ h]
 apply le_iSup₂_of_le p.c p.mem
 have eq:a.B.h*y ⊥=p.B.h:=mul_div_cancel₀ _ a.B.pos.ne'
 refine hg.rect_le p.c ?_ ?_ p.cube.1 le_rfl p.cube.2 (fun _ _ ↦ rfl)
 · exact ⟨p.sub.1,eq.ge⟩
 exact (FreqBox.μ_mono ((a.B.resize_le_self _).mpr (eq.le.trans p.sub.2))).trans ha.usable
namespace Chart
variable {tint:Finset I.Color} {B:FreqBox} (C:Chart g W tint B)
def score (B A:FreqBox) (d:ι → Bool) (k:ι → ℝ) (p:Ω ι):ℝ:=
 if band B p∈A.band then max 0 (simplexValue k (ages B A d p)) else 0
lemma measurable_score (B A:FreqBox) (d:ι → Bool) (k:ι → ℝ):
  Measurable (score B A d k):=
 Measurable.ite (measurableSet_Ico.preimage (continuous_band _).measurable)
  (measurable_const.max
   ((continuous_simplexValue _).comp (continuous_ages ..)).measurable) measurable_const
lemma R_strict (hk:0≤a.k) (hb:a.B≤B) (he:a.tint=tint)
  (d:ι → Bool) (hp:a.paint=C.paint d) {t:ℝ} (ht:0≤t):
  C.R ((g.simplex a).strict t) {p | t<score B a.B d a.k p}:=by
 have ha:a.OK W:=⟨(FreqBox.μ_mono hb).trans C.usable,hk⟩
 rw [C.good.strict_eq ha ht,he,hp]
 apply (R.iSup (fun z:Steps.Index a.k t ↦ C.R_jacket hb d z.property.1)).ae
 filter_upwards [ae_ages B a.B d] with p h
 let y:=ages B a.B d p
 simp only [mem_iUnion,Set.mem_ofPred_eq,score]
 constructor
 · rintro ⟨z,hb',hle⟩
   rw [ite_eq_left hb']
   exact z.property.2.trans_le ((antitone_simplexValue hk hle).trans (le_max_right ..))
 · intro hs
   split at hs
   case isFalse => exact (hs.not_ge ht).elim
   case isTrue h' =>
    have ht':t<simplexValue a.k y:=(lt_max_iff.mp hs).resolve_left (not_lt.mpr ht)
    have hy:y≤1:=by
     intro i; induction i using WithBot.recBotCoe
     · have:0≤1-y ⊥:=(ht.trans ht'.le).trans
        (sub_le_self _ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hk i) (h.1 _)))
       exact sub_nonneg.mp this
     · exact h.2 _
    obtain ⟨z,hz⟩:=Steps.cofinal ⟨h.1,hy⟩ ht'
    exact ⟨z,h',hz⟩
lemma R_level (hk:0≤a.k) (hb:a.B≤B) (he:a.tint=tint)
  (d:ι → Bool) (hp:a.paint=C.paint d) {t:ℝ} (ht:0<t):
  C.R ((g.simplex a).level t) {p | t ≤ score B a.B d a.k p} := by
 let J:={q:ℚ // (q:ℝ)∈Ico 0 t}
 have:Nonempty J:=⟨0,by simpa using ht⟩
 have eq:(g.simplex a).level t = ⨅ q:J,(g.simplex a).strict q.val:=by
  apply le_antisymm (le_iInf fun q ↦ (g.simplex a).level_le_strict q.property.2)
  rw [(g.simplex a).left t]
  apply le_iInf₂; intro s hs
  obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (max_lt hs ht)
  obtain ⟨h₁,h₂⟩:=max_lt_iff.mp hq
  apply iInf_le_of_le (⟨q,h₂.le,hq'⟩:J)
  exact iSup₂_le fun u hu ↦ (g.simplex a).antitone (h₁.le.trans hu.le)
 rw [eq]
 apply (R.iInf (fun q:J ↦ C.R_strict hk hb he d hp q.property.1)).ae
 apply Eventually.of_forall; intro p
 simp only [mem_iInter,Set.mem_ofPred_eq]
 refine ⟨fun h ↦ ?_,fun h q ↦ q.property.2.trans_le h⟩
 by_contra! h'
 obtain ⟨q,hq,hq'⟩:=exists_rat_btwn (max_lt h' ht)
 obtain ⟨h₁,h₂⟩:=max_lt_iff.mp hq
 exact h₁.not_gt (h ⟨q,h₂.le,hq'⟩)
lemma R_here_strict (hk:0≤a.k) (hb:a.B=B) (he:a.tint=tint)
  (hp:a.paint=C.P) {t:ℝ} (ht:0≤t):
  C.R ((g.simplex a).strict t) {p | t<simplexValue a.k p.2}:=by
 apply (C.R_strict hk hb.le he (fun _ ↦ false) hp ht).ae
 filter_upwards [ae_band B] with p hp
 simp [score,hb,hp,not_lt.mpr ht]
end Chart
end BSD.P2.Primary
end CurveBSD
end
namespace CurveBSD
open Polynomial hiding constantCoeff
open scoped PowerSeries
namespace BSD.P4.Slicing
namespace Picard
variable {R:Type*} [CommRing R]
open PowerSeries (constantCoeff)
variable (p:Polynomial R⟦X⟧)
def step:ℕ → R⟦X⟧
 | 0 => 0
 | n+1 => p.eval (step n)
def solve:R⟦X⟧:=
 PowerSeries.mk (fun n => PowerSeries.coeff n (step p n))
def Contracting:Prop:=constantCoeff (p.coeff 0)=0∧constantCoeff (p.coeff 1)=0
lemma solve_zero:constantCoeff (solve p)=0:=by
 rw [← PowerSeries.coeff_zero_eq_constantCoeff,solve,PowerSeries.coeff_mk,step,map_zero]
lemma const_eval {x} (hx:constantCoeff x=0):
  constantCoeff (p.eval x)=constantCoeff (p.coeff 0):=by
 rw [← eval₂_at_apply,hx, ← eval_map, ← coeff_zero_eq_eval_zero,coeff_map]
namespace Contracting
variable {p}
lemma step_zero (h:Contracting p) (n):constantCoeff (step p n)=0:=by
 induction n with
 | zero => rw [step,map_zero]
 | succ _ ih => rw [step,const_eval _ ih]; exact h.1
lemma contract (h:Contracting p) {x y:R⟦X⟧} (hx:constantCoeff x=0)
  (hy:constantCoeff y=0) {n:ℕ} (e:(PowerSeries.X)^n∣x-y):
  (PowerSeries.X)^(n+1)∣p.eval x-p.eval y:=by
 obtain ⟨c,hc⟩:=p.exists_mul_sq_add_linear_part_eq_eval_add y (x-y)
 rw [add_sub_cancel] at hc
 rw [← hc,add_sub_cancel_right,
  show _+_=(c*(x-y)+(derivative p).eval y)*(x-y) from by ring,pow_succ']
 refine mul_dvd_mul (PowerSeries.X_dvd_iff.mpr ?_) e
 rw [map_add,map_mul,map_sub,hx,hy,const_eval _ hy]
 simp [coeff_derivative,h.2]
lemma step_stable (h:Contracting p) {m n:ℕ} (le:m≤n):
  (PowerSeries.X)^(m+1)∣step p m-step p n:=by
 induction m generalizing n with
 | zero =>
   rw [Nat.zero_add,pow_one,PowerSeries.X_dvd_iff,map_sub,h.step_zero,h.step_zero,sub_self]
 | succ m ih =>
   obtain _|n:=n
   · omega
   rw [step,step]
   exact h.contract (h.step_zero _) (h.step_zero _) (ih (by omega))
lemma solve_coeff (h:Contracting p) {m n:ℕ} (le:m≤n):
  PowerSeries.coeff m (solve p)=PowerSeries.coeff m (step p n):=by
 rw [solve,PowerSeries.coeff_mk, ← sub_eq_zero, ← map_sub]
 exact PowerSeries.X_pow_dvd_iff.mp (h.step_stable le) m (by omega)
lemma eval_solve (h:Contracting p):p.eval (solve p)=solve p:=by
 ext n
 have d:(PowerSeries.X)^n∣solve p-step p n:=by
  rw [PowerSeries.X_pow_dvd_iff]
  intro m hm
  rw [map_sub,h.solve_coeff hm.le,sub_self]
 rw [h.solve_coeff (show n≤n+1 by omega),step, ← sub_eq_zero, ← map_sub]
 exact PowerSeries.X_pow_dvd_iff.mp
  (h.contract (solve_zero _) (h.step_zero _) d) n (by omega)
end Contracting
variable {S:Type*} [CommRing S] (f:R →+* S)
def adjust (p:R[X]) (r b:R):R[X]:=
 X-C b*taylor r p
def Ok (r b:R⟦X⟧):Prop:=
 constantCoeff (p.eval r)=0 ∧
 constantCoeff b*constantCoeff ((derivative p).eval r)=1
namespace Ok
variable {p} {r b:R⟦X⟧}
lemma contracting (h:Ok p r b):Contracting (adjust p r b):=by
 simp only [Contracting,adjust,coeff_sub,coeff_C_mul,taylor_coeff_zero,
  taylor_coeff_one,map_sub,map_mul,h.1,h.2]
 simp
lemma root_iff (h:Ok p r b) (x:R⟦X⟧):
  p.eval (x+r)=0 ↔ (adjust p r b).eval x=x:=by
 have u:IsUnit b:=
  PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_exists_inv.mpr ⟨_,h.2⟩)
 rw [adjust,eval_sub,eval_X,eval_mul,eval_C,taylor_eval,sub_eq_self,u.mul_right_eq_zero]
lemma root (h:Ok p r b):p.eval (solve (adjust p r b)+r)=0:=
 (h.root_iff _).mpr h.contracting.eval_solve
end Ok
open DiskSeries
variable {K:Type*} [NormedField K]
end Picard
end BSD.P4.Slicing
end CurveBSD
section
open Filter
namespace CurveBSD.BSD.H2
open Set Filter Filter Topology CAT SharedCat
variable {X:Type*} [Lattice X] [Shifted X] [MetricSpace X] [Zero X]
lemma isClosed_ind [Loose X]:IsClosed {x:X | IsInd x}:=by
 have:{x:X | IsInd x} =
  Icc 0 (shift 1 0)∩{x | dist 0 x^2=vol x}:=by
  ext x
  exact ⟨fun h => ⟨⟨h.1,h.2⟩,h.3⟩,fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
 rw [this]
 exact isClosed_Icc.inter (isClosed_eq (by fun_prop) continuous_vol)
namespace Inds
lemma val_injective:Function.Injective (val:Inds X → X):=by
 rintro ⟨_,_⟩ ⟨_,_⟩ rfl; rfl
@[simp] lemma val_inj {u v:Inds X}:u.val=v.val ↔ u=v:=val_injective.eq_iff
lemma nonneg (u:Inds X):0≤(u:X):=u.isInd.nonneg
lemma le (u : Inds X) : (u:X) ≤ shift 1 0 := u.isInd.le
lemma bound (u:Inds X):Bound 0 (u:X):=bound_ind u.isInd
instance:PartialOrder (Inds X):=PartialOrder.lift val val_injective
@[simp] lemma val_le {u v:Inds X}:u.val≤v.val ↔ u≤v:=Iff.rfl
@[simp] lemma val_lt {u v:Inds X}:u.val<v.val ↔ u<v:=Iff.rfl
variable [Loose X] [Based X]
instance:BoundedOrder (Inds X) where
 bot:=⟨0,isInd_zero⟩
 top:=⟨shift 1 0,isInd_top⟩
 bot_le u:=u.nonneg
 le_top u:=u.le
@[simp] lemma val_bot:(⊥:Inds X).val=0:=rfl
@[simp] lemma val_top:(⊤:Inds X).val=shift 1 0:=rfl
variable [CAT0 X] [IsCone X]
instance:Lattice (Inds X) where
 __:=(inferInstance:PartialOrder (Inds X))
 sup u v:=⟨_,u.isInd.sup v.isInd⟩
 inf u v:=⟨_,u.isInd.inf v.isInd⟩
 le_sup_left _ _:=val_le.mp le_sup_left
 le_sup_right _ _:=val_le.mp le_sup_right
 sup_le _ _ _ h k:=val_le.mp (sup_le (val_le.mpr h) (val_le.mpr k))
 inf_le_left _ _:=val_le.mp inf_le_left
 inf_le_right _ _:=val_le.mp inf_le_right
 le_inf _ _ _ h k:=val_le.mp (le_inf (val_le.mpr h) (val_le.mpr k))
@[simp] lemma val_sup (u v:Inds X):(u⊔v).val=u.val⊔v.val:=rfl
@[simp] lemma val_inf (u v:Inds X):(u⊓v).val=u.val⊓v.val:=rfl
lemma isSize:IsSize (fun u:Inds X => vol u.val) where
 bot:=vol_zero
 strictMono u v h:=lt_of_le_of_ne (vol_mono (val_le.mpr h.le)) fun e =>
  h.ne (val_injective ((u.bound.symm.trans v.bound).eq_of_vol (val_le.mpr h.le) e))
 modular _ _:=vol_modular ..
instance:MetricSpace (Inds X):=isSize.metricSpace
instance:LengthLattice (Inds X):=isSize.lengthLattice
lemma size_eq_vol (u:Inds X):size u=vol u.val:=rfl
@[simp] lemma vol_val (u:Inds X):vol u.val=size u:=rfl
@[simp] lemma size_top:size (⊤:Inds X)=mass X:=by
 rw [size_eq_vol,val_top,vol_shift,vol_zero]; ring
lemma dist_sq_val (u v:Inds X):dist u.val v.val^2=dist u v:=
 u.isInd.dist_sq_eq v.isInd
lemma isUniformEmbedding_val:IsUniformEmbedding (val:Inds X → X):=by
 refine Metric.isUniformEmbedding_iff.mpr ⟨val_injective,
  Metric.uniformContinuous_iff.mpr (fun ε he => ⟨ε^2,by positivity,fun _ _ h =>
   (sq_lt_sq₀ dist_nonneg he.le).mp ((dist_sq_val ..).trans_lt h)⟩),
  fun δ hd => ⟨√δ,by positivity,fun {u v} h => ?_⟩⟩
 rw [← dist_sq_val]
 exact (Real.lt_sqrt dist_nonneg).mp h
lemma continuous_val:Continuous (val:Inds X → X):=
 isUniformEmbedding_val.uniformContinuous.continuous
lemma tendsto_iff {ι:Type*} {f:ι → Inds X} {l:Filter ι} {u:Inds X}:
  Tendsto f l (𝓝 u) ↔ Tendsto (fun i => (f i).val) l (𝓝 u.val):=
 isUniformEmbedding_val.isEmbedding.tendsto_nhds_iff
lemma pair_val (u v:Inds X):
  pair u.val v.val=size (u⊓v):=
 u.isInd.pair_unit v.nonneg v.le
variable [CompleteSpace X]
instance:CompleteSpace (Inds X):=by
 apply isUniformEmbedding_val.isUniformInducing.completeSpace
 rw [show range (val:Inds X → X)={x | IsInd x} by
  ext x
  exact ⟨by rintro ⟨u,rfl⟩; exact u.isInd,fun h => ⟨⟨x,h⟩,rfl⟩⟩]
 exact isClosed_ind.isComplete
instance:CompleteLattice (Inds X):=LengthLattice.completeLattice
end Inds
end CurveBSD.BSD.H2
end
end
