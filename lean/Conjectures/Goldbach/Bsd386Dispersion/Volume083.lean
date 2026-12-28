import Conjectures.Goldbach.Bsd386Dispersion.Volume069
import Conjectures.Goldbach.Bsd386Dispersion.Volume071
import Conjectures.Goldbach.Bsd386Dispersion.Volume072
import Conjectures.Goldbach.Bsd386Dispersion.Volume075
import Mathlib.CategoryTheory.Localization.Linear
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.RingTheory.Localization.NumDen
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2.Wild.Casting
open MeasureTheory Set Filter Topology Displacement
open scoped ENNReal
open scoped Pointwise
variable {F L:Level} {C:Casting} {ω:Sample}
def Lit (C:Casting) (ω:Sample) (w:Place F):Prop:=ω∈C.event F w
def residual (C:Casting):Set Sample:={ω | ∀ {F:Level} (w:Place F), ¬ C.Lit ω w}
variable {v w:Place F} {x:Place L}
lemma unlit (h : ¬ C.Lit ω w):C.e F w ω=0:=
 (not_lt.mp h).antisymm (C.e_nonneg ..)
namespace Lit
lemma pos (h:C.Lit ω w):0<C.e F w ω:=h
lemma unique (h:C.Lit ω w) (k:C.Lit ω v):w=v:=by
 by_contra ne
 exact (lt_min h.pos k.pos).ne (C.e_disjoint ne ω).symm
lemma other (h:C.Lit ω w) (ne:v≠w):C.e F v ω=0:=
 unlit fun k => ne (k.unique h)
lemma e_below (h:C.Lit ω x) (le:F≤L):
  C.e F (Level.below le x) ω=C.e L x ω:=by
 rw [C.e_below le]
 rw [finsum_eq_single _ x]
 · simp
 · intro y ne
   simp [h.other ne]
lemma below (h:C.Lit ω x) (le:F≤L):C.Lit ω (Level.below le x):=
 h.pos.trans_eq (h.e_below le).symm
lemma lift (h:C.Lit ω w) (le:F≤L):
  ∃ x,C.Lit ω x∧Level.below le x=w:=by
 have a:=h.pos.ne'
 rw [C.e_below le] at a
 obtain ⟨x,hx,ne⟩:=exists_ne_zero_of_finsum_mem_ne_zero a
 exact ⟨x,by_contra fun n => ne (unlit n),hx⟩
lemma atLevel (h:C.Lit ω w) (L:Level):
  ∃ x:Place L,C.Lit ω x∧x.below ℚ=w.below ℚ∧C.e L x ω=C.e F w ω:=by
 have fl:F≤F⊔L:=le_sup_left
 obtain ⟨y,k,rfl⟩:=h.lift fl
 exact ⟨_,k.below le_sup_right,by rw [Level.below_base,Level.below_base],
  by rw [k.e_below,k.e_below]⟩
end Lit
lemma case (C:Casting) (ω:Sample) (F:Level):ω∈C.residual ∨ ∃ w:Place F,C.Lit ω w:=by
 refine or_iff_not_imp_right.mpr fun h L x k => ?_
 obtain ⟨w,l,-⟩:=k.atLevel F
 exact h ⟨w,l⟩
lemma dark (h:ω∈C.residual) (w:Place F):C.e F w ω=0:=
 unlit (h w)
lemma measurable_residual (C:Casting):MeasurableSet C.residual:=by
 simp only [residual,Set.ofPred_forall]
 exact MeasurableSet.iInter fun F => MeasurableSet.iInter fun w =>
  (C.measurable_event F w).compl
lemma paid_e (C:Casting) (F w):
  Paid C.P (fun ω => ENNReal.ofReal (C.e F w ω)) (ENNReal.ofReal (F.mass w)):=by
 refine ⟨(C.e_measurable F w).ennreal_ofReal.aemeasurable, ?_⟩
 rw [← C.e_mean,ofReal_integral_eq_lintegral_ofReal (C.e_integrable F w)
  (ae_of_all _ (C.e_nonneg F w))]
lemma Law.press_one (h:C.Law) (mass:F.mass w=1) {c} (hc:UnitPaid C.P c)
  (eq : ∀ᵐ ω ∂C.P,C.Lit ω w → C.OnLine F w ω (c ω)):
  ∀ᵐ ω ∂C.P,C.e F w ω=c ω:=by
 have int:Integrable c C.P:=by
  refine ⟨hc.meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hc.nonneg),hc.paid.mean]
  simp
 have le:=h.pressure F w c hc.nonneg hc.meas int eq
 have p:=C.paid_e F w
 rw [mass,ENNReal.ofReal_one] at p
 filter_upwards [p.saturate hc.paid ENNReal.one_ne_top (le.mono fun _ => ENNReal.ofReal_le_ofReal)]
  with ω he
 exact (ENNReal.ofReal_eq_ofReal_iff (C.e_nonneg ..) (hc.nonneg _)).mp he
end CurveBSD.BSD.P2.Wild.Casting
end
section
open CategoryTheory
open Filter
open CategoryTheory
namespace CurveBSD
open CategoryTheory MonoidalCategory Filter Topology
namespace BSD.P2.Tape.K10.Far
open CurveBSD.BSD.P2.H SharedCat BSD.H.Bundles
open scoped NNReal
variable {A:Arith}
variable [Shifts A] [H.Good A]
namespace Lens
variable {T:Tape A} [T.Good] {w:ℝ} {z:TimeAxis} {F:Level}
abbrev kernel (q:Lens T w z) (p:Profile) (n:ℝ):=block T w p n⊓q.k
abbrev image (q:Lens T w z) (p:Profile) (n:ℝ):=cutGrade (q.kernel p n) (block T w p n)
abbrev joining (T:Tape A) (w:ℝ) (z:TimeAxis) (F:Level):=
 (focus T w z F).curry (atTop (α:=ℝ))
omit [Shifts A] [H.Good A] [T.Good] in
lemma fst:Tendsto Prod.fst (joining T w z F) (focus T w z F):=
 tendsto_fst.mono_left curry_le_prod
omit [Shifts A] [H.Good A] [T.Good] in
lemma negligible {u:ℝ → ℝ} (h:Tendsto u atTop (𝓝 0)):
  Tendsto (fun i => u i.2/i.1.m) (joining T w z F) (𝓝 0):=by
 refine tendsto_iff_forall_eventually_mem.mpr fun S hS =>
  eventually_curry_iff.mpr (Eventually.of_forall fun q => ?_)
 exact (show Tendsto (fun n => u n/q.m) atTop (𝓝 0) by
  simpa using h.div_const q.m).eventually hS
variable {p:Profile} (hp:p.Lsc) (lev:p.AtLevel F) (hw:p.mu<w)
 (fr:Free (block T w p))
include hp lev fr
private lemma charge {ε} (he:0<ε):
  ∀ᶠ q in focus T w z F, ∀ᶠ n in atTop, ∀ Y,Rational Y → q.kernel p n≤Y →
   Y≤block T w p n →
   cutChi Y (-(z.R*(w-p.mu)))-cutChi (q.kernel p n) (-(z.R*(w-p.mu))) ≤
    cutChi (Y⊔q.k) (-(z.R*w))-cutChi q.k (-(z.R*w))+ε*q.m:=by
 obtain ⟨δ,hδ,h⟩:=shrink z.R (half_pos he)
 filter_upwards [slots_bare T w z hp lev hδ] with q s
 filter_upwards [s _ (mul_pos (half_pos he) q.pos)] with n ⟨d,lo,_,bare⟩ Y hy l u
 have fee:d.fee Y q.k≤ε/2*q.m:=
  (dirDist_mono (d.sp_mono hy.visible (fr.rat n).visible u) le_rfl).trans bare
 have gain:=d.excess_le hy q.k_rat
 have eq:Y⊓q.k=q.kernel p n:=
  le_antisymm (inf_le_inf_right _ u) (le_inf l inf_le_right)
 have lt:dirDist Y q.k≤q.m:=by
  rw [dirDist_eq_size_sup_sub, ← q.codim]
  exact sub_le_sub ((size_mono le_top).trans_eq (size_top _)) le_rfl
 have err:=mul_le_mul lt h (mul_nonneg hδ.le z.R_pos.le) q.pos.le
 have term:=mul_le_mul_of_nonneg_left lo (dirDist_nonneg Y q.k)
 unfold Depth.excess at gain
 unfold cutChi
 rw [eq] at gain
 have sz:size (Y⊔q.k)=dirDist Y q.k+size q.k:=by
  rw [dirDist_eq_size_sup_sub,sub_add_cancel]
 rw [sz,show size (q.kernel p n)=size Y-dirDist Y q.k by rw [← eq,dirDist,sub_sub_cancel]]
 linarith only [err,term,gain,fee]
private lemma calls:
  Tendsto (fun i => H0 (i.1.image p i.2) (-(z.R*(w-p.mu)))/i.1.m)
   (joining T w z F) (𝓝 0):=by
 refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall
  fun i => hb.trans_le (div_nonneg (H0_nonneg ..) i.1.pos.le), ?_⟩
 intro ε he
 refine eventually_curry_iff.mpr ?_
 filter_upwards [charge (z:=z) hp lev fr (half_pos he),
  (deviation_lim T w z F).eventually (gt_mem_nhds (half_pos he))] with q h lt
 filter_upwards [h] with n hn
 have rb:=fr.rat n
 have rk:Rational (q.kernel p n):=rb.inf q.k_rat
 obtain ⟨Y,hy⟩:=(show HasRational (q.kernel p n) (block T w p n)
  from ⟨_,rk,le_rfl,inf_le_left⟩).exists_wins (-(z.R*(w-p.mu)))
 refine (div_lt_iff₀ q.pos).mpr ?_
 rw [image,H0_cutGrade rk rb inf_le_left,← hy.value]
 refine (hn Y hy.rational hy.lower hy.upper).trans_lt ?_
 linarith only [H0_glass (q:=q) (hy.rational.sup q.k_rat) le_sup_right (-(z.R*w)),
  H0_le_deviation q.glass (z.R*w),(div_lt_iff₀ q.pos).mp lt]
omit lev [H.Good A] in
include hw in
lemma image_size:
  ∀ᶠ i in joining T w z F,P2.H.mass (i.1.image p i.2)=i.1.m:=by
 refine eventually_curry_iff.mpr ?_
 filter_upwards [crossing T w z F hp.toBasic hw] with q h
 filter_upwards [h] with n hn
 have e:=size_inf_add_size_sup (block T w p n) q.k
 rw [hn,size_top,← P2.H.mass] at e
 rw [image,mass_cutGrade ((fr.rat n).inf q.k_rat) (fr.rat n) inf_le_left]
 linarith only [q.codim,e]
include hw
lemma budget:
  Tendsto (fun i => (deviation (i.1.image p i.2) (z.R*(w-p.mu)) -
   cutChi (i.1.kernel p i.2) i.1.ξ)/i.1.m) (joining T w z F) (𝓝 0):=by
 have sc:=((((calls (z:=z) hp lev fr).const_mul 2).sub (negligible fr.cheap)).sub
  (((ratio T w z F).comp fst).mul_const (w-p.mu))).add
  (((tendsto_ξ T w z F).comp fst).add_const (z.R*(w-p.mu)))
 rw [show 2*(0:ℝ)-0-z.R*(w-p.mu)+(0+z.R*(w-p.mu))=0 by ring] at sc
 refine sc.congr' ?_
 filter_upwards [image_size hp hw fr] with ⟨q,n⟩ h
 dsimp [Function.comp_apply] at h ⊢
 have eq:=chi_cutGrade ((fr.rat n).inf q.k_rat) (fr.rat n) inf_le_left q.ξ
 have sz:size (block T w p n)=w-p.mu:=by
  rw [block,size_kernel _ _ ((Profile.right_nonneg ..).mpr hp.nonneg),
   Profile.mu_right,posPart_of_nonneg (sub_nonneg.mpr hw.le)]
 change H.chi (q.image p n) q.ξ=_ at eq
 rw [H.chi,h,cutChi,sz] at eq
 rw [deviation,H1,H.chi,h]
 field_simp [q.pos.ne']
 linear_combination eq
end Lens
end BSD.P2.Tape.K10.Far
end CurveBSD
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.SharedCat
open CurveBSD
open CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
open MonoidalCategory Transport.Rep
open Functor.LaxMonoidal Functor.OplaxMonoidal
section
variable [∀ i,MonoidalCategory (C i)] [U.Multiplicative]
namespace Ultra
instance:U.transport.P.IsMonoidal:=
 inferInstanceAs U.Bounded.IsMonoidal
variable [∀ i,TensorExact (C i)]
instance:U.transport.F.Monoidal:=(inferInstance:U.Q.Monoidal)
instance [∀ i,BraidedCategory (C i)]:U.transport.F.Braided:=
 (inferInstance:U.Q.Braided)
lemma tensor_refl (A B:U.UL):(U.refl A).tensor (U.refl B)=U.refl (A ⊗ B):=by
 apply iso_injective
 apply Iso.ext
 rw [tensor_iso_hom]
 change 𝟙 _ ≫ (𝟙 A ⊗ₘ 𝟙 B)=𝟙 _
 simp
lemma cut_tensor (A B:U.UL) (S : ∀ i,Subobject (A.rep i)) (T : ∀ i,Subobject (B.rep i)):
  U.cut (A ⊗ B) (fun i => (S i).tensor (T i))=(U.cut A S).tensor (U.cut B T):=by
 apply (U.sub_cut _ _).unique
 rw [← U.tensor_refl]
 exact (U.sub_cut _ S).tensor (U.sub_cut _ T)
end Ultra
end
namespace Transport.Rep
variable {U}
variable {X Y : ∀ i,C i} {A B:U.UL}
variable {x:U.Rep X A} {y:U.Rep Y B}
inductive OnNose {A:U.UL}:{X : ∀ i,C i} → U.Rep X A → Prop where
 | refl:OnNose (U.refl A)
variable [∀ i,MonoidalCategory (C i)] [U.Multiplicative] [∀ i,TensorExact (C i)]
end Transport.Rep
namespace Ultra
variable [∀ i,MonoidalCategory (C i)] [U.Multiplicative] [∀ i,TensorExact (C i)]
variable {J:Type*} [Finite J]
end Ultra
namespace Ultra
variable {A:Type*} [Category* A] (F : ∀ i,A ⥤ C i) (h:U.Lands F)
variable [∀ i,MonoidalCategory (C i)] [U.Multiplicative] [∀ i,TensorExact (C i)]
 [MonoidalCategory A] [∀ i,(F i).Monoidal]
end Ultra
namespace Transport.Rep
variable {U}
variable {J:Type*} {D:J → Type*} [∀ j,Category* (D j)] [∀ j,Abelian (D j)]
variable {V:Ultra D} {r:J → I} {F : ∀ j,C (r j) ⥤ D j}
 [∀ j,PreservesFiniteLimits (F j)] [∀ j,PreservesFiniteColimits (F j)]
 (h:U.Respects V r F)
variable {X Y : ∀ i,C i} {A B:U.UL}
variable {x:U.Rep X A} {y:U.Rep Y B}
variable [∀ i,MonoidalCategory (C i)] [U.Multiplicative] [∀ i,TensorExact (C i)]
 [∀ j,MonoidalCategory (D j)] [V.Multiplicative] [∀ j,TensorExact (D j)]
 [∀ j,(F j).Monoidal]
end Transport.Rep
end CurveBSD.BSD.SharedCat
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.SharedCat.Ultra
open CategoryTheory Limits
open Filter
open scoped ENNReal Topology
universe w v u
variable {I:Type w} {C:I → Type u}
variable [∀ i,Category.{v} (C i)] [∀ i,Abelian (C i)]
variable (U:Ultra C)
section
variable (K:Type*) [Ring K] [∀ i,Linear K (C i)]
lemma exists_linear : ∃ _l:Linear K U.UL,U.Q.Linear K:=
 ⟨_,Localization.functor_linear K U.Q U.bddLen.null.isoModSerre⟩
lemma exists_rawLinear : ∃ _l:Linear K U.Raw,U.rawQ.Linear K:=
 ⟨_,Localization.functor_linear K U.rawQ U.piLen.null.isoModSerre⟩
abbrev linear:Linear K U.UL:=(U.exists_linear K).choose
abbrev rawLinear:Linear K U.Raw:=(U.exists_rawLinear K).choose
lemma linear_Q:
  letI:=U.linear K
  U.Q.Linear K:=
 (U.exists_linear K).choose_spec
lemma linear_rawQ:
  letI:=U.rawLinear K
  U.rawQ.Linear K:=
 (U.exists_rawLinear K).choose_spec
end
variable (K:Type*) [DivisionRing K] [∀ i,Linear K (C i)]
instance:Linear K U.UL:=U.linear K
instance:Linear K U.Raw:=U.rawLinear K
instance:U.Q.Linear K:=U.linear_Q K
instance:U.rawQ.Linear K:=U.linear_rawQ K
instance:U.transport.IsLinear K:=⟨U.linear_Q K⟩
instance:U.rawTransport.IsLinear K:=
 ⟨inferInstanceAs (((⊤:ObjectProperty (∀ i,C i)).ι ⋙ U.rawQ).Linear K)⟩
section
variable {D:Type*} [Category* D] [Preadditive D] [Linear K D]
instance (F:U.Bdd ⥤ D) [F.Linear K]
  (h:U.bddLen.null.isoModSerre.IsInvertedBy F):(U.desc F h).Linear K:=by
 rw [← Functor.linear_comp_iff_of_essSurj K U.Q,Q_desc]
 infer_instance
instance (F:(∀ i,C i) ⥤ D) [F.Linear K]
  (h:U.piLen.null.isoModSerre.IsInvertedBy F):(U.rawDesc F h).Linear K:=by
 rw [← Functor.linear_comp_iff_of_essSurj K U.rawQ,rawQ_rawDesc]
 infer_instance
end
instance:U.incl.Linear K:=by
 rw [← Functor.linear_comp_iff_of_essSurj K U.Q,Q_incl]
 infer_instance
instance:U.toFin.Linear K:=
 (Functor.linear_comp_iff_of_faithful K _ (LengthInf.finite U.Raw).ι).mp
  (show U.incl.Linear K from inferInstance)
instance:U.fromFin.Linear K:=by
 have:U.finEquivalence.functor.Linear K:=inferInstanceAs (U.toFin.Linear K)
 exact inferInstanceAs (U.finEquivalence.inverse.Linear K)
instance:U.uniformInclusion.Linear K:=by
 unfold uniformInclusion
 infer_instance
instance:U.uniformQ.Linear K:=by
 unfold uniformQ
 infer_instance
variable {K}
variable (K)
end CurveBSD.BSD.SharedCat.Ultra
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit
open SharedCat P2.H
open CategoryTheory Limits MonoidalCategory
open Filter Topology
universe v
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
variable [CountablyIncomplete u]
abbrev atObj (c:FiberCat (U A u).UL) (X:(U A u).UL)
  (x:c.Fiber X):c.C:=⟨X,x⟩
structure Setup (A:I → Arith.{v}) (u:Ultrafilter I) [CountablyIncomplete u] where
 category:FiberCat (U A u).UL
 aboveData:OverArith category
 fiber (X:Fam A u):category.Fiber X.gen
 map {X Y} (f:X ⟶ Y):atObj category _ (fiber X) ⟶ atObj category _ (fiber Y)
 map_id X:map (𝟙 X)=𝟙 _
 map_comp {X Y Z} (f:X ⟶ Y) (g:Y ⟶ Z):map (f ≫ g)=map f ≫ map g
abbrev Setup.arith (s:Setup A u):=s.aboveData.arith
abbrev Setup.F (s:Setup A u):Fam A u ⥤ s.arith.C where
 obj X:=⟨_,s.fiber X⟩
 map:=s.map
 map_id:=s.map_id
 map_comp:=s.map_comp
instance (r:Setup A u):MonoidalCategory r.arith.C:=r.aboveData.iMonoidalCategoryC
instance (r:Setup A u):SymmetricCategory r.arith.C:=r.aboveData.iSymmetricCategoryC
instance (r:Setup A u):r.arith.η.Braided:=r.aboveData.iBraided
open Functor.LaxMonoidal
structure Receipt (A:I → Arith.{v}) (u:Ultrafilter I) [CountablyIncomplete u]
  [∀ i,FrameCompat (A i)] where
 r:Setup A u
 frameCompat':FrameCompat r.arith
 additive':r.F.Additive
 [braided':r.F.Braided]
 [bundle' : ∀ X,Bundle (r.F.obj X)]
 relaxed' (X:Fam A u):
  Relaxed (fun _ => 1) X.gen (fun i => cutD (X.rep i)) (cutD (r.F.obj X))
 generic_map' {X Y} (f:X ⟶ Y):
  r.arith.η.map (r.F.map f) =
   (U A u).arrow X.gen Y.gen (fun i => (A i).η.map (f.rep i))
 span' (B:r.arith.C) [Bundle B]:
  ∃ (X:Fam A u) (M:r.arith.C)
   (i:M ⟶ r.F.obj X) (p:M ⟶ B),Mono i∧Bundle (cokernel i)∧Epi p
 generic_ε':
  ε r.arith.η ≫ r.arith.η.map (ε r.F) =
   (U A u).arrow (𝟙_ _) (𝟙_ (Fam A u)).gen (fun i => ε (A i).η)
 generic_μ' (X Y:Fam A u):
  μ r.arith.η (r.F.obj X) (r.F.obj Y) ≫ r.arith.η.map (μ r.F X Y) =
   (U A u).arrow (X.gen ⊗ Y.gen) (X ⊗ Y).gen
    (fun i => μ (A i).η (X.rep i) (Y.rep i))
namespace Receipt
variable [∀ i,FrameCompat (A i)] (r:Receipt A u)
abbrev arith:Arith.{v}:=r.r.arith
abbrev F:Fam A u ⥤ r.arith.C:=r.r.F
instance:FrameCompat r.arith:=r.frameCompat'
instance:r.F.Additive:=r.additive'
instance:r.F.Braided:=r.braided'
instance (X):Bundle (r.F.obj X):=r.bundle' X
lemma span (B:r.arith.C) [Bundle B]:
  ∃ (X:Fam A u) (M:r.arith.C)
   (i:M ⟶ r.F.obj X) (p:M ⟶ B),Mono i∧Bundle (cokernel i)∧Epi p:=r.span' B
lemma relaxed (X:Fam A u):
  Relaxed (fun _ => 1) X.gen (fun i => cutD (X.rep i)) (cutD (r.F.obj X)):=
 r.relaxed' X
lemma generic_map {X Y} (f:X ⟶ Y):
  r.arith.η.map (r.F.map f) =
   (U A u).arrow X.gen Y.gen (fun i => (A i).η.map (f.rep i)):=
 r.generic_map' f
lemma generic_μ (X Y:Fam A u):
  μ r.arith.η (r.F.obj X) (r.F.obj Y) ≫ r.arith.η.map (μ r.F X Y) =
   (U A u).arrow (X.gen ⊗ Y.gen) (X ⊗ Y).gen
    (fun i => μ (A i).η (X.rep i) (Y.rep i)):=
 r.generic_μ' X Y
abbrev cut (X:Fam A u) (P : ∀ i,Cut (X.rep i)):
  Cut (r.F.obj X):=
 (U A u).cut X.gen P
variable (X:Fam A u)
lemma tendsto_mass:Tendsto (fun i => mass (X.rep i)) u (𝓝 (mass (r.F.obj X))):=
 X.mass_tends
lemma tendsto_deg:
  Tendsto (fun i => deg (X.rep i)) u (𝓝 (deg (r.F.obj X))):=by
 erw [← cutD_top (A:=r.arith) (r.F.obj X)]
 simp only [← cutD_top]
 simpa only [one_mul] using! (r.relaxed X).tendsto_top
lemma tendsto_H0 (a:ℝ):
  Tendsto (fun i => H0 (X.rep i) a) u (𝓝 (H0 (r.F.obj X) a)):=by
 rw [← neg_neg a]
 erw [← call_cutD (A:=r.arith) (r.F.obj X) (-a)]
 simp only [← call_cutD]
 simpa only [one_mul] using! (r.relaxed X).tendsto_call (-a)
lemma tendsto_H1 (a:ℝ):
  Tendsto (fun i => H1 (X.rep i) a) u (𝓝 (H1 (r.F.obj X) a)):=by
 rw [← neg_neg a]
 erw [← put_cutD (A:=r.arith) (r.F.obj X) (-a)]
 simp only [← put_cutD]
 simpa only [one_mul] using! (r.relaxed X).tendsto_put (-a)
lemma le_cut (P : ∀ i,Cut (X.rep i)) {f:I → ℝ} {a:ℝ}
  (ht:Tendsto f u (𝓝 a))
  (h : ∀ᶠ i in u,Rational (P i)∧f i≤cutDeg (P i)):
  Rational (r.cut X P)∧a≤cutDeg (r.cut X P):=by
 rw [← le_cutDegree, ← cutD_apply]
 refine (r.relaxed X).le P ht ?_
 refine h.mono fun i hi => ⟨(cutD_rat _).mpr hi.1, ?_⟩
 rw [one_mul,cutD_val hi.1]
 exact hi.2
lemma recover (Q:Cut (r.F.obj X)) (h:Rational Q):
  ∃ P,r.cut X P=Q∧(∀ᶠ i in u,Rational (P i)) ∧
   Tendsto (fun i => cutDeg (P i)) u (𝓝 (cutDeg Q)):=by
 obtain ⟨P,hP,hPr,t⟩:=(r.relaxed X).recover ((cutD_rat Q).mpr h)
 have hP' : ∀ᶠ i in u,Rational (X:=X.rep i) (P i):=
  hPr.mono fun i => (cutD_rat _).mp
 refine ⟨P,hP,hP',?_⟩
 rw [← cutD_val h]
 refine t.congr' ?_
 exact hP'.mono fun i hi => (one_mul _).trans (cutD_val hi)
lemma neutral_of_tendsto
  (h0:Tendsto (fun i => H0 (X.rep i) 0) u (𝓝 0))
  (h1:Tendsto (fun i => H1 (X.rep i) 0) u (𝓝 0)):
  Neutral (r.F.obj X):=by
 apply Semistable.neutral
 constructor
 · rw [SlopesLE,neg_zero]
   exact tendsto_nhds_unique (r.tendsto_H0 X 0) h0
 · rw [SlopesGE,neg_zero]
   exact tendsto_nhds_unique (r.tendsto_H1 X 0) h1
lemma neutral (h : ∀ᶠ i in u,Neutral (X.rep i)):Neutral (r.F.obj X):=by
 apply neutral_of_tendsto
 · apply tendsto_const_nhds.congr'
   filter_upwards [h] with i hi; simp [H0_neutral]
 · apply tendsto_const_nhds.congr'
   filter_upwards [h] with i hi; simp [H1_neutral _ le_rfl]
lemma clear [Neutral (r.F.obj X)] (P : ∀ i,Cut (X.rep i))
  (h : ∀ᶠ i in u,Clear (P i)):
  Clear (r.cut X P):=by
 obtain ⟨h₁,h₂⟩:=r.le_cut X P tendsto_const_nhds
  (h.mono fun i hi => ⟨hi.rational,hi.cutDeg_zero.ge⟩)
 exact ⟨h₁,(cutDeg_nonpos _).antisymm h₂⟩
section
variable (P Q : ∀ i,Cut (X.rep i))
lemma tendsto_size:
  Tendsto (fun i => size (P i)) u (𝓝 (size (r.cut X P))):=
 Ultra.std_tendsto_size X.gen P
lemma tendsto_dirDist:
  Tendsto (fun i => dirDist (P i) (Q i)) u
   (𝓝 (dirDist (r.cut X P) (r.cut X Q))):=
 Ultra.std_tendsto_dirDist X.gen P Q
lemma tendsto_dist:
  Tendsto (fun i => dist (P i) (Q i)) u (𝓝 (dist (r.cut X P) (r.cut X Q))):=
 Ultra.std_tendsto_dist X.gen P Q
lemma cut_top:r.cut X (fun _ => ⊤)=⊤:=(U A u).cut_top X.gen
lemma cut_bot:r.cut X (fun _ => ⊥)=⊥:=(U A u).cut_bot X.gen
lemma cut_inf:r.cut X (fun i => P i⊓Q i)=r.cut X P⊓r.cut X Q:=
 (U A u).cut_inf X.gen P Q
lemma cut_sup:r.cut X (fun i => P i⊔Q i)=r.cut X P⊔r.cut X Q:=
 (U A u).cut_sup X.gen P Q
variable {P Q}
lemma cut_le (h : ∀ᶠ i in u,P i≤Q i):r.cut X P≤r.cut X Q:=
 (U A u).cut_le X.gen h
lemma cut_congr (h : ∀ᶠ i in u,P i=Q i):r.cut X P=r.cut X Q:=
 (U A u).cut_congr X.gen h
end
lemma cut_tensor (Y:Fam A u) (P : ∀ i,Cut (X.rep i)) (Q : ∀ i,Cut (Y.rep i)):
  pushCut (μ r.F X Y) ((BSD.P2.H.tensorCut (r.cut X P) (r.cut Y Q))) =
   r.cut (X ⊗ Y) (fun i => (BSD.P2.H.tensorCut (P i) (Q i))):=by
 rw [tensorCut_eq_push,pushCut, ← Subobject.push_comp,generic_μ]
 unfold cut
 rw [← (U A u).cut_tensor X.gen Y.gen P Q]
 refine ((U A u).cut_push (X.gen ⊗ Y.gen) (X ⊗ Y).gen _ _).symm.trans ?_
 exact congrArg _ (funext fun i => (tensorCut_eq_push (P i) (Q i)).symm)
variable {X} {Y:Fam A u}
lemma cut_pushCut (f:X ⟶ Y) (P : ∀ i,Cut (X.rep i)):
  r.cut Y (fun i => pushCut (f.rep i) (P i))=pushCut (r.F.map f) (r.cut X P):=by
 unfold pushCut
 rw [generic_map]
 exact (U A u).cut_push X.gen Y.gen _ P
lemma cut_pullCut (f:X ⟶ Y) (P : ∀ i,Cut (Y.rep i)):
  r.cut X (fun i => pullCut (f.rep i) (P i))=pullCut (r.F.map f) (r.cut Y P):=by
 unfold pullCut
 rw [generic_map]
 exact (U A u).cut_pull X.gen Y.gen _ P
lemma map_congr {f g:X ⟶ Y} (h : ∀ᶠ i in u,f.rep i=g.rep i):
  r.F.map f=r.F.map g:=by
 apply generic_map_injective
 rw [generic_map,generic_map]
 exact (U A u).arrow_congr X.gen Y.gen (h.mono fun i => congrArg _)
lemma mono_map (f:X ⟶ Y) (h : ∀ᶠ i in u,Mono (f.rep i)):
  Mono (r.F.map f):=by
 rw [← mono_generic_iff,generic_map]
 exact (U A u).mono_arrow X.gen Y.gen (h.mono fun i _ => (A i).η.map_mono _)
lemma isIso_generic_map (f:X ⟶ Y)
  (h : ∀ᶠ i in u,IsIso ((A i).η.map (f.rep i))):
  IsIso (r.arith.η.map (r.F.map f)):=by
 rw [generic_map]
 exact (U A u).isIso_arrow X.gen Y.gen h
variable (X Y)
abbrev arrow
  (f : ∀ i,(A i).η.obj (X.rep i) ⟶ (A i).η.obj (Y.rep i)):
  r.arith.η.obj (r.F.obj X) ⟶ r.arith.η.obj (r.F.obj Y):=
 (U A u).arrow X.gen Y.gen f
lemma arrow_id:r.arrow X X (fun _ => 𝟙 _)=𝟙 _:=(U A u).arrow_id X.gen
lemma arrow_zero:r.arrow X Y (fun _ => 0)=0:=(U A u).arrow_zero X.gen Y.gen
lemma arrow_add (f g : ∀ i,(A i).η.obj (X.rep i) ⟶ (A i).η.obj (Y.rep i)):
  r.arrow X Y (fun i => f i+g i)=r.arrow X Y f+r.arrow X Y g:=
 (U A u).arrow_add X.gen Y.gen f g
lemma arrow_comp (Z:Fam A u)
  (f : ∀ i,(A i).η.obj (X.rep i) ⟶ (A i).η.obj (Y.rep i))
  (g : ∀ i,(A i).η.obj (Y.rep i) ⟶ (A i).η.obj (Z.rep i)):
  r.arrow X Y f ≫ r.arrow Y Z g=r.arrow X Z (fun i => f i ≫ g i):=
 (U A u).arrow_comp_arrow X.gen Y.gen Z.gen f g
lemma arrow_congr {f g : ∀ i,(A i).η.obj (X.rep i) ⟶ (A i).η.obj (Y.rep i)}
  (h : ∀ᶠ i in u,f i=g i):
  r.arrow X Y f=r.arrow X Y g:=
 (U A u).arrow_congr X.gen Y.gen h
lemma generic_map_arrow (f:X ⟶ Y):
  r.arith.η.map (r.F.map f)=r.arrow X Y (fun i => (A i).η.map (f.rep i)):=
 r.generic_map f
end Receipt
end CurveBSD.BSD.H.Bundles.ALimit
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit
open CurveBSD
open SharedCat P2.H
open CategoryTheory Limits MonoidalCategory
open Filter Topology
universe v
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
lemma imker {C:Type*} [Category* C] [Abelian C]
  {X Y Z:C} {f:X ⟶ Y} {g:Y ⟶ Z}:
  ExactPair f g ↔ imageSubobject f=kernelSubobject g:=by
 refine ⟨fun h => h.sc.exact_iff_image_eq_kernel.mp h.exact,fun h => ?_⟩
 refine ⟨Subobject.image_le_kernel_iff.mp h.le, ?_⟩
 exact (ShortComplex.exact_iff_image_eq_kernel _).mpr h
section Test
variable {B:Arith} {X Y Z:B.C} {f:X ⟶ Y} {g:Y ⟶ Z}
private def Test (f:X ⟶ Y) (g:Y ⟶ Z):Prop:=
 ∀ P:Cut Y,Rational P → cutDeg P≤cutDeg (pullCut f P)+cutDeg (pushCut g P)
private lemma test_of_isSES (h:IsSES f g):Test f g:=by
 have:=h.mono
 intro P hP
 calc
  cutDeg P=subdeg ((sat P).pull f)+subdeg ((sat P).push g):=by
   rw [subdeg_push g, ← subdeg_push_mono f,Subobject.push_pull,
    imker.mp h.toExactPair,inf_comm,add_sub_cancel,subdeg_sat]
  _≤_:=by
   have h':=add_le_add (subdeg_le_cutDeg ((sat P).pull f))
    (subdeg_le_cutDeg ((sat P).push g))
   rwa [liftCut_pull,liftCut_push,hP.liftCut_sat] at h'
private lemma isSES_of_test [Bundle X] [Bundle Z] (t:Test f g)
  (h:IsSES (B.η.map f) (B.η.map g)) (d:deg Y=deg X+deg Z):
  IsSES f g:=by
 have hf:=(mono_generic_iff f).mp h.mono
 have w:f ≫ g=0:=generic_map_injective (by rw [Functor.map_comp,h.zero,Functor.map_zero])
 have hd:subdeg (imageSubobject f)=deg X:=by rw [imageSubobject_mono,subdeg_mk]
 have e:liftCut (imageSubobject f)=liftCut (kernelSubobject g):=by
  rw [liftCut_image,liftCut_kernel,imker.mp h.toExactPair]
 have p:pullCut f (liftCut (kernelSubobject g))=⊤:=by
  rw [← e,liftCut_image,pullCut, ← Subobject.push_top,Subobject.pull_push,sup_top_eq]
 have q:pushCut g (liftCut (kernelSubobject g))=⊥:=by
  rw [liftCut_kernel,pushCut, ← Subobject.pull_bot,Subobject.push_pull,inf_bot_eq]
 have he:imageSubobject f=kernelSubobject g:=by
  refine eq_of_subdeg_le (Subobject.image_le_kernel_iff.mpr w) e
   ((subdeg_le_cutDeg _).trans ((t _ (rational_liftCut _)).trans ?_))
  rw [p,q,cutDeg_top,cutDeg_bot,hd,add_zero]
 refine ⟨imker.mpr he,hf,Subobject.image_eq_top_iff.mp (eq_of_subdeg_le le_top ?_ ?_)⟩
 · rw [liftCut_image,liftCut_top]
   exact Subobject.image_eq_top_iff.mpr h.epi
 · rw [subdeg_image, ← subdeg_kernelSubobject, ← he,hd,d,subdeg_top,add_sub_cancel_left]
end Test
namespace Receipt
variable [CountablyIncomplete u] [∀ i,FrameCompat (A i)] (r:Receipt A u)
 {X Y Z:Fam A u}
private lemma below_deg (X:Fam A u) (P : ∀ i,Cut (X.rep i))
  (h : ∀ᶠ i in u,Rational (P i)):
  Relaxed.Below u (fun i => cutDeg (P i)) (cutDeg (r.cut X P)):=
 .of_le fun _ ha => WithBot.coe_le_coe.mpr (r.le_cut X P tendsto_const_nhds (h.and ha)).2
private lemma test_map (f:X ⟶ Y) (g:Y ⟶ Z)
  (h : ∀ᶠ i in u,Test (f.rep i) (g.rep i)):
  Test (r.F.map f) (r.F.map g):=by
 intro Q hQ
 obtain ⟨P,rfl,hP,t⟩:=r.recover Y Q hQ
 rw [← cut_pullCut, ← cut_pushCut, ← WithBot.coe_le_coe,WithBot.coe_add]
 exact ((r.below_deg X _ (hP.mono fun _ hi => hi.pull _)).add
  (r.below_deg Z _ (hP.mono fun _ hi => hi.push _))).le t
   ((h.and hP).mono fun _ hi => hi.1 _ hi.2)
lemma isSES_map (f:X ⟶ Y) (g:Y ⟶ Z)
  (h : ∀ᶠ i in u,IsSES (f.rep i) (g.rep i)):
  IsSES (r.F.map f) (r.F.map g):=by
 refine isSES_of_test (r.test_map _ _ (h.mono fun _ => test_of_isSES)) ?_ ?_
 · have h':=h.mono fun i hi => hi.map (A i).η
   rw [generic_map,generic_map]
   refine ⟨imker.mpr ?_,(U A u).mono_arrow _ _ (h'.mono fun _ hi => hi.mono),
    (U A u).epi_arrow _ _ (h'.mono fun _ hi => hi.epi)⟩
   erw [← Ultra.cut_image, ← Ultra.cut_kernel]
   exact (U A u).cut_congr _ (h'.mono fun _ hi => imker.mp hi.toExactPair)
 · refine tendsto_nhds_unique ?_ ((r.tendsto_deg X).add (r.tendsto_deg Z))
   exact (r.tendsto_deg Y).congr' (h.mono fun _ hi => deg_shortExact hi.shortExact)
end Receipt
section Diamond
variable {B:Arith} {X Y Z W T:B.C}
open Subobject
private lemma cmp {f:X ⟶ T} {g:Y ⟶ T} (p:X ⟶ Y) (h:p ≫ g=f):
  imageSubobject f ≤ imageSubobject g := by
 rw [← h,image_comp, ← push_top g]
 exact push_mono g le_top
private lemma size_img (f:X ⟶ Y) [Mono f]:
  B.weight.size (imageSubobject f)=B.weight X:=by
 rw [Len.size_imageSubobject,Len.rk_of_mono]
private lemma eq_weight {P Q:Subobject T} (h:P≤Q):
  P=Q ↔ B.weight.size P=B.weight.size Q:=
 ⟨congrArg _,fun e => B.weight.eq_of_le_of_size_le B.weight_faithful h
  e.ge Contravariant.AddLECancellable⟩
private lemma exact_weight (f:X ⟶ Y) (g:Y ⟶ Z)
  [Mono f] [Epi g] (w:f ≫ g=0):
  ExactPair f g ↔ B.weight X+B.weight Z=B.weight Y:=by
 rw [imker,eq_weight (image_le_kernel_iff.mpr w),size_img,
  ← B.weight.size_kernel_add_rk g,Len.rk_of_epi,add_left_inj]
private lemma diamond (s:BinSum X Y)
  (x:X ⟶ T) (y:Y ⟶ T) (w:W ⟶ T) (z:Z ⟶ T)
  [Mono x] [Mono y] [Mono w] [Mono z]
  (a:W ⟶ X) (b:W ⟶ Y) (c:X ⟶ Z) (d:Y ⟶ Z)
  (ha:a ≫ x=w) (hb:b ≫ y=w) (hc:c ≫ z=x) (hd:d ≫ z=y):
  IsSES (s.lift a (-b)) (s.desc c d) ↔
   imageSubobject w=imageSubobject x⊓imageSubobject y ∧
   imageSubobject z=imageSubobject x⊔imageSubobject y:=by
 have:Mono (s.lift a (-b) ≫ s.fst ≫ x):=by
  rw [s.lift_fst_assoc,ha]
  infer_instance
 have:=mono_of_mono (s.lift a (-b)) (s.fst ≫ x)
 have hz:s.lift a (-b) ≫ s.desc c d=0:=by
  rw [s.lift_desc, ← cancel_mono z]
  simp [ha,hb,hc,hd]
 have e:imageSubobject z=imageSubobject x⊔imageSubobject y ↔ Epi (s.desc c d):=by
  rw [← image_eq_top_iff, ← (push_injective z).eq_iff,push_top,eq_comm,
   ← image_comp, ← push_top (s.desc c d ≫ z), ← s.subobj_top,BinSum.subobj,
   push_sup, ← push_comp, ← push_comp,s.inl_desc_assoc,s.inr_desc_assoc,hc,hd,
   push_top,push_top]
 have h:IsSES (s.lift a (-b)) (s.desc c d) ↔
   ExactPair (s.lift a (-b)) (s.desc c d)∧Epi (s.desc c d):=
  ⟨fun h => ⟨h.toExactPair,h.epi⟩,fun h => ⟨h.1,inferInstance,h.2⟩⟩
 rw [h,e]
 apply and_congr_left
 intro he
 have hs:B.weight s.pt=B.weight X+B.weight Y:=
  (B.weight.len_iso (s.iso (BinSum.std ..))).trans (B.weight.len_biprod ..)
 have hm:=B.weight.size_inf_add_size_sup (imageSubobject x) (imageSubobject y)
 rw [← e.mpr he,size_img,size_img,size_img] at hm
 rw [exact_weight _ _ hz,hs, ← hm,add_left_inj,
  eq_weight (le_inf (cmp a ha) (cmp b hb)),size_img]
end Diamond
namespace Receipt
variable [CountablyIncomplete u] [∀ i,FrameCompat (A i)] (r:Receipt A u)
def Realizes (X:Fam A u) (S : ∀ i,Subobject (X.rep i)) (s:Subobject (r.F.obj X)):
  Prop:=
 ∃ (Y:Fam A u) (f:Y ⟶ X),
  (∀ᶠ i in u,Mono (f.rep i)∧imageSubobject (f.rep i)=S i) ∧
  imageSubobject (r.F.map f)=s
variable {r} {X Y Z:Fam A u}
variable {S T : ∀ i,Subobject (X.rep i)} {s t:Subobject (r.F.obj X)}
omit [CountablyIncomplete u] [∀ i,FrameCompat (A i)] in
private lemma factor {f:Y ⟶ X} {g:Z ⟶ X}
  (hf : ∀ᶠ i in u,Mono (f.rep i)∧imageSubobject (f.rep i)=S i)
  (hg : ∀ᶠ i in u,Mono (g.rep i)∧imageSubobject (g.rep i)=T i)
  (h : ∀ᶠ i in u,S i≤T i):
  ∃ k:Y ⟶ Z, ∀ᶠ i in u,k.rep i ≫ g.rep i=f.rep i:=by
 classical
 let P (i) := ∃ k,k ≫ g.rep i=f.rep i
 have hp : ∀ᶠ i in u,P i:=by
  filter_upwards [hf,hg,h] with i ⟨_,h₁⟩ ⟨_,h₂⟩ hi
  rw [← h₁, ← h₂,imageSubobject_mono,imageSubobject_mono] at hi
  exact ⟨_,Subobject.ofMkLEMk_comp hi⟩
 refine ⟨⟨fun i => if h:P i then h.choose else 0⟩, ?_⟩
 filter_upwards [hp] with i hi
 simpa only [dite_eq_left hi] using hi.choose_spec
private lemma square {f:Y ⟶ X} {g:Z ⟶ X} {k:Y ⟶ Z}
  (h : ∀ᶠ i in u,k.rep i ≫ g.rep i=f.rep i):
  r.F.map k ≫ r.F.map g=r.F.map f:=by
 rw [← r.F.map_comp]
 exact r.map_congr h
lemma Realizes.le (hs:r.Realizes X S s) (ht:r.Realizes X T t)
  (h : ∀ᶠ i in u,S i≤T i):
  s≤t:=by
 obtain ⟨Y,f,hf,rfl⟩:=hs
 obtain ⟨Z,g,hg,rfl⟩:=ht
 obtain ⟨k,hk⟩:=factor hf hg h
 exact cmp _ (square hk)
lemma Realizes.eq (hs:r.Realizes X S s) (ht:r.Realizes X T t)
  (h : ∀ᶠ i in u,S i=T i):
  s=t:=
 (hs.le ht (h.mono fun _ => Eq.le)).antisymm (ht.le hs (h.mono fun _ => Eq.ge))
lemma realizes_top (r:Receipt A u) (X:Fam A u):r.Realizes X (fun _ => ⊤) ⊤:=by
 refine ⟨X,𝟙 X, .of_forall fun i => ?_, ?_⟩
 · change Mono (𝟙 (X.rep i))∧imageSubobject (𝟙 (X.rep i))=⊤
   exact ⟨inferInstance,Subobject.image_eq_top_iff.mpr inferInstance⟩
 · rw [Subobject.image_eq_top_iff,r.F.map_id]
   infer_instance
lemma Realizes.tendsto_deg (hs:r.Realizes X S s):
  Tendsto (fun i => deg (S i:(A i).C)) u (𝓝 (deg (s:r.arith.C))):=by
 obtain ⟨Y,f,hf,rfl⟩:=hs
 have:=r.mono_map f (hf.mono fun _ hi => hi.1)
 rw [imageSubobject_mono]
 change Tendsto _ _ (𝓝 (subdeg _))
 rw [subdeg_mk]
 refine (r.tendsto_deg Y).congr' ?_
 filter_upwards [hf] with i ⟨_,hi⟩
 rw [← hi,imageSubobject_mono]
 exact (subdeg_mk _).symm
lemma inf_sup {P Q : ∀ i,Subobject (X.rep i)} {p q:Subobject (r.F.obj X)}
  (hs:r.Realizes X S s) (ht:r.Realizes X T t)
  (hp:r.Realizes X P p) (hq:r.Realizes X Q q)
  (hi : ∀ᶠ i in u,P i=S i⊓T i) (hu : ∀ᶠ i in u,Q i=S i⊔T i):
  p=s⊓t∧q=s⊔t:=by
 obtain ⟨Y,f,hf,rfl⟩:=hs
 obtain ⟨Z,g,hg,rfl⟩:=ht
 obtain ⟨W,w,hw,rfl⟩:=hp
 obtain ⟨V,v,hv,rfl⟩:=hq
 obtain ⟨a,ha⟩:=factor hw hf (hi.mono fun _ h => h.le.trans inf_le_left)
 obtain ⟨b,hb⟩:=factor hw hg (hi.mono fun _ h => h.le.trans inf_le_right)
 obtain ⟨c,hc⟩:=factor hf hv (hu.mono fun _ h => le_sup_left.trans h.ge)
 obtain ⟨d,hd⟩:=factor hg hv (hu.mono fun _ h => le_sup_right.trans h.ge)
 have:=r.mono_map f (hf.mono fun _ h => h.1)
 have:=r.mono_map g (hg.mono fun _ h => h.1)
 have:=r.mono_map w (hw.mono fun _ h => h.1)
 have:=r.mono_map v (hv.mono fun _ h => h.1)
 let e:=BinSum.std Y Z
 refine (diamond (e.image r.F) _ _ _ _ _ _ _ _
  (square ha) (square hb) (square hc) (square hd)).mp ?_
 rw [← r.F.map_neg, ← e.image_lift, ← e.image_desc]
 apply isSES_map
 filter_upwards [hf,hg,hw,hv,ha,hb,hc,hd,hi,hu] with i ⟨_,i₁⟩ ⟨_,i₂⟩ ⟨_,i₃⟩ ⟨_,i₄⟩
  ha hb hc hd hi hu
 exact (diamond (e.image (Fam.ev A u i)) _ _ _ _ _ _ _ _ ha hb hc hd).mpr
  (by rw [i₁,i₂,i₃,i₄,hi,hu]; exact ⟨rfl,rfl⟩)
lemma Realizes.exists_ge (hs:r.Realizes X S s)
  (hfull : ∀ᶠ i in u,liftCut (S i)=⊤) (ht : ∀ᶠ i in u,S i≤T i):
  ∃ t,r.Realizes X T t:=by
 obtain ⟨Y,f,hf,-⟩:=hs
 let W:Fam A u:={
  rep:=fun i => T i
  bundle:=fun i => by infer_instance
  bound:=by
   obtain ⟨m,h⟩:=X.bound
   exact ⟨m,h.mono fun i hi => (mass_le_of_mono (T i).arrow).trans hi⟩
  h0:=X.h0.of_le (fun _ => .of_forall fun _ => H0_sub_le ..)
  h1:=by
   refine Y.h1.of_le (fun a => ?_)
   filter_upwards [hf,hfull,ht] with i ⟨_,he⟩ hs hi
   have hmk:Subobject.mk (f.rep i)≤Subobject.mk (T i).arrow:=by
    rw [← imageSubobject_mono (f.rep i),he,Subobject.mk_arrow]
    exact hi
   let k:=Subobject.ofMkLEMk _ _ hmk
   let G:=(A i).η
   have hk:Epi (G.map k):=by
    have htop:imageSubobject (G.map (f.rep i))=⊤:=by
     rw [← liftCut_image,he,hs]
    rw [← Subobject.ofMkLEMk_comp hmk,G.map_comp,Subobject.image_comp] at htop
    rw [← Subobject.image_eq_top_iff]
    exact (Subobject.push_injective (G.map (T i).arrow))
     (le_antisymm (Subobject.push_mono _ le_top) (le_top.trans_eq htop.symm))
   exact H1_le_of_genEpi k a }
 let g:W ⟶ X:=⟨fun i => (T i).arrow⟩
 refine ⟨_,W,g,.of_forall fun i => ?_,rfl⟩
 change Mono (T i).arrow∧imageSubobject (T i).arrow=T i
 rw [imageSubobject_mono,Subobject.mk_arrow]
 exact ⟨inferInstance,rfl⟩
lemma Realizes.inf_sup_of_lower {D : ∀ i,Subobject (X.rep i)}
  {d:Subobject (r.F.obj X)}
  (hd:r.Realizes X D d) (hfull : ∀ᶠ i in u,liftCut (D i)=⊤)
  (hs:r.Realizes X S s) (ht:r.Realizes X T t)
  (hds : ∀ᶠ i in u,D i≤S i) (hdt : ∀ᶠ i in u,D i≤T i):
  r.Realizes X (fun i => S i⊓T i) (s⊓t) ∧
  r.Realizes X (fun i => S i⊔T i) (s⊔t):=by
 obtain ⟨p,hp⟩:=hd.exists_ge (T:=fun i => S i⊓T i) hfull
  ((hds.and hdt).mono fun _ h => le_inf h.1 h.2)
 obtain ⟨q,hq⟩:=hd.exists_ge (T:=fun i => S i⊔T i) hfull
  (hds.mono fun _ h => h.trans le_sup_left)
 obtain ⟨rfl,rfl⟩:=inf_sup hs ht hp hq (.of_forall fun _ => rfl) (.of_forall fun _ => rfl)
 exact ⟨hp,hq⟩
end Receipt
end CurveBSD.BSD.H.Bundles.ALimit
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit.Receipt
open CurveBSD
open SharedCat P2.H
open CategoryTheory Limits MonoidalCategory
open Filter Topology
section
variable {B:Arith} {X:B.C}
private def Value (S T:Subobject X) (a:ℝ):ℝ:=
 subdeg T-subdeg S-a*dist (liftCut S) (liftCut T)
private lemma test_left (S:Subobject X) (a:ℝ):
  ∃ T,H1 (S:B.C) a=Value S T a:=by
 obtain ⟨W,hW⟩:=exists_subchi_eq (S:B.C) a
 refine ⟨W.push S.arrow, ?_⟩
 rw [H1, ← hW, ← subchi_push_of_mono S.arrow]
 have h:W.push S.arrow≤S:=
  (Subobject.push_mono _ le_top).trans_eq (Subobject.push_arrow_top _)
 rw [Value,dist_eq_size_sub (liftCut_mono h),size_liftCut,size_liftCut]
 unfold subchi chi subdeg
 ring
private lemma test_right (S:Subobject X) (a:ℝ):
  ∃ T,H0 S.quot (-a)=Value S T a:=by
 obtain ⟨W,hW⟩:=exists_subchi_eq S.quot (-a)
 refine ⟨W.pull S.proj, ?_⟩
 rw [← hW,eq_sub_of_add_eq' (subchi_pull_proj S W (-a)).symm]
 have h:S≤W.pull S.proj:=
  (Subobject.pull_proj_bot S).symm.trans_le (Subobject.pull_mono _ bot_le)
 rw [Value,dist_comm,dist_eq_size_sub (liftCut_mono h),size_liftCut,size_liftCut]
 unfold subchi chi subdeg
 ring
end
universe v
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
 [CountablyIncomplete u] [∀ i,FrameCompat (A i)] (r:Receipt A u)
 (X:Fam A u) (S : ∀ i,Subobject (X.rep i))
def Attains:Prop:=
 Tendsto (fun i => subdeg (S i)) u
  (𝓝 (cutDeg (r.cut X (fun i => liftCut (S i)))))
variable {r X S}
private lemma Attains.bound (h:r.Attains X S) {ε:ℝ} (hε:0<ε):
  ∃ a, ∀ᶠ i in u, ∀ T,Value (S i) T a<ε:=by
 by_contra hn
 let p (n:ℕ) (i:I) T:=ε≤Value (S i) T n
 have hp (n:ℕ) : ∀ᶠ i in u, ∃ T, ∀ m≤n,p m i T:=by
  have hb : ∀ᶠ i in u, ¬∀ T,Value (S i) T n<ε:=
   Ultrafilter.eventually_not.mpr fun k => hn ⟨_,k⟩
  filter_upwards [hb] with i hi
  push Not at hi
  obtain ⟨T,hT⟩:=hi
  exact ⟨T,fun m hm => hT.trans (sub_le_sub_left
   (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) dist_nonneg) _)⟩
 obtain ⟨T,hT⟩:=CountablyIncomplete.realize u p hp
 let P:=r.cut X (fun i => liftCut (S i))
 let Q:=r.cut X (fun i => liftCut (T i))
 unfold Attains at h
 have hb (n:ℕ):cutDeg P+n*dist P Q+ε≤cutDeg Q:=by
  refine (r.le_cut X _ ((h.add ((r.tendsto_dist X _ _).const_mul _)).add_const _) ?_).2
  filter_upwards [hT n] with i hi
  refine ⟨rational_liftCut _,le_trans ?_ (subdeg_le_cutDeg _)⟩
  unfold p Value at hi
  linarith only [hi]
 have e:P=Q:=by
  by_contra! ne
  obtain ⟨n,hn⟩:=exists_nat_gt ((cutDeg Q-cutDeg P)/dist P Q)
  linarith only [hb n,hε,(div_lt_iff₀ (dist_pos.mpr ne)).mp hn]
 rw [e,dist_self] at hb
 linarith only [hb 0,hε]
lemma Attains.left (h:r.Attains X S):
  Tail u (fun i => H1 (S i:(A i).C)):=by
 intro ε hε
 obtain ⟨a,ha⟩:=h.bound hε
 refine ⟨a,ha.mono fun i hi => ?_⟩
 obtain ⟨T,e⟩:=test_left (S i) a
 exact e.trans_lt (hi T)
lemma Attains.right (h:r.Attains X S):
  Tail u (fun i => H0 (S i).quot):=by
 intro ε hε
 obtain ⟨a,ha⟩:=h.bound hε
 refine ⟨-a,ha.mono fun i hi => ?_⟩
 obtain ⟨T,e⟩:=test_right (S i) a
 exact e.trans_lt (hi T)
def Presented (r:Receipt A u) (X:Fam A u) (s:Subobject (r.F.obj X)):Prop:=
 ∃ (Y Z:Fam A u) (f:Y ⟶ X) (g:X ⟶ Z),
  IsSES (r.F.map f) (r.F.map g)∧imageSubobject (r.F.map f)=s
private lemma parts (r:Receipt A u) (hs : ∀ i,Saturated (S i))
  (hf:Tail u (fun i => H1 (S i:(A i).C)))
  (hg:Tail u (fun i => H0 (S i).quot)):
  r.Attains X S ∧
  r.Realizes X S (sat (r.cut X fun i => liftCut (S i))) ∧
  r.Presented X (sat (r.cut X fun i => liftCut (S i))):=by
 obtain ⟨m,h⟩:=X.bound
 let Y:Fam A u:={
  rep:=fun i => S i
  bundle:=fun _ => inferInstance
  bound:=⟨m,h.mono fun i hi => (mass_le_of_mono (S i).arrow).trans hi⟩
  h0:=X.h0.of_le fun _ => .of_forall fun _ => H0_sub_le ..
  h1:=hf }
 let Z:Fam A u:={
  rep:=fun i => (S i).quot
  bundle:=fun i => (hs i).bundle
  bound:=⟨m,h.mono fun i hi => (mass_le_of_epi (S i).proj).trans hi⟩
  h0:=hg
  h1:=X.h1.of_le fun _ => .of_forall fun _ => H1_quot_le .. }
 let f:Y ⟶ X:=⟨fun i => (S i).arrow⟩
 let g:X ⟶ Z:=⟨fun i => (S i).proj⟩
 have e (i):IsSES (f.rep i) (g.rep i):=IsSES.cokernel (S i).arrow
 have t:=r.isSES_map f g (.of_forall e)
 have hf' (i):imageSubobject (f.rep i)=S i:=
  (imageSubobject_mono (S i).arrow).trans (Subobject.mk_arrow _)
 have hr:r.Realizes X S (imageSubobject (r.F.map f)):=
  ⟨Y,f, .of_forall fun i => ⟨(e i).mono,hf' i⟩,rfl⟩
 have hs':Saturated (imageSubobject (r.F.map f)):=by
  rw [imker.mp t.toExactPair]
  exact saturated_kernel _
 have k:liftCut (imageSubobject (r.F.map f))=r.cut X fun i => liftCut (S i):=by
  rw [liftCut_image, ← Subobject.push_top, ← cut_top r Y, ← pushCut, ← cut_pushCut]
  apply cut_congr
  exact .of_forall fun i => by rw [← hf' i,liftCut_image,pushCut,Subobject.push_top]
 unfold Attains
 rw [← k,hs'.cutDeg_liftCut,hs'.sat_liftCut]
 exact ⟨hr.tendsto_deg,hr,Y,Z,f,g,t,rfl⟩
lemma sat_represented (P : ∀ i,Cut (X.rep i)) (hp : ∀ᶠ i in u,Rational (P i))
  (ht:Tendsto (fun i => cutDeg (P i)) u (𝓝 (cutDeg (r.cut X P)))):
  r.Realizes X (fun i => sat (P i)) (sat (r.cut X P)) ∧
  r.Presented X (sat (r.cut X P)):=by
 have e:=r.cut_congr X (hp.mono fun i hi => hi.liftCut_sat)
 rw [← e] at ht ⊢
 have h:r.Attains X (fun i => sat (P i)):=ht
 exact (r.parts (fun _ => saturated_sat _) h.left h.right).2
lemma presented {s:Subobject (r.F.obj X)} (hs:Saturated s):
  r.Presented X s:=by
 obtain ⟨P,e,hp,ht⟩:=r.recover X _ (rational_liftCut s)
 rw [← e] at ht
 rw [← hs.sat_liftCut, ← e]
 exact (sat_represented P hp ht).2
end CurveBSD.BSD.H.Bundles.ALimit.Receipt
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.H.Bundles.ALimit
open CurveBSD
open SharedCat P2.H
open CategoryTheory Limits MonoidalCategory
open Filter Topology
universe v
variable {I:Type v} {A:I → Arith.{v}} {u:Ultrafilter I}
variable {d e : ∀ i,Depth (A i)}
def CostBound (u:Ultrafilter I) (d : ∀ i,Depth (A i)):Prop:=
 ∃ M, ∀ᶠ i in u,(d i).cost≤M
lemma CostBound.of_tendsto {a:ℝ} (h:Tendsto (fun i => (d i).cost) u (𝓝 a)):
  CostBound u d:=
 ⟨a+1,h.eventually (ge_mem_nhds (lt_add_one _))⟩
lemma CostBound.zero:CostBound (A:=A) u (fun _ => 0):=
 ⟨0,by simp⟩
lemma CostBound.add (hd:CostBound u d) (he:CostBound u e):
  CostBound u (fun i => d i+e i):=by
 obtain ⟨m,h⟩:=hd
 obtain ⟨n,k⟩:=he
 refine ⟨m+n, ?_⟩
 filter_upwards [h,k] with i hi ki
 rw [Depth.cost_add]
 exact add_le_add hi ki
lemma CostBound.mono (he:CostBound u e) (h : ∀ᶠ i in u,d i≤e i):
  CostBound u d:=by
 obtain ⟨n,k⟩:=he
 exact ⟨n,(h.and k).mono fun _ h => (Depth.cost_mono h.1).trans h.2⟩
namespace CostBound
section
variable {B:Arith} (D:Depth B)
private def linverse:B.C:=D.functor.objPreimage (𝟙_ B.C)
private def linverseIso:linverse D ⊗ D.obj ≅ 𝟙_ B.C:=
 D.functor.objObjPreimageIso (𝟙_ B.C)
private lemma mass_linverse:mass (linverse D)=1:=by
 rw [← D.mass_tensor_obj,mass_iso (linverseIso D),mass_unit]
private lemma linverse_bundle:Bundle (linverse D):=by
 have b:=Bundle.of_mono (linverseIso D).hom inferInstance
 refine bundle_iff_hom.mpr fun X hX f => D.functor.map_injective ?_
 rw [D.functor.map_zero]
 have h:Torsion (X ⊗ D.obj):=by rw [← mass_eq_zero,D.mass_tensor_obj]; exact mass_eq_zero.mpr hX
 exact b.eq_zero_of_torsion h _
noncomputable local instance projection2565L74p1:BsdAux.TypeOf (@linverse_bundle) := @linverse_bundle
private def downIso:(D.down (linverse D):B.C) ≅ 𝟙_ _:=
 (asIso (D.lift (linverse D))).symm ≪≫ linverseIso D
private lemma linverse_h0 {m : ℝ} (h : D.cost ≤ m) :
  H0 (linverse D) (-m)=0:=by
 rw [← add_sub_cancel_right (-m) D.cost, ← D.H0_down (linverse D),H0_iso (downIso D),H0_neutral,
  max_eq_right (show -m+D.cost≤0 by linarith),zero_mul]
private lemma linverse_h1:H1 (linverse D) 0=0:=by
 rw [← sub_self D.cost, ← D.H1_down (linverse D),H1_iso (downIso D),H1_neutral _ D.cost_nonneg]
 exact (sub_self _).symm
private lemma obj_h0:H0 D.obj 0=0:=by
 rw [Depth.obj, ← D.down_unit,D.H0_down (𝟙_ _),H0_neutral,
  max_eq_right (sub_nonpos.mpr D.cost_nonneg),zero_mul]
private lemma obj_h1 {m : ℝ} (h : D.cost ≤ m) : H1 D.obj m = 0 := by
 rw [Depth.obj, ← D.down_unit,D.H1_down (𝟙_ _),H1_neutral _ (sub_nonneg.mpr h)]
end
abbrev line (hd:CostBound u d):Fam A u where
 rep i:=(d i).obj
 bundle _:=inferInstance
 bound:=⟨1, .of_forall fun _ => (Depth.mass_obj _).le⟩
 h0 := .of_zero 0 (by simp [obj_h0])
 h1:=by
  obtain ⟨m,h⟩:=hd
  exact .of_zero m (tendsto_const_nhds.congr' (h.mono fun i hi => (obj_h1 (d i) hi).symm))
private def dual (hd:CostBound u d):Fam A u where
 rep i:=linverse (d i)
 bundle _:=linverse_bundle _
 bound:=⟨1, .of_forall fun _ => (mass_linverse _).le⟩
 h0:=by
  obtain ⟨m,h⟩:=hd
  exact .of_zero (-m) (tendsto_const_nhds.congr' (h.mono fun i hi => (linverse_h0 (d i) hi).symm))
 h1 := .of_zero 0 (by simp [linverse_h1])
variable [∀ i,FrameCompat (A i)]
lemma has_dual (hd:CostBound u d):
  ∃ L:Fam A u,Nonempty (L ⊗ hd.line ≅ 𝟙_ _):=
 ⟨hd.dual,⟨Fam.iso _ _ (fun i => linverseIso (d i))⟩⟩
abbrev inc (hd:CostBound u d):
  hd.line ⟶ 𝟙_ _:=⟨fun i => (d i).ι⟩
abbrev tr (hd:CostBound u d) (X:Fam A u):
  X ⊗ hd.line ⟶ X:=X ◁ hd.inc ≫ (ρ_ X).hom
lemma tr_rep (hd:CostBound u d) (X:Fam A u) (i):
  (hd.tr X).rep i=(d i).tr (X.rep i):=rfl
end CostBound
namespace Receipt
section
variable {B:Arith} {X L:B.C}
private lemma equiv (e:L ⊗ X ≅ 𝟙_ _):
  (tensorRight X).IsEquivalence:=by
 let eq {L X:B.C} (i:L ⊗ X ≅ 𝟙_ _):
   tensorRight L ⋙ tensorRight X ≅ 𝟭 _:=
  (tensorRightTensor _ _).symm ≪≫ (tensoringRight _).mapIso i ≪≫ rightUnitorNatIso _
 exact .mk' _ (eq (β_ _ _ ≪≫ e)).symm (eq e)
private lemma depth_of (f:X ⟶ 𝟙_ _) [Mono f] [IsIso (B.η.map f)]
  (e:L ⊗ X ≅ 𝟙_ _):
  ∃ D:Depth B, ∃ a:D.obj ≅ X,a.hom ≫ f=D.ι:=by
 let i:=Subobject.underlyingIso f
 let D:Depth B:={
  sub:=Subobject.mk f
  isEquivalence:=equiv (whiskerLeftIso _ i ≪≫ e)
  full:=by rw [← Subobject.underlyingIso_hom_comp_eq_mk,Functor.map_comp]; infer_instance }
 exact ⟨D,i,Subobject.underlyingIso_hom_comp_eq_mk _⟩
end
open Functor.Monoidal
variable [CountablyIncomplete u] [∀ i,FrameCompat (A i)] (r:Receipt A u)
lemma depth_exists (hd:CostBound u d):
  ∃ D:Depth r.arith, ∃ a:D.obj ≅ r.F.obj hd.line,
   a.hom ≫ r.F.map hd.inc ≫ (εIso r.F).inv=D.ι:=by
 obtain ⟨L,⟨e⟩⟩:=hd.has_dual
 have:=r.mono_map hd.inc (.of_forall fun i => inferInstanceAs (Mono (d i).ι))
 have hi:=r.isIso_generic_map hd.inc (.of_forall fun i => (d i).full)
 have:IsIso (r.arith.η.map (r.F.map hd.inc ≫ (εIso r.F).inv)):=by
  rw [Functor.map_comp]
  exact IsIso.comp_isIso' hi (r.arith.η.map_isIso (εIso r.F).inv)
 exact depth_of _ (μIso r.F L hd.line ≪≫ r.F.mapIso e ≪≫ (εIso r.F).symm)
open scoped Classical in
def depth (d : ∀ i,Depth (A i)):Depth r.arith:=
 if hd:CostBound u d then (r.depth_exists hd).choose else 0
lemma depth_line (hd:CostBound u d):
  ∃ a:(r.depth d).obj ≅ r.F.obj hd.line,
   a.hom ≫ r.F.map hd.inc ≫ (εIso r.F).inv=(r.depth d).ι:=by
 rw [depth,dite_eq_left hd]
 exact (r.depth_exists hd).choose_spec
lemma tendsto_cost (hd:CostBound u d):
  Tendsto (fun i => (d i).cost) u (𝓝 (r.depth d).cost):=by
 obtain ⟨a, -⟩:=r.depth_line hd
 rw [Depth.cost,deg_iso a]
 exact (r.tendsto_deg hd.line).neg
variable (X Y:Fam A u)
lemma depth_tr (hd:CostBound u d):
  ∃ a:r.F.obj X ⊗ (r.depth d).obj ≅ r.F.obj (X ⊗ hd.line),
   a.hom ≫ r.F.map (hd.tr X)=(r.depth d).tr (r.F.obj X):=by
 obtain ⟨a,ha⟩:=r.depth_line hd
 refine ⟨whiskerLeftIso _ a ≪≫ μIso r.F X hd.line, ?_⟩
 rw [Iso.trans_hom,whiskerLeftIso_hom,μIso_hom,Category.assoc,CostBound.tr,
  Functor.map_comp, ← Functor.LaxMonoidal.μ_natural_right_assoc,map_rightUnitor,
  μ_δ_assoc, ← whiskerLeft_comp_assoc, ← whiskerLeft_comp_assoc,Depth.tr, ← ha,
  Category.assoc,εIso_inv]
lemma carries (hd:CostBound u d) (he:CostBound u e)
  (f : ∀ i,GenHom (X.rep i) (Y.rep i))
  (h : ∀ᶠ i in u,Carries (d i) (e i) (f i)):
  Carries (r.depth d) (r.depth e) (r.arrow X Y f):=by
 classical
 let g:X ⊗ hd.line ⟶ Y ⊗ he.line:=
  ⟨fun i => if hi:Carries (d i) (e i) (f i) then hi.choose else 0⟩
 obtain ⟨x,hx⟩:=r.depth_tr X hd
 obtain ⟨y,hy⟩:=r.depth_tr Y he
 refine ⟨x.hom ≫ r.F.map g ≫ y.inv, ?_⟩
 rw [← hx, ← hy,Category.assoc,Category.assoc,Iso.inv_hom_id_assoc,
  ← r.F.map_comp,Functor.map_comp,r.arith.η.map_comp,Category.assoc,
  generic_map_arrow,generic_map_arrow,arrow_comp]
 refine congrArg _ (r.arrow_congr _ _ ?_)
 filter_upwards [h] with i hi
 rw [Fam.comp_rep,CostBound.tr_rep,CostBound.tr_rep]
 simpa only [g,dite_eq_left hi] using hi.choose_spec
lemma Realizes.onSub {r:Receipt A u} {X:Fam A u} {S s}
  (hs:r.Realizes X S s) (hd:CostBound u d):
  r.Realizes X (fun i => (d i).onSub (S i)) ((r.depth d).onSub s):=by
 obtain ⟨Y,f,hf,rfl⟩:=hs
 obtain ⟨a,ha⟩:=r.depth_tr Y hd
 refine ⟨_,hd.tr Y ≫ f, ?_, ?_⟩
 · filter_upwards [hf] with i ⟨_,h⟩
   rw [← h,Depth.onSub_image]
   exact ⟨inferInstanceAs (Mono ((d i).tr (Y.rep i) ≫ f.rep i)),rfl⟩
 · rw [Depth.onSub_image, ← ha,Category.assoc a.hom,Subobject.image_comp_epi a.hom,
    ← r.F.map_comp]
lemma realizes_down (hd:CostBound u d):
  r.Realizes X (fun i => (d i).down (X.rep i)) ((r.depth d).down (r.F.obj X)):=by
 have z:=(r.realizes_top X).onSub hd
 erw [(r.depth d).onSub_top (r.F.obj X)] at z
 simpa only [Depth.onSub_top] using! z
@[simp] lemma depth_zero:r.depth (fun _ => 0)=0:=by
 rw [← Depth.cost_eq_zero]
 exact tendsto_nhds_unique (r.tendsto_cost CostBound.zero) (by simp)
private lemma sub_eq (D:Depth r.arith):
  D.sub=(D.down (r.F.obj (𝟙_ _))).push (εIso r.F).inv:=by
 rw [D.push_down_of_epi,D.down_unit]
lemma depth_add (hd:CostBound u d) (he:CostBound u e):
  r.depth (fun i => d i+e i)=r.depth d+r.depth e:=by
 apply Depth.ext
 rw [sub_eq,sub_eq,Depth.add_down]
 exact congrArg _ ((r.realizes_down _ (hd.add he)).eq
  ((r.realizes_down _ hd).onSub he) (.of_forall fun _ => Depth.add_down ..))
private lemma down_anti {B:Arith} {D E:Depth B} (h:D≤E) (X:B.C):
  E.down X≤D.down X:=by
 simpa only [Depth.onSub_top] using Depth.onSub_anti h (⊤:Subobject X)
lemma depth_le (he:CostBound u e) (h : ∀ᶠ i in u,d i≤e i):
  r.depth d≤r.depth e:=by
 rw [Depth.le_def,sub_eq,sub_eq]
 exact Subobject.push_mono _ ((r.realizes_down _ he).le
  (r.realizes_down _ (he.mono h)) (h.mono fun _ hi => down_anti hi _))
lemma depth_congr (h : ∀ᶠ i in u,d i=e i):
  r.depth d=r.depth e:=by
 have h₁:=h.mono fun _ hi => hi.le
 have h₂:=h.mono fun _ hi => hi.ge
 by_cases he:CostBound u e
 · exact (r.depth_le he h₁).antisymm (r.depth_le (he.mono h₁) h₂)
 · have hd : ¬ CostBound u d:=fun hd => he (hd.mono h₂)
   simp [depth,hd,he]
lemma coprm (hd:CostBound u d) (he:CostBound u e)
  (h : ∀ᶠ i in u,(d i).Coprm (e i)):
  (r.depth d).Coprm (r.depth e):=by
 let X:=𝟙_ (Fam A u)
 have a:=((r.realizes_down X (hd.add he)).inf_sup_of_lower
  (.of_forall fun _ => Depth.liftCut_down ..)
  (r.realizes_down X hd) (r.realizes_down X he)
  (.of_forall fun i => down_anti (le_add_of_nonneg_right (e i).nonneg) _)
  (.of_forall fun i => down_anti (le_add_of_nonneg_left (d i).nonneg) _)).2
 have b:=a.eq (r.realizes_top X) (h.mono fun _ hi => hi.down_sup _)
 rw [Depth.Coprm,sub_eq,sub_eq, ← Subobject.push_sup,b,Subobject.push_top,
  Subobject.image_eq_top_iff]
 infer_instance
end Receipt
namespace Receipt
open Subobject
section
variable {B:Arith} {X Y:B.C} (D:Depth B)
private lemma down_le_pull (S:Subobject (D.red X)):
  D.down X≤S.pull (D.π X):=by
 rw [← D.kernel_π, ← pull_bot]
 exact pull_mono _ bot_le
abbrev redSize (S:Subobject (D.red X)):=size S
private lemma redEq {S T:Subobject (D.red X)} (h:S≤T) (e:redSize D T≤redSize D S):
  S=T:=eq_of_le_of_size_le h e
private lemma size_pull (S:Subobject (D.red X)):
  size S=subdeg (S.pull (D.π X))-subdeg (D.down X):=by
 have h:=D.size_push_π (S.pull (D.π X))
 rwa [push_pull_of_epi,inf_of_le_right (down_le_pull D S)] at h
end
variable [CountablyIncomplete u] [∀ i,FrameCompat (A i)] (r:Receipt A u)
 (X:Fam A u)
def RealizesRed (d : ∀ i,Depth (A i)) (S : ∀ i,Subobject ((d i).red (X.rep i)))
  (s:Subobject ((r.depth d).red (r.F.obj X))):Prop:=
 r.Realizes X (fun i => (S i).pull ((d i).π _)) (s.pull ((r.depth d).π _))
lemma exists_realizesRed (hd:CostBound u d)
  (S : ∀ i,Subobject ((d i).red (X.rep i))):
  ∃ s,r.RealizesRed X d S s:=by
 have low:=Eventually.of_forall (f:=(u:Filter I)) (fun i => down_le_pull (d i) (S i))
 have h:=r.realizes_down X hd
 obtain ⟨t,ht⟩:=h.exists_ge (.of_forall fun _ => Depth.liftCut_down ..) low
 refine ⟨t.push ((r.depth d).π _), ?_⟩
 rwa [RealizesRed,pull_push,Depth.kernel_π,sup_eq_right.mpr (h.le ht low)]
private lemma hom_realizesRed (hd:CostBound u d):
  ∃ l:BoundedLatticeHom (∀ i,Subobject ((d i).red (X.rep i)))
    (Subobject ((r.depth d).red (r.F.obj X))),
   ∀ S,r.RealizesRed X d S (l S):=by
 choose l hl using r.exists_realizesRed X hd
 unfold RealizesRed at hl
 have ops (S T):=inf_sup (hl S) (hl T) (hl (S⊓T)) (hl (S⊔T))
  (.of_forall fun _ => pull_inf ..) (.of_forall fun _ => pull_sup ..)
 have inj:=pull_injective ((r.depth d).π (r.F.obj X))
 refine ⟨{
  toFun:=l
  map_inf':=fun S T => inj ((ops S T).1.trans (pull_inf ..).symm)
  map_sup':=fun S T => inj ((ops S T).2.trans (pull_sup ..).symm)
  map_top':=inj ?_
  map_bot':=inj ?_
 },hl⟩
 · rw [pull_top]
   exact (hl ⊤).eq (r.realizes_top X) (.of_forall fun _ => pull_top _)
 · rw [pull_bot,Depth.kernel_π]
   exact (hl ⊥).eq (r.realizes_down X hd)
    (.of_forall fun _ => (pull_bot _).trans (Depth.kernel_π ..))
section
variable {r X} {s:Subobject ((r.depth d).red (r.F.obj X))}
lemma RealizesRed.tendsto_size {S} (hs:r.RealizesRed X d S s) (hd:CostBound u d):
  Tendsto (fun i => size (S i)) u (𝓝 (redSize (r.depth d) s)):=by
 unfold RealizesRed at hs
 unfold redSize
 erw [size_pull (r.depth d) s]
 exact (hs.tendsto_deg.sub (r.realizes_down X hd).tendsto_deg).congr
  (fun i => (size_pull _ (S i)).symm)
lemma RealizesRed.spec {P : ∀ i,Cut (X.rep i)}
  (hs:r.RealizesRed X d (fun i => (d i).spec (P i)) s)
  (hd:CostBound u d) (h : ∀ᶠ i in u,Rational (P i))
  (h':Rational (r.cut X P)):
  s=(r.depth d).spec (r.cut X P):=by
 have sz : redSize (r.depth d) s = redSize (r.depth d) ((r.depth d).spec (r.cut X P)) := by
  unfold redSize
  erw [(r.depth d).size_spec (X := r.F.obj X) h']
  apply tendsto_nhds_unique (hs.tendsto_size hd)
  exact ((r.tendsto_size X P).mul (r.tendsto_cost hd)).congr'
   (h.mono fun i hi => ((d i).size_spec hi).symm)
 suffices (r.depth d).spec (r.cut X P) ≤ s from (redEq (r.depth d) this sz.le).symm
 obtain ⟨Q,e,hQ,t⟩ := r.recover X _ h'
 rw [← e] at t ⊢
 let T (i) := (d i).spec (Q i) ⊔ (d i).spec (P i)
 obtain ⟨y, hy⟩ := r.exists_realizesRed X hd T
 have hle : s ≤ y := (pull_le_pull_iff ((r.depth d).π _)).mp
  (Realizes.le hs hy (.of_forall fun _ => pull_mono _ le_sup_right))
 have k := le_of_tendsto_of_tendsto ((hy.tendsto_size hd).sub (hs.tendsto_size hd))
  ((r.tendsto_dirDist X Q P).mul (r.tendsto_cost hd)) (by
   filter_upwards [hQ, h] with i q p
   simpa only [dirDist_eq_size_sup_sub] using (d i).dirDist_spec_le q p)
 rw [e, dirDist_self, zero_mul] at k
 rw [redEq (r.depth d) hle (sub_nonpos.mp k)]
 rw [Depth.spec, push_le_iff_le_pull]
 refine (sat_represented Q hQ t).1.le hy (.of_forall fun _ => ?_)
 exact push_le_iff_le_pull.mp le_sup_left
end
lemma specialize (hd:CostBound u d)
  (D:Depth r.arith) (hD:D=r.depth d):
  ∃ l:BoundedLatticeHom (∀ i,Subobject ((d i).red (X.rep i)))
    (Subobject (D.red (r.F.obj X))),
   (∀ S,Tendsto (fun i => size (S i)) u (𝓝 (redSize D (l S)))) ∧
   ∀ P : ∀ i,Cut (X.rep i),(∀ᶠ i in u,Rational (P i)) → Rational (r.cut X P) →
    l (fun i => (d i).spec (P i))=D.spec (r.cut X P):=by
 subst D
 obtain ⟨l,hl⟩:=r.hom_realizesRed X hd
 exact ⟨l,fun S => (hl S).tendsto_size hd,fun _ => (hl _).spec hd⟩
end Receipt
end CurveBSD.BSD.H.Bundles.ALimit
end
section
open Filter
namespace CurveBSD
open Set Filter Topology
namespace BSD.H.Restrict.Microscope
open SharedCat P2 P2.Score P2.Primary
section
variable {L:Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
 {f:Score L}
private lemma trace_low (hf:f.L1) (a:ℝ):
  (f⊓const a).trace-a*size (⊤:L)=(f.shift (-a)⊓0).trace:=by
 simpa [shift_inf,sub_eq_add_neg,zero_eq] using
  (trace_shift (hf.inf (.const a)) (-a)).symm
private lemma low_gap (hf:f.L1) {a s:ℝ} (hs:s<a):
  (a-s)*(size (⊤:L)-size (f.level s)) ≤ - (f.shift (-a)⊓0).trace:=by
 have h:=(div_le_iff₀' (sub_pos.mpr hs)).mp ((call_slope_bounds hf hs).2.trans
  (size_mono (f.strict_le_level _)))
 rw [call_via_inf hf,call_via_inf hf] at h
 have h':=trace_mono (hf.inf (.const s)) (.const s) inf_le_right
 rw [trace_const] at h'
 rw [← trace_low hf]
 linarith only [h,h']
private lemma high_gap (g:Score L) (hg:g.L1) {a b s:ℝ} (hs:b<s):
  b*size (⊤:L)+(s-b)*size (f.level s) ≤
   (((g⊔const a)⊓const b).trace +
    (((f⊔const b)⊓const s).shift (-b)).trace) +
    - (g.shift (-b)⊓0).trace:=by
 have h₁:=trace_mono (hg.inf (.const b)) ((hg.sup (.const a)).inf (.const b))
  (inf_le_inf le_sup_left le_rfl)
 let c:=(f⊔const b)⊓const s
 have lo:const b≤c:=le_inf le_sup_right (const_mono hs.le)
 have hi:c≤const s:=inf_le_right
 have hc:c.Bounded:=⟨_,_,lo,hi⟩
 have h₂:=(le_div_iff₀' (sub_pos.mpr hs)).mp (call_slope_bounds hc.l1 hs).1
 have he:c.level s=f.level s:=by simp [c,hs.not_ge]
 rw [call_low lo,call_high hi,he] at h₂
 rw [trace_shift hc.l1, ← trace_low hg]
 linarith only [h₁,h₂]
end
section
variable {I:Type} {X:I → Type} [∀ i,CompleteLattice (X i)]
def Box (f : ∀ i,Score (X i)) (a b:ℝ):Prop:=
 ∀ i,const a≤f i∧f i≤const b
variable {f : ∀ i,Score (X i)} {a b:ℝ}
lemma Box.const {t} (ha:a≤t) (hb:t≤b):
  Box (X:=X) (fun _ => Score.const t) a b:=fun _ => ⟨const_mono ha,const_mono hb⟩
lemma Box.mono (h:Box f a b) {a' b'} (ha:a'≤a) (hb:b≤b'):Box f a' b':=
 fun i => ⟨(const_mono ha).trans (h i).1,(h i).2.trans (const_mono hb)⟩
lemma Box.bounded (h:Box f a b) (i):(f i).Bounded:=⟨_,_,h i⟩
lemma patch {l:Filter I} (hab:a≤b)
  (h : ∀ᶠ i in l,const a≤f i∧f i≤const b):
  ∃ g,(∀ᶠ i in l,f i=g i)∧Box g a b:=by
 classical
 let P (i):=const a≤f i∧f i≤const b
 refine ⟨fun i => if P i then f i else const a,
  h.mono (fun _ hi => (ite_eq_left hi).symm),fun i => ?_⟩
 dsimp; split
 · assumption
 · exact ⟨le_rfl,const_mono hab⟩
end
section
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)]
 {u:Ultrafilter ℕ} {f : ∀ n,Score (X n)}
lemma Box.uniform {a b} (h:Box f a b):Uniform u f:=
 ⟨_,_,.of_forall h⟩
lemma uniform_bounded (h:Uniform u f) : ∀ᶠ n in u,(f n).Bounded:=
 let ⟨_,_,h⟩:=h
 h.mono fun _ hn => ⟨_,_,hn⟩
lemma uniform_patch (h:Uniform u f):
  ∃ g A,(∀ᶠ n in u,f n=g n)∧0≤A∧Box g (-A) A:=by
 obtain ⟨a,b,h⟩:=h
 let A:=max 0 (max (-a) b)
 have hA:0≤A:=le_max_left ..
 have h₁ : -A≤a:=neg_le.mp ((le_max_left ..).trans (le_max_right ..))
 have h₂:b≤A:=(le_max_right ..).trans (le_max_right ..)
 obtain ⟨g,he,hg⟩:=patch ((neg_nonpos.mpr hA).trans hA) (h.mono fun _ hn =>
  ⟨(const_mono h₁).trans hn.1,hn.2.trans (const_mono h₂)⟩)
 exact ⟨_,_,he,hA,hg⟩
end
variable {X:ℕ → Type} [∀ n,CompleteLattice (X n)] [∀ n,MetricSpace (X n)]
 [∀ n,LengthLattice (X n)] [∀ n,CompleteSpace (X n)]
variable {Y:ℕ → Type} [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
 [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)]
structure IsLift (G : ∀ n,Score (X n) → Score (Y n)):Prop where
 l2 : ∀ n {f},f.Bounded → (G n f).L2
 add : ∀ n {f g},f.Bounded → g.Bounded → G n (f+g)=G n f+G n g
 scale : ∀ n {f},f.Bounded → ∀ a,G n (f.scale a)=(G n f).scale a
variable {u:Ultrafilter ℕ} {π:Plate u}
structure Frame (M:Microscope Y π)
  (G : ∀ n,Score (X n) → Score (Y n)) (k : ∀ n,Y n → WithTop ℝ) extends Film M where
 lift:IsLift G
 sharp:M.Sharp (size (⊤:T)) G k
 rank:Tendsto (fun n => size (⊤:X n)) ↑u (𝓝 (size (⊤:T)))
namespace Frame
variable {M:Microscope Y π}
 {G : ∀ n,Score (X n) → Score (Y n)} {k : ∀ n,Y n → WithTop ℝ}
variable (F:M.Frame G k)
 {f g : ∀ n,Score (X n)} {a b:ℝ}
lemma make (hu : ↑u≤(atTop:Filter ℕ)) {W:ℝ}
  (hr:Tendsto (fun n => size (⊤:X n)) ↑u (𝓝 W))
  (hl:IsLift G) (hs:M.Sharp W G k):
  Nonempty (M.Frame G k):=by
 obtain ⟨F⟩:=M.film hu hs.rank
 obtain rfl:=tendsto_nhds_unique hs.rank F.mass
 exact ⟨⟨F,hl,hs,hr⟩⟩
abbrev raw (_:M.Frame G k) (f : ∀ n,Score (X n)):
  ∀ i:π.I,Score (M.Piece i):=
 fun i => (M.row i).sample (G _ (f (π.n i)))
lemma raw_l2 (i) (h:(f (π.n i)).Bounded):
  (F.raw f i).L2:=
 ((F.lift.l2 _ h).scale _).restrict _
lemma raw_congr (h : ∀ᶠ n in u,f n=g n):
  ∀ᶠ i in π.v,F.raw f i=F.raw g i:=by
 filter_upwards [π.tendsto.eventually h] with i hi
 exact congrArg (fun x => (M.row i).sample (G _ x)) hi
open MeasureTheory in
lemma negative_sq {L:Type} [CompleteLattice L] [MetricSpace L] [LengthLattice L] [CompleteSpace L]
  (q:Score L) (x:ℝ):
  (q.shift (-x)⊓0).d₂ 0^2 = ∫ t,(max (x-t) 0)^2 ∂q.law:=by
 rw [d₂_zero_sq,inner_self,zero_eq,law_inf_const,
  integral_map (by fun_prop) (by fun_prop),law_shift,
  integral_map (by fun_prop) (by fun_prop)]
 refine integral_congr_ae (.of_forall fun t => ?_)
 dsimp only
 rw [← neg_sq]
 congr 1
 rcases le_total x t with h | h
 · rw [min_eq_right (by linarith),max_eq_right (by linarith),neg_zero]
 · rw [min_eq_left (by linarith),max_eq_left (by linarith)]
   abel
lemma loss_limit (hab:a≤b) (h:Box f a b):
  Tendsto (fun i => (M.row i).w * -(((F.raw f i).shift (-a)⊓0).trace))
   ↑π.v (𝓝 0):=by
 let q i:=(F.raw f i).shift (-a)⊓0
 have hp i:(q i).L2:=((F.raw_l2 i (h.bounded _)).shift _).inf .zero
 have eq i:(q i).d₁ 0 = -(q i).trace:=by
  rw [d₁_of_le (hp i).l1 .zero inf_le_right,trace_zero,zero_sub]
 have t:=(F.mass.mul (F.sharp.loss _ _ _ hab h)).sqrt
 rw [mul_zero,Real.sqrt_zero] at t
 refine squeeze_zero (fun i => mul_nonneg (M.row i).w_pos.le
  ((d₁_nonneg (q i) 0).trans (eq i).le)) (fun i => ?_) t
 apply Real.le_sqrt_of_sq_le
 rw [← eq i,mul_pow]
 refine (mul_le_mul_of_nonneg_left (d₁_sq_le (hp i) .zero) (sq_nonneg _)).trans ?_
 rw [Lens.loss, ← negative_sq]
 change _≤((M.row i).w*size (⊤:M.Piece i))*(_*(q i).d₂ 0^2)
 exact le_of_eq (by ring)
omit [∀ n,CompleteSpace (Y n)] in
lemma rank_eq (i):(M.row i).rank=(M.row i).w*size (⊤:M.Piece i):=rfl
private lemma low (h : ∀ᶠ n in u,const a≤f n∧f n≤const b) {s} (hs:s<a):
  F.q (fun i => (F.raw f i).level s)=⊤:=by
 obtain ⟨g,he,hg⟩:=patch (le_max_left a b) (h.mono fun _ hn =>
  ⟨hn.1,hn.2.trans (const_mono (le_max_right ..))⟩)
 refine (F.congr ((F.raw_congr he).mono fun i hi => congrArg (level · s) hi)).trans ?_
 let x i:=(F.raw g i).level s
 suffices (a-s)*(size (⊤:F.T)-size (F.q x))≤0 by
  apply eq_of_le_of_size_le le_top
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right this (sub_pos.mpr hs))
 apply le_of_tendsto_of_tendsto' ((F.mass.sub (F.size_limit x)).const_mul _)
  (F.loss_limit (le_max_left ..) hg)
 intro i
 rw [rank_eq, ← mul_sub,mul_left_comm]
 exact mul_le_mul_of_nonneg_left (low_gap (F.raw_l2 _ (hg.bounded _)).l1 hs)
  (M.row i).w_pos.le
private lemma high (h : ∀ᶠ n in u,const a≤f n∧f n≤const b) {s} (hs:b<s):
  F.q (fun i => (F.raw f i).level s)=⊥:=by
 let d:=min a b
 have hd:d≤b:=min_le_right ..
 obtain ⟨g,he,hg⟩:=patch hd (h.mono fun _ hn =>
  ⟨(const_mono (min_le_left ..)).trans hn.1,hn.2⟩)
 refine (F.congr ((F.raw_congr he).mono fun i hi => congrArg (level · s) hi)).trans ?_
 let x i:=(F.raw g i).level s
 let k' : ∀ n,Score (X n):=fun _ => const b
 have hk:Box k' b b := .const le_rfl le_rfl
 suffices b*size (⊤:F.T)+(s-b)*size (F.q x)≤b*size (⊤:F.T) by
  symm
  apply eq_of_le_of_size_le bot_le
  rw [size_bot]
  exact nonpos_of_mul_nonpos_right (by linarith only [this]) (sub_pos.mpr hs)
 apply le_of_forall_pos_le_add
 intro ε hε
 rw [← add_zero (_+ε)]
 apply le_of_tendsto_of_tendsto
  ((F.mass.const_mul b).add ((F.size_limit x).const_mul _))
  ((((F.rank.comp π.tendsto).const_mul b).add_const ε).add (F.loss_limit le_rfl hk))
 filter_upwards [F.sharp.cross k' g _ _ _ hd hs.le (hk.mono hd hs.le)
  (hg.mono le_rfl hs.le) ε hε] with n hn
 rw [sup_eq_left.mpr (hg (π.n n)).2] at hn
 rw [show k' (π.n n)=const b from rfl,trace_const] at hn
 refine le_trans ?_ (add_le_add hn le_rfl)
 rw [rank_eq,mul_left_comm,mul_left_comm (s-b), ← mul_add,Lens.cross, ← mul_add]
 exact mul_le_mul_of_nonneg_left (high_gap _ (F.raw_l2 _ (hk.bounded _)).l1 hs)
  (M.row n).w_pos.le
private lemma exists_record (hf:Uniform u f) : ∃ r,Tracks F.q (F.raw f) r:=
 let ⟨a,b,h⟩:=hf
 let ⟨_,hs⟩:=exists_lt a
 let ⟨_,ht⟩:=exists_gt b
 Tracks.exists_of_empty_tails (F.low h hs) (F.high h ht)
def record (f : ∀ n,Score (X n)):Score F.T:=by
 classical
 exact if h:Uniform u f then (F.exists_record h).choose else 0
lemma tracks (hf:Uniform u f):Tracks F.q (F.raw f) (F.record f):=by
 unfold record; rw [dite_eq_left hf]
 exact (F.exists_record hf).choose_spec
lemma record_bounds (h : ∀ᶠ n in u,const a≤f n∧f n≤const b):
  const a≤F.record f∧F.record f≤const b:=by
 have tr:=F.tracks (show Uniform u f from ⟨_,_,h⟩)
 constructor
 · rw [const_le_iff,tr.level]
   exact top_unique (le_iInf₂ fun _ hs => (F.low h hs).ge)
 · intro s
   rcases le_or_gt s b with hs | hs
   · simp [hs]
   obtain ⟨_,ht,hs⟩:=exists_between hs
   exact (tr.level_le hs).trans ((F.high h ht).le.trans bot_le)
lemma bounds (h:Box f a b):const a≤F.record f∧F.record f≤const b:=
 F.record_bounds (.of_forall h)
lemma bounded (h:Uniform u f):(F.record f).Bounded:=
 let ⟨_,_,h⟩:=h
 ⟨_,_,F.record_bounds h⟩
@[simp] lemma record_const (c):F.record (fun _ => const c)=const c:=
 have h:=F.bounds (.const (le_refl c) (le_refl c))
 le_antisymm h.2 h.1
@[simp] lemma record_zero:F.record (fun _ => 0)=0:=F.record_const 0
lemma tracks_le {p q : ∀ i,Score (M.Piece i)} {P Q}
  (hp:Tracks F.q p P) (hq:Tracks F.q q Q)
  (h : ∀ᶠ i in π.v,p i≤q i):P≤Q:=
 hp.le_of_levels hq fun t => F.mono (h.mono fun _ hi => hi t)
lemma tracks_eq {p q : ∀ i,Score (M.Piece i)} {P Q}
  (hp:Tracks F.q p P) (hq:Tracks F.q q Q)
  (h : ∀ᶠ i in π.v,p i=q i):P=Q:=
 le_antisymm (F.tracks_le hp hq (h.mono fun _ => Eq.le))
  (F.tracks_le hq hp (h.mono fun _ => Eq.ge))
lemma record_congr (h : ∀ᶠ n in u,f n=g n):F.record f=F.record g:=by
 by_cases hf:Uniform u f
 · exact F.tracks_eq (F.tracks hf) (F.tracks (hf.congr h)) (F.raw_congr h)
 · have hg : ¬ Uniform u g:=fun hg => hf (hg.congr (h.mono fun _ => Eq.symm))
   unfold record
   rw [dite_eq_right hf,dite_eq_right hg]
lemma scale_swap {L:Type} [CompleteLattice L] (p:Score L) (c d):
  (p.scale c).scale d=(p.scale d).scale c:=by
 rcases le_or_gt c 0 with h | h
 · simp [scale_of_nonpos _ h]
 rcases le_or_gt d 0 with k | k
 · simp [scale_of_nonpos _ k]
 exact ext fun _ => by simp only [level_scale _ h,level_scale _ k]; ring_nf
lemma shift_cancel {L:Type} [CompleteLattice L] (p:Score L) (c):
  (p.shift c).shift (-c)=p:=
 ext fun _ => by simp
lemma record_scale (hf:Uniform u f) (c):
  F.record (fun n => (f n).scale c)=(F.record f).scale c:=by
 apply F.tracks_eq (F.tracks (hf.scale c)) ((F.tracks hf).scale c)
 filter_upwards [π.tendsto.eventually (uniform_bounded hf)] with i hi
 simp only [raw,Lens.sample,Lens.zoom,F.lift.scale _ hi]
 rw [scale_swap]
 exact map_scale ..
lemma record_add (hf:Uniform u f) (hg:Uniform u g):
  F.record f+F.record g≤F.record (fun n => f n+g n):=by
 apply F.tracks_le ((F.tracks hf).add (F.tracks hg)) (F.tracks (hf.add hg))
 filter_upwards [π.tendsto.eventually (uniform_bounded hf),
  π.tendsto.eventually (uniform_bounded hg)] with i hi hj
 simp only [raw,Lens.sample,Lens.zoom,F.lift.add _ hi hj,scale_add]
 exact restrict_add_ge _ _ (M.row i).C
lemma record_shift (hf:Uniform u f) (c):
  F.record (fun n => (f n).shift c)=(F.record f).shift c:=by
 apply le_antisymm
 · rw [← shift_le_shift _ _ (-c),shift_cancel]
   simpa only [record_const,add_const,shift_cancel] using
    F.record_add (hf.shift c) (.const (-c))
 · simpa only [record_const,add_const] using F.record_add hf (.const c)
private lemma select {Z:ℕ → Type} (z : ∀ n,Z n) {P : ∀ n,Z n → Prop}
  (h : ∀ᶠ n in u, ∃ x,P n x):
  ∃ x : ∀ n,Z n, ∀ᶠ n in u,P n (x n):=by
 classical
 refine ⟨fun n => if hn : ∃ x,P n x then hn.choose else z n,?_⟩
 filter_upwards [h] with n hn
 rw [dite_eq_left hn]; exact hn.choose_spec
lemma record_mono (hf:Uniform u f) (hg:Uniform u g)
  (hs : ∀ᶠ n in u,(f n).HasOpp) (h : ∀ᶠ n in u,f n≤g n):
  F.record f≤F.record g:=by
 suffices ∀ δ,0<δ → F.record f≤(F.record g).shift δ by
  intro t
  rw [(F.record g).left]
  refine le_iInf₂ fun s hst => ?_
  simpa using this (t-s) (sub_pos.mpr hst) t
 intro δ hδ
 rw [← F.record_shift hg]
 obtain ⟨a,_,hf⟩:=hf
 obtain ⟨_,b,hg⟩:=hg
 obtain ⟨m,hm⟩:=exists_nat_gt ((b+δ-a)/δ)
 have hm':=(div_lt_iff₀ hδ).mp hm
 have hp : ∀ᶠ n in u, ∃ k p:ℕ → Score (X n),
   k 0=f n∧k m=(g n).shift δ ∧ ∀ i,
    (const a≤k i∧k i≤const (b+δ)) ∧
    (const 0≤p i∧p i≤const δ) ∧
    k i+p i=k (i+1):=by
  filter_upwards [hs,h,hf,hg] with n hs h hf hg
  obtain ⟨k,p,hk,he,hb,hp⟩:=exists_path hs h m hf.1 hg.2 hδ.le
   (by linarith only [hm'])
  rw [← shift_const]
  exact ⟨k,p,hk,he,fun i => ⟨⟨hf.1.trans (hb i).1,
   (hb i).2.trans (shift_mono hg.2 le_rfl)⟩,⟨(hp i).1,(hp i).2.1⟩,(hp i).2.2⟩⟩
 obtain ⟨k,hk⟩:=select 0 hp
 obtain ⟨p,hp⟩:=select 0 hk
 rw [← F.record_congr (hp.mono fun _ hn => hn.1),
  ← F.record_congr (hp.mono fun _ hn => hn.2.1)]
 suffices Monotone (fun i => F.record (fun n => k n i)) from this (Nat.zero_le _)
 apply monotone_nat_of_le_succ
 intro i
 have hk:Uniform u (fun n => k n i):=⟨_,_,hp.mono fun _ hn => (hn.2.2 i).1⟩
 have hb : ∀ᶠ n in u,const 0≤p n i∧p n i≤const δ:=
  hp.mono fun _ hn => (hn.2.2 i).2.1
 rw [← F.record_congr (hp.mono fun _ hn => (hn.2.2 i).2.2)]
 refine le_trans ?_ (F.record_add hk ⟨_,_,hb⟩)
 simpa using add_mono (le_refl (F.record (fun n => k n i)))
  (show 0≤_ from (F.record_bounds hb).1)
abbrev eval (M:Microscope Y π) (i:π.I):(π.I → ℝ) →ₗ[ℝ] ℝ:=
 (M.row i).w•(LinearMap.proj i)
omit [∀ n,CompleteLattice (Y n)] [∀ n,MetricSpace (Y n)]
  [∀ n,LengthLattice (Y n)] [∀ n,CompleteSpace (Y n)] in
lemma eval_mono (M:Microscope Y π) (i):Monotone (eval M i):=
 fun _ _ h => mul_le_mul_of_nonneg_left (h i) (M.row i).w_pos.le
end Frame
lemma Film.trace_limit {M:Microscope Y π} (F:M.Film) {a b:ℝ} {p : ∀ i,Score (M.Piece i)} {P}
  (hp:Tracks F.q p P) (hb:Box p a b):
  Tendsto (fun i => (M.row i).w*(p i).trace) ↑π.v (𝓝 P.trace):=
 hp.tendsto_linear_trace (Frame.eval M) (.of_forall (Frame.eval_mono M)) F.size_limit hb
namespace Frame
variable {M:Microscope Y π}
 {G : ∀ n,Score (X n) → Score (Y n)} {k : ∀ n,Y n → WithTop ℝ}
variable (F:M.Frame G k)
 {f g : ∀ n,Score (X n)} {a b:ℝ}
lemma cross_limit (hf:Box f a b) (hg:Box g a b) {t} (ha:a≤t) (hb:t≤b):
  Tendsto (fun n => (M.row n).cross (G _ (f (π.n n))) (G _ (g (π.n n))) a t b) ↑π.v
   (𝓝 ((F.record f⊓const t).trace +
    ((F.record g⊔const t).trace-t*size (⊤:F.T)))):=by
 let p i:=(F.raw f i⊔const a)⊓const t
 let r i:=(F.raw g i⊔const t)⊓const b
 have h₁:=((F.tracks hf.uniform).sup (.const a)).inf (.const t)
 have h₂:=((F.tracks hg.uniform).sup (.const t)).inf (.const b)
 rw [sup_eq_left.mpr (F.bounds hf).1] at h₁
 rw [inf_eq_left.mpr (sup_le (F.bounds hg).2 (const_mono hb))] at h₂
 have hp:Box p a t:=fun _ => ⟨le_inf le_sup_right (const_mono ha),inf_le_right⟩
 have hr:Box r t b:=fun _ => ⟨le_inf le_sup_right (const_mono hb),inf_le_right⟩
 refine ((F.trace_limit h₁ hp).add
  ((F.trace_limit h₂ hr).sub (F.mass.const_mul t))).congr (fun n => ?_)
 rw [rank_eq,mul_left_comm, ← mul_sub, ← mul_add,Lens.cross]
 change _=_*(_+((r n).shift (-t)).trace)
 rw [trace_shift (hr.bounded n).l1,neg_mul]; rfl
end Frame
end BSD.H.Restrict.Microscope
end CurveBSD
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology Real
open scoped Classical
namespace BSD.P2.Detection
open H SharedCat CategoryTheory CategoryTheory
structure Probe where
 F:Level
 g:F.G
 x:ℝ
 B:ℕ → FreqBox
 thin:ThinBox x B
namespace Probe
variable (r:Probe)
def ρ:=exp r.x
lemma ρ_pos:0<r.ρ:=exp_pos _
def hue:=Tint.single r.F r.g
def tag (n):=(r.B n).pole r.hue
def vol (n):=(r.tag n).width
lemma vol_pos (n):0<r.vol n:=(r.B n).width_pole_pos _
lemma vol_eq (n):r.vol n=(r.B n).μ/r.hue.deg:=(r.B n).width_pole _
lemma tag_nn (n):0≤r.tag n:=(r.B n).pole_nonneg _
lemma vol_small {w} (hw:0<w) : ∀ᶠ n in atTop,r.vol n≤w:=by
 have h:Tendsto r.vol atTop (𝓝 0):=by
  simpa only [← r.vol_eq,zero_div] using r.thin.tendsto_μ.div_const r.hue.deg
 exact h.eventually (ge_mem_nhds hw)
def image (v:Place r.F):Place r.F:=r.g⁻¹•v
def line (A:Arith) [Shifts A] (v:Place r.F):=A.shiftAt r.F (r.image v)
variable {A:Arith} (T:Tape A)
def K (w:ℝ) (n):=T.cut w (r.tag n)
def wave (n):=(r.B n).pulse r.F r.g
lemma mu (n):(r.wave n).mu=r.vol n:=(FreqBox.mu_pulse ..).trans (r.vol_eq n).symm
abbrev S (w:ℝ) (n):=T.slot w (r.wave n)
abbrev e (w:ℝ) (n):T.obj w ⟶ r.S T w n:=T.eval w (r.wave n)
lemma far (A:Arith) [Shifts A] (p:Pole) (hp:0≤p) (vp:p.IsPin):
  ∃ q, ∀ s,(A.depth p).Coprm (A.shiftP q s):=by
 let i (q:Nat.Primes):=Place.finite (ratPlace q)
 have hi:Function.Injective i:=fun _ _ h => Place.finite.inj h
 obtain ⟨q,hq⟩:=(p.finite_baseSupport.preimage hi.injOn).exists_notMem
 refine ⟨q,fun s => ?_⟩
 rcases le_total s 0 with hs|hs
 · rw [(A.shiftP q).of_nonpos hs]
   simp [Depth.Coprm]
 change (A.depth p).Coprm (A.shiftBase (i q) s)
 have nn:=smul_nonneg hs (Pole.atBase_nonneg (i q))
 have he:p⊓(s•Pole.atBase (i q))=0:=by
  apply le_antisymm _ (le_inf hp nn)
  rintro (v|z)
  · rcases (hp (.inl v)).eq_or_lt with e|h
    · exact le_trans inf_le_left e.ge
    · have ne:v.base≠i q:=fun e => hq (show i q∈p.baseSupport from
       e ▸ Pole.mem_baseSupport h.ne')
      simp [Pole.atBase_inl,ne]
  · simp [vp z]
 rw [Depth.Coprm,← A.depth_base _ hs,← A.depth_inf hp vp nn
  ((Pole.isPin_atBase _).smul _),he,A.depth_zero]
 rfl
def drop (v:Place r.F) (s δ:ℝ):=
 s•(Cell.place r.F v).pole+δ•Pole.H
variable [Shifts A]
def leak (v:Place r.F) (s δ w:ℝ) (n):=
 (r.line A v (r.ρ*s)).leak (r.e T w n) (T.cut w (r.drop v s δ))/r.vol n
lemma leak_nonneg (v s δ w n):0≤r.leak T v s δ w n:=
 div_nonneg (Depth.leak_nonneg ..) (r.vol_pos _).le
variable [T.Good]
def fee (w:ℝ) (n:ℕ):=
 (r.wave n).nu*(w+T.rates (some r.F)*(r.B n).h*(r.B n).len⁻¹)
lemma fee_limit (w:ℝ):
  Tendsto (fun n => r.fee T w n/r.vol n) atTop (𝓝 (r.ρ*w)):=by
 have h:Tendsto (fun n => (r.wave n).nu/(r.wave n).mu) atTop (𝓝 r.ρ):=
  r.thin.tendsto_nu_div_mu_pulse r.F r.g
 have k:=h.mul ((r.thin.tendsto_h_mul_inv.const_mul (T.rates (some r.F))).const_add w)
 simpa only [fee,mul_zero,add_zero,r.mu,div_mul_eq_mul_div,mul_assoc] using k
variable [Good A] {s δ w:ℝ}
lemma spoken (n):T.Spoken (r.wave n):=T.spoken_pulse ..
lemma mass_S (n):P2.H.mass (r.S T w n)=r.vol n:=
 ((r.spoken T n).mass_slot w).trans (r.mu n)
lemma fee_le (w) (n):deg (r.S T w n)≤r.fee T w n:=
 T.deg_slot_pulse_le ..
lemma ker (n):pullCut (r.e T w n) ⊥=r.K T w n:=
 ((r.spoken T n).pull_eval_bot w).trans (T.kernel_pulse ..)
lemma epi {n} (h:r.vol n≤w):Epi (A.η.map (r.e T w n)):=by
 have hw:=(r.vol_pos n).le.trans h
 have ht:pushCut (r.e T w n) ⊤=⊤:=by
  rw [← size_eq_mass,size_pushCut,r.ker,top_inf_eq,r.mass_S]
  simp [K,T.size_cut_of_le (r.tag_nn n) h,posPart_eq_self.mpr hw,vol]
 exact Subobject.image_eq_top_iff.mp (by simpa [pushCut,Subobject.push_top] using ht)
lemma stride (n) {q:Nat.Primes} {d:Depth A}
  (hq : ∀ s,d.Coprm (A.shiftP q s)) {W} (h:w≤W):
  ∃ b:r.S T w n ⟶ r.S T W n,
   r.e T w n ≫ b=T.radix q w W ≫ r.e T W n∧IsIso (d.redMap b):=
 ⟨_,(r.spoken T n).eval_slotRadix q h,(r.spoken T n).iso_red_slotRadix q h hq⟩
def window (v:FPlace r.F) (n:ℕ) (s:ℝ):=
 (r.B n).digitDur (r.g⁻¹•v).p s
lemma tends_window (v:FPlace r.F) (s:ℝ):
  Tendsto (fun n => r.window v n s) atTop (𝓝 (r.ρ*s)):=by
 simpa only [zero_mul,sub_zero] using!
  r.thin.tendsto_x.rexp.mul ((r.thin.tendsto_h.mul_const
   (logPeriod (r.g⁻¹•v).p)).const_sub s)
omit [Good A] in
lemma digit {s t:ℝ} (v:FPlace r.F) (n:ℕ) (hw:s≤w) (ht:t≤r.window v n s):
  let d:=r.line A (.finite v) t
  d.spec (T.cut w (s•(Cell.place r.F (.finite v)).pole))≤d.spec (r.K T w n):=by
 have hd:=T.spec_digit (.single r.F (r.g⁻¹•v) r.g) (r.B n) hw
  ((r.line A (.finite v)).monotone ht)
 simpa only [Route.target,Sector.pole,smul_inv_smul] using! hd
end Probe
end BSD.P2.Detection
end CurveBSD
end
end
section
open Filter
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open Filter Topology Real CategoryTheory Limits
noncomputable section
namespace BSD.P2.Detection
open H SharedCat
private lemma carry {A:Arith} {X Y:A.C} (d m:Depth A) (f:X ⟶ Y)
  (h : imageSubobject f ≤ m.down Y) :
  ∃ g,d.π X ≫ g=f ≫ (m+d).π Y:=by
 refine ⟨_,d.π_desc _ ?_⟩
 rw [← Category.assoc, ← Subobject.image_le_kernel_iff,Depth.kernel_π,
  ← Depth.onSub_image,Depth.add_down]
 exact d.onSub_mono h
namespace Probe
variable (r:Probe) {A:Arith} [Shifts A] (T:Tape A) [T.Good] [Good A]
variable {P:Pole} {s t w u:ℝ} (v:FPlace r.F) (n:ℕ)
private lemma lands (hs : 0 ≤ s) (hw : s ≤ w)
  (ht:t≤r.window v n s) (h:P.Drop u w)
  (hp:s•(Cell.place r.F (.finite v)).pole≤P):
  imageSubobject (T.incl u w P ≫ r.e T w n) ≤
   (r.line A (.finite v) t).down _:=by
 let m:=r.line A (.finite v) t
 have z:m.leak (r.e T w n) (T.cut w P)=0:=
  m.leak_zero _ (T.rational_cut w (r.tag_nn n)) (r.ker T n)
   ((T.spec_cut_antitone _ _ (smul_nonneg hs (Cell.pole_nonneg _)) hp).trans
    (r.digit T v n hw ht))
 rw [m.leak_eq,size_eq_zero,m.thru_eq_bot] at z
 rw [Subobject.image_comp,T.image_incl h]
 exact z
private def page (w) (d:Depth A):=r.e T w n ≫ d.π _
private lemma carries_wide (hs : 0 ≤ s) (hw : s ≤ w)
  (active:(r.B n).Active (r.g⁻¹•v).p u)
  (ht:t≤r.window v n s) (h:P.Drop u w)
  (hp:s•(Cell.place r.F (.finite v)).pole≤P)
  (x:ℝ):
  let l:=r.line A (.finite v)
  ∃ g,r.page T n u (l x) ≫ g=T.incl u w P ≫ r.page T n w (l t+l x):=by
 let m:=r.line A (.finite v) t
 let d:=r.line A (.finite v) x
 let K:=T.kernel u (r.wave n)
 let V:=T.kernel w (r.wave n)
 let i:=T.incl u w P
 let f:=faceMap i K V ≫ T.toSlot w (r.wave n)
 have k (z):T.kernel z (r.wave n)=r.K T z n:=T.kernel_pulse ..
 have vk:Rational V:=(r.spoken T n).rational _
 have ik:pushCut i K≤V:=by
  rw [show K=_ from k _,show V=_ from k _]
  exact T.push_incl_cut_le h (r.tag_nn _)
 have eq:faceπ K ≫ f=i ≫ r.e T w n:=
  faceπ_faceMap_assoc vk ik _
 have lands : imageSubobject f ≤ m.down _ := by
  rw [← Subobject.image_comp_epi (faceπ K),eq]
  exact r.lands T v n hs hw ht h hp
 obtain ⟨g,hg⟩:=carry d m f lands
 have:IsIso (d.redMap (T.toSlot u (r.wave n))):=
  T.iso_red_toSlot_pulse _ _ _ active (A.shiftAt_le_shiftP _ _ x)
 refine ⟨inv (d.redMap (T.toSlot u (r.wave n))) ≫ g,?_⟩
 rw [page,page,e,Tape.eval,Category.assoc,Category.assoc,
  ← Depth.π_redMap_assoc,IsIso.hom_inv_id_assoc,hg,
  ← Category.assoc,eq,Category.assoc]
private lemma advance (d:Depth A) {q:Nat.Primes} (hq : ∀ s,d.Coprm (A.shiftP q s)) (h:u≤w):
  ∃ g,IsIso g∧r.page T n u d ≫ g=T.radix q u w ≫ r.page T n w d:=by
 obtain ⟨b,e,i⟩:=r.stride T n hq h
 refine ⟨_,i,?_⟩
 rw [page,page,Category.assoc,d.π_redMap,← Category.assoc,e,Category.assoc]
private lemma carries (hs : 0 ≤ s)
  (ht:t≤r.window v n s) (h:P.Drop u w)
  (hp:s•(Cell.place r.F (.finite v)).pole≤P)
  (x:ℝ):
  let l:=r.line A (.finite v)
  ∃ g,r.page T n u (l x) ≫ g=T.incl u w P ≫ r.page T n w (l t+l x):=by
 intro l
 let p:=(r.g⁻¹•v).p
 let u':=max u (max s ((r.B n).h*logPeriod p))
 let w':=u'+P.width
 have h':P.Drop u' w':=⟨h.nonneg,h.isPin,rfl⟩
 have hu:u≤u':=le_max_left ..
 have hw:w≤w':=h.eq.trans_le (by unfold w';gcongr)
 obtain ⟨f,hf⟩:=r.carries_wide T v n hs
  (((le_max_left ..).trans (le_max_right ..)).trans
   (show u'≤w' from le_add_of_nonneg_right (Pole.width_nonneg h.nonneg)))
  ((le_max_right ..).trans (le_max_right ..)) ht h' hp x
 obtain ⟨q,hq⟩:=exists_ne p
 have off (y a):(l y).Coprm (A.shiftP q a):=
  (A.shiftP_coprm hq.symm y a).of_le_left (A.shiftAt_le_shiftP _ _ _)
 obtain ⟨g,_,hg⟩:=r.advance T n _ (off x) hu
 obtain ⟨b,i,hb⟩:=r.advance T n _ (fun a => (off t a).add_left (off x a)) hw
 have comm:T.radix q u u' ≫ T.incl u' w' P=T.incl u w P ≫ T.radix q w w':=by
  rw [Tape.radix,Tape.radix,T.incl_comp (Pole.radix_drop q hu) h',
   T.incl_comp h (Pole.radix_drop q hw),add_comm _ P,
   show w'-w=u'-u by rw [h'.eq,h.eq];abel]
 refine ⟨g ≫ f ≫ inv b,?_⟩
 rw [← cancel_mono b,Category.assoc,Category.assoc,Category.assoc,
  IsIso.inv_hom_id,Category.comp_id, ← Category.assoc,hg,Category.assoc,hf,
  ← Category.assoc,comm,Category.assoc,Category.assoc,hb]
private lemma leak_incl (hs : 0 ≤ s)
  (ht:t≤r.window v n s) (h:P.Drop u w)
  (hp:s•(Cell.place r.F (.finite v)).pole≤P)
  (x:ℝ) {U:Cut (T.obj u)} (hU:Clear U):
  let l:=r.line A (.finite v)
  (l t+l x).leak (r.e T w n) (pushCut (T.incl u w P) U)
   ≤ (l x).leak (r.e T u n) U:=by
 intro l
 obtain ⟨f,e⟩:=r.carries T v n hs ht h hp x
 rw [page,page] at e
 rw [Depth.leak_eq,Depth.thru,hU.sat_push,← Subobject.push_comp,
  ← e,Subobject.push_comp]
 simpa using! (Torsion.dirDist_push_le f ((l x).thru (r.e T u n) U) ⊥)
def Pass (v:FPlace r.F) (x:ℝ) (U:Cut (T.obj u)):=
 Tendsto (fun n => (r.line A (.finite v) x).leak (r.e T u n) U/r.vol n) atTop (𝓝 0)
lemma pass_incl (hs : 0 ≤ s) (h : P.Drop u w)
  (hp:s•(Cell.place r.F (.finite v)).pole≤P)
  (x:ℝ) (hx:0≤x)
  {U:Cut (T.obj u)} (hU:Clear U) (pass:r.Pass T v x U):
  r.Pass T v (r.ρ*s+x) (pushCut (T.incl u w P) U):=by
 let l:=r.line A (.finite v)
 let t:=r.ρ*s
 let dur (n):=min t (r.window v n s)
 have ht:Tendsto dur atTop (𝓝 t):=by
  simpa using! (tendsto_const_nhds (x:=r.ρ*s)).min (r.tends_window v s)
 have fee:Tendsto (fun n => (l t).cost-(l (dur n)).cost) atTop (𝓝 0):=by
  simp_rw [Shift.cost_apply']
  have hc:=(ht.max (tendsto_const_nhds (x:=0))).const_mul l.weight
  simpa using hc.const_sub (l.weight*max t 0)
 unfold Pass at *
 have lim:=pass.add fee
 rw [add_zero] at lim
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds lim
  (.of_forall (fun _ => div_nonneg (Depth.leak_nonneg ..) (r.vol_pos _).le))
  (.of_forall (fun n => ?_))
 have h1:=r.leak_incl T v n hs (show dur n≤_ from min_le_right ..) h hp x hU
 have h2:=Depth.leak_depth (r.e T w n) (show l (dur n)+l x≤l t+l x from add_le_add_left (l.monotone (min_le_left ..)) _) (pushCut (T.incl u w P) U)

 rw [r.mass_S,Depth.cost_add,Depth.cost_add,add_sub_add_right_eq_sub] at h2
 rw [l.map_add' _ _ (mul_nonneg r.ρ_pos.le hs) hx,
  div_le_iff₀' (r.vol_pos _),mul_add,mul_div_cancel₀ _ (r.vol_pos _).ne']
 exact h2.trans (add_le_add h1 le_rfl)
omit [Good A] [T.Good] in
private lemma pass_zero (U:Cut (T.obj u)):r.Pass T v 0 U:=by
 refine tendsto_const_nhds.congr fun n => ?_
 have:(r.line A (.finite v) 0).leak (r.e T u n) U=0:=by
  rw [Depth.leak_eq,size_eq_zero,Depth.thru_eq_bot]
  simp
 rw [this,zero_div]
variable {δ:ℝ}
lemma finite (hs:0<s) (hδ:0≤δ):
  Tendsto (r.leak T (.finite v) s δ w) atTop (𝓝 0):=by
 let P:=r.drop (.finite v) s δ
 have hp:s•(Cell.place r.F (.finite v)).pole≤P:=
  le_add_of_nonneg_right (smul_nonneg hδ Pole.H_nonneg)
 have dr:P.Drop (w-P.width) w:=⟨(smul_nonneg hs.le (Cell.pole_nonneg _)).trans hp,
  ((Cell.isPin_place _ _).smul _).add (Pole.isPin_H.smul _),by ring⟩
 have a:=r.pass_incl T v hs.le dr hp 0 le_rfl (clear_top _) (r.pass_zero T v _)
 rw [T.push_incl_top dr,add_zero] at a
 exact a
end Probe
variable {A:Arith} [Shifts A] (T:Tape A) [T.Good] [Good A]
def Arch:Prop:=
 ∀ r:Probe, ∀ v, ∀ s δ,0<s → 0<δ → ∀ w,
  (r.drop (.infinite v) s δ).width<w →
  Tendsto (r.leak T (.infinite v) s δ w) atTop (𝓝 0)
lemma of_arch (h:Arch T):T.Detection where
 sense F v g {s w δ} hs _ hδ {x B} thin:=by
  let r:Probe:=⟨F,g,x,B,thin⟩
  have tend:Tendsto (r.leak T v s δ w) atTop (𝓝 0):=by
   have h0:0≤δ:=hδ.elim le_of_lt (fun h => h.1.ge)
   cases v with
   | finite v => exact r.finite T v hs h0
   | infinite v =>
     have hd:=hδ.resolve_right (by rintro ⟨_,_,e⟩; cases e)
     rcases lt_or_ge (r.drop (.infinite v) s δ).width w with lt|ge
     · exact h r v s δ hs hd w lt
     have nn:0≤r.drop (.infinite v) s δ:= add_nonneg (smul_nonneg hs.le (Cell.pole_nonneg _)) (smul_nonneg h0 Pole.H_nonneg)

     refine tendsto_const_nhds.congr fun n => ?_
     simp [Probe.leak,Depth.leak_eq,Depth.thru,T.cut_eq_bot nn ge,sat_bot,Subobject.push_bot]
  have hn:(r.hue.deg:ℝ)≠0:=by exact_mod_cast r.hue.deg_pos.ne'
  simpa only [Probe.leak,r.vol_eq,div_div_eq_mul_div,div_right_comm (_*_) _ (r.hue.deg:ℝ),
   mul_div_cancel_right₀ _ hn,zero_div] using!
   (tend.div_const r.hue.deg)
end BSD.P2.Detection
end
end CurveBSD
end
noncomputable section
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
namespace BSD.P2.Gauss
open CategoryTheory Limits SharedCat
variable {d:Type} {p:SVal d}
variable {C D:Type*}
 [Category* C] [Abelian C] [Linear ℚ C]
 [Category* D] [Abelian D] [Linear ℚ D]
 {X X' Y Y' Z Z':C}
namespace Test.Factors
variable {T:Test d} {g:Y ⟶ Z}
lemma map (h:T.Factors X g) (F:C ⥤ D) [F.Additive]:
  T.Factors (F.obj X) (F.map g):=by
 obtain ⟨a,b,h⟩:=h
 refine ⟨fun j => F.map (a j),fun k => F.map (b k),fun i => ?_⟩
 simpa using congrArg F.map (h i)
lemma iso (h:T.Factors X g) (e:X ≅ X'):T.Factors X' g:=by
 obtain ⟨a,b,h⟩:=h
 exact ⟨fun j => a j ≫ e.hom,fun k => e.inv ≫ b k,fun i => by simp [h]⟩
lemma mono (h:T.Factors X g) (f:X ⟶ X') [Mono f]:
  ∃ (W:C) (e:Z ⟶ W),Mono e∧T.Factors X' (g ≫ e):=by
 obtain ⟨a,b,h⟩:=h
 let f₀:=biproduct.map (fun _:T.m => f)
 let e:=pushout.inr f₀ (biproduct.desc b)
 let i:=pushout.inl f₀ (biproduct.desc b)
 let b' (k:T.m):=biproduct.ι _ k ≫ i
 have hb (k:T.m):f ≫ b' k=b k ≫ e:=by
  simpa [f₀,b',i,e] using
   congrArg (biproduct.ι _ k ≫ ·) (pushout.condition (f:=f₀) (g:=biproduct.desc b))
 refine ⟨_,e,inferInstance,fun j => a j ≫ f,b',fun s => ?_⟩
 simpa [hb,Preadditive.sum_comp] using congrArg (· ≫ e) (h s)
lemma epi (h:T.Factors X g) (f:X' ⟶ X) [Epi f]:
  ∃ (W:C) (e:W ⟶ Y),Epi e∧T.Factors X' (e ≫ g):=by
 obtain ⟨a,b,h⟩:=h
 let f₀:=biproduct.map (fun _:T.n => f)
 let e:=pullback.snd f₀ (biproduct.lift a)
 let i:=pullback.fst f₀ (biproduct.lift a)
 let a' (j:T.n):=i ≫ biproduct.π _ j
 have ha (j:T.n):a' j ≫ f=e ≫ a j:=by
  simpa [f₀,a',i,e] using
   congrArg (· ≫ biproduct.π _ j) (pullback.condition (f:=f₀) (g:=biproduct.lift a))
 refine ⟨_,e,inferInstance,a',fun k => f ≫ b k,fun s => ?_⟩
 simpa only [Preadditive.comp_sum,Linear.comp_smul, ← Category.assoc,ha] using
  congrArg (e ≫ ·) (h s)
end Test.Factors
variable [Length C] [Length D]
lemma Safe.iso (h:Safe p X) (e:X ≅ X'):Safe p X':=by
 intro T Y Z g hf
 rw [← len_iso e]
 exact h T g (hf.iso e.symm)
end BSD.P2.Gauss
namespace BSD.P2.Gauss
open CategoryTheory Limits MonoidalCategory BSD.SharedCat
open scoped Classical
variable {d:Type} {p:SVal d}
namespace Test
def prod (T U:Test d):Test d where
 I:=T.I×U.I
 F:=T.F.prod U.F
 n:=T.n×U.n
 m:=T.m×U.m
 s a:=T.s (a.1.1,a.2.1.1,a.2.2.1)*U.s (a.1.2,a.2.1.2,a.2.2.2)
 t a:=T.t a.1*U.t a.2
lemma prod_price (T U:Test d) (hp:Scalar p):
  (T.prod U).price p=T.price p*U.price p:=
 hp.mul ..
lemma prod_budget (T U:Test d) (hp:Scalar p):
  (T.prod U).budget p=T.budget p*U.budget p:=by
 unfold budget
 rw [← hp.mul]
 dsimp only [prod]
 apply hp.reindex_of_eq
  ((Equiv.prodCongr (Equiv.refl _) (Equiv.prodProdProdComm ..)).trans
   (Equiv.prodProdProdComm ..))
 · simp [ends,Prod.ext_iff,forall_and]
   simp [Format.leg,Prod.ext_iff,forall_and]
   intros
   tauto
 · intro; rfl
def dual (T:Test d):Test d where
 I:=T.I
 F:=T.F.map mirror
 n:=T.m
 m:=T.n
 s a:=T.s (a.1,a.2.2,a.2.1)
 t:=T.t
lemma dual_price (T:Test d) (p:SVal d):T.dual.price p=T.price (reversed p):=rfl
lemma dual_budget (T:Test d) (hp:Scalar p):
  T.dual.budget p=T.budget (reversed p):=by
 unfold budget reversed
 dsimp only [dual]
 apply hp.reindex_of_eq (Equiv.prodCongr (Equiv.refl _) (Equiv.prodComm ..))
 · simp [ends,and_comm]
   simp [Format.leg]
 · intro; rfl
namespace Factors
variable {C D:Type*} [Category* C] [Abelian C] [Linear ℚ C]
 [Category* D] [Abelian D] [Linear ℚ D]
variable {X Y Z X' Y' Z':C} {T U:Test d}
lemma of_mono [Length C] {g:Y ⟶ Z} (h:T.Factors X g) (u:X ⟶ X') [Mono u]:
  ∃ (W:C) (g':Y ⟶ W),rk g'=rk g∧T.Factors X' g':=by
 obtain ⟨W,e,_,he⟩:=h.mono u
 exact ⟨W,_,rk_comp_mono .., he⟩
lemma of_epi [Length C] {g:Y ⟶ Z} (h:T.Factors X g) (u:X' ⟶ X) [Epi u]:
  ∃ (W:C) (g':W ⟶ Z),rk g'=rk g∧T.Factors X' g':=by
 obtain ⟨W,e,_,he⟩:=h.epi u
 exact ⟨W,_,rk_epi_comp .., he⟩
lemma op {g:Y ⟶ Z} (h:T.Factors X g):
  T.dual.Factors (Opposite.op X) g.op:=by
 obtain ⟨a,b,e⟩:=h
 refine ⟨fun j => (b j).op,fun i => (a i).op,fun i => ?_⟩
 dsimp only [dual]
 rw [← op_smul,e i,op_sum]
 exact Fintype.sum_equiv (Equiv.prodComm ..) _ _ (fun _ => rfl)
end Factors
end Test
variable {C:Type*} [Category* C] [Abelian C] [Linear ℚ C]
 [MonoidalCategory C] [MonoidalPreadditive C]
variable {X Y Z X' Y' Z':C} {T U:Test d}
lemma q_tensor_q (r:ℚ) (f:Y ⟶ Z) (s:ℚ) (g:Y' ⟶ Z'):
  (r•f) ⊗ₘ (s•g)=(r*s)•(f ⊗ₘ g):=by
 rw [tensorHom_def,tensorHom_def]
 have hf:(r•f) ▷ Y'=r•f ▷ Y':=(tensorRight Y').map_smul r f
 have hg:Z ◁ (s•g)=s•Z ◁ g:=(tensorLeft Z).map_smul s g
 rw [hf,hg,Linear.smul_comp,Linear.comp_smul,mul_smul]
omit [Linear ℚ C] in
lemma sum_tensor_sum {ι κ:Type*} [Fintype ι] [Fintype κ] (f:ι → (Y ⟶ Z)) (g:κ → (Y' ⟶ Z')):
  (∑ i,f i) ⊗ₘ (∑ j,g j) = ∑ z:ι×κ,(f z.1 ⊗ₘ g z.2):=by
 rw [sum_tensor,Fintype.sum_prod_type]
 simp only [tensor_sum]
namespace Test.Factors
lemma tensor {g:Y ⟶ Z} {g':Y' ⟶ Z'} (h:T.Factors X g) (h':U.Factors X' g'):
  (T.prod U).Factors (X ⊗ X') (g ⊗ₘ g'):=by
 obtain ⟨a,b,e⟩:=h
 obtain ⟨a',b',e'⟩:=h'
 refine ⟨fun z => a z.1 ⊗ₘ a' z.2,fun z => b z.1 ⊗ₘ b' z.2, ?_⟩
 rintro ⟨i,j⟩
 dsimp only [prod]
 rw [← q_tensor_q,e,e',sum_tensor_sum]
 refine Fintype.sum_equiv (Equiv.prodProdProdComm ..) _ _ fun z => ?_
 rw [q_tensor_q,tensorHom_comp_tensorHom]
 rfl
lemma whiskerRight {g:Y ⟶ Z} (h:T.Factors X g) (B:C):
  T.Factors (X ⊗ B) (g ▷ B):=
 h.map (tensorRight B)
end Test.Factors
end BSD.P2.Gauss
namespace BSD.P2.Gauss
open CategoryTheory Limits Opposite SharedCat
variable {d:Type} {p:SVal d}
variable {C:Type*} [Category* C] [Abelian C] [Linear ℚ C] [Length C]
lemma Safe.unop {X:Cᵒᵖ} (h:Safe p X) (hp:Scalar p):Safe (reversed p) X.unop:=by
 intro T Y Z g f
 rw [← T.dual_price, ← T.dual_budget hp, ← rk_op]
 exact h _ _ f.op
end BSD.P2.Gauss
end CurveBSD
end
section
open Filter
open CategoryTheory
namespace CurveBSD.BSD.Common
open CategoryTheory AlgebraicGeometry Filter
open scoped Topology
variable {R:Type} [CommRing R]
def denIdeal {F:Type} [Field F] (i:R →+* F) (x:F):Ideal R :=
 { carrier:={r | i r*x∈i.range}
 , add_mem':=by
    intro r s hr hs
    change _ * x∈i.range
    rw [map_add,add_mul]; exact add_mem hr hs
 , zero_mem':=⟨0,by simp⟩
 , smul_mem':=by
    intro r s hs
    change i (r*s)*x∈i.range
    rw [map_mul,mul_assoc]
    exact mul_mem (i.mem_range_self _) hs }
variable {F:Type} [Field F]
lemma den_local (M:Submonoid R) {S:Type} [CommRing S] [Algebra R S] [IsLocalization M S]
  {i:R →+* F} (j:S →+* F) (h:j.comp (algebraMap R S)=i) (x:F):
  (denIdeal i x).map (algebraMap R S)=denIdeal j x:=by
 subst i
 apply le_antisymm
 · rw [Ideal.map_le_iff_le_comap]
   rintro a ⟨b,e⟩
   exact ⟨_,e⟩
 · rintro s ⟨t,ht⟩
   obtain ⟨a,b,d,ha,hb⟩:=IsLocalization.surj₂ M S s t
   rw [← Ideal.unit_mul_mem_iff_mem _ (IsLocalization.map_units S d),mul_comm,ha]
   exact Ideal.mem_map_of_mem _ ⟨b,by
    rw [RingHom.comp_apply,RingHom.comp_apply,← hb,← ha,map_mul,map_mul,ht,mul_right_comm]⟩
def PoleDen (i:R →+* F) (x:F) (d:Fˣ):Prop:=
 d.val∈i.range∧d.val*x∈i.range∧denIdeal i x≤denIdeal i (d.val⁻¹)
lemma PoleDen.clear {i:R →+* F} {x:F} {d} (h:PoleDen i x d)
  (y:F) (hy:y∈i.range) (e:y*x∈i.range):
  y*d.val⁻¹∈i.range:=by
 obtain ⟨a,rfl⟩:=hy
 exact @h.2.2 a e
open IsFractionRing in
lemma PoleDen.exists (R:Type) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
  [Algebra R F] [IsFractionRing R F] (x:F):
  ∃ d,PoleDen (algebraMap R F) x d:=by
 let i:=algebraMap R F
 let b:R:=den R x
 let a:=num R x
 have h:i b≠0:=IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (den R x).prop
 have e:i a=i b*x:=
  (num_mul_den_eq_num_iff_eq.mpr rfl).symm.trans (mul_comm ..)
 refine ⟨Units.mk0 _ h,⟨b,rfl⟩,⟨a,e⟩,?_⟩
 rintro r ⟨s,hs⟩
 change i s=i r*x at hs
 have hb:b∣a*r:=⟨s,(IsFractionRing.injective R F) (by
  change i _=i _
  rw [map_mul,map_mul,e,hs]; ring)⟩
 obtain ⟨t,rfl⟩:=(num_den_reduced R x).symm.dvd_of_dvd_mul_left hb
 exact ⟨t,by
  change i t=i (b*t)*(i b)⁻¹
  rw [map_mul,mul_comm (i b),mul_assoc,mul_inv_cancel₀ h,mul_one]⟩
namespace Sch
section
variable {K:Type} [CommRing K] {X:Sch K} [AlgebraicGeometry.IsIntegral X.scheme.left]
variable {p:X.scheme.left}
abbrev den (p:X.scheme.left):=denIdeal (X.stalkFF p).toRingHom
lemma AffChart.den_stalk (c:X.AffChart) [Nontrivial c.S] (hp:p∈c.opens) (x:X.ff):
  (denIdeal c.toFF x).map (c.germ hp)=den p x:=by
 let:=(c.germ hp).toAlgebra
 have:=c.stalk_isLocalization hp
 exact den_local (c.prime hp).asIdeal.primeCompl _ (c.stalkFF_germ hp) x
lemma eventually_den_le [IsNoetherianRing K] [LocallyOfFiniteType X.scheme.hom] {x y:X.ff}
  (h:den p x≤den p y) : ∀ᶠ q in 𝓝 p,den q x≤den q y:=by
 obtain ⟨c,hc⟩:=X.exists_affChart_contains (X.localPt p)
 have hp:=c.contains_localPt.mp hc
 have:=c.nontrivial hp
 have:IsNoetherianRing c.S:=by
  let:=c.a.toAlgebra
  have:Algebra.FiniteType K c.S:=c.finiteType
  exact Algebra.FiniteType.isNoetherianRing K _
 obtain ⟨s,e⟩:=(isNoetherianRing_iff_ideal_fg _).mp this (denIdeal c.toFF x)
 have eq (q:X.scheme.left) (hq:q∈c.opens):
   den q x≤den q y ↔ ∀ a∈(s:Set c.S),RegularFnAt (c.toFF a*y) q:=by
  rw [← c.den_stalk hq x,← e,Ideal.map_le_iff_le_comap,Submodule.span_le]
  exact forall_congr' fun a => forall_congr' fun _ => by
   rw [← c.stalkFF_germ hq]
   rfl
 have H:=(eventually_all_finite (s.finite_toSet)).mpr (fun a ha =>
  (isOpen_regularFnAt _).eventually_mem ((eq p hp).mp h a ha))
 filter_upwards [H,c.opens.isOpen.eventually_mem hp] with q hq m
 exact (eq q m).mpr hq
abbrev pole (p:X.scheme.left):=PoleDen (X.stalkFF p).toRingHom
variable {x:X.ff} {d e:X.ffˣ}
lemma eventually_pole [IsNoetherianRing K] [LocallyOfFiniteType X.scheme.hom] (h:pole p x d):
  ∀ᶠ q in 𝓝 p,pole q x d:=by
 filter_upwards [(isOpen_regularFnAt d.val).eventually_mem h.1,
  (isOpen_regularFnAt (d.val*x)).eventually_mem h.2.1,eventually_den_le h.2.2]
  with q h k l
 exact ⟨h,k,l⟩
lemma pole_le (h:pole p x d) (he:RegularFnAt e.val p) (hxe:RegularFnAt (e.val*x) p):
  eqn p d≤eqn p e:=by
 rw [← sub_nonneg,← eqn_div,eqn_nonneg]
 simpa [div_eq_mul_inv,RegularFnAt] using h.clear _ he hxe
lemma pole_unique (h:pole p x d) (k:pole p x e):eqn p d=eqn p e:=
 le_antisymm (pole_le h k.1 k.2.1) (pole_le k h.1 h.2.1)
lemma pole_eq_zero (h:pole p x d):eqn p d=0 ↔ RegularFnAt x p:=by
 constructor
 · intro z
   have k:d.val⁻¹∈(X.stalkFF p).range:=by
    rw [← Units.val_inv_eq_inv_val]
    change RegularFnAt (d⁻¹).val p
    rw [← eqn_nonneg,eqn_inv,z,neg_zero]
   rw [← inv_mul_cancel_left₀ d.ne_zero x]
   exact show _∈(X.stalkFF p).range from mul_mem k h.2.1
 · intro hx
   exact le_antisymm (pole_le (e:=1) h ⟨1,map_one _⟩ (by simpa))
    (eqn_nonneg.mpr h.1)
end
variable {K:Type} [Field K] {X:Sch K} [AlgebraicGeometry.IsIntegral X.scheme.left]
variable {p:X.scheme.left}
variable [Smooth X.scheme.hom]
lemma exists_pole_divisor (x:X.ff):
  ∃ D:X.Cartier,0≤D ∧ ∀ p,D p=0 ↔ RegularFnAt x p:=by
 have k (p:X.scheme.left) : ∃ d,pole p x d:=by
  have:IsRegularRing (X.stalk p):=Regular.stalk K X.scheme.hom p
  have:=Regular.factorial (X.stalk p)
  exact PoleDen.exists _ _
 choose d hd using k
 exact ⟨Cartier.mk (fun p => eqn p (d p)) (fun p =>
   ⟨d p,(eventually_pole (hd p)).mono (fun q h => pole_unique h (hd q))⟩),
  fun p => eqn_nonneg.mpr (hd p).1,fun p => pole_eq_zero (hd p)⟩
lemma exists_pole_divisor_finite (s:Finset X.ff):
  ∃ D:X.Cartier,0≤D ∧ ∀ p,D p=0 ↔ ∀ x∈s,RegularFnAt x p:=by
 classical
 induction s using Finset.induction_on with
 | empty => exact ⟨0,le_rfl,by simp⟩
 | @insert x s _ ih =>
   obtain ⟨D,hD,kD⟩:=exists_pole_divisor x
   obtain ⟨E,hE,kE⟩:=ih
   exact ⟨D+E,add_nonneg hD hE,fun p => by
    rw [Cartier.add_apply,add_eq_zero_iff_of_nonneg (hD p) (hE p),kD,kE]
    simp⟩
variable [IsSeparated X.scheme.hom]
omit [Smooth X.scheme.hom] in
lemma AffChart.mem_iff_regular (c:X.AffChart) [Nontrivial c.S]
  {ι:Type} {z:ι → c.S} (h:Generates c.a z):
  p∈c.opens ↔ ∀ i,RegularFnAt (c.toFF (z i)) p:=by
 constructor
 · intro hp i
   exact ⟨_,DFunLike.congr_fun (c.stalkFF_germ hp) (z i)⟩
 · intro hr
   let y:(spec c.a).pts X.ff:=⟨c.toFF,c.toFF_a⟩
   have m:=X.stalkFF_injective p
   have w:=(X.stalkFF p).comp_algebraMap
   obtain ⟨x,hx⟩:=(h.mem_range_map _ w m y).mpr hr
   have k:=c.hom.naturality _ w x
   rw [hx,show c.hom.app _ y=X.eta from c.map_toFF] at k
   have e:=(X.map_stalkFF p).trans k
   rw [← c.contains_localPt]
   rw [X.map_injective_sep m w e]
   exact c.contains_app _
lemma AffChart.exists_basicOpen (c:X.AffChart) [Nontrivial c.S]:
  ∃ (L:LineBundle X) (s:L.Section),s.basicOpen.opens=c.opens:=by
 classical
 obtain ⟨n,z,hz⟩:=exists_generates c.finiteType
 obtain ⟨D,hD,k⟩:=exists_pole_divisor_finite (Finset.univ.image (fun i => c.toFF (z i)))
 refine ⟨_,D.canonical hD,?_⟩
 ext p
 change p∈(D.canonical hD).basicOpen.opens ↔ p∈c.opens
 rw [D.canonical_open,k,c.mem_iff_regular hz]
 simp
lemma divisorial_of_smooth:X.Divisorial:=by
 intro p
 obtain ⟨c,hc⟩:=X.exists_affChart_contains (X.localPt p)
 have hp:=c.contains_localPt.mp hc
 have:=c.nontrivial hp
 obtain ⟨L,s,e⟩:=c.exists_basicOpen
 have a:IsAffine s.basicOpen.ι.scheme.left.opensRange:=by
  rw [OpenSub.opensRange_ι,e]
  exact c.isAffineOpen
 exact ⟨L,s,e.symm ▸ hp,⟨isAffine_of_isAffineHom s.basicOpen.ι.scheme.left.isoOpensRange.hom⟩⟩
end Sch
variable {K:Type} [Field K] {X:Sch K}
  [AlgebraicGeometry.IsIntegral X.scheme.left] [IsProper X.scheme.hom]
namespace Sch
lemma exists_valuation_center (v:ValuationSubring X.ff)
  (hv : ∀ z:K,algebraMap K X.ff z∈v):
  ∃ p, ∀ x,RegularFnAt x p → x∈v:=by
 let i:=(algebraMap K X.ff).codRestrict v hv
 have e:(algebraMap v X.ff).comp i=algebraMap K X.ff:=rfl
 obtain ⟨z,hz⟩:=X.map_surjective_valuation e X.eta
 let p:=X.support z
 obtain ⟨j,w,d,-⟩:=exists_map_localPt_of_eq (x:=z) (p:=p) rfl
 have eq:=(X.map_map j w _ e _).symm.trans ((congrArg _ d).trans hz)
 have k:(algebraMap v X.ff).comp j=(X.stalkFF p).toRingHom:=
  X.localPt_inj p (hj:=(X.stalkFF p).comp_algebraMap) (eq.trans (X.map_stalkFF p).symm)
 refine ⟨p,?_⟩
 rintro _ ⟨a,rfl⟩
 change (X.stalkFF p).toRingHom a∈v
 rw [← k]
 exact (j a).property
namespace Cartier
lemma sections_finite_proper (D:X.Cartier):Module.Finite K D.sections:=by
 have:=QuasiCompact.compactSpace_of_compactSpace X.scheme.hom
 obtain ⟨s,hs⟩:=isCompact_univ.elim_finite_subcover _
  (fun f => (principal f).isOpen_eq D)
  (fun p _ => Set.mem_iUnion.mpr <| (eqn_surjective p (D p)))
 let r (f:X.ffˣ):=f.val⁻¹
 let V:=Submodule.span K (r '' (s:Set X.ffˣ))
 have:Module.Finite K V := .span_of_finite _ (s.finite_toSet.image _)
 obtain ⟨W,_,hW⟩:=Intersection.rr_finite K X.ff V
 suffices D.sections≤W from .of_injective (Submodule.inclusion this) (Submodule.inclusion_injective _)
 intro x hx
 apply hW
 intro v hv
 obtain ⟨p,hp⟩:=exists_valuation_center v hv
 obtain ⟨f,hf,e⟩:=Set.mem_iUnion₂.mp (hs (Set.mem_univ p))
 refine ⟨r f,Submodule.subset_span ⟨f,hf,rfl⟩,?_⟩
 have hm:=(v.valuation_le_one_iff _).mpr (hp _ (hx p f e))
 calc v.valuation x
  _=v.valuation (x*f.val)*v.valuation (r f):=by
    rw [← map_mul,mul_assoc,show f.val*r f=1 from mul_inv_cancel₀ f.ne_zero,mul_one]
  _≤v.valuation (r f):=by simpa using mul_le_mul_left hm (v.valuation (r f))
end Cartier
end Sch
lemma LineBundle.sections_finite_proper (L:LineBundle X):
  Module.Finite K L.Section:=
 let s:L.RFrame:=Classical.ofNonempty
 have:=(L.div s).sections_finite_proper
 Module.Finite.of_surjective (sectionsEquiv s).symm.toLinearMap
  (sectionsEquiv s).symm.surjective
end CurveBSD.BSD.Common
end
section
open Filter
open CategoryTheory
open CurveBSD CategoryTheory
namespace CurveBSD.BSD.P2.Gauss
open CurveBSD
open CategoryTheory Limits SharedCat
open scoped Classical
variable {d:Type}
variable {C:Type*} [Category* C] [Abelian C] [Linear ℚ C]
namespace Test
structure Ports (T:Test d) (X:C) where
 N:C
 pn:T.n → (N ⟶ X)
 in_:T.n → (X ⟶ N)
 np (j k):in_ j ≫ pn k=if j=k then 𝟙 X else 0
 M:C
 pm:T.m → (M ⟶ X)
 im:T.m → (X ⟶ M)
 mp (j k):im j ≫ pm k=if j=k then 𝟙 X else 0
def standard (T:Test d) (X:C):T.Ports X where
 N := ⨁ fun _:T.n => X
 pn:=biproduct.π _
 in_:=biproduct.ι _
 np j k:=by by_cases h:j=k <;> simp [h]
 M := ⨁ fun _:T.m => X
 pm:=biproduct.π _
 im:=biproduct.ι _
 mp j k:=by by_cases h:j=k <;> simp [h]
namespace Ports
variable {T:Test d} {X Y Z:C} (P:T.Ports X)
def row (i:T.I):P.N ⟶ P.M:=
 ∑ z:T.n×T.m,T.s (i,z)•(P.pn z.1 ≫ P.im z.2)
def w (j:T.I):P.N ⟶ P.M:=
 (T.t j)⁻¹•P.row j
def diff (j i:T.I):=P.row i-T.t i•P.w j
def denom (j:T.I) (U:Subobject P.N):Subobject P.M:=
 Finset.univ.sup fun i => U.push (P.diff j i)
def gap [Length C] (j:T.I) (U:Subobject P.N):ℝ:=
 dirDist (U.push (P.w j)) (P.denom j U)
lemma factors_iff (g:Y ⟶ Z):
  T.Factors X g ↔ ∃ (a:Y ⟶ P.N) (b:P.M ⟶ Z),
   ∀ i,T.t i•g=a ≫ P.row i ≫ b:=by
 have eq (a:Y ⟶ P.N) (b:P.M ⟶ Z) (i:T.I):
   a ≫ P.row i ≫ b =
    ∑ z:T.n×T.m,T.s (i,z)•((a ≫ P.pn z.1) ≫ P.im z.2 ≫ b):=by
  simp [row,Preadditive.sum_comp,Preadditive.comp_sum]
 constructor
 · rintro ⟨u,v,h⟩
   let a := ∑ j,u j ≫ P.in_ j
   let b := ∑ k,P.pm k ≫ v k
   have ua j:a ≫ P.pn j=u j:=by simp [a,Preadditive.sum_comp,P.np,apply_ite]
   have vb k:P.im k ≫ b=v k:=by
    simp [b,Preadditive.comp_sum, ← Category.assoc,P.mp,ite_comp]
   exact ⟨a,b,fun i => by simp only [eq,ua,vb,h]⟩
 · rintro ⟨a,b,h⟩
   exact ⟨fun j => a ≫ P.pn j,fun k => P.im k ≫ b,fun i => (h i).trans (eq a b i)⟩
variable [Length C]
lemma attain (j:T.I) (U:Subobject P.N):
  ∃ (Y Z:C) (g:Y ⟶ Z),T.Factors X g∧rk g=P.gap j U:=by
 let b:=(P.denom j U).proj
 refine ⟨_,_,(U.arrow ≫ P.w j) ≫ b,(P.factors_iff _).mpr ⟨U.arrow,b,fun i => ?_⟩, ?_⟩
 · have e:(U.arrow ≫ P.diff j i) ≫ b=0:=by
    rw [← Subobject.image_le_kernel_iff,Subobject.kernel_proj]
    exact Finset.le_sup (f:=fun i => U.push (P.diff j i)) (Finset.mem_univ i)
   apply Eq.symm
   apply sub_eq_zero.mp
   simpa [diff] using e
 · rw [rk_comp_eq_dirDist,Subobject.kernel_proj]
   rfl
lemma bound {g:Y ⟶ Z} (h:T.Factors X g) {j:T.I} (hj:T.t j≠0):
  ∃ U,rk g≤P.gap j U:=by
 obtain ⟨a,b,e⟩:=(P.factors_iff _).mp h
 have hg:(a ≫ P.w j) ≫ b=g:=by simp [w, ← e,hj]
 refine ⟨imageSubobject a, ?_⟩
 rw [← hg,rk_comp_eq_dirDist,Subobject.image_comp]
 refine dirDist_mono le_rfl (Finset.sup_le fun i _ => ?_)
 rw [← Subobject.image_comp,Subobject.image_le_kernel_iff]
 rw [Category.assoc] at hg
 simp [diff, ← e,hg]
end Ports
end Test
variable {p:SVal d}
section
variable [Length C] {X:C}
lemma Safe.criterion (h:Safe p X) {T:Test d} (P:T.Ports X) (j:T.I) (U:Subobject P.N):
  T.price p*P.gap j U≤T.budget p*len X:=by
 obtain ⟨_,_,g,hg,e⟩:=P.attain j U
 rw [← e]
 exact h _ g hg
lemma Safe.of_criterion (hp:Scalar p)
  (h : ∀ (T:Test d) (j:T.I),T.t j≠0 → T.s≠0 →
   ∃ P:T.Ports X, ∀ U,T.price p*P.gap j U≤T.budget p*len X):
  Safe p X:=by
 intro T Y Z g hg
 have rhs:0≤T.budget p*len X:=mul_nonneg (hp.nonneg ..) (len_nonneg _)
 by_cases ht:T.t=0
 · rw [Test.price,ht,hp.zero,zero_mul]
   exact rhs
 obtain ⟨j,hj⟩ : ∃ j,T.t j≠0:=by simpa [funext_iff] using ht
 by_cases hs:T.s=0
 · obtain ⟨_,_,e⟩:=hg
   have:g=0:=by simpa [hs,hj] using e j
   rw [this,rk_zero,mul_zero]
   exact rhs
 obtain ⟨P,hP⟩:=h T j hj hs
 obtain ⟨U,hu⟩:=P.bound hg hj
 exact (mul_le_mul_of_nonneg_left hu (hp.nonneg ..)).trans (hP _)
end
variable {D:Type*} [Category* D] [Abelian D] [Linear ℚ D]
namespace Test.Ports
variable {T:Test d} {X:C} (P:T.Ports X) (F:C ⥤ D)
variable [PreservesFiniteLimits F]
local instance add_inst:F.Additive:=F.additive_of_preserves_binary_products
abbrev map:T.Ports (F.obj X) where
 N:=F.obj P.N
 M:=F.obj P.M
 pn j:=F.map (P.pn j)
 pm j:=F.map (P.pm j)
 in_ j:=F.map (P.in_ j)
 im j:=F.map (P.im j)
 np j k:=by rw [← F.map_comp,P.np]; split <;> simp
 mp j k:=by rw [← F.map_comp,P.mp]; split <;> simp
lemma map_row (i):(P.map F).row i=F.map (P.row i):=by
 simp [row,map]
lemma map_w (j):(P.map F).w j=F.map (P.w j):=by
 simp [w,map_row]
lemma map_diff (j i):(P.map F).diff j i=F.map (P.diff j i):=by
 simp [diff,map_row,map_w]
variable [PreservesFiniteColimits F]
lemma map_denom (j) (U:Subobject P.N):
  (P.map F).denom j (U.fmap F)=(P.denom j U).fmap F:=by
 simp [denom,map_diff,Subobject.fmap_finset_sup,Subobject.fmap_push]
variable [Length D]
omit [Abelian C] [Linear ℚ C] [Linear ℚ D] [PreservesFiniteColimits F] in
private lemma size_fmap {X:C} (S:Subobject X):
  size (S.fmap F)=len (F.obj S):=by rw [Subobject.fmap_eq_mk,size_mk]
lemma map_gap (j) (U:Subobject P.N):
  (P.map F).gap j (U.fmap F) =
   len (F.obj (U.push (P.w j))) -
    len (F.obj ((U.push (P.w j)⊓P.denom j U:Subobject P.M))):=by
 rw [gap,map_w,map_denom, ← Subobject.fmap_push,
  dirDist, ← Subobject.fmap_inf,size_fmap,size_fmap]
end Test.Ports
open Filter Topology
lemma Safe.of_limit
  [Length D] (Q:C ⥤ D) [PreservesFiniteLimits Q] [PreservesFiniteColimits Q]
  {ι:Type*} {E:ι → Type*} [∀ i,Category* (E i)] [∀ i,Abelian (E i)]
  [∀ i,Linear ℚ (E i)] [∀ i,Length (E i)]
  (F : ∀ i,C ⥤ E i) [∀ i,PreservesFiniteLimits (F i)] [∀ i,PreservesFiniteColimits (F i)]
  (l:Filter ι) [l.NeBot]
  (hQ : ∀ A,Function.Surjective (Subobject.fmap (X:=A) Q))
  (w:ι → ℝ) (hw : ∀ᶠ i in l,0≤w i)
  (hlen : ∀ A,Tendsto (fun i => w i*len ((F i).obj A)) l (𝓝 (len (Q.obj A))))
  (pi:ι → SVal d) (hp:Scalar p)
  (t : ∀ {I} (G:Format (Point d) I) (a:I → ℚ),
   Tendsto (fun i => pi i G a) l (𝓝 (p G a)))
  (X:C) (h : ∀ᶠ i in l,Safe (pi i) ((F i).obj X)):Safe p (Q.obj X):=by
 apply Safe.of_criterion hp
 intro T j _ _
 let P:=T.standard X
 refine ⟨P.map Q,fun U => ?_⟩
 obtain ⟨V,rfl⟩:=hQ _ U
 rw [P.map_gap]
 refine le_of_tendsto_of_tendsto ((t _ _).mul ((hlen _).sub (hlen _))) ((t _ _).mul (hlen _)) ?_
 filter_upwards [hw,h] with i hw hi
 have h':=hi.criterion (P.map (F i)) j (V.fmap (F i))
 rw [P.map_gap] at h'
 rw [← mul_sub,mul_left_comm _ (w i),mul_left_comm _ (w i)]
 exact mul_le_mul_of_nonneg_left h' hw
end CurveBSD.BSD.P2.Gauss
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
namespace World
open FreqBox
variable (w:World σ F) (c d:Coords σ) {u v:ℝ} {p q:Pole}
lemma le_anchor {X:Subobject (w.tape c u)}:
  X≤w.anchor c u p ↔ ∀ i:Tile F,i.pole≤p → X≤w.box c u i.slot i.g:=by
 simp only [anchor,le_iInf_iff]
 exact ⟨fun h i ↦ h i.slot i.g,fun h B g ↦ h ⟨B,g⟩⟩
lemma anchor_anti (h:p≤q):w.anchor c u q≤w.anchor c u p:=
 (le_anchor ..).mpr fun i hp ↦ (le_anchor ..).mp le_rfl i (hp.trans h)
lemma anchor_zero (u):w.anchor c u 0=⊤:=by
 apply top_unique
 refine (w.le_anchor c).mpr fun i hi ↦ ?_
 have H : 0 < i.pole.width := i.slot.width_pole_pos _
 rw [le_antisymm hi i.pole_nonneg] at H
 simp at H
lemma dye_single (B:FreqBox) (g:F.G):
  w.dye c u B (.single F g)=w.box c u B g:=by
 simp [dye]
variable [Good w] (hu:0≤u)
include hu
lemma anti_box {B C:FreqBox} (h:B≤C) (g:F.G):
  w.box c u C g≤w.box c u B g:=
 Good.anti_box c hu h g
lemma box_anti_tile {i j:Tile F} (h:i≤j):
  w.box c u j.slot j.g≤w.box c u i.slot i.g:=by
 rw [h.1]
 exact w.anti_box c hu h.2 _
lemma size_tiles {s:Finset (Tile F)} (h:Tiling s p):
  size (⨅ i∈s,w.box c u i.slot i.g)=cap F c*(u-p.width)⁺ := by
 rw [Good.size_joint _ hu s Tile.slot Tile.g h.apart,h.eq_sum]
 simp [Tile.width_pole]
lemma box_tiles (i:Tile F) {s} (h:Tiling s i.pole):
  w.box c u i.slot i.g = ⨅ j∈s,w.box c u j.slot j.g:=by
 apply eq_of_le_of_size_eq
 · exact le_iInf₂ fun j hj ↦ w.box_anti_tile c hu ((j.pole_le_iff i).mp (h.tile_le hj))
 have hs:Tiling {i} i.pole:=⟨by simp,by simp⟩
 simpa [w.size_tiles c hu h] using w.size_tiles c hu hs
lemma anchor_tiles {s:Finset (Tile F)} (h:Tiling s p):
  w.anchor c u p = ⨅ i∈s,w.box c u i.slot i.g:=by
 apply le_antisymm
 · exact le_iInf₂ fun i hi ↦ (w.le_anchor c).mp le_rfl i (h.tile_le hi)
 refine (w.le_anchor c).mpr fun i hi ↦ ?_
 obtain ⟨t,ht,hj⟩:=h.refine i hi
 rw [w.box_tiles c hu i ht]
 refine le_iInf₂ fun k hk ↦ ?_
 obtain ⟨j,hj,hkj⟩:=hj k hk
 exact iInf₂_le_of_le j hj (w.box_anti_tile c hu hkj)
lemma anchor_pole {t:Tint} (ht:t.Good F) (B:FreqBox):
  w.anchor c u (B.pole t)=w.dye c u B t:=by
 rw [w.anchor_tiles c hu (Tint.tiling_tiles ht B)]
 apply eq_of_forall_le_iff
 simp [Tint.tiles,dye]
lemma size_anchor (hp:0≤p) (ha:p.IsAnchor) (hl:p.AtLevel F):
  size (w.anchor c u p)=cap F c*(u-p.width)⁺ := by
 obtain ⟨s,h⟩:=exists_tiling hp ha hl
 rw [w.anchor_tiles c hu h,w.size_tiles c hu h]
lemma anchor_sup (hp:0≤p) (hpF:p.AtLevel F) (hq:0≤q) (hqF:q.AtLevel F):
  w.anchor c u (p⊔q)=w.anchor c u p⊓w.anchor c u q:=by
 refine le_antisymm (le_inf (w.anchor_anti c le_sup_left) (w.anchor_anti c le_sup_right)) ?_
 refine (w.le_anchor c).mpr fun i hi ↦ ?_
 obtain ⟨t,h,hle⟩:=i.split_sup hp hpF hq hqF hi
 rw [w.box_tiles c hu i h]
 refine le_iInf₂ fun j hj ↦ ?_
 obtain hp | hq:=hle j hj
 · exact (w.le_anchor c).mp inf_le_left j hp
 · exact (w.le_anchor c).mp inf_le_right j hq
variable {c d} (hv:u≤v) {M:Mat c d} (hM:Allowed σ F (v-u) M)
include hv hM
lemma le_pull_anchor (p):
  w.anchor c u p≤(w.anchor d v p).pull (w.through u v M):=by
 simp only [anchor,pull_iInf]
 exact iInf_mono fun B ↦ iInf_mono fun g ↦ iInf_mono fun _ ↦ Good.le_pull_box hu hv hM B g
lemma pull_anchor (hi:Inj σ M) (p):
  (w.anchor d v p).pull (w.through u v M)=w.anchor c u p:=by
 simp only [anchor,pull_iInf,Good.pull_box hu hv hM hi]
end World
lemma count_comp {X:CountCat σ} (S:Subobject X):IsComplemented S:=by
 obtain ⟨f,h⟩:=CountCat.split S.arrow
 exact S.exists_ret_iff.mp ⟨f,(cancel_mono S.arrow).mp (by rw [Category.assoc,h,Category.id_comp])⟩
lemma World.comp_fmap (w:World σ F) {X:CountCat σ} (S:Subobject X):
  IsComplemented (S.fmap w.inc):=by
 obtain ⟨T,hT⟩:=count_comp S
 refine ⟨T.fmap w.inc, ?_⟩
 simp [isCompl_iff,disjoint_iff,codisjoint_iff, ← fmap_inf, ← fmap_sup,
  hT.inf_eq_bot,hT.sup_eq_top]
lemma valH (u:ℝ):(u•Pole.H).Valid F:=Pole.Valid.H.smul _
lemma cap_nonneg (F:Level) (c:Coords σ):0≤cap F c:=
 mul_nonneg c.volume_nonneg (Nat.cast_nonneg _)
lemma len_room (c:Coords σ) (F:Level) (p):
  len (room c F p)=cap F c*p.width⁺ := by
 rw [CountCat.len_eq,weight_room]
 exact ENNReal.toReal_ofReal
  (mul_nonneg (cap_nonneg F c) (posPart_nonneg _))
lemma len_wire (F:Level) (c:Coords σ) (u):
  len (wire F c u)=cap F c*u⁺ := by simp [wire,len_room]
lemma World.len_tape (w:World σ F) (c:Coords σ) (u):
  len (w.tape c u)=cap F c*u⁺ :=
 (w.lenPres _).trans (len_wire ..)
variable {u v z:ℝ}
section
variable {A B:ℕ → Type} {M : ∀ n,Matrix (B n) (A n) Qbar}
lemma Allowed.mono (hM:Allowed σ F u M) (h:u≤v):Allowed σ F v M:=
 ⟨hM.bound.mono (smul_le_smul_of_nonneg_right h Pole.H_nonneg),hM.entire⟩
lemma Allowed.mb (hM:Allowed σ F (v-u) M):
  MatBound σ F (v•Pole.H-u•Pole.H) M:=by
 rw [← sub_smul]
 exact hM.bound
lemma Allowed.one [∀ n,DecidableEq (A n)] (hu:0≤u):
  Allowed σ F u (1 : ∀ n,Matrix (A n) (A n) Qbar):=by
 refine ⟨MatBound.one.mono (smul_nonneg hu Pole.H_nonneg),Eventually.of_forall ?_⟩
 intro n i j
 simp only [Pi.one_apply,Matrix.one_apply]
 split
 · exact isIntegral_one
 · exact isIntegral_zero
lemma Inj.one [∀ n,DecidableEq (A n)] [∀ n,Fintype (A n)]:
  Inj σ (1 : ∀ n,Matrix (A n) (A n) Qbar):=
 Eventually.of_forall fun n _ _ e ↦ by simpa using e
end
variable {c d e:Coords σ} {M:Mat c d} {N:Mat d e}
lemma mono_roomMap {p q} (hp:Pole.Valid p F) (hq:Pole.Valid q F)
  (hM:MatBound σ F (q-p) M) (hi:Inj σ M):
  Mono (roomMap c d F p q M):=by
 refine CountCat.mono_of_app (fun I x y h ↦ ?_)
 obtain ⟨a,ha,rfl⟩:=roomRead_surj hp x
 obtain ⟨b,hb,rfl⟩:=roomRead_surj hp y
 rw [roomMap_read hp hq hM ha,roomMap_read hp hq hM hb,
  roomRead_eq hq (hM.run ha) (hM.run hb)] at h
 rw [roomRead_eq hp ha hb]
 refine nonpos_iff_eq_zero.mp (le_trans (cost_le_of_fibers ?_) h.le)
 filter_upwards [hi] with n hn i j h
 exact hn (by simpa [run,Matrix.mulVec_sub] using h)
lemma mono_feed (hM:Allowed σ F (v-u) M) (hi:Inj σ M):Mono (feed F u v M):=
 mono_roomMap (valH _) (valH _) hM.mb hi
lemma feed_comp (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (z-v) N):
  feed F u v M ≫ feed F v z N=feed F u z (fun n ↦ N n*M n):=
 roomMap_comp (valH _) (valH _) (valH _) hM.mb hN.mb
lemma feed_one [∀ n,DecidableEq (c n)]:
  feed F u u (1:Mat c c)=𝟙 _:=by
 rw [feed,roomMap_one (valH _) (valH _) le_rfl,roomIncl_refl (valH _)]
namespace World
variable (w:World σ F)
lemma mono_through (hM:Allowed σ F (v-u) M) (hi:Inj σ M):
  Mono (w.through u v M):=by
 have:=mono_feed hM hi
 unfold through
 infer_instance
lemma through_comp (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (z-v) N):
  w.through u v M ≫ w.through v z N=w.through u z (fun n ↦ N n*M n):=by
 simp only [through, ← Functor.map_comp,feed_comp hM hN]
lemma through_one [∀ n,DecidableEq (c n)]:
  w.through u u (1:Mat c c)=𝟙 _:=by simp [through,feed_one]
variable (c)
def widen (u v:ℝ):w.tape c u ⟶ w.tape c v:=
 w.through u v (1:Mat c c)
lemma mono_widen (h:u≤v):Mono (w.widen c u v):=
 w.mono_through (.one (sub_nonneg.mpr h)) .one
variable {c}
lemma widen_through (hu:u≤v) (hM:Allowed σ F (z-v) M):
  w.widen c u v ≫ w.through v z M=w.through u z M:=by
 rw [widen,through_comp _ (.one (sub_nonneg.mpr hu)) hM]
 simp
lemma through_widen (hM:Allowed σ F (v-u) M) (hz:v≤z):
  w.through u v M ≫ w.widen d v z=w.through u z M:=by
 rw [widen,through_comp _ hM (.one (sub_nonneg.mpr hz))]
 simp
variable (c)
variable [Good w]
lemma pull_widen_anchor (hu:0≤u) (hv:u≤v) (p):
  (w.anchor c v p).pull (w.widen c u v)=w.anchor c u p:=
 w.pull_anchor hu hv (.one (sub_nonneg.mpr hv)) .one p
end World
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
open CategoryTheory
namespace CurveBSD
open CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {A B C:ℕ → Type} {c d e:Coords σ}
variable {u v z:ℝ}
abbrev Mx (A B:ℕ → Type) := ∀ n,Matrix (B n) (A n) Qbar
variable {M N:Mx A B}
def Moderate (σ:Scale) (F:Level) (M:Mx A B):=
 ∃ u:ℝ,Allowed σ F u M
namespace Allowed
lemma moderate (hM:Allowed σ F u M):Moderate σ F M:=⟨_,hM⟩
lemma zero:Allowed σ F u (0:Mx A B):=
 ⟨.zero, .of_forall fun _ _ _ ↦ isIntegral_zero⟩
lemma add (hM:Allowed σ F u M) (hN:Allowed σ F u N):
  Allowed σ F u (M+N):=
 ⟨hM.bound.add hN.bound,(hM.entire.and hN.entire).mono fun _ h _ _ ↦ (h.1 ..).add (h.2 ..)⟩
lemma congr (hM:Allowed σ F u M) (h : ∀ᶠ n in σ.f,M n=N n):Allowed σ F u N:=
 ⟨hM.bound.congr h,(hM.entire.and h).mono fun _ g ↦ g.2 ▸ g.1⟩
lemma mul [∀ n,Fintype (A n)] {L:Mx C A} (hM:Allowed σ F u M) (hL:Allowed σ F v L)
  (hs:Slow σ (fun n ↦ Fintype.card (A n))):
  Allowed σ F (u+v) (fun n ↦ M n*L n):=by
 constructor
 · rw [add_smul]; exact hM.bound.mul hL.bound hs
 · filter_upwards [hM.entire,hL.entire] with n h k i j
   rw [Matrix.mul_apply]
   exact IsIntegral.sum _ fun a _ ↦ (h ..).mul (k ..)
lemma comp {M:Mx A c} {N:Mx c C} (hN:Allowed σ F (z-v) N) (hM:Allowed σ F (v-u) M):
  Allowed σ F (z-u) (fun n ↦ N n*M n):=
 (hN.mul hM c.slow).mono (sub_add_sub_cancel ..).le
lemma of_entries {D:ℕ → Type} {L:Mx C D} (hM:Allowed σ F u M)
  (h : ∀ᶠ n in σ.f, ∀ i j,L n i j=0 ∨ ∃ x y,L n i j=M n x y):
  Allowed σ F u L:=by
 constructor
 · apply Bound.of_range hM.bound
   filter_upwards [h] with n hn ⟨i,j⟩
   exact (hn i j).imp id (fun ⟨x,y,h'⟩ ↦ ⟨⟨x,y⟩,h'.symm⟩)
 · filter_upwards [h,hM.entire] with n hn k i j
   rcases hn i j with e|⟨x,y,e⟩
   · exact e.symm ▸ isIntegral_zero
   · rw [e]; apply k
lemma bit (h : ∀ᶠ n in σ.f, ∀ i j,M n i j=0∨M n i j=1):Allowed σ F 0 M:=by
 apply of_entries (.one (A:=fun _ ↦ Unit) le_rfl)
 filter_upwards [h] with n hn i j
 exact (hn i j).imp id fun e ↦ ⟨(),(),by simp [e]⟩
end Allowed
namespace Moderate
lemma up (h:Moderate σ F M) (u:ℝ) : ∃ v≥u,Allowed σ F (v-u) M:=by
 obtain ⟨a,h⟩:=h
 exact ⟨max u (u+a),le_max_left .., h.mono (by rw [le_sub_iff_add_le,add_comm]; exact le_max_right ..)⟩
lemma joint (h:Moderate σ F M) (k:Moderate σ F N) (u:ℝ):
  ∃ v≥u,Allowed σ F (v-u) M∧Allowed σ F (v-u) N:=by
 obtain ⟨v,hv,hM⟩:=h.up u
 obtain ⟨z,hz,hN⟩:=k.up u
 exact ⟨max v z,hv.trans (le_max_left ..),hM.mono (by gcongr; exact le_max_left ..),
  hN.mono (by gcongr; exact le_max_right ..)⟩
lemma zero:Moderate σ F (0:Mx A B):=⟨0,.zero⟩
lemma add (h:Moderate σ F M) (k:Moderate σ F N):Moderate σ F (M+N):=
 let ⟨_,_,hM,hN⟩:=h.joint k 0
 ⟨_,hM.add hN⟩
lemma mul {M:Mx A c} {N:Mx c C} (h:Moderate σ F N) (k:Moderate σ F M):
  Moderate σ F (fun n ↦ N n*M n):=
 let ⟨_,hN⟩:=h
 let ⟨_,hM⟩:=k
 ⟨_,hN.mul hM c.slow⟩
end Moderate
section
variable {M N:Mat c d}
lemma feed_add (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (v-u) N):
  feed F u v (M+N)=feed F u v M+feed F u v N:=
 roomMap_add (valH _) (valH _) hM.mb hN.mb
lemma feed_zero:feed F u v (0:Mat c d)=0:=
 roomMap_zero (valH _) (valH _)
lemma feed_congr (hM:Allowed σ F (v-u) M) (h : ∀ᶠ n in σ.f,M n=N n):
  feed F u v M=feed F u v N:=
 roomMap_congr (valH _) (valH _) hM.mb h
namespace World
variable (w:World σ F)
lemma through_add (hM:Allowed σ F (v-u) M) (hN:Allowed σ F (v-u) N):
  w.through u v (M+N)=w.through u v M+w.through u v N:=by
 simp only [through,feed_add hM hN,Functor.map_add]
lemma through_zero:w.through u v (0:Mat c d)=0:=by
 simp only [through,feed_zero,Functor.map_zero]
lemma through_congr (hM:Allowed σ F (v-u) M) (h : ∀ᶠ n in σ.f,M n=N n):
  w.through u v M=w.through u v N:=
 congrArg w.inc.map (feed_congr hM h)
end World
end
def Subrow (σ:Scale) (M:Mx A B) (N:Mx A C):=
 ∀ᶠ n in σ.f, ∀ i,M n i=0 ∨ ∃ j,M n i=N n j
lemma Allowed.subrow {N:Mx A C} (h:Allowed σ F u N) (k:Subrow σ M N):
  Allowed σ F u M:=
 h.of_entries <| k.mono fun _ hk i j ↦ (hk i).imp (congrFun · j)
  (fun ⟨l,e⟩ ↦ ⟨l,j,congrFun e j⟩)
lemma Moderate.subrow {N:Mx A C} (h:Moderate σ F N) (k:Subrow σ M N):
  Moderate σ F M:=
 let ⟨_,hN⟩:=h; ⟨_,hN.subrow k⟩
lemma Subrow.factor [∀ n,Fintype (C n)] {N:Mx A C} (h:Subrow σ M N) (F:Level):
  ∃ D:Mx C B,Allowed σ F 0 D ∧ ∀ᶠ n in σ.f,D n*N n=M n:=by
 let D:Mx C B:=fun n ↦ .of fun i j ↦
  if h : ∃ l,M n i=N n l then if h.choose=j then 1 else 0 else 0
 refine ⟨D,.bit ?_,?_⟩
 · exact .of_forall fun _ _ _ ↦ by dsimp [D]; split_ifs <;> simp
 · filter_upwards [h] with n hn
   ext i j
   by_cases e : ∃ l,M n i=N n l
   · simpa [Matrix.mul_apply,D,e] using congrFun e.choose_spec.symm j
   · have hm:=(hn i).resolve_right e
     simpa [Matrix.mul_apply,D,e] using congrFun hm.symm j
lemma pivot {K I R:Type*} [Field K] [Fintype I] [Fintype R] (X:Matrix R I K)
  (h:Function.Surjective X.mulVec):
  ∃ D:Matrix I R K,(∀ i j,D i j=0∨D i j=1)∧Function.Injective (X*D).mulVec:=by
 obtain ⟨κ,b,_,hs,hli⟩:=exists_linearIndependent' K X.col
 rw [← Matrix.range_mulVecLin,LinearMap.range_eq_top.mpr h] at hs
 let e:R ≃ κ:=(Pi.basisFun K R).indexEquiv (.mk hli hs.ge)
 let D:Matrix I R K := .of fun i j ↦ if i=b (e j) then 1 else 0
 have hx:(X*D).col=(X.col∘b)∘e:=by
  ext i j
  simp [Matrix.col,Matrix.mul_apply,D] <;> rfl
 refine ⟨D,fun i j ↦ by dsimp [D]; split <;> simp, ?_⟩
 rw [Matrix.mulVec_injective_iff,hx]
 exact hli.comp _ e.injective
variable [∀ n,Fintype (A n)] [∀ n,Fintype (B n)]
def Surj (σ:Scale) (M:Mx A B) := ∀ᶠ n in σ.f,Function.Surjective (M n).mulVec
lemma Surj.pivot (h:Surj σ M) (F:Level):
  ∃ D:Mx B A,Allowed σ F 0 D∧Inj σ (fun n ↦ M n*D n):=by
 choose! D hD using fun n ↦ Primary.pivot (M n)
 exact ⟨D, .bit (h.mono fun n hn ↦ (hD n hn).1),h.mono fun n hn ↦ (hD n hn).2⟩
lemma Inj.surj {M:Mx A A} (h:Inj σ M):Surj σ M:=
 h.mono fun n hn ↦ (LinearMap.injective_iff_surjective (f:=(M n).mulVecLin)).mp hn
end BSD.P2.Primary
end CurveBSD
end
section
open CategoryTheory
open Filter
open CurveBSD CategoryTheory
namespace CurveBSD
open CurveBSD
open CategoryTheory Limits Subobject Filter
open scoped Classical
namespace BSD.P2.Primary
open CurveBSD.BSD.P2.Count SharedCat
variable {σ:Scale} {F:Level}
variable {A B C:ℕ → Type} {c d e:Coords σ}
variable {u v z:ℝ}
open OrderDual
section
variable {G:Type*} [Category* G] [Abelian G] {X Y Z:G}
def conduct (f:X ⟶ Y) (p:(Subobject Y)ᵒᵈ):=toDual (p.ofDual.pull f)
lemma conduct_mono (f:X ⟶ Y):Monotone (conduct f):=
 fun _ _ h ↦ pull_mono f h
lemma conduct_iSup [SubobjectComplete G] (f:X ⟶ Y) {ι:Sort*} (p:ι → (Subobject Y)ᵒᵈ):
  conduct f (⨆ i,p i) = ⨆ i,conduct f (p i):=
 congrArg toDual <| pull_iInf _ _
lemma conduct_comp (f:X ⟶ Y) (g:Y ⟶ Z) (p):
  conduct (f ≫ g) p=conduct f (conduct g p):=
 congrArg toDual <| pull_comp _ _ _
lemma conduct_add_le (f g:X ⟶ Y) (p):
  conduct (f+g) p≤conduct f p⊔conduct g p:=
 inf_le_pull_add ..
lemma size_conduct_le [Length G] (f:X ⟶ Y) (p):
  size (conduct f p) ≤ size p := by
 obtain ⟨p,rfl⟩:=toDual.surjective p
 simpa only [conduct,ofDual_toDual,size_toDual,pull_top,dirDist,top_inf_eq] using dirDist_pull_le f ⊤ p
end
namespace World
variable (w:World σ F)
abbrev Cond (c:Coords σ) (u:ℝ):=(Subobject (w.tape c u))ᵒᵈ
def parcel (c:Coords σ) (u:ℝ) (B:FreqBox) (s:Finset F.G):w.Cond c u:=
 ⨆ g∈s,toDual (w.box c u B g)
variable {R S:FreqBox} {s t:Finset F.G}
section
variable (c) [w.Good]
lemma parcel_mono (hu:0≤u) (h:R≤S) (hst:s⊆t):
  w.parcel c u R s≤w.parcel c u S t:=
 iSup₂_le fun g hg ↦ le_iSup₂_of_le g (hst hg) (w.anti_box c hu h g)
lemma size_parcel (hR:R.μ≤u) (s:Finset F.G):
  size (w.parcel c u R s)=cap F c*(R.μ/F.degree*s.card):=by
 have hu:=R.μ_pos.le.trans hR
 have hd:(s.card:ℝ)≤F.degree:=by
  rw [← F.card_G,Nat.card_eq_fintype_card]
  exact_mod_cast s.card_le_univ
 have hp:0<(F.degree:ℝ):=Nat.cast_pos.mpr F.degree_pos
 have hm:(s.card:ℝ)*(R.μ/F.degree)≤u:=calc
  _≤F.degree*(R.μ/F.degree):=
   mul_le_mul_of_nonneg_right hd (div_nonneg R.μ_pos.le hp.le)
  _=R.μ:=mul_div_cancel₀ _ hp.ne'
  _≤_:=hR
 change size (toDual (⨅ g∈s,w.box c u R g))=_
 rw [size_toDual,size_top,w.len_tape,posPart_eq_self.mpr hu,
  Good.size_joint c hu s (fun _ ↦ R) (fun g ↦ g) (fun _ _ _ _ hn e ↦ (hn e).elim),
  Finset.sum_const,nsmul_eq_mul,posPart_eq_self.mpr (sub_nonneg.mpr hm)]
 ring
end
variable {M N:Mat c d}
def send (u:ℝ) (M:Mat c d) (R:FreqBox) (s:Finset F.G):w.Cond c u:=
 ⨆ v≥u, ⨆ (_:Allowed σ F (v-u) M),
  conduct (w.through u v M) (w.parcel d v R s)
variable [w.Good]
lemma pass_parcel_le (hu:0≤u) (hv:u≤v) (hM:Allowed σ F (v-u) M) (R s):
  conduct (w.through u v M) (w.parcel d v R s)≤w.parcel c u R s:=by
 simp only [parcel,conduct_iSup]
 exact iSup₂_mono fun g _ ↦ Good.le_pull_box hu hv hM R g
lemma pass_parcel (hu:0≤u) (hv:u≤v) (hM:Allowed σ F (v-u) M)
  (hi:Inj σ M) (R s):
  conduct (w.through u v M) (w.parcel d v R s)=w.parcel c u R s:=by
 simp only [parcel,conduct_iSup]
 exact iSup_congr fun g ↦ iSup_congr fun _ ↦ congrArg toDual <| Good.pull_box hu hv hM hi R g
lemma widen_parcel (hu:0≤u) (hv:u≤v) (R s):
  conduct (w.widen c u v) (w.parcel c v R s)=w.parcel c u R s:=
 w.pass_parcel hu hv (.one (sub_nonneg.mpr hv)) .one R s
lemma send_eq (hu:0≤u) (hv:u≤v) (hM:Allowed σ F (v-u) M) (R s):
  w.send u M R s=conduct (w.through u v M) (w.parcel d v R s):=by
 apply le_antisymm
 · refine iSup₂_le fun z hz ↦ iSup_le fun h ↦ ?_
   rcases le_total z v with hzv|hvz
   · rw [← w.widen_parcel (hu.trans hz) hzv, ← conduct_comp,w.through_widen h hzv]
   · rw [← w.widen_parcel (hu.trans hv) hvz, ← conduct_comp,w.through_widen hM hvz]
 · exact le_iSup₂_of_le v hv (le_iSup_of_le hM le_rfl)
lemma pass_send (hu:0≤u) (hv:u≤v) (hM:Allowed σ F (v-u) M)
  {L:Mat d e} (h:Moderate σ F L) (R s):
  conduct (w.through u v M) (w.send v L R s)=w.send u (fun n ↦ L n*M n) R s:=by
 obtain ⟨z,hz,hL⟩:=h.up v
 rw [w.send_eq (hu.trans hv) hz hL, ← conduct_comp,w.through_comp hM hL,
  w.send_eq hu (hv.trans hz) (hL.comp hM)]
lemma send_le (hu:0≤u) (M:Mat c d) (R s):w.send u M R s≤w.parcel c u R s:=
 iSup₂_le fun _ hv ↦ iSup_le fun hM ↦ w.pass_parcel_le hu hv hM R s
section
variable (hu:0≤u)
include hu
lemma send_mono (M:Mat c d) (h:R≤S) (hst:s⊆t):
  w.send u M R s≤w.send u M S t:=
 iSup₂_mono fun _ hv ↦ iSup_mono fun _ ↦
  conduct_mono _ (w.parcel_mono _ (hu.trans hv) h hst)
lemma send_inj (h:Moderate σ F M) (hi:Inj σ M) (R s):
  w.send u M R s=w.parcel c u R s:=by
 obtain ⟨v,hv,hM⟩:=h.up u
 rw [w.send_eq hu hv hM,w.pass_parcel hu hv hM hi]
lemma send_mul_le (h:Moderate σ F M) {L:Mat d e} (k:Moderate σ F L) (R s):
  w.send u (fun n ↦ L n*M n) R s≤w.send u M R s:=by
 obtain ⟨v,hv,hM⟩:=h.up u
 rw [← w.pass_send hu hv hM k,w.send_eq hu hv hM]
 exact conduct_mono _ (w.send_le (hu.trans hv) ..)
lemma send_mul (h:Moderate σ F M) {L:Mat d e} (k:Moderate σ F L) (hi:Inj σ L) (R s):
  w.send u (fun n ↦ L n*M n) R s=w.send u M R s:=by
 obtain ⟨v,hv,hM⟩:=h.up u
 rw [← w.pass_send hu hv hM k,w.send_eq hu hv hM,w.send_inj (hu.trans hv) k hi]
lemma send_congr (h:Moderate σ F M) (he : ∀ᶠ n in σ.f,M n=N n) (R s):
  w.send u M R s=w.send u N R s:=by
 obtain ⟨v,hv,hM⟩:=h.up u
 rw [w.send_eq hu hv hM,w.send_eq hu hv (hM.congr he),w.through_congr hM he]
lemma send_subrow (h:Moderate σ F M) {L:Mat c e} (hs:Subrow σ L M) (R s):
  w.send u L R s≤w.send u M R s:=by
 obtain ⟨D,hD,hL⟩:=hs.factor F
 rw [← w.send_congr hu (hD.moderate.mul h) hL]
 exact w.send_mul_le hu h hD.moderate ..
lemma send_zero (R s):w.send u (0:Mat c d) R s=⊥:=by
 rw [w.send_eq hu le_rfl .zero,w.through_zero,conduct,pull_zero]
 rfl
lemma send_add_le (h:Moderate σ F M) (k:Moderate σ F N) (R s):
  w.send u (M+N) R s≤w.send u M R s⊔w.send u N R s:=by
 obtain ⟨v,hv,hM,hN⟩:=h.joint k u
 rw [w.send_eq hu hv (hM.add hN),w.send_eq hu hv hM,w.send_eq hu hv hN,
  w.through_add hM hN]
 exact conduct_add_le ..
lemma send_cover {ι:Type*} (p:Finset ι) {d:ι → Coords σ}
  (A : ∀ i,Mat c (d i)) (h : ∀ i∈p,Moderate σ F (A i)) {M:Mat c e}
  (hc : ∀ᶠ n in σ.f, ∀ j,M n j=0 ∨ ∃ i∈p, ∃ k,M n j=A i n k) (R s):
  Moderate σ F M∧w.send u M R s ≤ ⨆ i∈p,w.send u (A i) R s:=by
 induction p using Finset.induction_on generalizing M with
 | empty =>
   have h0 : ∀ᶠ n in σ.f,(0:Mat c e) n=M n:=by
    filter_upwards [hc] with n hn
    exact (funext fun j ↦ (hn j).resolve_right (by simp)).symm
   refine ⟨?_, ?_⟩
   · exact ⟨0,Allowed.zero.congr h0⟩
   · rw [← w.send_congr hu .zero h0,w.send_zero hu]
     exact bot_le
 | insert i p hi ih =>
   let N:Mat c e:=fun n ↦ .of fun j ↦ if ∃ k,M n j=A i n k then M n j else 0
   have eN n j:N n j=if ∃ k,M n j=A i n k then M n j else 0:=rfl
   have hs:Subrow σ N (A i):=Eventually.of_forall fun n j ↦ by
    rw [eN]
    split
    · exact Or.inr ‹_›
    · exact Or.inl rfl
   have hc' : ∀ᶠ n in σ.f, ∀ j,
     (M-N) n j=0 ∨ ∃ i∈p, ∃ k,(M-N) n j=A i n k:=by
    filter_upwards [hc] with n hn j
    rw [show (M-N) n j=M n j-N n j from rfl]
    rw [eN]
    split
    · exact Or.inl (sub_self _)
    · rw [sub_zero]
      simpa [‹¬_›] using hn j
   obtain ⟨hm,hl⟩:=ih (fun _ hj ↦ h _ (Finset.mem_insert_of_mem hj)) hc'
   have ha:=h i (Finset.mem_insert_self ..)
   have hn:=ha.subrow hs
   rw [← add_sub_cancel N M]
   exact ⟨hn.add hm,(w.send_add_le hu hn hm R s).trans <|
    sup_le (le_iSup₂_of_le i (Finset.mem_insert_self ..) (w.send_subrow hu ha hs R s))
     (hl.trans (iSup₂_mono' fun j hj ↦ ⟨j,Finset.mem_insert_of_mem hj,le_rfl⟩))⟩
end
lemma size_send (h:Moderate σ F M) (hi:Surj σ M) (hR:R.μ≤u) (s):
  size (w.send u M R s)=cap F d*(R.μ/F.degree*s.card):=by
 have hu:=R.μ_pos.le.trans hR
 apply le_antisymm
 · obtain ⟨v,hv,hM⟩:=h.up u
   rw [w.send_eq hu hv hM, ← w.size_parcel d (hR.trans hv)]
   exact size_conduct_le ..
 · obtain ⟨D,hD,hin⟩:=hi.pivot F
   have hD':Allowed σ F (u-u) D:=by rwa [sub_self]
   rw [← w.size_parcel d hR, ← w.send_inj hu (h.mul hD.moderate) hin,
    ← w.pass_send hu le_rfl hD' h]
   exact size_conduct_le ..
omit [w.Good] in
lemma send_colors (u) (M:Mat c d) (R s):
  w.send u M R s = ⨆ g∈s,w.send u M R {g}:=by
 simp only [send,parcel,conduct_iSup,Finset.mem_singleton,iSup_iSup_eq_left]
 apply eq_of_forall_ge_iff; intro x; simp only [iSup_le_iff]
 exact ⟨fun h _ _ _ _ _ ↦ h _ ‹_› ‹_› _ ‹_›,fun h _ _ _ _ _ ↦ h _ ‹_› _ ‹_› ‹_›⟩
end World
end BSD.P2.Primary
end CurveBSD
end
end
