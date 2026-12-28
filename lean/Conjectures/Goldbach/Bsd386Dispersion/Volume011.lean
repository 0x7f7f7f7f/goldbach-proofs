import Conjectures.Goldbach.Bsd386Dispersion.Volume001
import Conjectures.Goldbach.Bsd386Dispersion.Volume008
import Conjectures.Goldbach.Bsd386Dispersion.Volume009
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Algebra.Category.Grp.Injective
import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
open Filter
namespace CurveBSD.BSD
open NumberField Filter
variable {K:Type} [Field K] [NumberField K] [Places K]
lemma IPlace.norm_pow_localDegree (v:IPlace K) (x:K):
  ‖algebraMap K v.Completion x‖ ^ v.localDegree =
   v.toInfinite x^v.toInfinite.mult:=by
 rw [v.norm_eq,v.localDegree_eq_mult]
namespace FPlace
lemma norm_pow_localDegree (v:FPlace K) (x:K):
  ‖algebraMap K v.Completion x‖ ^ v.localDegree=FinitePlace.mk v.toPrime x:=by
 exact ProductImpl.norm_pow_localDegree v x
def equivFinite:FPlace K ≃ FinitePlace K:=
 equivPrime.trans FinitePlace.equivHeightOneSpectrum.symm
lemma norm_pow_localDegree' (v:FPlace K) (x:K):
  ‖algebraMap K v.Completion x‖ ^ v.localDegree=equivFinite v x:=
 v.norm_pow_localDegree x
lemma eventually_norm_eq_one {x:K} (hx:x≠0):
  ∀ᶠ v:FPlace K in cofinite, ‖algebraMap K v.Completion x‖ = 1:=by
 have h : ∀ᶠ w:FinitePlace K in cofinite,w x=1:=
  FinitePlace.hasFiniteMulSupport hx
 filter_upwards [equivFinite.injective.tendsto_cofinite.eventually h] with v hv
 exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) v.localDegree_pos.ne').mp
  ((v.norm_pow_localDegree' x).trans hv)
lemma eventually_norm_le_one (x:K):
  ∀ᶠ v:FPlace K in cofinite, ‖algebraMap K v.Completion x‖ ≤ 1:=by
 by_cases hx:x=0
 · simp [hx]
 · exact (eventually_norm_eq_one hx).mono fun _ => Eq.le
end FPlace
namespace Place
lemma eventually_norm_eq_one {x:K} (hx:x≠0):
  ∀ᶠ v:Place K in cofinite, ‖algebraMap K v.Completion x‖ = 1:=
 eventually_cofinite_iff.mpr (FPlace.eventually_norm_eq_one hx)
lemma eventually_modulus_eq_one {x:K} (hx:x≠0):
  ∀ᶠ v:Place K in cofinite,v.modulus (algebraMap K v.Completion x)=1:=
 (eventually_norm_eq_one hx).mono fun v hv => by rw [modulus,hv,one_pow]
lemma product_formula {x:K} (hx:x≠0):
  ∏ᶠ v:Place K, ‖algebraMap K v.Completion x‖ ^ v.localDegree=1:=by
 refine (finprod_split _ (eventually_modulus_eq_one hx)).trans ?_
 rw [mul_comm]
 have h:=prod_abs_eq_one hx
 rw [← finprod_eq_prod_of_fintype, ← finprod_comp_equiv IPlace.equivInfinite,
  ← finprod_comp_equiv FPlace.equivFinite] at h
 exact (congrArg₂ (· * ·)
  (finprod_congr fun v => v.norm_pow_localDegree x)
  (finprod_congr fun v => v.norm_pow_localDegree' x)).trans h
lemma product_formula_modulus {x:K} (hx:x≠0):
  ∏ᶠ v:Place K,v.modulus (algebraMap K v.Completion x)=1:=
 product_formula hx
lemma product_formula_log (x:K):
  ∑ᶠ v:Place K,(v.localDegree:ℝ)*Real.log ‖algebraMap K v.Completion x‖ = 0:=by
 by_cases hx:x=0
 · simp [hx]
 simp_rw [← Real.log_pow]
 rw [← Real.log_finprod,product_formula hx,Real.log_one]
 exact fun v => v.modulus_pos ((map_ne_zero _).mpr hx)
lemma hasFiniteSupport_log_norm (x:K):
  Function.HasFiniteSupport (fun v:Place K => Real.log ‖algebraMap K v.Completion x‖):=by
 change ∀ᶠ v:Place K in cofinite,_=0
 by_cases hx:x=0
 · simp [hx]
 exact (eventually_norm_eq_one hx).mono fun v hv => by rw [hv,Real.log_one]
end Place
end CurveBSD.BSD
end
section
noncomputable section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
variable {K:Type} [Field K] [NumberField K] [Places K]
def O:(v:Place K) → Subring v.Completion
 | .finite w => (localSubring w.Completion).toSubring
 | .infinite _ => ⊤
def U (v:Place K):Subgroup v.Completionˣ where
 carrier:={x | (x:v.Completion)∈O v∧((x⁻¹:_ˣ):v.Completion)∈O v}
 one_mem':=by simp
 mul_mem':=by
  rintro x y ⟨a,b⟩ ⟨c,d⟩
  exact ⟨(O v).mul_mem a c,by rw [mul_inv_rev]; exact (O v).mul_mem d b⟩
 inv_mem':=by
  rintro x ⟨a,b⟩
  exact ⟨b,by rw [inv_inv]; exact a⟩
lemma U_finite (w:FPlace K) (x:w.Completionˣ):
  x∈U (.finite w) ↔ ‖(x:w.Completion)‖ = 1:=by
 change (‖(x:w.Completion)‖ ≤ 1 ∧ ‖(↑(x⁻¹):w.Completion)‖ ≤ 1) ↔ _
 rw [Units.val_inv_eq_inv_val,norm_inv,inv_le_one₀ (norm_pos_iff.mpr x.ne_zero)]
 exact le_antisymm_iff.symm
lemma U_infinite (w:IPlace K) (x:w.Completionˣ):x∈U (.infinite w):=⟨trivial,trivial⟩
lemma O_finite (w:FPlace K):
  (O (.finite w):Set w.Completion)=Metric.closedBall 0 1:=
 Set.ext fun x => by rw [Metric.mem_closedBall,dist_zero_right]; rfl
lemma O_open (v:Place K):IsOpen (O v:Set v.Completion):=by
 cases v with
 | infinite => exact isOpen_univ
 | finite w =>
   change IsOpen (O (.finite w):Set w.Completion)
   rw [O_finite]
   exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
lemma U_open (v:Place K):IsOpen (U v:Set v.Completionˣ):=
 ((O_open v).preimage Units.continuous_val).inter
  ((O_open v).preimage (Units.continuous_val.comp continuous_inv))
lemma O_compact (w:FPlace K):IsCompact (O (.finite w):Set w.Completion):=by
 rw [O_finite]; exact isCompact_closedBall _ _
lemma U_compact (w:FPlace K):IsCompact (U (.finite w):Set w.Completionˣ):=by
 rw [Units.isOpenEmbedding_val.isEmbedding.isCompact_iff]
 suffices Units.val '' (U (.finite w):Set w.Completionˣ)=Metric.sphere 0 1 by
  rw [this]
  exact isCompact_sphere _ _
 ext x
 rw [Metric.mem_sphere,dist_zero_right]
 exact ⟨by rintro ⟨y,h,rfl⟩; exact (U_finite _ _).mp h,
  fun h => ⟨Units.mk0 x (by rintro rfl; simp at h),(U_finite _ _).mpr h,rfl⟩⟩
variable (K)
abbrev Ade:=Πʳ v:Place K,[v.Completion,O v]
abbrev Ide:=Πʳ v:Place K,[v.Completionˣ,U v]
instance:Fact (∀ v:Place K,IsOpen (O v:Set v.Completion)):=⟨O_open⟩
instance:Fact (∀ v:Place K,IsOpen (U v:Set v.Completionˣ)):=⟨U_open⟩
instance:SecondCountableTopology (Ade K):=RP.second_countable O_open
scoped instance {R:Type} [NontriviallyNormedField R] [ProperSpace R]:
  SecondCountableTopology Rˣ:=Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology
instance:SecondCountableTopology (Ide K):=RP.second_countable U_open
instance:LocallyCompactSpace (Ade K):=
 locallyCompactSpace_of_addGroup _ (Place.eventually_cofinite_iff.mpr
  (Eventually.of_forall O_compact))
instance:LocallyCompactSpace (Ide K):=
 locallyCompactSpace_of_group _ (Place.eventually_cofinite_iff.mpr
  (Eventually.of_forall U_compact))
def diag:K →+* Ade K where
 toFun x:=⟨fun _ => algebraMap K _ x,Place.eventually_cofinite_iff.mpr
  (FPlace.eventually_norm_le_one x)⟩
 map_zero':=Subtype.ext (funext fun _ => map_zero _)
 map_one':=Subtype.ext (funext fun _ => map_one _)
 map_add' _ _:=Subtype.ext (funext fun _ => map_add _ _ _)
 map_mul' _ _:=Subtype.ext (funext fun _ => map_mul _ _ _)
variable {K}
@[simp] lemma diag_apply (x) (v):diag K x v=algebraMap K _ x:=rfl
def atPlace (v:Place K):Kˣ →* v.Completionˣ:=
 Units.map (algebraMap K v.Completion).toMonoidHom
def principal (K:Type) [Field K] [NumberField K] [Places K]:Kˣ →* Ide K where
 toFun x:=⟨fun v => atPlace v x,Place.eventually_cofinite_iff.mpr
  ((FPlace.eventually_norm_eq_one x.ne_zero).mono fun w => (U_finite w (atPlace (.finite w) x)).mpr)⟩
 map_one':=Subtype.ext (funext fun v => map_one (atPlace v))
 map_mul' x y:=Subtype.ext (funext fun v => map_mul (atPlace v) x y)
@[simp] lemma principal_apply (x) (v):principal K x v=atPlace v x:=rfl
def forget:Ide K →* Ade K where
 toFun x:=⟨fun v => x v,x.2.mono fun _ h => h.1⟩
 map_one':=rfl
 map_mul' _ _:=rfl
lemma continuous_forget:Continuous (forget:Ide K → Ade K):=by
 refine continuous_iff_continuousAt.mpr fun x =>
  RP.tendsto O_open (fun v => (Units.continuous_val.comp (continuous_eval v)).continuousAt) x.2 ?_
 have:{y:Ide K | ∀ v,x v∈U v → y v∈U v}∈𝓝 x:=
  (isOpen_forall_imp_mem U_open).mem_nhds fun _ => id
 filter_upwards [this] with y hy v hx
 exact (hy v hx).1
lemma diag_discrete : ∃ B∈𝓝 0, ∀ x,diag K x∈B → x=0:=by
 let v:Place K:=Place.infinite (Classical.ofNonempty)
 refine ⟨(RP.box (fun v => Metric.closedBall 0 1)) ∩
  (fun x:Ade K => x v) ⁻¹' Metric.ball 0 1,inter_mem ?_ ?_, ?_⟩
 · exact RP.box_nhds O_open (fun _ => Metric.closedBall_mem_nhds _ zero_lt_one)
    (Place.eventually_cofinite_iff.mpr (Eventually.of_forall fun w => (O_finite w).le))
 · exact (continuous_eval v).continuousAt (Metric.ball_mem_nhds _ zero_lt_one)
 rintro x ⟨hx,hv⟩
 by_contra nz
 have e:=Place.product_formula nz
 let f:=fun w:Place K => ‖algebraMap K w.Completion x‖ ^ w.localDegree
 have p (w):0<f w:=w.modulus_pos ((map_ne_zero _).mpr nz)
 have q (w):f w≤1:=
  pow_le_one₀ (norm_nonneg _) (by simpa using hx w)
 have j:f v<1:=pow_lt_one₀ (norm_nonneg _) (by simpa using hv) v.localDegree_pos.ne'
 have h:(Function.mulSupport f).Finite:=Place.eventually_modulus_eq_one nz
 have:=Finset.prod_lt_prod₀ (s:=h.toFinset) (fun w _ => p w)
  (fun w _ => q w) ⟨v,h.mem_toFinset.mpr j.ne,j⟩
 rw [Finset.prod_const_one, ← finprod_eq_prod_of_mulSupport_subset _ (by simp)] at this
 exact this.ne e
lemma principal_discrete : ∃ B∈𝓝 1, ∀ x,principal K x∈B → x=1:=by
 obtain ⟨B,n,h⟩:=diag_discrete (K:=K)
 refine ⟨(fun x => forget x-1) ⁻¹' B,(continuous_forget.sub continuous_const).continuousAt
  (show B∈𝓝 (forget 1-1) by simpa), ?_⟩
 intro x hx
 have:=h (↑x-1) (by rw [map_sub,map_one]; exact hx)
 exact Units.ext (sub_eq_zero.mp this)
variable (K)
abbrev AQ:=Ade K ⧸ (diag K).toAddMonoidHom.range
abbrev Classes:=Ide K ⧸ (principal K).range
instance:DiscreteTopology ((diag K).toAddMonoidHom.range):=by
 obtain ⟨B,n,h⟩:=diag_discrete (K:=K)
 apply discreteTopology_of_isOpen_singleton_zero
 apply isOpen_iff_mem_nhds.mpr; rintro _ rfl
 refine mem_of_superset (continuous_subtype_val.continuousAt n) ?_
 rintro ⟨_,x,rfl⟩ hx
 exact Subtype.ext (show diag K x=0 by rw [h x hx,map_zero])
instance:DiscreteTopology (principal K).range:=by
 obtain ⟨B,n,h⟩:=principal_discrete (K:=K)
 apply discreteTopology_of_isOpen_singleton_one
 apply isOpen_iff_mem_nhds.mpr; rintro _ rfl
 refine mem_of_superset (continuous_subtype_val.continuousAt n) ?_
 rintro ⟨_,x,rfl⟩ hx
 exact Subtype.ext (show principal K x=1 by rw [h x hx,map_one])
instance:IsClosed ((diag K).toAddMonoidHom.range:Set (Ade K)):=
 AddSubgroup.isClosed_of_discreteTopology
instance:IsClosed ((principal K).range:Set (Ide K)):=
 Subgroup.isClosed_of_discreteTopology
variable {K}
abbrev q:Ide K →* Classes K:=QuotientGroup.mk' _
abbrev qa:Ade K →+ AQ K:=QuotientAddGroup.mk' _
lemma open_q:IsOpenQuotientMap (q (K:=K)):=QuotientGroup.isOpenQuotientMap_mk
lemma open_qa:IsOpenQuotientMap (qa (K:=K)):=QuotientAddGroup.isOpenQuotientMap_mk
lemma q_one (x):q (principal K x)=1:=
 (QuotientGroup.eq_one_iff _).mpr ⟨_,rfl⟩
lemma qa_zero (x):qa (diag K x)=0:=
 (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,rfl⟩
open Classical in
def inject (v:Place K):v.Completionˣ →* Ide K where
 toFun:=mulSingle U v
 map_one':=mulSingle_one ..
 map_mul':=mulSingle_mul U v
open Classical in
@[simp] lemma inject_same (v:Place K) (x):inject v x v=x:=mulSingle_eq_same (G:=fun v:Place K => v.Completionˣ) U v x
open Classical in
@[simp] lemma inject_ne (v:Place K) (x) (w) (h:w≠v):inject v x w=1:=
 mulSingle_eq_of_ne (G:=fun v:Place K => v.Completionˣ) U x h
lemma continuous_inject (v:Place K):Continuous (inject v):=by
 refine continuous_iff_continuousAt.mpr fun _ =>
  RP.tendsto U_open (fun w => ?_) (eventually_cofinite_ne v)
   (Eventually.of_forall fun _ _ h => by simp [h])
 by_cases h:w=v
 · subst w; simp_rw [inject_same]; exact tendsto_id
 · simp [h]
lemma hasProd_inject (x:Ide K):HasProd (fun v => inject v (x v)) x:=by
 let f v:=inject v (x v)
 let g (v:Place K):Ide K →* v.Completionˣ:=
  ⟨⟨fun y => y v,rfl⟩,fun _ _ => rfl⟩
 have k (s:Finset (Place K)) (v):(∏ w∈s,f w) v = ∏ w∈s,f w v:=
  map_prod (g v) f s
 change Tendsto (fun s => ∏ w∈s,f w) atTop (𝓝 x)
 refine RP.tendsto U_open (fun v => ?_) x.2 (Eventually.of_forall fun s v h => ?_)
 · refine tendsto_const_nhds.congr' ?_
   filter_upwards [eventually_finset_mem_atTop v] with s h
   rw [k,Finset.prod_eq_single_of_mem v h (fun w _ e => inject_ne _ _ _ e.symm)]
   exact (inject_same ..).symm
 · rw [k]
   apply (U v).prod_mem
   intro w _
   by_cases e:v=w
   · subst w; simpa [f]
   · simp [f,e]
section assemble
variable {G:Type*} [CommMonoid G] [TopologicalSpace G]
lemma assemble [ContinuousMul G]
  (f : ∀ v:Place K,v.Completionˣ →* G) (cf : ∀ v,Continuous (f v))
  (tail : ∀ᶠ v in cofinite, ∀ x∈U v,f v x=1)
  (pr : ∀ x, ∏ᶠ v,f v (atPlace v x)=1):
  ∃ m:Classes K →* G,Continuous m ∧
   (∀ x,m (q x) = ∏ᶠ v,f v (x v)) ∧
   (∀ v x,m (q (inject v x))=f v x):=by
 have fs (x:Ide K):Function.HasFiniteMulSupport (fun v => f v (x v)):=by
  change ∀ᶠ v in cofinite,f v (x v)=1
  filter_upwards [tail,x.2] with v hv hx
  exact hv _ hx
 let g:Ide K →* G:={
  toFun x := ∏ᶠ v,f v (x v)
  map_one':=by simp
  map_mul' x y:=by
   simp only [RestrictedProduct.mul_apply,map_mul]
   exact finprod_mul_distrib (fs _) (fs _)
 }
 refine ⟨QuotientGroup.lift _ g (by rintro _ ⟨x,rfl⟩; exact pr x), ?_,fun _ => rfl, ?_⟩
 · exact open_q.isQuotientMap.continuous_iff.mpr (RP.continuous_finprod U_open tail cf)
 · intro v x
   change (∏ᶠ w,f w (inject v x w))=_
   rw [finprod_eq_single _ v,inject_same]
   intro w h
   rw [inject_ne _ _ _ h,map_one]
end assemble
def modAt (v:Place K):v.Completionˣ →* ℝ where
 toFun x:=v.modulus x
 map_mul' _ _:=v.modulus_mul ..
 map_one':=by simp [Place.modulus]
lemma modAt_pos (v : Place K) (x) : 0 < modAt v x := v.modulus_pos x.ne_zero
lemma modAt_cont (v:Place K):Continuous (modAt v):=
 Units.continuous_val.norm.pow _
lemma modAt_tail : ∀ᶠ v:Place K in cofinite, ∀ x∈U v,modAt v x=1:=
 Place.eventually_cofinite_iff.mpr (Eventually.of_forall fun w x h =>
  show ‖(x:w.Completion)‖ ^ w.localDegree=_ by rw [(U_finite w x).mp h,one_pow])
lemma modAt_finite (x:Ide K):Function.HasFiniteMulSupport (fun v => modAt v (x v)):=by
 change ∀ᶠ v in cofinite,_
 filter_upwards [modAt_tail,x.2] with v hv hx
 exact hv _ hx
lemma modulus_exists : ∃ m:Classes K →* ℝ,Continuous m ∧
   (∀ x,m (q x) = ∏ᶠ v,modAt v (x v)) ∧
   (∀ v x,m (q (inject v x))=modAt v x):=
 assemble modAt modAt_cont modAt_tail (fun x => Place.product_formula_modulus x.ne_zero)
def modulus:Classes K →* ℝ:=modulus_exists.choose
lemma modulus_cont:Continuous (modulus (K:=K)):=modulus_exists.choose_spec.1
lemma modulus_q (x:Ide K):modulus (q x) = ∏ᶠ v,modAt v (x v):=
 modulus_exists.choose_spec.2.1 _
lemma modulus_inject (v:Place K) (x):modulus (q (inject v x))=modAt v x:=
 modulus_exists.choose_spec.2.2 _ _
lemma modulus_pos (z : Classes K) : 0 < modulus z := by
 obtain ⟨x,rfl⟩:=open_q.surjective z
 rw [modulus_q]
 have h:(Function.mulSupport (fun v => modAt v (x v))).Finite:=modAt_finite x
 rw [finprod_eq_prod_of_mulSupport_subset (s:=h.toFinset) _ (by simp)]
 exact Finset.prod_pos fun _ _ => modAt_pos _ _
def logSize (z:Classes K):ℝ:=Real.log (modulus z)
lemma logSize_mul (x y:Classes K):logSize (x*y)=logSize x+logSize y:=by
 rw [logSize,map_mul,Real.log_mul (modulus_pos _).ne' (modulus_pos _).ne']
 rfl
lemma logSize_cont:Continuous (logSize (K:=K)):=
 modulus_cont.log (fun _ => (modulus_pos _).ne')
lemma logSize_surj:Function.Surjective (logSize (K:=K)):=by
 obtain ⟨w⟩:=(inferInstance:Nonempty (IPlace K))
 intro t
 let x:w.Completionˣ:=Units.mk0
  (algebraMap ℝ _ (Real.exp (t/w.localDegree))) ((map_ne_zero _).mpr (Real.exp_pos _).ne')
 refine ⟨q (inject (.infinite w) x), ?_⟩
 rw [logSize,modulus_inject]
 change Real.log (‖(x:w.Completion)‖ ^ w.localDegree)=_
 rw [Real.log_pow]
 dsimp [x]
 rw [norm_algebraMap',Real.norm_of_nonneg (Real.exp_pos _).le,Real.log_exp,mul_div_cancel₀]
 exact_mod_cast w.localDegree_pos.ne'
end CurveBSD.BSD.CFT
end
end
section
noncomputable section
open Filter
namespace CurveBSD.BSD.CFT
open Filter Topology
structure Phases (K:Type) [Field K] [NumberField K] [Places K] where
 ψ (v:Place K):AddChar v.Completion ℂ
 cont : ∀ v,Continuous (ψ v)
 norm : ∀ v x, ‖ψ v x‖ = 1
 small : ∀ w:FPlace K, ∀ x:w.Completion, ‖x‖ ≤ 1 → ψ (.finite w) x=1
namespace Phases
variable {K:Type} [Field K] [NumberField K] [Places K] (P:Phases K)
lemma tail : ∀ᶠ v in cofinite, ∀ x∈O v,P.ψ v x=1:=
 Place.eventually_cofinite_iff.mpr (Eventually.of_forall fun w x => P.small w x)
lemma fs (x:Ade K):Function.HasFiniteMulSupport (fun v => P.ψ v (x v)):=by
 change ∀ᶠ v in cofinite,_
 filter_upwards [P.tail,x.2] with v hv hx
 exact hv _ hx
def e:AddChar (Ade K) ℂ where
 toFun x := ∏ᶠ v,P.ψ v (x v)
 map_zero_eq_one':=by simp
 map_add_eq_mul' x y:=by
  simp only [RestrictedProduct.add_apply,AddChar.map_add_eq_mul]
  exact finprod_mul_distrib (P.fs _) (P.fs _)
lemma continuous:Continuous P.e:=RP.continuous_finprod O_open P.tail P.cont
lemma norm_e (x:Ade K) : ‖P.e x‖ = 1:=by
 have h:(Function.mulSupport (fun v => P.ψ v (x v))).Finite:=P.fs x
 change ‖∏ᶠ v,P.ψ v (x v)‖ = 1
 rw [finprod_eq_prod_of_mulSupport_subset (s:=h.toFinset) _ (by simp)]
 simp [norm_prod,P.norm]
def Exact:Prop:=
 ∀ x,(∀ y,P.e (x*diag K y)=1) ↔ ∃ z,x=diag K z
end Phases
open Complex (I)
def wave (r:ℝ):ℂ:=Complex.exp (r*(2*Real.pi*I))
lemma wave_add (r s:ℝ):wave (r+s)=wave r*wave s:=by
 simp [wave,add_mul,Complex.exp_add]
lemma norm_wave (r:ℝ) : ‖wave r‖ = 1:=by simp [wave,Complex.norm_exp]
lemma wave_one (r:ℝ):wave r=1 ↔ ∃ z:ℤ,r=z:=by
 have h:(2*Real.pi*I)≠0:=by
  have:=Real.pi_pos.ne'
  simp [this]
 rw [wave,Complex.exp_eq_one_iff]
 refine exists_congr fun z => ?_
 rw [mul_left_inj' h]
 norm_cast
namespace Rational
lemma integral (x:ℚ) (h : ∀ p:Nat.Primes, ‖(x:ℚ_[p])‖ ≤ 1):
  ∃ z:ℤ,x=z:=by
 refine ⟨x.num,Eq.symm ((Rat.den_eq_one_iff x).mp ?_)⟩
 by_contra ne
 obtain ⟨p,hp,d⟩:=Nat.exists_prime_and_dvd ne
 have:Fact p.Prime:=⟨hp⟩
 have m:(x:ℚ_[p])*x.den=x.num:=by exact_mod_cast Rat.mul_den_eq_num x
 have a:(p:ℤ)∣x.num:=by
  rw [← Padic.norm_intCast_lt_one_iff,← m,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h ⟨p,hp⟩)).trans_lt
   (Padic.norm_natCast_lt_one_iff.mpr d)
 have e:p∣x.num.natAbs:=by simpa using Int.natAbs_dvd_natAbs.mpr a
 have:=Nat.dvd_gcd e d
 rw [x.reduced] at this
 exact hp.not_dvd_one this
private lemma small_sub {p:Nat.Primes} {x y:ℚ_[p]} (h : ‖x‖ ≤ 1) (j : ‖y‖ ≤ 1):
  ‖x-y‖ ≤ 1:=(localSubring _).sub_mem h j
private lemma small_add {p:Nat.Primes} {x y:ℚ_[p]} (h : ‖x‖ ≤ 1) (j : ‖y‖ ≤ 1):
  ‖x+y‖ ≤ 1:=(IsUltrametricDist.norm_add_le_max _ _).trans (max_le h j)
lemma cross {p q:Nat.Primes} (h:q≠p):
  ‖(p.val:ℚ_[q])‖ = 1:=
 Padic.norm_natCast_eq_one_iff.mpr (q.prop.coprime_iff_not_dvd.mpr fun d =>
  h (Subtype.ext (((Nat.dvd_prime p.prop).mp d).resolve_left q.prop.ne_one)))
lemma decay (p:Nat.Primes):
  Tendsto (fun n:ℕ => (p.val:ℚ_[p])^n) atTop (𝓝 0):=
 tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mpr (Padic.norm_natCast_lt_one_iff.mpr dvd_rfl)
def Fits (p:Nat.Primes) (x:ℚ_[p]) (y:ℚ):=
 ‖x-y‖ ≤ 1 ∧ ∀ q:Nat.Primes,q≠p → ‖(y:ℚ_[q])‖ ≤ 1
lemma fits (p:Nat.Primes) (x:ℚ_[p]) : ∃ y,Fits p x y:=by
 obtain ⟨n,hn⟩ : ∃ n:ℕ, ‖x*(p.val:ℚ_[p])^n‖ ≤ 1:=
  (((decay p).const_mul x).norm.eventually (ge_mem_nhds (by simp))).exists
 let a:ℤ_[p]:=⟨_,hn⟩
 have h:(p.val:ℚ_[p])^n≠0:=pow_ne_zero _ (by exact_mod_cast p.prop.ne_zero)
 obtain ⟨z,hz⟩:=Metric.denseRange_iff.mp PadicInt.denseRange_intCast a _
  (norm_pos_iff.mpr h)
 rw [dist_eq_norm,PadicInt.norm_def,PadicInt.coe_sub,PadicInt.coe_intCast] at hz
 refine ⟨z/(p.val:ℚ)^n, ?_,fun q hq => ?_⟩
 · push_cast
   rw [← mul_le_mul_iff_left₀ (norm_pos_iff.mpr h), ← norm_mul,
    sub_mul,div_mul_cancel₀ _ h,one_mul]
   exact hz.le
 · push_cast
   rw [norm_div,norm_pow,cross hq,one_pow,div_one]
   exact Padic.norm_int_le_one _
lemma wave_fits {p:Nat.Primes} {x:ℚ_[p]} {y z} (h:Fits p x y) (j:Fits p x z):
  wave (-y)=wave (-z):=by
 obtain ⟨a,e⟩:=integral (z-y) (by
  intro q; push_cast
  by_cases b:q=p
  · subst q
    simpa using small_sub h.1 j.1
  · exact small_sub (j.2 q b) (h.2 q b))
 have e':(z:ℝ)-y=a:=by exact_mod_cast e
 rw [show -(y:ℝ) = -z+a by linarith,wave_add,(wave_one _).mpr ⟨a,rfl⟩,mul_one]
def pulse (p:Nat.Primes):AddChar ℚ_[p] ℂ where
 toFun x:=wave (-(fits p x).choose)
 map_zero_eq_one':=by
  rw [wave_fits (fits ..).choose_spec (z:=0) (by simp [Fits])]
  simp [wave]
 map_add_eq_mul' x y:=by
  rw [wave_fits (fits ..).choose_spec (z:=(fits p x).choose+(fits p y).choose)]
  · rw [Rat.cast_add,neg_add,wave_add]
  · constructor
    · rw [Rat.cast_add,add_sub_add_comm]
      exact small_add (fits ..).choose_spec.1 (fits ..).choose_spec.1
    · intro q h; rw [Rat.cast_add]
      exact small_add ((fits p x).choose_spec.2 q h) ((fits p y).choose_spec.2 q h)
lemma pulse_eq {p:Nat.Primes} {x:ℚ_[p]} {y} (h:Fits p x y):
  pulse p x=wave (-y):=wave_fits (fits ..).choose_spec h
lemma pulse_one (p:Nat.Primes) (x:ℚ_[p]):pulse p x=1 ↔ ‖x‖ ≤ 1:=by
 constructor
 · obtain ⟨y,h⟩:=fits p x
   rw [pulse_eq h,wave_one]
   rintro ⟨z,e⟩
   have:y = -z:=by exact_mod_cast neg_eq_iff_eq_neg.mp e
   subst y
   exact (by simpa using small_add h.1 (show ‖((-z:ℚ):ℚ_[p])‖ ≤ 1 by
    simpa using Padic.norm_int_le_one (p:=p.val) z))
 · intro h
   rw [pulse_eq (y:=0) (by simp [Fits,h])]
   simp [wave]
lemma pulse_cont (p:Nat.Primes):Continuous (pulse p):=by
 refine continuous_iff_continuousAt.mpr fun x => tendsto_const_nhds.congr' ?_
 filter_upwards [Metric.closedBall_mem_nhds x zero_lt_one] with y hy
 rw [Metric.mem_closedBall,dist_eq_norm] at hy
 conv_rhs => rw [← sub_add_cancel y x,AddChar.map_add_eq_mul,(pulse_one ..).mpr hy,one_mul]
def arch:AddChar ℝ ℂ:=⟨wave,by simp [wave],wave_add⟩
private lemma waveCont:Continuous wave:=
 Complex.continuous_exp.comp (Complex.continuous_ofReal.mul (continuous_const (y:=(2*Real.pi*I:ℂ))))
set_option maxHeartbeats 500000 in
def standard:Phases ℚ where
 ψ v:=match v with
  | .finite w => pulse w
  | .infinite _ => arch
 cont v:=by
  cases v with
  | finite w => exact pulse_cont w
  | infinite => exact waveCont
 norm v:=by
  cases v with
  | finite w => exact fun x => norm_wave (-(fits w x).choose)
  | infinite => exact norm_wave
 small w x:=(pulse_one w x).mpr
abbrev Fin (x:Ade ℚ) (p:Nat.Primes):ℚ_[p]:=x (.finite (ratPlace p))
abbrev Inf (x:Ade ℚ):ℝ:=x (.infinite ratInf)
lemma eval (x:Ade ℚ):
  standard.e x=(∏ᶠ p,pulse p (Fin x p))*wave (Inf x):=by
 refine (Place.finprod_split _ (standard.fs x)).trans ?_
 congr 1
 exact finprod_eq_single (fun j:IPlace ℚ => standard.ψ _ (x (.infinite j))) ratInf (fun j h => (h (Subsingleton.elim ..)).elim)
def Integral (x:Ade ℚ) := ∀ p, ‖Fin x p‖ ≤ 1
lemma e_integral {x:Ade ℚ} (h:Integral x):standard.e x=wave (Inf x):=by
 rw [eval,finprod_eq_one_of_forall_eq_one (fun p => (pulse_one ..).mpr (h p)),one_mul]
private lemma fundamental (x:Ade ℚ):
  ∃ y,Integral (x-diag ℚ y)∧standard.e (diag ℚ y)=1:=by
 have s:{p | ¬ ‖Fin x p‖ ≤ 1}.Finite:=Place.eventually_cofinite_iff.mp x.2
 suffices ∀ (S:Finset Nat.Primes) (a:Ade ℚ),
   (∀ p∉S, ‖Fin a p‖ ≤ 1) → ∃ y,Integral (a-diag ℚ y)∧standard.e (diag ℚ y)=1 from
  this s.toFinset x fun p h => by simpa using h
 classical
 intro S
 induction S using Finset.induction with
 | empty =>
   intro a h
   exact ⟨0,by simpa [Integral] using h,by simp⟩
 | @insert p S _ ih =>
   intro a h
   obtain ⟨y,hy⟩:=fits p (Fin a p)
   obtain ⟨z,hz,e⟩:=ih (a-diag ℚ y) fun q hq => by
    by_cases b:q=p
    · subst q; exact hy.1
    · exact small_sub (h q (by simp [b,hq])) (hy.2 q b)
   refine ⟨y+z, ?_, ?_⟩
   · rwa [map_add, ← sub_sub]
   rw [map_add,AddChar.map_add_eq_mul,e,mul_one,eval,
    finprod_eq_single (fun p => pulse p (Fin (diag ℚ y) p)) p (fun q b => (pulse_one ..).mpr (hy.2 q b))]
   have k:Fits p (y:ℚ_[p]) y:=⟨by simp,hy.2⟩
   change pulse p y*wave y=1
   rw [pulse_eq k, ← wave_add,neg_add_cancel]
   simp [wave]
lemma e_diag (x:ℚ):standard.e (diag ℚ x)=1:=by
 obtain ⟨y,h,e⟩:=fundamental (diag ℚ x)
 rw [← map_sub] at h
 obtain ⟨a,b⟩:=integral (x-y) h
 rw [← sub_add_cancel x y,map_add,AddChar.map_add_eq_mul,e,mul_one,e_integral h]
 exact (wave_one (↑(x-y:ℚ))).mpr ⟨a,by exact_mod_cast b⟩
lemma bounded (x:Ade ℚ):
  ∃ y,Integral (x-diag ℚ y)∧Inf (x-diag ℚ y)∈Set.Ico 0 1:=by
 obtain ⟨y,h,_⟩:=fundamental x
 let z:=Inf (x-diag ℚ y)
 refine ⟨y + ⌊z⌋, ?_⟩
 rw [map_add, ← sub_sub]
 refine ⟨fun p => small_sub (h p) ?_, ?_⟩
 · change ‖((⌊z⌋:ℚ):ℚ_[p])‖ ≤ 1
   rw [Rat.cast_intCast]
   exact Padic.norm_int_le_one _
 · change z-((⌊z⌋:ℚ):ℝ)∈_
   rw [Rat.cast_intCast]
   exact ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
instance:CompactSpace (AQ ℚ):=by
 let B (v:Place ℚ):=Metric.closedBall (0:v.Completion) 1
 have K:IsCompact (RP.box B:Set (Ade ℚ)):=
  RP.isCompact_box O_open (fun _ => isCompact_closedBall _ _)
   (Place.eventually_cofinite_iff.mpr (Eventually.of_forall fun w => (O_finite w).ge))
 refine ⟨(K.image open_qa.continuous).of_isClosed_subset isClosed_univ (fun z _ => ?_)⟩
 obtain ⟨x,rfl⟩:=open_qa.surjective z
 obtain ⟨y,hy,l,u⟩:=bounded x
 refine ⟨_,fun v => ?_,show qa (x-diag ℚ y)=qa x by rw [map_sub,qa_zero,sub_zero]⟩
 unfold B; rw [Metric.mem_closedBall,dist_zero_right]
 cases v with
 | finite p => exact hy p
 | infinite w =>
   rw [Subsingleton.elim w ratInf]
   exact (Real.norm_of_nonneg l).trans_le u.le
private lemma all_zero {x:Ade ℚ} (h:Integral x) (l:Inf x∈Set.Ico 0 1)
  (a : ∀ y,standard.e (x*diag ℚ y)=1):x=0:=by
 have i:Inf x=0:=by
  have:=a 1
  rw [map_one,mul_one,e_integral h,wave_one] at this
  obtain ⟨z,hz⟩:=this
  obtain ⟨lo,hi⟩:=l
  rw [hz] at lo hi ⊢
  norm_cast at lo hi ⊢
  omega
 have f (p:Nat.Primes) (n:ℕ) : ‖Fin x p‖ ≤ ‖(p.val:ℚ_[p])^n‖ := by
  let y:=((p.val:ℚ)^n)⁻¹
  have e:=a y
  have:Inf (x*diag ℚ y)=0:=show Inf x*y=0 by rw [i,zero_mul]
  rw [eval,this,show wave 0=1 by simp [wave],mul_one,finprod_eq_single _ p] at e
  · rw [pulse_one] at e
    change ‖Fin x p*y‖ ≤ 1 at e
    simp only [y,Rat.cast_inv,Rat.cast_pow,Rat.cast_natCast,norm_mul,norm_inv] at e
    have nz:(p.val:ℚ_[p])≠0:=by exact_mod_cast p.prop.ne_zero
    simpa using (mul_inv_le_iff₀ (norm_pos_iff.mpr (pow_ne_zero n nz))).mp e
  · intro q b
    rw [pulse_one]
    change ‖Fin x q*y‖ ≤ 1
    simpa [y,norm_mul,norm_pow,cross b] using h q
 apply Subtype.ext; funext v
 cases v with
 | infinite w =>
   rw [Subsingleton.elim w ratInf]
   exact i
 | finite p =>
   have:=ge_of_tendsto' (decay p).norm (f p)
   exact show Fin x p=0 by simpa using this
lemma exact_standard:standard.Exact:=by
 intro x
 constructor
 · intro h
   obtain ⟨y,hy,l⟩:=bounded x
   refine ⟨y,sub_eq_zero.mp (all_zero hy l (fun z => ?_))⟩
   rw [sub_mul,← map_mul,AddChar.map_sub_eq_div,h,e_diag,div_one]
 · rintro ⟨y,rfl⟩ z
   rw [← map_mul,e_diag]
end Rational
end CurveBSD.BSD.CFT
end
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open MeasureTheory LocalFld
open scoped Pointwise NNReal ENNReal
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace DVR
variable (v:FPlace K)
def ord (x:v.Completionˣ):ℤ:=(LocalFld.ord v.Completion x).toAdd
lemma ord_mul (x y):ord v (x*y)=ord v x+ord v y:=by simp [ord]
lemma ord_div (x y):ord v (x/y)=ord v x-ord v y:=by simp [ord]
lemma ord_zpow (x) (n:ℤ):ord v (x^n)=n*ord v x:=by simp [ord]
lemma ord_pow (x) (n:ℕ):ord v (x^n)=n*ord v x:=by simpa using ord_zpow v x (n:ℤ)
def π:v.Completionˣ:=
 (ord_surjective v.Completion (Multiplicative.ofAdd 1)).choose
lemma ord_pi:ord v (π v)=1:=
 congrArg Multiplicative.toAdd (ord_surjective v.Completion (Multiplicative.ofAdd 1)).choose_spec
lemma ord_zero (x):ord v x=0 ↔ x∈U (.finite v):=by
 rw [U_finite]; exact ord_eq_one _
lemma ord_le (x y):ord v x≤ord v y ↔ ‖(y:v.Completion)‖ ≤ ‖(x:v.Completion)‖ :=
 LocalFld.ord_le _
lemma ord_one:ord v 1=0:=by simp [ord]
lemma ord_nonneg (x):0≤ord v x ↔ ‖(x:v.Completion)‖ ≤ 1:=by
 rw [← ord_one v,ord_le,Units.val_one,norm_one]
lemma ord_pos (x):0<ord v x ↔ ‖(x:v.Completion)‖ < 1:=by
 rw [← ord_one v,← not_le,ord_le,Units.val_one,norm_one,not_le]
lemma pi_lt : ‖(π v:v.Completion)‖ < 1:=by rw [← ord_pos,ord_pi]; exact zero_lt_one
lemma pi_succ (x:v.Completion) (y:v.Completionˣ):
  ‖x‖ < ‖(y:v.Completion)‖ ↔ ‖x‖ ≤ ‖((y*π v:_ˣ):v.Completion)‖ := by
 by_cases h:x=0
 · simp [h]
 lift x to v.Completionˣ using isUnit_iff_ne_zero.mpr h
 rw [← not_le,← ord_le,← ord_le,ord_mul,ord_pi,not_le]
 omega
lemma ord_loc:IsLocallyConstant (ord v):=
 (isLocallyConstant_ord _).comp _
lemma mod (x):modAt (.finite v) x=(v.q:ℝ)^(-ord v x):=v.modulus_eq x
lemma split (x) : ∃ u∈U (.finite v),x=π v^(ord v x)*u:=
 ⟨_,(ord_zero _ _).mp (by rw [ord_div,ord_zpow,ord_pi,mul_one,sub_self]),
  (mul_div_cancel _ x).symm⟩
end DVR
private lemma smul_ball {F:Type} [NormedField F] (a:Fˣ):
  a•Metric.closedBall (0:F) 1=Metric.closedBall 0 ‖(a:F)‖ := by
 ext x
 rw [Set.mem_smul_set_iff_inv_smul_mem,Metric.mem_closedBall,Metric.mem_closedBall,
  dist_zero_right,dist_zero_right]
 change ‖(↑(a⁻¹):F)*x‖ ≤ 1 ↔ _
 rw [norm_mul,Units.val_inv_eq_inv_val,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr a.ne_zero),
  mul_one]
private lemma distrib_eq {F:Type} [NormedField F] [ProperSpace F]
  [MeasurableSpace F] [BorelSpace F] {μ:Measure F} [μ.IsAddHaarMeasure]
  {a:Fˣ} {r:ℝ} (hr:0≤r)
  (h:μ (Metric.closedBall 0 ‖(a:F)‖)=ENNReal.ofReal r*μ (Metric.closedBall 0 1)):
  (distribHaarChar F a:ℝ)=r:=by
 suffices distribHaarChar F a=r.toNNReal by rw [this,Real.coe_toNNReal _ hr]
 exact distribHaarChar_eq_of_measure_smul_eq_mul
  (μ.measure_pos_of_mem_nhds (Metric.closedBall_mem_nhds 0 zero_lt_one)).ne'
  (isCompact_closedBall ..).measure_lt_top.ne (by rw [smul_ball]; exact h)
namespace DVR
variable (v:FPlace K)
open IsLocalRing
private lemma volume_one [MeasurableSpace v.Completion] [BorelSpace v.Completion]
  (μ:Measure v.Completion) [μ.IsAddHaarMeasure]:
  μ (Metric.closedBall 0 1)=v.q*μ (Metric.ball 0 1):=by
 let F:=v.Completion
 choose x hx using (residue_surjective (R:=LocalInt F))
 let B (i):=(fun y:F => y + -(x i:F)) ⁻¹' Metric.ball 0 1
 have mem (i y):y∈B i ↔ ‖y-(x i:F)‖ < 1:=by simp [B,sub_eq_add_neg]; rw [dist_eq_norm,sub_eq_add_neg]
 have iff (i) (y:LocalInt F):(y:F)∈B i ↔ residue _ y=i:=by
  rw [mem]
  exact LocalInt.residue_eq.symm.trans (by rw [hx])
 have sub (i y) (h:y∈B i) : ‖y‖ ≤ 1:=by
  rw [← sub_add_cancel y (x i:F)]
  exact (localSubring F).toSubring.add_mem ((mem _ _).mp h).le (x i).property
 have d:Pairwise (Function.onFun Disjoint B):=by
  refine fun i j ne => Set.disjoint_left.mpr (fun y h k => ?_)
  let z:LocalInt F:=⟨y,sub i y h⟩
  exact ne (((iff i z).mp h).symm.trans ((iff j z).mp k))
 have eq:Metric.closedBall 0 1 = ⋃ i,B i:=by
  ext y
  rw [Metric.mem_closedBall,dist_zero_right,Set.mem_iUnion]
  exact ⟨fun h => ⟨_,(iff _ ⟨y,h⟩).mpr rfl⟩,by rintro ⟨i,h⟩; exact sub _ _ h⟩
 let:=Fintype.ofFinite (LocalRes F)
 rw [eq,measure_iUnion d (fun _ => measurableSet_ball.preimage (measurable_id'.add_const _)),
  tsum_fintype, ← v.card_localRes,Nat.card_eq_fintype_card]
 have m (i):μ (B i)=μ (Metric.ball 0 1):=measure_preimage_add_right ..
 calc
  _ = ∑ _:LocalRes F,μ (Metric.ball 0 1):=Finset.sum_congr rfl (fun i _ => m i)
  _=_:=by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
private lemma distrib (x:v.Completionˣ):
  (distribHaarChar v.Completion x:ℝ)=modAt (.finite v) x:=by
 borelize v.Completion
 let μ:=Measure.addHaar (G:=v.Completion)
 obtain ⟨u,hu,h⟩:=split v x
 have e:(distribHaarChar v.Completion u:ℝ)=1:=by
  apply distrib_eq (μ:=μ) zero_le_one
  rw [(U_finite v u).mp hu,ENNReal.ofReal_one,one_mul]
 have p:(distribHaarChar v.Completion (π v):ℝ)=(v.q:ℝ)⁻¹:=by
  have q:0<(v.q:ℝ):=by exact_mod_cast v.q_pos
  apply distrib_eq (μ:=μ) (by positivity)
  have s:Metric.closedBall (0:v.Completion) ‖(π v:v.Completion)‖ = Metric.ball 0 1:=by
   ext y
   simpa using (pi_succ v y 1).symm
  rw [s,volume_one,ENNReal.ofReal_inv_of_pos q,ENNReal.ofReal_natCast,
   ← mul_assoc,ENNReal.inv_mul_cancel,one_mul]
  · exact_mod_cast v.q_pos.ne'
  · exact ENNReal.natCast_ne_top _
 rw [mod]
 conv_lhs => rw [h,map_mul,map_zpow]
 rw [NNReal.coe_mul,e,mul_one,NNReal.coe_zpow,p,inv_zpow,zpow_neg]
end DVR
variable (v:Place K)
private lemma distrib (x:v.Completionˣ):
  (distribHaarChar v.Completion x:ℝ)=modAt v x:=by
 cases v with
 | finite v => exact DVR.distrib v x
 | infinite v =>
   change (distribHaarChar v.Completion (x:v.Completionˣ):ℝ) =
    ‖(x:v.Completion)‖ ^ Module.finrank ℝ v.Completion
   borelize v.Completion
   apply distrib_eq (μ:=Measure.addHaar (G:=v.Completion)) (by positivity)
   rw [Measure.addHaar_closedBall _ _ (norm_nonneg _),
    Measure.addHaar_closedBall _ _ zero_le_one,
    one_pow,ENNReal.ofReal_one,one_mul]
variable [MeasurableSpace v.Completion] [BorelSpace v.Completion]
  (μ:Measure v.Completion) [μ.IsAddHaarMeasure]
private lemma map_scale (a:v.Completionˣ):
  μ.map (fun x => (a:v.Completion)*x) =
   ENNReal.ofReal ((modAt v a)⁻¹)•μ:=by
 ext s hs
 rw [Measure.map_apply (by fun_prop) hs,
  Measure.smul_apply,smul_eq_mul, ← map_inv, ← distrib,ENNReal.ofReal_coe_nnreal,
  distribHaarChar_mul]
 congr 1
 ext x
 rw [Set.mem_smul_set_iff_inv_smul_mem,inv_inv]
 rfl
lemma integral_scale (a:v.Completionˣ) (f:v.Completion → ℂ):
  ∫ x,f ((a:v.Completion)*x) ∂μ =
   (modAt v a:ℂ)⁻¹ * ∫ x,f x ∂μ:=by
 have e:MeasurableEmbedding (fun x => (a:v.Completion)*x):=
  (Homeomorph.smul a).measurableEmbedding
 rw [← e.integral_map f,map_scale,integral_smul_measure,
  ENNReal.toReal_ofReal (inv_nonneg.mpr (modAt_pos _ _).le),
  Complex.real_smul,Complex.ofReal_inv]
lemma int_scale {f:v.Completion → ℂ} (h:Integrable f μ) (a:v.Completionˣ):
  Integrable (fun x => f ((a:v.Completion)*x)) μ:=by
 have e:MeasurableEmbedding (fun x => (a:v.Completion)*x):=
  (Homeomorph.smul a).measurableEmbedding
 apply (e.integrable_map_iff (g:=f)).mp
 rw [map_scale]
 exact h.smul_measure ENNReal.ofReal_ne_top
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD.CFT
open Topology Filter RestrictedProduct
open Common
open scoped ComplexConjugate
structure Ray (K:Type) [Field K] [NumberField K] [Places K] where
 χ:Classes K →* ℂ
 small : ∀ᶠ x in 𝓝 1,χ x=1
 finite : ∃ n:ℕ,0<n ∧ ∀ x,χ x^n=1
variable {K:Type} [Field K] [NumberField K] [Places K]
namespace Ray
variable (m:Ray K)
instance:One (Ray K):=⟨⟨1,Eventually.of_forall (fun _ => rfl),1,Nat.one_pos,
 fun _ => one_pow _⟩⟩
@[simp] lemma one_χ:(1:Ray K).χ=1:=rfl
lemma norm_χ (x) : ‖m.χ x‖ = 1:=by
 obtain ⟨n,p,h⟩:=m.finite
 exact (pow_left_inj₀ (norm_nonneg _) zero_le_one p.ne').mp (by rw [← norm_pow,h,norm_one,one_pow])
lemma cont:Continuous m.χ:=by
 refine continuous_iff_continuousAt.mpr (fun x => tendsto_const_nhds.congr' ?_)
 have t:Tendsto (fun y => y/x) (𝓝 x) (𝓝 1):=by simpa using (tendsto_id (α:=Classes K) (x:=𝓝 x)).div_const x
 filter_upwards [t.eventually m.small] with y h
 exact (congrArg m.χ (div_mul_cancel y x)).symm.trans (by rw [map_mul,h,one_mul]) |>.symm
def atV (v:Place K):v.Completionˣ →* ℂ:=m.χ.comp (q.comp (inject v))
lemma norm_at (v) (x) : ‖m.atV v x‖ = 1:=m.norm_χ _
lemma small_at (v) : ∀ᶠ x in 𝓝 1,m.atV v x=1:=by
 have t:Tendsto (q.comp (inject v)) (𝓝 1) (𝓝 1):=by
  rw [← map_one (q.comp (inject v))]
  exact (open_q.continuous.comp (continuous_inject _)).continuousAt
 exact t.eventually m.small
lemma tail : ∀ᶠ v in cofinite, ∀ x∈U v,m.atV v x=1:=by
 have t:Tendsto (q (K:=K)) (𝓝 1) (𝓝 1):=by
  simpa only [map_one] using open_q.continuous.tendsto (1:Ide K)
 obtain ⟨B,⟨b,e⟩,h⟩:=(RP.basis U_open _).mem_iff.mp (t.eventually m.small)
 filter_upwards [e] with v hv x hx
 refine h (show inject v x∈_ from fun w => ?_)
 by_cases j:w=v
 · subst w; rw [inject_same,hv]; exact hx
 · rw [inject_ne _ _ _ j]
   exact mem_of_mem_nhds (b w)
lemma tail_one (x:Ide K):Function.HasFiniteMulSupport (fun v => m.atV v (x v)):=by
 change ∀ᶠ v in cofinite,_
 filter_upwards [m.tail,x.2] with v h hx
 exact h _ hx
lemma product (x:Ide K) : ∏ᶠ v,m.atV v (x v)=m.χ (q x):=by
 rw [← tprod_eq_finprod (L:=SummationFilter.unconditional _) (m.tail_one x)]
 exact (((hasProd_inject x).map q open_q.continuous).map _ m.cont).tprod_eq
section finite
variable (v:FPlace K)
def Unr := ∀ x∈U (.finite v),m.atV (.finite v) x=1
lemma unr_tail : ∀ᶠ v in cofinite,m.Unr v:=
 Place.eventually_cofinite_iff.mp m.tail
def Kills (n:ℕ) := ∀ x∈U (.finite v),
 ‖(x:v.Completion)-1‖ ≤ ‖(DVR.π v:v.Completion)‖ ^ n → m.atV (.finite v) x=1
lemma kills_zero:m.Kills v 0 ↔ m.Unr v:=by
 refine ⟨fun h x hx => h x hx ?_,fun h x hx _ => h x hx⟩
 rw [pow_zero]
 exact (O (.finite v)).sub_mem hx.1 (O _).one_mem
lemma kills : ∃ n,m.Kills v n:=by
 obtain ⟨S,hS,s⟩:=(Units.isOpenEmbedding_val.isInducing.nhds_eq_comap (1:v.Completionˣ)).ge
  (m.small_at (.finite v))
 obtain ⟨r,hr,b⟩:=Metric.mem_nhds_iff.mp hS
 obtain ⟨n,hn⟩:=exists_pow_lt_of_lt_one hr (DVR.pi_lt v)
 exact ⟨n,fun _ _ h => s (b (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact h.trans_lt hn)))⟩
open Classical in
def exponent:ℕ:=Nat.find (m.kills v)
lemma kills_iff (n):m.Kills v n ↔ m.exponent v≤n:=by
 classical
 exact ⟨Nat.find_min' _,fun h x hx e => Nat.find_spec (m.kills v) x hx (e.trans
  (pow_le_pow_of_le_one (norm_nonneg _) (DVR.pi_lt v).le h))⟩
lemma exp_zero:m.exponent v=0 ↔ m.Unr v:=by
 rw [← m.kills_zero,m.kills_iff,Nat.le_zero]
end finite
open Polynomial
open Classical in
def euler:Euler (FPlace K):=
 fun v => if m.Unr v then X-C (m.atV (.finite v) (DVR.π v)) else 1
lemma euler_unr {v} (h:m.Unr v):
  m.euler v=X-C (m.atV (.finite v) (DVR.π v)):=ite_eq_left h
lemma euler_ram {v} (h : ¬ m.Unr v):m.euler v=1:=ite_eq_right h
lemma good:m.euler.Good 0 where
 monic v:=by unfold euler; split; exact monic_X_sub_C _; exact monic_one
 root_le v x:=by
  unfold euler
  split
  · rw [roots_X_sub_C,Multiset.mem_singleton]
    rintro rfl; rw [m.norm_at,Real.rpow_zero]
  · simp
 degree_bdd:=⟨1,fun v => by unfold euler; split <;> simp⟩
lemma D_unr {v} (h:m.Unr v) (s):
  m.euler.D v s=1-m.atV (.finite v) (DVR.π v)*(v.q:ℂ)^(-s):=by
 rw [Euler.D,m.euler_unr h,reverse,natDegree_X_sub_C,reflect_sub,reflect_C,
  reflect_one_X,pow_one,eval_sub,eval_one,eval_mul,eval_C,eval_X]
 rfl
lemma D_ram {v} (h : ¬ m.Unr v) (s):m.euler.D v s=1:=by
 simp [Euler.D,m.euler_ram h,reverse,reflect_one]
def logConductor:ℝ:=
 Real.log |(NumberField.discr K:ℝ)| + ∑ᶠ v:FPlace K,m.exponent v*Real.log v.q
open Classical in
def pos (v:IPlace K):ℕ:=
 if v.localDegree=1∧m.atV (.infinite v) (-1)≠1 then 0 else 1
open Classical in
def neg (v:IPlace K):ℕ:=
 if v.localDegree=1∧m.atV (.infinite v) (-1)=1 then 0 else 1
def plus := ∑ᶠ v,m.pos v
def minus := ∑ᶠ v,m.neg v
def factor:Place K → ℂ → ℂ
 | .finite v,s => (m.euler.D v s)⁻¹
 | .infinite v,s => Complex.Gammaℝ s^m.pos v*Complex.Gammaℝ (s+1)^m.neg v
lemma hasProd_place {G:Type*} [CommMonoid G] [TopologicalSpace G] [ContinuousMul G]
  (f:Place K → G) (a b:G)
  (hi:HasProd (fun v => f (.infinite v)) a)
  (hf:HasProd (fun v => f (.finite v)) b):HasProd f (a*b):=by
 let e:IPlace K⊕FPlace K ≃ Place K:=
  ⟨Sum.elim Place.infinite Place.finite,Place.rec Sum.inr Sum.inl,
   by rintro (_|_) <;> rfl,by rintro (_|_) <;> rfl⟩
 exact e.hasProd_iff.mp (.sum hi hf)
def unscaled (s:ℂ):=
 Complex.Gammaℝ s^m.plus*Complex.Gammaℝ (s+1)^m.minus*m.euler.L s
lemma hasProd {s:ℂ} (h:1<s.re):
  HasProd (fun v => m.factor v s) (m.unscaled s):=by
 refine hasProd_place _ _ _ ?_ (m.good.hasProd_L (by simpa))
 let:=Fintype.ofFinite (IPlace K)
 simpa only [factor,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,plus,minus,
  finsum_eq_sum_of_fintype] using hasProd_fintype (fun v => m.factor (.infinite v) s)
lemma unscaled_ne {s:ℂ} (h:1<s.re):m.unscaled s≠0:=
 mul_ne_zero (mul_ne_zero
  (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by linarith)))
  (pow_ne_zero _ (Complex.Gammaℝ_ne_zero_of_re_pos (by simp; linarith))))
  (m.good.L_ne_zero (by simpa))
def completed (s:ℂ):=Complex.exp (s*m.logConductor/2)*m.unscaled s
open Classical in
def pole:ℕ:=if m.χ=1 then 1 else 0
structure Continued (f:ℂ → ℂ):Prop where
 right : ∀ s:ℂ,1<s.re → f s=(s*(s-1))^m.pole*m.completed s
 at_one:m.χ=1 → f 1≠0
 diff:Differentiable ℂ f
 growth : ∃ C:ℝ,0<C ∧ ∀ z:ℂ,z.re∈Set.Icc (-1) 2 → ‖f z‖ ≤ C*(1 + ‖z‖)^2
 fe : ∃ ε:ℂ, ‖ε‖ = 1∧(m.χ=1 → ε=1) ∧
    ∀ z:ℂ,conj (f (1-conj z))=ε*f z
end Ray
end CurveBSD.BSD.CFT
end
section
open Filter
namespace CurveBSD.BSD
open Filter
variable {F:Type} [Field F] [NumberField F] [Places F]
 {I J:Type}
namespace H
def archNorm (σ:IPlace F) (a:I → F):ℝ:=
 √(∑ᶠ i,σ.abs (a i)^2)
def logHeight (a:I → F):ℝ:=
 arch fun σ => Real.log (archNorm σ a)
def BasicAt (v:FPlace F) (a:I → F):Prop:=
 ∀ i,v.abs (a i)≤1
def GoodOutside (s:Finset (FPlace F)) (a:I → F):Prop:=
 ∀ v∉s,BasicAt v a
lemma archNorm_eq [Fintype I] (σ:IPlace F) (a:I → F):
  archNorm σ a = √(∑ i,σ.abs (a i)^2):=by
 simp only [archNorm,finsum_eq_sum_of_fintype]
lemma archNorm_nonneg (σ:IPlace F) (a:I → F):
  0≤archNorm σ a:=Real.sqrt_nonneg _
lemma archNorm_single_le [Finite I] (σ:IPlace F) (a:I → F) (i):
  σ.abs (a i)≤archNorm σ a:=by
 let:=Fintype.ofFinite I
 rw [archNorm_eq]
 exact Real.le_sqrt_of_sq_le (Finset.single_le_sum
  (f:=fun j => σ.abs (a j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
lemma archNorm_pos [Finite I] (σ:IPlace F) {a:I → F} (ha:a≠0):
  0<archNorm σ a:=by
 obtain ⟨i,hi⟩:=Function.ne_iff.mp ha
 exact (σ.abs.pos hi).trans_le (archNorm_single_le σ a i)
lemma logHeight_le [Finite I] {a:I → F} (ha:a≠0) {b:IPlace F → ℝ}
  (h : ∀ σ,archNorm σ a≤Real.exp (b σ)):
  logHeight a≤arch b:=
 arch_mono fun σ => (Real.log_le_iff_le_exp (archNorm_pos σ ha)).mpr (h σ)
lemma archNorm_equiv (e:I ≃ J) (a:I → F) (b:J → F) (h : ∀ i,a i=b (e i))
  (σ:IPlace F):
  archNorm σ a=archNorm σ b:=by
 unfold archNorm
 rw [← finsum_comp_equiv e (f:=fun j => σ.abs (b j)^2)]
 simp only [h]
lemma logHeight_equiv (e:I ≃ J) (a:I → F) (b:J → F) (h : ∀ i,a i=b (e i)):
  logHeight a=logHeight b:=by
 simp only [logHeight,archNorm_equiv e _ _ h]
@[simp] lemma archNorm_single [Unique I] (σ:IPlace F) (a:I → F):
  archNorm σ a=σ.abs (a default):=by
 simp [archNorm_eq,Real.sqrt_sq (σ.abs.nonneg _)]
section
variable [Finite I] [Finite J]
lemma archNorm_prod (a:I → F) (b:J → F) (σ:IPlace F):
  archNorm σ (fun x:I×J => a x.1*b x.2)=archNorm σ a*archNorm σ b:=by
 let:=Fintype.ofFinite I
 let:=Fintype.ofFinite J
 simp only [archNorm_eq,map_mul,mul_pow,Fintype.sum_prod_type,
  ←Finset.mul_sum,←Finset.sum_mul]
 exact Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _) _
lemma logHeight_prod {a:I → F} {b:J → F} (ha:a≠0) (hb:b≠0):
  logHeight (fun x:I×J => a x.1*b x.2)=logHeight a+logHeight b:=by
 unfold logHeight
 rw [←map_add]
 exact congrArg arch (funext fun σ => by
  rw [Pi.add_apply,archNorm_prod,Real.log_mul
   (archNorm_pos σ ha).ne' (archNorm_pos σ hb).ne'])
end
section
variable {L:Type} [Fintype L] {ι:L → Type} [∀ l,Finite (ι l)]
lemma archNorm_pi (a : ∀ l,ι l → F) (σ:IPlace F):
  archNorm σ (fun x : ∀ l,ι l => ∏ l,a l (x l)) = ∏ l,archNorm σ (a l):=by
 let : ∀ l,Fintype (ι l):=fun _ => Fintype.ofFinite _
 classical
 simp only [archNorm_eq,map_prod,←Finset.prod_pow]
 rw [← Fintype.prod_sum (fun l i => σ.abs (a l i)^2)]
 exact Real.sqrt_prod _ fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma logHeight_pi {a : ∀ l,ι l → F} (ha : ∀ l,a l≠0):
  logHeight (fun x : ∀ l,ι l => ∏ l,a l (x l)) = ∑ l,logHeight (a l):=by
 unfold logHeight
 rw [←map_sum]
 exact congrArg arch (funext fun σ => by
  rw [Finset.sum_apply,archNorm_pi,Real.log_prod (fun l _ => (archNorm_pos σ (ha l)).ne')])
end
lemma BasicAt.prod {v:FPlace F} {a:I → F} {b:J → F}
  (ha:BasicAt v a) (hb:BasicAt v b):
  BasicAt v (fun x:I×J => a x.1*b x.2):=by
 intro x; rw [map_mul]; exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) (ha _)) (hb _)
lemma BasicAt.pi {L:Type} [Fintype L] {ι:L → Type}
  {v:FPlace F} {a : ∀ l,ι l → F} (ha : ∀ l,BasicAt v (a l)):
  BasicAt v (fun x : ∀ l,ι l => ∏ l,a l (x l)):=by
 intro x; rw [map_prod]
 exact Finset.prod_le_one₀ (fun _ _ => v.abs.nonneg _) fun _ _ => ha _ _
lemma GoodOutside.mono {a:I → F} {s t:Finset (FPlace F)}
  (ha:GoodOutside s a) (h:s⊆t):GoodOutside t a:=
 fun _ hv => ha _ (mt (@h _) hv)
lemma exists_goodOutside [Finite I] (a:I → F) : ∃ s,GoodOutside s a:=by
 have h : ∀ᶠ v in cofinite,BasicAt v a:=
  eventually_all.mpr fun i => FPlace.eventually_norm_le_one (a i)
 have hh:=eventually_cofinite.mp h
 exact ⟨hh.toFinset,fun _ hv => not_not.mp (mt hh.mem_toFinset.mpr hv)⟩
end H
namespace Flat.Ten
variable {P L:Type}
def logHeight (t:Ten P F):ℝ:=H.logHeight t.val
def BasicAt (t:Ten P F) (v:FPlace F):Prop:=H.BasicAt v t.val
def GoodOutside (t:Ten P F) (s:Finset (FPlace F)):Prop:=H.GoodOutside s t.val
lemma exists_goodOutside (t:Ten P F) : ∃ s,t.GoodOutside s:=
 H.exists_goodOutside t.val
lemma logHeight_mul {t u:Ten P F} (ht:t.NZ) (hu:u.NZ):
  (t*u).logHeight=t.logHeight+u.logHeight:=
 H.logHeight_prod ht hu
lemma BasicAt.mul {v:FPlace F} {t u:Ten P F}
  (ht:t.BasicAt v) (hu:u.BasicAt v):
  (t*u).BasicAt v:=
 H.BasicAt.prod ht hu
lemma GoodOutside.mul {s:Finset (FPlace F)} {t u:Ten P F}
  (ht:t.GoodOutside s) (hu:u.GoodOutside s):
  (t*u).GoodOutside s:=
 fun v hv => BasicAt.mul (ht v hv) (hu v hv)
lemma GoodOutside.mono {s u:Finset (FPlace F)} {t:Ten P F}
  (ht:t.GoodOutside s) (h:s⊆u):t.GoodOutside u:=H.GoodOutside.mono ht h
lemma logHeight_pi [Fintype L] {t:L → Ten P F} (ht : ∀ l,(t l).NZ):
  (pi t).logHeight = ∑ l,(t l).logHeight:=by
 change H.logHeight (fun x : ∀ l,(t l).I => ∏ᶠ l,(t l).val (x l))=_
 simp only [finprod_eq_prod_of_fintype]
 exact H.logHeight_pi ht
lemma logHeight_pow {t:Ten P F} (ht:t.NZ) (n:ℕ):
  (t^n).logHeight=n*t.logHeight:=
 (logHeight_pi (t:=fun _:Fin n => t) (fun _ => ht)).trans (by simp)
lemma BasicAt.pi [Finite L] {v:FPlace F} {t:L → Ten P F}
  (ht : ∀ l,(t l).BasicAt v):(pi t).BasicAt v:=by
 let:=Fintype.ofFinite L
 intro i
 rw [pi_val,finprod_eq_prod_of_fintype]
 exact H.BasicAt.pi ht i
lemma GoodOutside.pi [Finite L] {s:Finset (FPlace F)} {t:L → Ten P F}
  (ht : ∀ l,(t l).GoodOutside s):(pi t).GoodOutside s:=
 fun _ hv => BasicAt.pi fun l => ht l _ hv
lemma BasicAt.pow {v:FPlace F} {t:Ten P F} (ht:t.BasicAt v) (n:ℕ):
  (t^n).BasicAt v:=
 BasicAt.pi (t:=fun _:Fin n => t) (fun _ => ht)
lemma GoodOutside.pow {s:Finset (FPlace F)} {t:Ten P F} (ht:t.GoodOutside s) (n:ℕ):
  (t^n).GoodOutside s:=
 GoodOutside.pi (t:=fun _:Fin n => t) (fun _ => ht)
end Flat.Ten
end CurveBSD.BSD
end
namespace CurveBSD.BSD.Flat.TF
open H
variable {P K:Type} [Field K] [NumberField K] [Places K]
def HasSplit (g:TF P K) (v:FPlace K) (t:Ten P K) (geo loc:ℝ):Prop:=
 ∃ b x:t.I → K,t.val=b+x ∧
  g (t.toBox.tensor b)≤(geo:WithBot ℝ) ∧
  ∀ i,v.abs (x i)≤Real.exp loc
def HeightCondition (g:TF P K):Prop:=
 ∀ t:Ten P K,t.NZ → (∀ v,t.BasicAt v) →
 ∀ (s:Finset (FPlace K)) (a:FPlace K → ℝ),(∀ v∈s,0<a v) →
  ∀ δ:ℝ,0<δ →
  (∀ N:ℕ, ∃ n:ℕ,N≤n ∧ ∀ v∈s,
   g.HasSplit v (t^n) (n*(g.real t-δ)) (-(n*a v))) →
   ∑ v∈s,wf v*a v≤t.logHeight
end Flat.TF
namespace H
section
open BSD.Flat
def CAlg (p:Nat.Primes):Type:=algebraicClosure ℚ (CPlus p)
variable {F:Type} [Field F] [NumberField F] [Places F]
namespace CAlg
section
variable {p:Nat.Primes}
instance:NormedField (CAlg p):=by unfold CAlg; infer_instance
instance:CharZero (CAlg p):=(inferInstance:CharZero (algebraicClosure ℚ (CPlus p)))
instance:IsUltrametricDist (CAlg p):=
 (inferInstance:IsUltrametricDist (algebraicClosure ℚ (CPlus p)))
instance:IsAlgClosure ℚ (CAlg p):=
 algebraicClosure.isAlgClosure ℚ (CPlus p)
instance:IsAlgClosed (CAlg p):=IsAlgClosure.isAlgClosed ℚ
def incl:CAlg p →+* CPlus p:=
 (algebraicClosure ℚ (CPlus p)).val.toRingHom
@[simp] lemma incl_norm (x:CAlg p) : ‖incl x‖ = ‖x‖ := rfl
lemma range_incl {x:CPlus p}:x∈Set.range incl ↔ IsAlgebraic ℚ x:=by
 rw [← mem_algebraicClosure_iff]
 exact ⟨by rintro ⟨⟨_,h⟩,rfl⟩; exact h,fun h => ⟨⟨_,h⟩,rfl⟩⟩
end
def embed (v:FPlace F):F →+* CAlg v.p:=
 (CPlus.embed v).codRestrict (algebraicClosure ℚ _) fun x =>
  mem_algebraicClosure_iff.mpr
   ((Algebra.IsIntegral.isIntegral (R:=ℚ) x).map
    (CPlus.embed v).toRatAlgHom).isAlgebraic
@[simp] lemma incl_embed (v:FPlace F) (x:F):
  incl (embed v x)=CPlus.embed v x:=rfl
@[simp] lemma norm_embed (v:FPlace F) (x:F):
  ‖embed v x‖ = v.abs x:=CPlus.norm_embed v x
end CAlg
variable {P:Type} [Dist P]
structure Admissible (g:TF P F) (v:FPlace F) (t:ℕ+)
  (p:TF P (CAlg v.p)):Prop where
 realizes:p.Realizes
 temp:p.AtTemp (t:ℝ)
 le (a:Ten P F) (ha:a.BasicAt v):p (a.mapCoeff (CAlg.embed v))≤g a
structure Proto (dil:ℝ → P → P) (g:TF P F):Prop where
 realizes:g.Realizes
 triv:g.Triv
 homog:g.Homogeneous dil
 productFormula (t:ℕ+) (a:Ten P F) (ha:a.NZ) (s:Finset (FPlace F))
   (hs:a.GoodOutside s) (ε:ℝ) (he:0<ε):
  ∃ p : ∀ v:FPlace F,TF P (CAlg v.p),
   (∀ v,Admissible g v t (p v)) ∧
   ∑ v∈s,wf v*(g.real a-(p v).real (a.mapCoeff (CAlg.embed v)))
    ≤ a.logHeight/(t:ℝ)+ε
abbrev ProtoBase (n:ℕ):=PiLp 2 (fun _:Fin (n+1) => Base)
abbrev ProtoD (n:ℕ):=Fin 7⊕Fin n
def ProtoExists (F:Type) [Field F] [NumberField F] [Places F]:Prop:=
 ∀ n, ∃ g:TF (Space (ProtoBase n) (ProtoD n)) F,Proto Space.dilate g
end
section
open BSD.Flat
variable (F:Type) [Field F] [NumberField F] [Places F]
structure Sampling where
 Ω:FPlace F → Temp → Type
 mean : ∀ v t,Mean (Ω v t)
variable {F}
instance (s:Sampling F) (v t):Nonempty (s.Ω v t):=(s.mean v t).nonempty
structure AdelicAtlas (s:Sampling F) (d:Type) [Fintype d] where
 geo:TF (Space Base d) F
 loc : ∀ v t,s.Ω v t → TF (Space Base d) (CPlus v.p)
 geo_realizes:geo.Realizes
 geo_triv:geo.Triv
 geo_large:geo.Large
 geo_homogeneous:geo.Homogeneous Space.dilate
 geo_invariant (g:Base → Base) (hg:Isometry g):geo.Invariant (Space.map g)
 loc_realizes (v t i):(loc v t i).Realizes
 loc_temp (v t i):(loc v t i).AtTemp (t:ℝ)
 loc_large (v t i):(loc v t i).Large
 loc_invariant (v t i) (g:Base → Base) (hg:Isometry g):
  (loc v t i).Invariant (Space.map g)
 loc_dom (v t) (a:Ten (Space Base d) (CPlus v.p)):
  Dom (fun i => (loc v t i).real a)
 loc_le (v t i) (a:Ten (Space Base d) F) (ha:a.BasicAt v):
  loc v t i (a.mapCoeff (CPlus.embed v))≤geo a
 formula (t:Temp) (a:Ten (Space Base d) F) (ha:a.NZ)
   (S:Finset (FPlace F)) (hS:a.GoodOutside S):
  ∑ v∈S,wf v*(geo.real a-s.mean v t
   (fun i => (loc v t i).real (a.mapCoeff (CPlus.embed v))))≤a.logHeight/(t:ℝ)
variable (F)
structure Supply extends Sampling F,AdelicAtlas toSampling (Fin 7) where
 extensions (d:Type) [Fintype d]:
  ∃ A:AdelicAtlas toSampling d,
   (∀ a:Ten Base F,A.geo (a.push (Space.ofBase d)) =
    geo (a.push (Space.ofBase _))) ∧
   (∀ v t i, ∀ a:Ten Base (CPlus v.p),
    A.loc v t i (a.push (Space.ofBase d))=loc v t i (a.push (Space.ofBase _)))
end
section
variable {p:Nat.Primes} {A:Type*} [NormedCommRing A] [WNice A] [WPrime p A]
 {B:Type*} [NormedCommRing B] [WNice B] [WPrime p B]
 {I:Type*}
namespace Tilt
lemma all_surj (f:ℤ → A) (hf : ∀ i,f i^(p:ℕ)=f (i+1))
  (h : ∀ i, ‖f i‖ ≤ 1):
  ∃ x:Tilt p A, ∀ i:ℤ,sharp (phi i x)=f i:=by
 obtain ⟨x,hx⟩:=sharp_surj (fun n => f (-n))
  (by intro n; rw [hf]; congr 1; omega) (fun n => h _)
 refine ⟨x, ?_⟩
 intro i
 by_cases hi:i<0
 · obtain ⟨n,rfl⟩ : ∃ n:ℕ,i = -n:=⟨(-i).toNat,by omega⟩
   exact hx _
 obtain ⟨n,rfl⟩ : ∃ n:ℕ,i=n:=⟨i.toNat,by omega⟩
 clear hi
 induction n with
 | zero => simpa using hx 0
 | succ n ih =>
   rw [Nat.cast_succ, ← hf,add_comm,phi_add,phi_one,map_pow,ih]
end Tilt
namespace Font
def Conserves (f:(I → A) →+* B):Prop:=
 ∀ x:I → A,(∀ i, ‖x i‖ ≤ 1) → ‖f x‖ ≤ 1
variable (f:(I → A) →+* B) (hf:Conserves f)
include hf
namespace MapAux
lemma exists_tilt (x:I → Tilt p A):
  ∃ y:Tilt p B, ∀ j:ℤ,
   Tilt.sharp (Tilt.phi j y)=f (fun i => Tilt.sharp (Tilt.phi j (x i))):=by
 apply Tilt.all_surj
 · intro j
   rw [← map_pow]
   congr 1
   ext i
   rw [add_comm,Tilt.phi_add,Tilt.phi_one,map_pow]
   rfl
 · intro j
   exact hf _ (fun _ => Tilt.sharp_norm_le_one _)
def tm (x:I → Tilt p A):Tilt p B:=(exists_tilt f hf x).choose
def fm (x:I → Font p A):Font p B:=
 ofDigits fun n => tm f hf (fun i => (x i).digit n)
lemma fm_drop (x:I → Font p A):
  (fm f hf x).drop=fm f hf (fun i => (x i).drop):=by
 apply Font.ext; simp [fm]
lemma fm_lead (x:I → Font p A) (j:ℤ):
  ghost j (teich (lead (fm f hf x)))=f (fun i => ghost j (teich (lead (x i)))):=by
 simp only [ghost_teich,fm,lead_eq_digit,digit_ofDigits]
 exact (exists_tilt f hf _).choose_spec _
lemma ghost_fm_aux (x:I → Font p A) (j:ℤ) (n:ℕ):
  ‖ghost j (fm f hf x)-f (fun i => ghost j (x i))‖ ≤ (p:ℝ)⁻¹^n:=by
 induction n generalizing x with
 | zero =>
   rw [sub_eq_add_neg,pow_zero]
   exact (IsUltrametricDist.norm_add_le_max ..).trans
    (max_le (norm_ghost_le ..) (by rw [norm_neg]; exact hf _ (fun _ => norm_ghost_le ..)))
 | succ n ih =>
   have h:(fun i => ghost j (x i)) =
     (fun i => ghost j (teich (lead (x i))))+(p:I → A)*fun i => ghost j (x i).drop:=by
    ext i
    nth_rw 1 [← cons_drop (x i)]
    simp only [map_add,map_mul,map_natCast,Pi.add_apply,Pi.mul_apply,Pi.natCast_apply]
   rw [← cons_drop (fm ..),map_add,map_mul,map_natCast,h,map_add,map_mul,map_natCast,
    fm_lead,add_sub_add_left_eq_sub,fm_drop, ← mul_sub,WPrime.norm_mul_p,pow_succ']
   exact mul_le_mul_of_nonneg_left (ih (fun i => (x i).drop)) (by positivity)
lemma ghost_fm (x:I → Font p A) (j:ℤ):
  ghost j (fm f hf x)=f (fun i => ghost j (x i)):=
 sub_eq_zero.mp (norm_le_zero_iff.mp
  (ge_of_tendsto' (WPrime.tendsto_pow p) (ghost_fm_aux f hf x j)))
def ghostFamily (j:ℤ):(I → Font p A) →+* (I → A):=
 RingHom.pi fun i => (ghost j).comp (Pi.evalRingHom _ i)
lemma ghost_fm' (x:I → Font p A) (j:ℤ):
  ghost j (fm f hf x)=(f.comp (ghostFamily j)) x:=ghost_fm f hf x j
end MapAux
open MapAux
def familyMap:(I → Font p A) →+* Font p B where
 toFun:=fm f hf
 map_one':=ext_ghost fun j => by rw [ghost_fm',map_one,map_one]
 map_mul' x y:=ext_ghost fun j => by rw [ghost_fm',map_mul,map_mul,ghost_fm',ghost_fm']
 map_zero':=ext_ghost fun j => by rw [ghost_fm',map_zero,map_zero]
 map_add' x y:=ext_ghost fun j => by rw [ghost_fm',map_add,map_add,ghost_fm',ghost_fm']
lemma ghost_familyMap (x:I → Font p A) (j:ℤ):
  ghost j (familyMap f hf x)=f (fun i => ghost j (x i)):=ghost_fm ..
lemma familyMap_phi (x:I → Font p A) (j:ℤ):
  familyMap f hf (fun i => phi j (x i))=phi j (familyMap f hf x):=by
 apply ext_ghost
 intro k
 simp only [ghost_familyMap,ghost_phi]
lemma sharp_digit_familyMap (x:I → Font p A) (n:ℕ) (j:ℤ):
  Tilt.sharp (Tilt.phi j ((familyMap f hf x).digit n)) =
  f (fun i => Tilt.sharp (Tilt.phi j ((x i).digit n))):=by
 change Tilt.sharp (Tilt.phi j ((ofDigits _).digit n))=_
 rw [digit_ofDigits]
 exact (exists_tilt f hf _).choose_spec _
lemma lead_familyMap_raw (x:I → Font p A):
  lead (familyMap f hf x)=tm f hf (fun i => lead (x i)):=by
 change lead (fm f hf x)=_
 simp only [lead_eq_digit,fm,digit_ofDigits]
def piLead:(I → Font p A) →+* I → Tilt p A:=
 RingHom.pi fun i => lead.comp (Pi.evalRingHom _ i)
omit hf in
lemma piLead_surj:
  Function.Surjective (piLead:(I → Font p A) →+* _):=
 fun x => ⟨fun i => teich (x i),funext fun _ => lead_teich _⟩
def tiltFamilyMap:(I → Tilt p A) →+* Tilt p B:=
 RingHom.liftOfSurjective piLead piLead_surj
  ⟨lead.comp (familyMap f hf),by
   intro x hx
   have h:piLead x=piLead 0:=by rw [RingHom.mem_ker.mp hx,map_zero]
   rw [RingHom.mem_ker, ← map_zero (lead.comp (familyMap f hf))]
   simp only [RingHom.comp_apply,lead_familyMap_raw]
   exact congrArg (tm f hf) h⟩
lemma tfm_apply (x:I → Tilt p A):tiltFamilyMap f hf x=tm f hf x:=by
 obtain ⟨y,rfl⟩:=piLead_surj x
 rw [tiltFamilyMap,RingHom.liftOfSurjective_comp_apply]
 exact lead_familyMap_raw ..
lemma digit_familyMap (x:I → Font p A) (i:ℕ):
  (familyMap f hf x).digit i=tiltFamilyMap f hf (fun a => (x a).digit i):=by
 rw [tfm_apply]
 change (ofDigits _).digit _=_
 rw [digit_ofDigits]
lemma sharp_phi_tiltFamilyMap (x:I → Tilt p A) (j:ℤ):
  Tilt.sharp (Tilt.phi j (tiltFamilyMap f hf x)) =
   f (fun i => Tilt.sharp (Tilt.phi j (x i))):=by
 rw [tfm_apply]
 exact (exists_tilt f hf _).choose_spec _
omit hf
lemma exists_maps (g:A →+* B) (hg : ∀ x, ‖x‖ ≤ 1 → ‖g x‖ ≤ 1):
  ∃ (t:Tilt p A →+* Tilt p B) (m:Font p A →+* Font p B),
   (∀ x j,Tilt.sharp (Tilt.phi j (t x))=g (Tilt.sharp (Tilt.phi j x))) ∧
   (∀ x j,ghost j (m x)=g (ghost j x)) ∧
   (∀ x i,(m x).digit i=t (x.digit i)):=by
 let f:=g.comp (Pi.evalRingHom (fun _:Unit => A) ())
 have hf:Conserves f:=fun x hx => hg (x ()) (hx ())
 exact ⟨(tiltFamilyMap f hf).comp (Pi.constRingHom _ _),
  (familyMap f hf).comp (Pi.constRingHom _ _),
  fun x j => sharp_phi_tiltFamilyMap f hf (fun _ => x) j,
  fun x j => ghost_familyMap f hf (fun _ => x) j,
  fun x i => digit_familyMap f hf (fun _ => x) i⟩
end Font
namespace Tilt
lemma norm_phi_neg (x:Tilt p A) (n:ℕ):
  ‖phi (-n) x‖ ^ ((p:ℕ)^n) = ‖x‖ := by rw [← norm_pow,pow_phi_neg]
variable {C:Type*} [NormedField C] [WNice C] [WPrime p C]
instance:NormMulClass (Tilt p C) where
 norm_mul x y:=by rw [← norm_sharp,map_mul,norm_mul,norm_sharp,norm_sharp]
variable [NormedAlgebra C A]
lemma norm_map_mul
  (t:Tilt p C →+* Tilt p A) (ht : ∀ x,sharp (t x)=algebraMap C A (sharp x))
  (x:Tilt p C) (y:Tilt p A):
  ‖t x*y‖ = ‖x‖ * ‖y‖ := by
 rw [← norm_sharp,map_mul,ht, ← Algebra.smul_def,norm_smul,norm_sharp,norm_sharp]
lemma map_dvd
  (t:Tilt p C →+* Tilt p A)
  (ht : ∀ x j,sharp (phi j (t x))=algebraMap C A (sharp (phi j x)))
  (x:Tilt p C) (y:Tilt p A):
  t x∣y ↔ ‖y‖ ≤ ‖x‖ := by
 constructor
 · rintro ⟨z,rfl⟩
   rw [norm_map_mul t (fun a => by simpa using ht a 0)]
   exact mul_le_of_le_one_right (norm_nonneg _) (norm_le_one z)
 intro h
 by_cases hx:x=0
 · have hy:y=0:=by simpa [hx] using h
   simp [hy]
 have hxx (n:ℕ):sharp (phi (-n) x)≠0:=by
  rw [← norm_pos_iff,norm_sharp,norm_pos_iff]
  simpa using hx
 obtain ⟨z,hz⟩:=sharp_surj (fun n => (sharp (phi (-n) x))⁻¹•sharp (phi (-n) y)) (by
  intro n
  rw [smul_pow,inv_pow, ← map_pow sharp, ← map_pow sharp, ← phi_one, ← phi_one, ← phi_add, ← phi_add,
   show 1 + -(n+1:ℕ) = -(n:ℤ) by omega]) (by
   intro n
   rw [norm_smul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr (hxx n)),mul_one,
    norm_sharp,norm_sharp]
   apply le_of_pow_le_pow_left₀ (pow_ne_zero n p.2.ne_zero) (norm_nonneg _)
   rwa [norm_phi_neg,norm_phi_neg])
 refine ⟨z,sharp_ext fun n => ?_⟩
 rw [map_mul,map_mul,hz,ht, ← Algebra.smul_def,smul_inv_smul₀ (hxx _)]
instance:IsDomain (Tilt p C):=NoZeroDivisors.to_isDomain _
lemma dvd_iff (x y:Tilt p C):x∣y ↔ ‖y‖ ≤ ‖x‖ :=
 map_dvd (RingHom.id _) (fun _ _ => rfl) x y
lemma unit_iff (x:Tilt p C):IsUnit x ↔ ‖x‖ = 1:=by
 rw [isUnit_iff_dvd_one,dvd_iff,norm_one]
 exact ⟨le_antisymm (norm_le_one x),Eq.ge⟩
end Tilt
end
section
variable (p:Nat.Primes)
lemma CPlus.norm_p : ‖(p:CPlus p)‖ = (p:ℝ)⁻¹:=by
 rw [← map_natCast (algebraMap ℚ_[p] (CPlus p)),norm_algebraMap',Padic.norm_p]
instance:WNice (CPlus p) where
 power_norm:=norm_pow
variable (A:Type*) [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
instance:WPrime p A where
 norm_mul_p x:=by
  rw [← map_natCast (algebraMap (CPlus p) A), ← Algebra.smul_def,norm_smul,CPlus.norm_p]
 isUnit_p:=by
  rw [← map_natCast (algebraMap (CPlus p) A)]
  exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).map _
abbrev Ink:=Font p (CPlus p)
class FontFrame where
 [tilt:Algebra (Tilt p (CPlus p)) (Tilt p A)]
 [font:Algebra (Ink p) (Font p A)]
 sharp : ∀ x:Tilt p (CPlus p), ∀ j,
  Tilt.sharp (Tilt.phi j (algebraMap _ (Tilt p A) x)) =
   algebraMap _ _ (Tilt.sharp (Tilt.phi j x))
 ghost : ∀ x:Ink p, ∀ j,
  Font.ghost j (algebraMap _ (Font p A) x)=algebraMap _ _ (Font.ghost j x)
 digit : ∀ x:Ink p, ∀ i,
  (algebraMap _ (Font p A) x).digit i=algebraMap _ _ (x.digit i)
instance [FontFrame p A]:Algebra (Tilt p (CPlus p)) (Tilt p A):=
 FontFrame.tilt
instance [FontFrame p A]:Algebra (Ink p) (Font p A):=
 FontFrame.font
instance:FontFrame p (CPlus p) where
 tilt:=Algebra.id _
 font:=Algebra.id _
 sharp _ _:=rfl
 ghost _ _:=rfl
 digit _ _:=rfl
lemma FontFrame.nonempty:Nonempty (FontFrame p A):=by
 obtain ⟨t,m,h₁,h₂,h₃⟩:=Font.exists_maps (p:=p) (algebraMap (CPlus p) A)
  (fun x h => by simpa using h)
 exact ⟨@FontFrame.mk _ _ _ _ _ t.toAlgebra m.toAlgebra h₁ h₂ h₃⟩
section Frame
variable {p} [FontFrame p A]
namespace Tilt
lemma sharp_phi_algebraMap (x:Tilt p (CPlus p)) (j:ℤ):
  sharp (phi j (algebraMap _ (Tilt p A) x))=algebraMap _ _ (sharp (phi j x)):=
 FontFrame.sharp ..
lemma sharp_algebraMap (x:Tilt p (CPlus p)):
  sharp (algebraMap _ (Tilt p A) x)=algebraMap _ _ (sharp x):=by
 simpa using sharp_phi_algebraMap A x 0
lemma norm_algebraMap_tilt (x:Tilt p (CPlus p)):
  ‖algebraMap _ (Tilt p A) x‖ = ‖x‖ := by
 rw [← norm_sharp,sharp_algebraMap,norm_algebraMap',norm_sharp]
variable {A}
lemma algebraMap_dvd (x:Tilt p (CPlus p)) (y:Tilt p A):
  algebraMap _ _ x∣y ↔ ‖y‖ ≤ ‖x‖ :=
 map_dvd _ (sharp_phi_algebraMap A) _ _
lemma norm_algebraMap_mul (x:Tilt p (CPlus p)) (y:Tilt p A):
  ‖algebraMap _ _ x*y‖ = ‖x‖ * ‖y‖ :=
 norm_map_mul _ (sharp_algebraMap A) _ _
lemma norm_smul_tilt (x:Tilt p (CPlus p)) (y:Tilt p A):
  ‖x•y‖ = ‖x‖ * ‖y‖ := by rw [Algebra.smul_def,norm_algebraMap_mul]
end Tilt
namespace Font
lemma ghost_algebraMap (x:Ink p) (j:ℤ):
  ghost j (algebraMap _ (Font p A) x)=algebraMap _ _ (ghost j x):=
 FontFrame.ghost ..
lemma digit_algebraMap (x:Ink p) (i:ℕ):
  (algebraMap _ (Font p A) x).digit i=algebraMap _ _ (x.digit i):=
 FontFrame.digit ..
lemma lead_algebraMap (x:Ink p):
  lead (algebraMap _ (Font p A) x)=algebraMap _ _ (lead x):=by
 rw [lead_eq_digit,lead_eq_digit,digit_algebraMap]
lemma phi_algebraMap (x:Ink p) (j:ℤ):
  phi j (algebraMap _ (Font p A) x)=algebraMap _ _ (phi j x):=by
 apply ext_ghost; intro i
 rw [ghost_phi,ghost_algebraMap,ghost_algebraMap,ghost_phi]
lemma algebraMap_teich (x:Tilt p (CPlus p)):
  algebraMap _ (Font p A) (teich x)=teich (algebraMap _ _ x):=by
 apply ext_ghost; intro j
 rw [ghost_algebraMap,ghost_teich,ghost_teich,Tilt.sharp_phi_algebraMap]
variable {A}
lemma ghost_smul (j:ℤ) (x:Ink p) (y:Font p A):
  ghost j (x•y)=ghost j x•ghost j y:=by
 rw [Algebra.smul_def,map_mul,ghost_algebraMap,Algebra.smul_def]
lemma lead_smul (x:Ink p) (y:Font p A):
  lead (x•y)=lead x•lead y:=by
 rw [Algebra.smul_def,map_mul,lead_algebraMap,Algebra.smul_def]
lemma digit_teich_smul (x:Tilt p (CPlus p)) (y:Font p A) (i:ℕ):
  (teich x•y).digit i=x•y.digit i:=by
 rw [Algebra.smul_def,algebraMap_teich,digit_teich_mul,Algebra.smul_def]
omit [FontFrame p A] in
lemma factor {x:Font p A} (hx:x≠0):
  ∃ (n:ℕ) (y:Font p A),x=(p:Font p A)^n*y∧lead y≠0:=by
 classical
 have hx' : ∃ i,x.digit i≠0:=by
  by_contra! h
  exact hx (Font.ext (fun i => by simpa using h i))
 let n:=Nat.find hx'
 obtain ⟨y,hy⟩:=(pow_dvd x n).mpr (fun i hi => not_not.mp (Nat.find_min hx' hi))
 refine ⟨n,y,hy,fun h => Nat.find_spec hx'
  ((pow_dvd x (n+1)).mp ?_ n (by simp))⟩
 rw [hy,pow_succ]
 exact mul_dvd_mul_left _ ((lead_zero y).mp h)
lemma eq_zero_or_eq_zero_of_smul_eq_zero {x:Ink p} {y:Font p A}
  (h:x•y=0):x=0∨y=0:=by
 by_contra! hc
 obtain ⟨n,u,rfl,hu⟩:=factor hc.1
 obtain ⟨m,v,rfl,hv⟩:=factor hc.2
 have h':u•v=0:=by
  apply (p_regular.pow (n+m)).left
  beta_reduce
  rw [mul_zero,pow_add,mul_assoc,mul_smul_comm]
  rw [mul_smul,Algebra.smul_def,map_pow,map_natCast] at h
  exact h
 have hz : ‖lead u‖ * ‖lead v‖ = 0:=by
  rw [← Tilt.norm_smul_tilt, ← lead_smul,h',map_zero,norm_zero]
 simp [hu,hv] at hz
instance:Module.IsTorsionFree (Ink p) (Font p A):=
 .of_smul_eq_zero (fun _ _ => eq_zero_or_eq_zero_of_smul_eq_zero)
instance:IsDomain (Ink p):=by
 have:NoZeroDivisors (Ink p):=⟨fun {a b} => eq_zero_or_eq_zero_of_smul_eq_zero (x:=a) (y:=b)⟩
 exact NoZeroDivisors.to_isDomain _
end Font
end Frame
variable {p A}
namespace Font
lemma unit_iff (x:Font p A):IsUnit x ↔ IsUnit (lead x):=by
 refine ⟨fun h => h.map _,fun h => ?_⟩
 obtain ⟨z,hz⟩:=isUnit_iff_dvd_one.mp h
 obtain ⟨y,rfl⟩:=lead_surjective z
 have hx:x*y-1∈(⊥:Ideal (Font p A)).jacobson:=
  IsAdicComplete.le_jacobson_bot _ (Ideal.mem_span_singleton.mpr
   ((lead_zero _).mp (by rw [map_sub,map_mul,map_one, ← hz,sub_self])))
 have hy:=Ideal.mem_jacobson_bot.mp hx 1
 rw [mul_one,sub_add_cancel] at hy
 exact isUnit_iff_dvd_one.mpr (dvd_trans (dvd_mul_right x y) (isUnit_iff_dvd_one.mp hy))
end Font
namespace Ink
open Font
instance:CharZero (Ink p) where
 cast_injective n m h:=by simpa using congrArg (ghost 0) h
lemma unit_iff (x:Ink p):IsUnit x ↔ ‖lead x‖ = 1:=
 (Font.unit_iff x).trans (Tilt.unit_iff _)
lemma nonunit_iff (x:Ink p) : ¬IsUnit x ↔ ‖lead x‖ < 1:=by
 rw [unit_iff, ← Ne.eq_def,lt_iff_le_and_ne,and_iff_right (Tilt.norm_le_one _)]
instance:IsLocalRing (Ink p):=
 .of_nonunits_add fun x y hx hy => (nonunit_iff _).mpr (by
  rw [map_add]
  exact (IsUltrametricDist.norm_add_le_max ..).trans_lt
   (max_lt ((nonunit_iff _).mp hx) ((nonunit_iff _).mp hy)))
lemma sharp_surj (x:CPlus p) (hx : ‖x‖ ≤ 1):
  ∃ a:Tilt p (CPlus p),Tilt.sharp a=x:=by
 choose y hy using fun t:CPlus p => IsAlgClosed.exists_pow_nat_eq t p.2.pos
 let f (n:ℕ):=y^[n] x
 have hf (n:ℕ):f (n+1)^(p:ℕ)=f n:=by simp [f,Function.iterate_succ_apply',hy]
 obtain ⟨a,ha⟩:=Tilt.sharp_surj f hf (by
  intro n; induction n with
  | zero => exact hx
  | succ n ih =>
    apply le_of_pow_le_pow_left₀ p.2.ne_zero zero_le_one
    rwa [← norm_pow,hf,one_pow])
 exact ⟨a,by simpa [f] using ha 0⟩
lemma ghost_surj (j:ℤ) (x:CPlus p) (hx : ‖x‖ ≤ 1):
  ∃ a:Ink p,ghost j a=x:=by
 obtain ⟨a,ha⟩:=sharp_surj x hx
 exact ⟨teich (Tilt.phi (-j) a),by rw [ghost_teich, ← Tilt.phi_add]; simpa⟩
lemma norm_sub_sharp_le (x:Ink p):
  ‖ghost 0 x-Tilt.sharp (lead x)‖ ≤ (p:ℝ)⁻¹:=by
 simpa using norm_sub_ghost_le x 0
lemma unit_iff_ghost (x:Ink p) (j:ℤ):
  IsUnit x ↔ ‖ghost j x‖ = 1:=by
 constructor
 · intro h
   apply le_antisymm (norm_ghost_le ..)
   obtain ⟨y,hy⟩:=isUnit_iff_dvd_one.mp h
   simpa [← norm_mul, ← map_mul, ← hy] using
    mul_le_of_le_one_right (norm_nonneg (ghost j x)) (norm_ghost_le y j)
 · intro h
   have hh : ‖ghost 0 (phi j x)‖ = 1:=by rwa [ghost_phi,zero_add]
   have hu:IsUnit (phi j x):=by
    by_contra h'
    have hs:=(nonunit_iff _).mp h'
    rw [← Tilt.norm_sharp] at hs
    apply hh.not_lt
    simpa using (IsUltrametricDist.norm_add_le_max ..).trans_lt
     (max_lt ((norm_sub_sharp_le (phi j x)).trans_lt (WPrime.inv_lt_one _)) hs)
   simpa using hu.map (phi j).symm
end Ink
namespace Ink
variable (p)
lemma p_one_lt:1<(p:ℝ):=Nat.one_lt_cast.mpr p.2.one_lt
lemma p_pos:0<(p:ℝ):=Nat.cast_pos.mpr p.2.pos
lemma logp_pos:0<Real.log p:=Real.log_pos (p_one_lt _)
lemma pz_pos (j:ℤ):0<(p:ℝ)^j:=zpow_pos (p_pos _) j
lemma exp_neg_logp:Real.exp (-Real.log p)=(p:ℝ)⁻¹:=by
 rw [Real.exp_neg,Real.exp_log (p_pos _)]
end Ink
lemma Tilt.deep_phi (x:Tilt p A) (j:ℤ) (b:ℝ):
  Deep ((p:ℝ)^j*b) (phi j x) ↔ Deep b x:=by
 induction j using Int.negInduction generalizing x b with
 | nat n =>
   rw [phi_nat,zpow_natCast, ← Nat.cast_pow]
   exact ⟨Deep.of_pow (pow_ne_zero n p.2.ne_zero) (Tilt.norm_pow _ _),fun h => h.pow _⟩
 | neg ih n =>
   rw [← ih n, ← phi_add, ← mul_assoc, ← zpow_add₀ (Ink.p_pos p).ne']
   simp
lemma Font.deep_ghost (x:Font p A) (j:ℤ) {b:ℝ} (hb:(p:ℝ)^j*b≤Real.log p):
  Deep ((p:ℝ)^j*b) (ghost j x) ↔ Deep b (lead x):=by
 have h:=norm_sub_ghost_le x j
 rw [← Ink.exp_neg_logp, ← Deep] at h
 rw [(h.mono hb).iff_of_sub, ← Tilt.deep_phi _ j b,Deep,Tilt.norm_sharp,Deep]
end
namespace Ink
private lemma section_aux {G:Type*} [AddCommGroup G]
  (roots : ∀ x:G, ∀ n:ℕ,0<n → ∃ y:G,n•y=x)
  (f:G →+ ℝ) (hf:Function.Surjective f) (x:G) (hx:f x≠0):
  ∃ g:ℝ →+ G,(∀ b,f (g b)=b)∧g (f x)=x:=by
 let:DivisibleBy f.ker ℕ:=divisibleByOfSMulRightSurj _ _ (by
  intro n hn k
  obtain ⟨y,hy⟩:=roots k n (Nat.pos_of_ne_zero hn)
  exact ⟨⟨y,by
   change f y=0
   have:f (n•y)=0:=hy ▸ k.prop
   simpa [nsmul_eq_mul,hn] using (map_nsmul f n y).symm.trans this⟩,Subtype.ext hy⟩)
 let:=AddGroup.divisibleByIntOfDivisibleByNat f.ker
 let i:f.ker×ℤ →+ G:=f.ker.subtype.coprod (zmultiplesHom _ x)
 have hi:Function.Injective i:=by
  rw [injective_iff_map_eq_zero]
  rintro ⟨k,n⟩ h
  change k.1+n•x=0 at h
  have h':=congrArg f h
  rw [map_add,map_zsmul,map_zero,show f k=0 from k.prop,
   zero_add,zsmul_eq_mul] at h'
  have:n=0:=by simpa [hx] using h'
  subst n
  rw [zero_smul,add_zero] at h
  exact Prod.ext (Subtype.ext h) rfl
 obtain ⟨g,hg⟩:=(Module.Baer.of_divisible f.ker).extension_property_addMonoidHom
  i hi (AddMonoidHom.fst _ _)
 have hg' (k:f.ker) (n:ℤ):g (k+n•x)=k:=AddMonoidHom.ext_iff.mp hg (k,n)
 let h:G →+ G:=AddMonoidHom.id _-f.ker.subtype.comp g
 have hh:f.ker≤h.ker:=by
  intro k hk
  change k-(g k:G)=0
  simpa [sub_eq_zero] using congrArg Subtype.val (hg' ⟨k,hk⟩ 0).symm
 let g':=f.liftOfSurjective hf ⟨h,hh⟩
 have hg'' (y:G):g' (f y)=h y:=by simp [g',AddMonoidHom.liftOfSurjective]
 refine ⟨g',fun b => ?_, ?_⟩
 · obtain ⟨y,rfl⟩:=hf b
   rw [hg'']
   change f (y-(g y:G))=_
   rw [map_sub,show f (g y)=0 from (g y).prop,sub_zero]
 · rw [hg'']
   change x-(g x:G)=x
   rw [show g x=0 by simpa using hg' 0 1]
   simp
variable (p:Nat.Primes)
open Additive in
lemma section_exists:
  ∃ g:ℝ → CPlus p,
   (∀ a b,g (a+b)=g a*g b) ∧
   (∀ b, ‖g b‖ = Real.exp (-b)) ∧
   g (Real.log p)=p:=by
 let f:Additive (CPlus p)ˣ →+ ℝ:=
  { toFun:=fun x => -Real.log ‖x.toMul.val‖
    map_zero':=by simp
    map_add':=by
     intro x y
     simp only [toMul_add,Units.val_mul,norm_mul, ← neg_add]
     rw [Real.log_mul] <;> simp }
 let x:=ofMul (Units.mk0 (p:CPlus p) (Nat.cast_ne_zero.mpr p.2.ne_zero))
 have h:f x=Real.log p:=by simp [f,x,CPlus.norm_p]
 have roots : ∀ y:Additive (CPlus p)ˣ, ∀ n:ℕ,0<n → ∃ z,n•z=y:=by
  intro y n hn
  obtain ⟨z,hz⟩:=IsAlgClosed.exists_pow_nat_eq y.toMul.val hn
  have hz':z≠0:=fun hz' => y.toMul.ne_zero (hz.symm.trans (by rw [hz',zero_pow hn.ne']))
  exact ⟨ofMul (Units.mk0 z hz'),toMul.injective (Units.ext hz)⟩
 have hf:Function.Surjective f:=by
  intro b
  obtain ⟨y,hy⟩:=CPlus.exists_norm_eq p (Real.exp_pos (-b)).le
  have hz:y≠0:=norm_pos_iff.mp (hy.symm ▸ Real.exp_pos _)
  exact ⟨ofMul (Units.mk0 y hz),by simp [f,hy]⟩
 obtain ⟨g,hg,hx⟩:=section_aux roots f hf x (h.trans_ne (logp_pos p).ne')
 · exact ⟨fun b => (g b).toMul.val,fun a b => by simp,fun b => by
    have:Real.log ‖(g b).toMul.val‖ = -b:=neg_eq_iff_eq_neg.mp (hg b)
    rw [← this,Real.exp_log]; simp,
    by beta_reduce; rw [← h,hx]; rfl⟩
def hue:ℝ → CPlus p:=(section_exists p).choose
lemma hue_add (a b:ℝ):hue p (a+b)=hue p a*hue p b:=
 (section_exists p).choose_spec.1 ..
lemma norm_hue (b:ℝ) : ‖hue p b‖ = Real.exp (-b):=
 (section_exists p).choose_spec.2.1 ..
lemma hue_ne_zero (b:ℝ):hue p b≠0:=norm_pos_iff.mp (by rw [norm_hue]; positivity)
@[simp] lemma hue_log:hue p (Real.log p)=p:=
 (section_exists p).choose_spec.2.2
@[simp] lemma hue_zero:hue p 0=1:=
 mul_right_cancel₀ (hue_ne_zero p 0) (by rw [← hue_add,add_zero,one_mul])
lemma hue_nat_mul (n:ℕ) (b:ℝ):hue p (n*b)=hue p b^n:=by
 induction n with
 | zero => simp
 | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,hue_add,ih,pow_succ]
lemma tilt_hue_exists (b:ℝ):
  ∃ x:Tilt p (CPlus p), ∀ j:ℤ,Tilt.sharp (Tilt.phi j x)=hue p ((p:ℝ)^j*b⁺):=by
 apply Tilt.all_surj
 · intro j
   rw [← hue_nat_mul,add_comm,zpow_add₀ (p_pos p).ne',zpow_one,mul_assoc]
 · intro j
   rw [norm_hue,Real.exp_le_one_iff,neg_nonpos]
   exact mul_nonneg (pz_pos p _).le (posPart_nonneg _)
def veil (b:ℝ):Tilt p (CPlus p):=(tilt_hue_exists p b).choose
lemma sharp_phi_veil (b:ℝ) (j:ℤ):
  Tilt.sharp (Tilt.phi j (veil p b))=hue p ((p:ℝ)^j*b⁺):=
 (tilt_hue_exists p b).choose_spec ..
lemma sharp_veil (b:ℝ):Tilt.sharp (veil p b)=hue p b⁺ := by
 simpa using sharp_phi_veil p b 0
lemma norm_veil (b:ℝ) : ‖veil p b‖ = Real.exp (-b⁺):=by
 rw [← Tilt.norm_sharp,sharp_veil,norm_hue]
lemma veil_ne_zero (b:ℝ):veil p b≠0:=norm_pos_iff.mp (by rw [norm_veil]; positivity)
variable {A:Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
 [FontFrame p A]
lemma algebraMap_veil_dvd (b:ℝ) (x:Tilt p A):
  algebraMap _ _ (veil p b)∣x ↔ Deep b x:=by
 rw [Tilt.algebraMap_dvd,norm_veil,posPart_def,neg_sup,neg_zero,
  Real.exp_strictMono.monotone.map_min,Real.exp_zero,le_min_iff,and_iff_left (Tilt.norm_le_one x)]
 rfl
open Font
def shade (b:ℝ):Ink p:=teich (veil p b)
@[simp] lemma lead_shade (b:ℝ):lead (shade p b)=veil p b:=lead_teich _
lemma shade_ne_zero (b:ℝ):shade p b≠0:=
 fun h => veil_ne_zero p b (by rw [← lead_shade,h,map_zero])
lemma ghost_shade (b:ℝ) (j:ℤ):ghost j (shade p b)=hue p ((p:ℝ)^j*b⁺):=by
 rw [shade,ghost_teich,sharp_phi_veil]
lemma norm_ghost_shade (b:ℝ) (j:ℤ):
  ‖ghost j (shade p b)‖ = Real.exp (-((p:ℝ)^j*b⁺)):=by
 rw [ghost_shade,norm_hue]
lemma mul_posPart {a:ℝ} (ha:0≤a) (b:ℝ):
  a*b⁺ = (a*b)⁺ := by
 rw [posPart_def,posPart_def,mul_max_of_nonneg _ _ ha,mul_zero]
lemma phi_shade (j:ℤ) (b:ℝ):phi j (shade p b)=shade p ((p:ℝ)^j*b):=by
 apply ext_ghost; intro i
 rw [ghost_phi,ghost_shade,ghost_shade,zpow_add₀ (p_pos p).ne',mul_assoc,
  mul_posPart (pz_pos p _).le]
lemma shade_of_nonpos {b:ℝ} (hb:b≤0):shade p b=1:=by
 apply ext_ghost; intro i
 rw [ghost_shade,posPart_of_nonpos hb,mul_zero,hue_zero,map_one]
@[simp] lemma shade_zero:shade p 0=1:=shade_of_nonpos p le_rfl
@[simp] lemma shade_posPart (b:ℝ):shade p b⁺ = shade p b:=by
 apply ext_ghost; simp [ghost_shade]
lemma shade_add {a b:ℝ} (ha:0≤a) (hb:0≤b):
  shade p (a+b)=shade p a*shade p b:=by
 apply ext_ghost; intro i
 rw [map_mul,ghost_shade,ghost_shade,ghost_shade,
  posPart_of_nonneg (add_nonneg ha hb),posPart_of_nonneg ha,posPart_of_nonneg hb,
  mul_add,hue_add]
lemma shade_nat_mul (n:ℕ) (b:ℝ):
  shade p (n*b)=shade p b^n:=by
 apply ext_ghost; intro i
 rw [map_pow,ghost_shade,ghost_shade, ← mul_posPart (Nat.cast_nonneg _),
  mul_left_comm,hue_nat_mul]
lemma shade_dvd {a b:ℝ} (h:a≤b):shade p a∣shade p b:=by
 have hp:=sub_nonneg.mpr (show a⁺ ≤ b⁺ from max_le_max h le_rfl)
 exact ⟨shade p (b⁺-a⁺),by rw [← shade_posPart p a, ← shade_add p (posPart_nonneg a) hp, add_sub_cancel,shade_posPart]⟩

lemma digit_shade_smul (b:ℝ) (x:Font p A) (i:ℕ):
  (shade p b•x).digit i=veil p b•x.digit i:=
 digit_teich_smul _ _ _
variable {p}
variable {M N:Type*} [AddCommGroup M] [Module (Ink p) M]
 [AddCommGroup N] [Module (Ink p) N]
def shifter (p:Nat.Primes) (b:ℝ) {M:Type*} [AddCommGroup M] [Module (Ink p) M]:
  M →ₗ[Ink p] M:=DistribSMul.toLinearMap _ _ (shade p b)
@[simp] lemma shifter_apply (b:ℝ) (x:M):shifter p b x=shade p b•x:=rfl
variable {U V:Submodule (Ink p) M} {x:M} {a b:ℝ}
def slide (b:ℝ) (U:Submodule (Ink p) M):Submodule (Ink p) M:=
 U.map (shifter p b)
open scoped Pointwise
lemma slide_def:slide b U=shade p b•U:=rfl
lemma mem_slide:x∈slide b U ↔ ∃ y∈U,shade p b•y=x:=Iff.rfl
lemma mem_slide_top:x∈slide b (⊤:Submodule (Ink p) M) ↔ ∃ y,shade p b•y=x:=by
 simp [mem_slide]
lemma mem_slide_of_mem (b:ℝ) (hx:x∈U):shade p b•x∈slide b U:=⟨_,hx,rfl⟩
lemma slide_mono (b : ℝ) (h : U ≤ V) : slide b U ≤ slide b V :=
 Submodule.map_mono h
lemma slide_le_iff:
  slide b U≤V ↔ ∀ x∈U,shade p b•x∈V:=by
 rw [slide,Submodule.map_le_iff_le_comap]
 rfl
lemma slide_le:slide b U≤U:=slide_le_iff.mpr fun _ => U.smul_mem _
lemma slide_anti (h : a ≤ b) (U : Submodule (Ink p) M) : slide b U ≤ slide a U := by
 obtain ⟨c,hc⟩:=shade_dvd p h
 rw [slide_le_iff,hc]
 simp_rw [mul_smul]
 exact fun _ hx => mem_slide_of_mem _ (U.smul_mem _ hx)
@[simp] lemma slide_zero:slide 0 U=U:=by rw [slide_def,shade_zero,one_smul]
lemma slide_of_nonpos (hb:b≤0):slide b U=U:=by
 rw [slide_def,shade_of_nonpos _ hb,one_smul]
@[simp] lemma slide_posPart:slide b⁺ U=slide b U:=by
 rw [slide_def,slide_def,shade_posPart]
lemma slide_add (ha:0≤a) (hb:0≤b):
  slide (a+b) U=slide a (slide b U):=by
 simp only [slide_def,shade_add _ ha hb,mul_smul]
lemma slide_inf (h:IsSMulRegular M (shade p b)):
  slide b (U⊓V)=slide b U⊓slide b V:=
 Submodule.map_inf _ h
end Ink
section
namespace Ink
def panel (p:Nat.Primes) (k:ℕ) (b:ℝ):Ideal (Ink p):=
 Ideal.span {shade p b}⊔Ideal.span {(p:Ink p)^k}
def panelOn (p:Nat.Primes) (R:Type*) [CommRing R] [Algebra (Ink p) R]
  (k:ℕ) (b:ℝ):Ideal R:=Ideal.map (algebraMap (Ink p) R) (panel p k b)
variable {p:Nat.Primes} {k:ℕ} {b:ℝ}
@[simp] lemma panelOn_self:panelOn p (Ink p) k b=panel p k b:=by
 rw [panelOn,Algebra.algebraMap_self,Ideal.map_id]
variable {R:Type*} [CommRing R] [Algebra (Ink p) R]
lemma panelOn_eq:
  panelOn p R k b =
   Ideal.span {algebraMap _ _ (shade p b)}⊔Ideal.span {(p:R)^k}:=by
 simp [panelOn,panel,Ideal.map_sup,Ideal.map_span]
lemma mem_panelOn {x:R}:
  x∈panelOn p R k b ↔ ∃ y,(p:R)^k∣x-shade p b•y:=by
 rw [panelOn_eq,Submodule.mem_sup]
 simp only [Ideal.mem_span_singleton,Algebra.smul_def]
 constructor
 · rintro ⟨_,⟨y,rfl⟩,z,h,rfl⟩
   exact ⟨y,by rwa [add_sub_cancel_left]⟩
 · exact fun ⟨y,h⟩ => ⟨_,⟨y,rfl⟩,_,h,by abel⟩
lemma shade_smul_mem_panelOn (x:R):
  shade p b•x∈panelOn p R k b:=
 mem_panelOn.mpr ⟨x,by simp⟩
lemma pow_mem_panelOn:(p:R)^k∈panelOn p R k b:=
 mem_panelOn.mpr ⟨0,by simp⟩
lemma shade_mem_panel:shade p b∈panel p k b:=by
 simpa using shade_smul_mem_panelOn (k:=k) (p:=p) (b:=b) (1:Ink p)
end Ink
namespace Font
open Ink
variable {p:Nat.Primes} {A:Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
def Depth (k:ℕ) (b:ℝ) (x:Font p A):Prop := ∀ i<k,Deep b (x.digit i)
namespace Depth
variable {k k':ℕ} {a b:ℝ} {x y:Font p A}
lemma mono (hx:Depth k b x) (hk:k'≤k) (hab:a≤b):Depth k' a x:=
 fun _ hi => (hx _ (hi.trans_le hk)).mono hab
@[simp] lemma zero:Depth k b (0:Font p A):=by simp [Depth]
@[simp] lemma zero_count:Depth 0 b x:=by simp [Depth]
lemma nonpos (hb:b≤0):Depth k b x:=
 fun _ _ => (Deep.zero_iff.mpr (Tilt.norm_le_one _)).mono hb
@[simp] lemma zero_bound:Depth k 0 x:=nonpos le_rfl
@[simp] lemma posPart:Depth k b⁺ x ↔ Depth k b x:=by
 rcases le_total 0 b with h|h
 · rw [posPart_of_nonneg h]
 · simp [posPart_of_nonpos h,nonpos h]
lemma of_forall_lt (h : ∀ a<b,Depth k a x):Depth k b x:=
 fun _ hi => Deep.of_forall_lt fun _ ha => h _ ha _ hi
lemma of_pow_dvd (hx:(p:Font p A)^k∣x):Depth k b x:=by
 intro i hi
 rw [(pow_dvd ..).mp hx i hi]; simp
lemma iff_of_pow_dvd (h:(p:Font p A)^k∣x-y):
  Depth k b x ↔ Depth k b y:=
 forall₂_congr fun i hi => by rw [(pow_dvd_sub ..).mp h i hi]
lemma pow_dvd (h : ∀ b,Depth k b x):(p:Font p A)^k∣x:=
 (Font.pow_dvd ..).mpr fun i hi => Deep.eq_zero fun b => h b i hi
lemma one_count:Depth 1 b x ↔ Deep b (lead x):=by simp [Depth,lead_eq_digit]
lemma ghost (j:ℤ) (hb:(p:ℝ)^j*b≤Real.log p):
  Deep ((p:ℝ)^j*b) (ghost j x) ↔ Depth 1 b x:=by
 rw [one_count,deep_ghost _ _ hb]
lemma ghost_zero (hb:b≤Real.log p):
  Deep b (Font.ghost 0 x) ↔ Depth 1 b x:=by
 simpa using ghost (x:=x) 0 (b:=b) (by simpa)
lemma phi (j:ℤ):
  Depth k ((p:ℝ)^j*b) (phi j x) ↔ Depth k b x:=by
 simp [Depth,Tilt.deep_phi]
lemma p_mul:
  Depth (k+1) b ((p:Font p A)*x) ↔ Depth k b x:=by
 constructor
 · exact fun h i hi => by simpa using h (i+1) (by omega)
 · rintro h (_|i) hi
   · simp
   · simpa using h i (by omega)
variable [FontFrame p A]
@[simp] lemma algebraMap_iff {x:Ink p}:
  Depth k b (algebraMap _ (Font p A) x) ↔ Depth k b x:=by
 simp [Depth,digit_algebraMap,Deep,Tilt.norm_algebraMap_tilt]
lemma shift (ha:0≤a):
  Depth k (a+b) (shade p a•x) ↔ Depth k b x:=by
 simp only [Depth,Deep,digit_shade_smul,Tilt.norm_smul_tilt,norm_veil,
  posPart_of_nonneg ha,neg_add,Real.exp_add,mul_le_mul_iff_right₀ (Real.exp_pos _)]
lemma shade_smul (x:Font p A):Depth k b (shade p b•x):=by
 rcases le_total b 0 with h|h
 · exact nonpos h
 · simpa using (shift (x:=x) h).mpr (zero_bound (k:=k))
private lemma exists_lift (b:ℝ) (x:Font p A):
  ∃ y:Font p A, ∀ i,Deep b (x.digit i) → x.digit i=(shade p b•y).digit i:=by
 classical
 have aux (i) (h:Deep b (x.digit i)):=
  (algebraMap_veil_dvd p b (x.digit i)).mpr h
 unfold Dvd.dvd at aux
 choose! f hf using aux
 exact ⟨ofDigits f,fun i hi => by
  rw [digit_shade_smul,digit_ofDigits,Algebra.smul_def]
  exact hf _ hi⟩
lemma all_count:(∀ k,Depth k b x) ↔ ∃ y,shade p b•y=x:=by
 constructor
 · intro h
   obtain ⟨y,hy⟩:=exists_lift b x
   exact ⟨y,Font.ext (fun i => (hy i (h (i+1) i (by omega))).symm)⟩
 · rintro ⟨y,rfl⟩ k; exact shade_smul _
lemma iff_exists:
  Depth k b x ↔ ∃ y,(p:Font p A)^k∣x-shade p b•y:=by
 constructor
 · intro h
   obtain ⟨y,hy⟩:=exists_lift b x
   exact ⟨y,(pow_dvd_sub ..).mpr fun i hi => hy i (h i hi)⟩
 · rintro ⟨y,h⟩; exact (iff_of_pow_dvd h).mpr (shade_smul _)
lemma iff_panel:Depth k b x ↔ x∈panelOn p _ k b:=by rw [iff_exists,mem_panelOn]
lemma add (hx:Depth k b x) (hy:Depth k b y):Depth k b (x+y):=
 iff_panel.mpr (add_mem (iff_panel.mp hx) (iff_panel.mp hy))
lemma sub (hx:Depth k b x) (hy:Depth k b y):Depth k b (x-y):=
 iff_panel.mpr (sub_mem (iff_panel.mp hx) (iff_panel.mp hy))
lemma neg (hx:Depth k b x):Depth k b (-x):=
 iff_panel.mpr (neg_mem (iff_panel.mp hx))
lemma iff_of_sub (h:Depth k b (x-y)):Depth k b x ↔ Depth k b y:=
 ⟨fun hx => by simpa using hx.sub h,fun hy => by simpa using h.add hy⟩
lemma sum {ι:Type*} {s:Finset ι} {f:ι → Font p A} (h : ∀ i∈s,Depth k b (f i)):
  Depth k b (∑ i∈s,f i):=iff_panel.mpr (sum_mem fun i hi => iff_panel.mp (h i hi))
lemma mul_left (hy:Depth k b y) (x:Font p A):Depth k b (x*y):=
 iff_panel.mpr (Ideal.mul_mem_left _ x (iff_panel.mp hy))
lemma mul_right (hx:Depth k b x) (y:Font p A):Depth k b (x*y):=by
 rw [mul_comm]; exact hx.mul_left _
lemma smul (hx:Depth k b x) (y:Ink p):Depth k b (y•x):=by
 rw [Algebra.smul_def]; exact hx.mul_left _
lemma map {B:Type*} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B]
  [FontFrame p B] (hx:Depth k b x) (f:Font p A →ₗ[Ink p] Font p B):
  Depth k b (f x):=by
 obtain ⟨y,z,h⟩:=iff_exists.mp hx
 refine iff_exists.mpr ⟨f y,f z, ?_⟩
 rw [← map_smul, ← map_sub,h, ← map_natCast (algebraMap (Ink p) (Font p A)),
  ← map_pow, ← Algebra.smul_def,map_smul,Algebra.smul_def,map_pow,map_natCast]
end Depth
end Font
namespace Ink
open Font
variable {p:Nat.Primes} {k l:ℕ} {a b:ℝ} {x:Ink p}
lemma mem_panel:x∈panel p k b ↔ Depth k b x:=by
 rw [Depth.iff_panel,panelOn_self]
lemma panel_mono (hk:k≤l) (h:a≤b):panel p l b≤panel p k a:=
 fun _ hx => mem_panel.mpr ((mem_panel.mp hx).mono hk h)
@[simp] lemma panel_posPart:panel p k b⁺ = panel p k b:=by
 ext; simp [mem_panel]
@[simp] lemma panel_zero:panel p k 0=⊤:=by ext; simp [mem_panel]
@[simp] lemma panel_zero_count:panel p 0 b=⊤:=by ext; simp [mem_panel]
lemma panel_nonpos (hb:b≤0):panel p k b=⊤:=by
 rw [← panel_posPart,posPart_of_nonpos hb,panel_zero]
lemma p_mul_mem_panel_iff:
  (p:Ink p)*x∈panel p (k+1) b ↔ x∈panel p k b:=by
 rw [mem_panel,mem_panel]; exact Depth.p_mul
end Ink
namespace Font
open Ink
variable (p:Nat.Primes) (A:Type*) [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A]
 [FontFrame p A]
def blur (k:ℕ):Ideal (Font p A) :=
 { carrier:={x | ∃ b>0,Depth k b x}
 , zero_mem':=⟨1,zero_lt_one,Depth.zero⟩
 , add_mem':=fun ⟨a,ha,hx⟩ ⟨b,hb,hy⟩ =>
    ⟨min a b,lt_min ha hb,(hx.mono le_rfl (min_le_left ..)).add
     (hy.mono le_rfl (min_le_right ..))⟩
 , smul_mem':=fun _ _ ⟨a,ha,hx⟩ => ⟨a,ha,hx.mul_left _⟩ }
def thick:Ideal (Font p A) := ⨅ k,blur p A k
variable {p A} {k:ℕ} {x:Font p A}
lemma mem_blur:x∈blur p A k ↔ ∃ b>0,Depth k b x:=Iff.rfl
lemma mem_thick:x∈thick p A ↔ ∀ k,x∈blur p A k:=by
 simp [thick,Submodule.mem_iInf]
lemma thick_le_blur:thick p A≤blur p A k:=iInf_le _ k
lemma shade_smul_mem_thick {b:ℝ} (hb:0<b) (x:Font p A):
  shade p b•x∈thick p A:=
 mem_thick.mpr fun _ => mem_blur.mpr ⟨b,hb,Depth.shade_smul _⟩
lemma blur_anti {l:ℕ} (h:k≤l):blur p A l≤blur p A k:=by
 rintro x ⟨b,hb,hx⟩
 exact ⟨b,hb,hx.mono h le_rfl⟩
lemma blur_eq:blur p A k=thick p A⊔Ideal.span {(p:Font p A)^k}:=by
 apply le_antisymm
 · rintro x ⟨b,hb,hx⟩
   obtain ⟨y,hy⟩:=Depth.iff_exists.mp hx
   exact Submodule.mem_sup.mpr
    ⟨_,shade_smul_mem_thick hb y,_,Ideal.mem_span_singleton.mpr hy,by abel⟩
 · exact sup_le thick_le_blur fun x hx => mem_blur.mpr ⟨1,zero_lt_one,
    Depth.of_pow_dvd (Ideal.mem_span_singleton.mp hx)⟩
@[simp] lemma blur_zero:blur p A 0=⊤:=by simp [blur_eq]
lemma p_mul_mem_blur:
  (p:Font p A)*x∈blur p A (k+1) ↔ x∈blur p A k:=by
 simp [mem_blur,Depth.p_mul]
lemma p_mul_mem_thick:
  (p:Font p A)*x∈thick p A ↔ x∈thick p A:=
 ⟨fun h => mem_thick.mpr fun _ => p_mul_mem_blur.mp (thick_le_blur h),
  fun h => Ideal.mul_mem_left _ _ h⟩
lemma phi_mem_blur (j:ℤ):phi j x∈blur p A k ↔ x∈blur p A k:=by
 have H {j} {x:Font p A}:x∈blur p A k → phi j x∈blur p A k:=by
  rintro ⟨b,hb,hx⟩
  exact ⟨_,mul_pos (pz_pos ..) hb,(Depth.phi _).mpr hx⟩
 exact ⟨fun h => by simpa [← phi_add] using H (j := -j) h,H⟩
lemma phi_mem_thick (j:ℤ):phi j x∈thick p A ↔ x∈thick p A:=by
 simp [mem_thick,phi_mem_blur]
lemma map_mem_blur {B:Type*} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B]
  [FontFrame p B] (f:Font p A →ₗ[Ink p] Font p B) (hx:x∈blur p A k):
  f x∈blur p B k:=by
 obtain ⟨b,hb,h⟩:=hx
 exact ⟨b,hb,h.map f⟩
lemma map_mem_thick {B:Type*} [NormedCommRing B] [WNice B] [NormedAlgebra (CPlus p) B]
  [FontFrame p B] (f:Font p A →ₗ[Ink p] Font p B) (hx:x∈thick p A):
  f x∈thick p B:=
 mem_thick.mpr fun _ => map_mem_blur _ (thick_le_blur hx)
end Font
end
end CurveBSD.BSD.H
section
open Filter
namespace CurveBSD.BSD.H
namespace Ink
open Font
open scoped ENNReal
variable {p:Nat.Primes}
 {M:Type*} [AddCommGroup M] [Module (Ink p) M]
 {N:Type*} [AddCommGroup N] [Module (Ink p) N]
inductive Worth (U:Submodule (Ink p) M):Submodule (Ink p) M → ℝ≥0∞ → Prop
| nil (V):Worth U V 0
| pay {V t} {a:ℝ} (ha:0<a) {x:M} (hx:x∈U)
   (ann : ∀ r:Ink p,r•x∈V → Depth 1 a r)
   (tail:Worth U (V⊔Ink p ∙ x) t):Worth U V (ENNReal.ofReal a+t)
def col (U V:Submodule (Ink p) M):ℝ≥0∞ :=
 ⨆ t, ⨆ _:Worth U V t,t
variable {U V U' V' W:Submodule (Ink p) M} {t s:ℝ≥0∞}
lemma Worth.le_col (h:Worth U V t):t≤col U V:=
 le_iSup₂ (f:=fun t (_:Worth U V t) => t) t h
lemma col_le (h : ∀ t, Worth U V t → t ≤ s) : col U V ≤ s :=
 iSup₂_le h
lemma Worth.transfer (h:Worth U V t)
  {A B:Submodule (Ink p) N}
  (R:M → N → Prop)
  (sub : ∀ {x y x' y'},R x y → R x' y' → R (x-x') (y-y'))
  (smul : ∀ (r:Ink p) {x y},R x y → R (r•x) (r•y))
  (total : ∀ x∈U, ∃ y∈A,R x y)
  (incl : ∀ {x y},R x y → x∈U → y∈B → x∈V):
  Worth A B t:=by
 induction h generalizing B with
 | nil => exact .nil _
 | @pay V t a ha x hx ann _ ih =>
   obtain ⟨y,hy,hxy⟩:=total x hx
   refine .pay ha hy
    (fun r h => ann r (incl (smul r hxy) (U.smul_mem _ hx) h)) (ih ?_)
   intro x' y' hr hx' hy'
   rw [Submodule.mem_sup] at hy' ⊢
   obtain ⟨z,hz,w,hw,rfl⟩:=hy'
   obtain ⟨r,rfl⟩:=Submodule.mem_span_singleton.mp hw
   exact ⟨_,incl (sub hr (smul r hxy)) (U.sub_mem hx' (U.smul_mem _ hx)) (by simpa),
    _,Submodule.mem_span_singleton.mpr ⟨r,rfl⟩,by abel⟩
lemma Worth.weaken (h:Worth U V t) (hU:U≤U') (hV:V'⊓U≤V):
  Worth U' V' t:=
 h.transfer Eq (by simp +contextual) (by simp +contextual)
  (fun x hx => ⟨x,hU hx,rfl⟩)
  (by rintro x _ rfl hx hv; exact hV ⟨hv,hx⟩)
lemma Worth.mono (h:Worth U V t) (hU:U≤U') (hV:V'≤V):
  Worth U' V' t:=
 h.weaken hU (inf_le_left.trans hV)
lemma col_mono (hU:U≤U') (hV:V'≤V):
  col U V≤col U' V':=
 col_le fun _ h => (h.mono hU hV).le_col
lemma col_inf_of_le (hU:U≤W):
  col U (V⊓W)=col U V:=
 le_antisymm (col_le fun _ h => (h.weaken le_rfl (inf_le_inf_left _ hU)).le_col)
  (col_mono le_rfl inf_le_left)
@[simp] lemma col_inf_right (U V:Submodule (Ink p) M):
  col U (V⊓U)=col U V:=col_inf_of_le le_rfl
@[simp] lemma col_inf_left (U V:Submodule (Ink p) M):
  col U (U⊓V)=col U V:=by rw [inf_comm,col_inf_right]
lemma col_sup_of_le (hW:W≤V):
  col (U⊔W) V=col U V:=by
 refine le_antisymm (col_le fun _ h => Worth.le_col (h.transfer
  (fun x y => x-y∈V) ?_ ?_ ?_ ?_)) (col_mono le_sup_left le_rfl)
 · intro _ _ _ _ h h'; rw [sub_sub_sub_comm]; exact V.sub_mem h h'
 · intro _ _ _ h; rw [← smul_sub]; exact V.smul_mem _ h
 · intro x hx; obtain ⟨u,hu,w,hw,rfl⟩:=Submodule.mem_sup.mp hx
   exact ⟨u,hu,by simpa using hW hw⟩
 · intro x y h _ hy; simpa using V.add_mem h hy
@[simp] lemma col_sup_right (U V:Submodule (Ink p) M):
  col (U⊔V) V=col U V:=col_sup_of_le le_rfl
@[simp] lemma col_sup_left (U V:Submodule (Ink p) M):
  col (V⊔U) V=col U V:=by rw [sup_comm,col_sup_right]
lemma col_map (f:M →ₗ[Ink p] N) (U:Submodule (Ink p) M) (V:Submodule (Ink p) N):
  col (U.map f) V=col U (V.comap f):=by
 apply le_antisymm
 · exact col_le fun _ h => Worth.le_col (h.transfer (fun y x => f x=y)
    (by simp +contextual) (by simp +contextual)
    (fun _ hy => hy) (by rintro _ x rfl _ h; exact h))
 · exact col_le fun _ h => Worth.le_col (h.transfer (fun x y => f x=y)
    (by simp +contextual) (by simp +contextual)
    (fun x hx => ⟨f x,⟨x,hx,rfl⟩,rfl⟩) (by rintro x _ rfl _ h; exact h))
lemma col_zero (h:U≤V):col U V=0:=by
 apply le_antisymm (col_le ?_) bot_le
 intro t ht
 cases ht with
 | nil => exact le_rfl
 | @pay _ t a ha x hx ann =>
   have:=ann 1 (by simpa using h hx)
   rw [Depth.one_count,map_one,Deep.one_iff] at this
   exact False.elim (ha.not_ge this)
@[simp] lemma col_self:col U U=0:=col_zero le_rfl
@[simp] lemma col_bot:col ⊥ V=0:=col_zero bot_le
@[simp] lemma col_top:col U ⊤=0:=col_zero le_top
private lemma add_col_le (h : ∀ t', Worth U V t' → t + t' ≤ s) :
  t + col U V ≤ s := by
 have:Nonempty (Subtype (Worth U V)):=⟨⟨0,.nil _⟩⟩
 rw [col,iSup_subtype',ENNReal.add_iSup]
 exact iSup_le fun x => h _ x.2
lemma col_pay {x:M} {a:ℝ} (hx:x∈U)
  (ann : ∀ r:Ink p,r•x∈V → Depth 1 a r):
  ENNReal.ofReal a+col U (V⊔Ink p ∙ x)≤col U V:=by
 rcases le_or_gt a 0 with h|h
 · rw [ENNReal.ofReal_of_nonpos h,zero_add]
   exact col_mono le_rfl le_sup_left
 · exact add_col_le fun _ ht => (Worth.pay h hx ann ht).le_col
lemma le_col_of_ann {x:M} {a:ℝ} (hx:x∈U)
  (ann : ∀ r:Ink p,r•x∈V → Depth 1 a r):
  ENNReal.ofReal a≤col U V:=
 le_self_add.trans (col_pay hx ann)
private lemma col_superadd (hV:V≤W) (hW:W≤U):
  col U W+col W V≤col U V:=by
 apply add_col_le
 intro _ h
 induction h with
 | nil => rw [add_zero]; exact col_mono le_rfl hV
 | @pay V t a ha x hx ann _ ih =>
   rw [add_left_comm]
   apply le_trans _ (col_pay (hW hx) ann)
   gcongr
   exact ih (sup_le hV ((Submodule.span_singleton_le_iff_mem ..).mpr hx))
private lemma splitBound {a:ℝ} (ha:0≤a) {x y x' y':ℝ≥0∞}
  (hx:x≤x') (hy:y≤y')
  (h : ∀ b,ENNReal.ofReal b+x≤x'∨ENNReal.ofReal (a-b)+y≤y'):
  ENNReal.ofReal a+(x+y)≤x'+y':=by
 have hoc:=ENNReal.continuous_ofReal
 obtain ⟨b,⟨hb,hba⟩,h1,h2⟩:=isPreconnected_closed_iff.mp
  (isPreconnected_Icc (a:=0) (b:=a))
  {b | ENNReal.ofReal b+x≤x'} {b | ENNReal.ofReal (a-b)+y≤y'}
  (isClosed_le (by fun_prop) continuous_const)
  (isClosed_le (by fun_prop) continuous_const)
  (fun b _ => h b) ⟨0,⟨le_rfl,ha⟩,by simpa⟩ ⟨a,⟨ha,le_rfl⟩,by simpa⟩
 rw [← add_sub_cancel b a,ENNReal.ofReal_add hb (sub_nonneg.mpr hba),add_add_add_comm]
 exact add_le_add h1 h2
lemma col_triangle (U W V:Submodule (Ink p) M):
  col U V≤col U W+col W V:=by
 apply col_le
 intro t h
 induction h generalizing W with
 | nil => exact bot_le
 | @pay V t a ha x hx ann _ ih =>
   replace ih:=ih (W⊔Ink p ∙ x)
   rw [col_sup_of_le le_sup_right] at ih
   apply le_trans (add_le_add_right ih _)
   apply splitBound ha.le (col_mono le_rfl le_sup_left) (col_mono le_rfl le_sup_left)
   intro b
   by_cases hh : ∀ r:Ink p,r•x∈W → Depth 1 b r
   · exact Or.inl (col_pay hx hh)
   right
   push Not at hh
   obtain ⟨r,hr,hn⟩:=hh
   refine le_trans ?_ (col_pay (a:=a-b) hr ?_)
   · gcongr
     apply col_mono le_rfl
     exact sup_le_sup_left ((Submodule.span_singleton_le_iff_mem ..).mpr
      (Submodule.mem_span_singleton.mpr ⟨r,rfl⟩)) _
   intro s hs
   rw [← mul_smul] at hs
   have hd:=ann _ hs
   simp only [Depth.one_count,Deep,map_mul,norm_mul,not_le] at hn hd ⊢
   apply le_of_mul_le_mul_right _ (Real.exp_pos (-b))
   rw [← Real.exp_add,show -(a-b) + -b = -a by ring]
   exact le_trans (mul_le_mul_of_nonneg_left hn.le (norm_nonneg _)) hd
lemma col_add (hV:V≤W) (hW:W≤U):
  col U W+col W V=col U V:=
 le_antisymm (col_superadd hV hW) (col_triangle ..)
open Filter Topology in
private lemma panel_upper {V:Submodule (Ink p) (Ink p)}
  (h:Worth ⊤ V t) {b:ℝ} (hV:panel p 1 b≤V):
  t≤ENNReal.ofReal b:=by
 induction h generalizing b with
 | nil => exact bot_le
 | @pay V t a ha x hx ann _ ih =>
   have hx:Real.exp (-(b-a)) ≤ ‖lead x‖ := by
    have hc:Continuous fun z => Real.exp (-(b-z)):=by fun_prop
    apply le_of_tendsto (x:=𝓝[<] a)
     ((hc.tendsto a).mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
     with z (hz:z<a) (hz0:0<z)
    by_contra! hlo
    have hd:=ann (shade p z) (hV (mem_panel.mpr (by
     rw [show b=z+(b-z) by ring,Depth.shift hz0.le,Depth.one_count]; exact hlo.le)))
    rw [Depth.one_count,Deep,lead_shade,norm_veil,posPart_of_nonneg hz0.le,
     Real.exp_le_exp,neg_le_neg_iff] at hd
    exact hz.not_ge hd
   have hba:=hx.trans (Tilt.norm_le_one _)
   rw [Real.exp_le_one_iff,neg_nonpos] at hba
   rw [show b=a+(b-a) by ring,ENNReal.ofReal_add ha.le hba]
   apply add_le_add_right (ih _) _
   intro y hy
   rw [mem_panel,Depth.one_count,Deep] at hy
   obtain ⟨r,hr⟩:=(Tilt.dvd_iff ..).mpr (hy.trans hx)
   obtain ⟨r,rfl⟩:=lead_surjective r
   refine Submodule.mem_sup.mpr
    ⟨y-r*x,hV ?_,_,Submodule.mem_span_singleton.mpr ⟨r,rfl⟩,by simp⟩
   rw [mem_panel,Depth.one_count,map_sub,map_mul,hr,mul_comm,sub_self]
   simp
lemma col_panel_one (p:Nat.Primes) (b:ℝ):
  col ⊤ (panel p 1 b)=ENNReal.ofReal b:=
 le_antisymm (col_le fun _ h => panel_upper h le_rfl)
  (le_col_of_ann (x:=1) trivial fun _ h => mem_panel.mp (by simpa using h))
lemma col_inf_add (U W V:Submodule (Ink p) M):
  col U W+col (U⊓W) V=col U (W⊓V):=by
 have:=col_add (V:=(W⊓V)⊓U) (W:=U⊓W) (U:=U)
  (le_inf inf_le_right (inf_le_left.trans inf_le_left)) inf_le_left
 rw [col_inf_left,col_inf_right (U:=U),show (W⊓V)⊓U=(U⊓W)⊓V by ac_rfl,
  col_inf_left] at this
 exact this
lemma col_sup_add (U W V:Submodule (Ink p) M):
  col U (W⊔V)+col W V=col (U⊔W) V:=by
 have:=col_add (U:=(U⊔W)⊔V) (W:=W⊔V) (V:=V)
  le_sup_right (sup_le (le_sup_right.trans le_sup_left) le_sup_right)
 rw [col_sup_right (U:=U⊔W),col_sup_right (U:=W),sup_assoc,col_sup_right] at this
 exact this
private lemma killed_one {b:ℝ} (h:col U V<ENNReal.ofReal b)
  {x:M} (hx:x∈U) (hk:(p:Ink p)•x∈V):
  shade p b•x∈V:=by
 by_contra hnx
 refine h.not_ge (le_col_of_ann hx ?_)
 intro r hr
 rw [Depth.one_count,Deep]
 by_contra! hh
 have hb:=ENNReal.ofReal_pos.mp (bot_le.trans_lt h)
 obtain ⟨s,hs⟩:lead r∣lead (shade p b):=by
  rw [Tilt.dvd_iff,lead_shade,norm_veil,posPart_of_nonneg hb.le]
  exact hh.le
 obtain ⟨s,rfl⟩:=lead_surjective s
 obtain ⟨t,ht⟩:(p:Ink p)∣shade p b-s*r:=by
  rw [← lead_zero,map_sub,hs,map_mul,mul_comm,sub_self]
 apply hnx
 rw [sub_eq_iff_eq_add.mp ht,add_smul,mul_comm _ t,mul_smul,mul_smul]
 exact V.add_mem (V.smul_mem _ hk) (V.smul_mem _ hr)
lemma shade_mem_of_col_lt {b:ℝ} (h:col U V<ENNReal.ofReal b)
  {x:M} (hx:x∈U) {k:ℕ} (hk:(p:Ink p)^k•x∈V):
  shade p b•x∈V:=by
 induction k generalizing b V with
 | zero => exact V.smul_mem _ (by simpa using hk)
 | succ k ih =>
   let W:=V.comap (LinearMap.lsmul _ _ (p:Ink p))
   have hW:V≤W:=fun _ hh => V.smul_mem _ hh
   rw [← inf_eq_right.mpr hW, ← col_inf_add] at h
   have hn:=(h.trans ENNReal.ofReal_lt_top).ne
   obtain ⟨h1,h2⟩:=ENNReal.add_ne_top.mp hn
   rw [ENNReal.lt_ofReal_iff_toReal_lt hn,ENNReal.toReal_add h1 h2, ← lt_sub_iff_add_lt] at h
   obtain ⟨c,hc,hbc⟩:=exists_between h
   rw [lt_sub_comm] at hbc
   rw [← sub_add_cancel b c,shade_add _ (ENNReal.toReal_nonneg.trans hbc.le)
    (ENNReal.toReal_nonneg.trans hc.le),mul_smul]
   rw [pow_succ',mul_smul] at hk
   have hy:shade p c•x∈W:=ih ((ENNReal.lt_ofReal_iff_toReal_lt h1).mpr hc) hk
   exact killed_one ((ENNReal.lt_ofReal_iff_toReal_lt h2).mpr hbc) ⟨U.smul_mem _ hx,hy⟩ hy
end Ink
end CurveBSD.BSD.H
end
namespace CurveBSD.BSD.H.Ink
section
open Font
open scoped ENNReal
variable {p:Nat.Primes}
 {M:Type*} [AddCommGroup M] [Module (Ink p) M]
 {N:Type*} [AddCommGroup N] [Module (Ink p) N]
variable {U V W:Submodule (Ink p) M}
 {ι:Type*}
section Map
variable (f:M →ₗ[Ink p] N)
lemma col_comap_le (U V:Submodule (Ink p) N):
  col (U.comap f) (V.comap f)≤col U V:=by
 rw [← col_map,Submodule.map_comap_eq]
 exact col_mono inf_le_right le_rfl
lemma col_range (V:Submodule (Ink p) N):
  col f.range V=col ⊤ (V.comap f):=by
 rw [LinearMap.range_eq_map,col_map]
lemma col_top_comap_le (V:Submodule (Ink p) N):
  col ⊤ (V.comap f)≤col ⊤ V:=by
 rw [← col_range]; exact col_mono le_top le_rfl
variable {f}
lemma col_map_inj (hf:Function.Injective f) (U V:Submodule (Ink p) M):
  col (U.map f) (V.map f)=col U V:=by
 rw [col_map,Submodule.comap_map_eq,LinearMap.ker_eq_bot.mpr hf,sup_bot_eq]
lemma col_comap_surj (hf:Function.Surjective f) (U V:Submodule (Ink p) N):
  col (U.comap f) (V.comap f)=col U V:=by
 rw [← col_map,Submodule.map_comap_eq,LinearMap.range_eq_top.mpr hf,top_inf_eq]
lemma col_top_comap_surj (hf:Function.Surjective f) (V:Submodule (Ink p) N):
  col ⊤ (V.comap f)=col ⊤ V:=by
 rw [← col_range,LinearMap.range_eq_top.mpr hf]
lemma col_top_comap_equiv (e:M ≃ₗ[Ink p] N) (V:Submodule (Ink p) N):
  col ⊤ (V.comap (e:M →ₗ[Ink p] N))=col ⊤ V:=
 col_top_comap_surj (f:=(e:M →ₗ[Ink p] N)) e.surjective _
lemma col_top_exact (f:M →ₗ[Ink p] N) (V:Submodule (Ink p) N):
  col ⊤ (f.range⊔V)+col ⊤ (V.comap f)=col ⊤ V:=by
 rw [← col_range,col_sup_add,top_sup_eq]
end Map
lemma col_top_add (h:V≤W):col ⊤ W+col W V=col ⊤ V:=
 col_add h le_top
lemma col_top_inf (V W:Submodule (Ink p) M):
  col ⊤ (V⊓W)=col ⊤ V+col V W:=by rw [← col_inf_add,top_inf_eq]
lemma col_inf_le (U V W:Submodule (Ink p) M):
  col U (V⊓W)≤col U V+col U W:=by
 rw [← col_inf_add]
 exact add_le_add_right (col_mono inf_le_left le_rfl) _
lemma col_iInf_finset_le (U:Submodule (Ink p) M) (V:ι → Submodule (Ink p) M)
  (s:Finset ι):
  col U (⨅ i∈s,V i) ≤ ∑ i∈s,col U (V i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s hi ih =>
   rw [Finset.sum_insert hi,Finset.iInf_insert]
   exact (col_inf_le ..).trans (add_le_add_right ih _)
lemma col_iInf_le [Fintype ι] (U:Submodule (Ink p) M) (V:ι → Submodule (Ink p) M):
  col U (⨅ i,V i) ≤ ∑ i,col U (V i):=by
 simpa using col_iInf_finset_le U V Finset.univ
lemma col_prod (UM VM:Submodule (Ink p) M) (UN VN:Submodule (Ink p) N):
  col (UM.prod UN) (VM.prod VN)=col UM VM+col UN VN:=by
 let f:=LinearMap.fst (Ink p) M N
 let g:=LinearMap.snd (Ink p) M N
 have hf:(UM.prod UN).map f=UM:=
  le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx.1)
   (fun y hy => ⟨(y,0),⟨hy,zero_mem _⟩,rfl⟩)
 have hg:((UM.prod UN)⊓VM.comap f).map g=UN:=
  le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact hx.1.2)
   (fun y hy => ⟨(0,y),⟨⟨zero_mem _,hy⟩,VM.zero_mem⟩,rfl⟩)
 have h:VM.prod VN=VM.comap f⊓VN.comap g:=by ext; rfl
 rw [h, ← col_inf_add, ← col_map, ← col_map,hf,hg]
lemma col_top_prod (VM:Submodule (Ink p) M) (VN:Submodule (Ink p) N):
  col ⊤ (VM.prod VN)=col ⊤ VM+col ⊤ VN:=by
 simpa using col_prod ⊤ VM ⊤ VN
section Pi
variable {E:ι → Type*} [∀ i,AddCommGroup (E i)] [∀ i,Module (Ink p) (E i)]
lemma col_pi_finset (U V : ∀ i,Submodule (Ink p) (E i)) (s:Finset ι):
  col (Submodule.pi Set.univ U) (Submodule.pi (↑s) V) = ∑ i∈s,col (U i) (V i):=by
 classical
 induction s using Finset.induction_on with
 | empty => simp
 | insert i s hi ih =>
   let f:(∀ i,E i) →ₗ[Ink p] E i:=LinearMap.proj i
   have hf:((Submodule.pi Set.univ U)⊓Submodule.pi (↑s) V).map f=U i:=by
    refine le_antisymm (by
     rintro _ ⟨x,hx,rfl⟩; exact (Submodule.mem_pi.mp hx.1) i trivial) ?_
    intro y hy
    refine ⟨Pi.single i y,⟨Submodule.mem_pi.mpr ?_,Submodule.mem_pi.mpr ?_⟩,
     by simp [f]⟩
    · intro j _
      obtain rfl|hn:=eq_or_ne j i
      · simpa
      · simp [hn]
    · intro j hj
      have:j≠i:=by rintro rfl; exact hi hj
      simp [this]
   have h:Submodule.pi ↑(insert i s) V =
     Submodule.pi (↑s) V⊓(V i).comap f:=by
    ext; simp [Submodule.mem_pi,f,and_comm]
   rw [Finset.sum_insert hi,h, ← col_inf_add,ih, ← col_map,hf,add_comm]
lemma col_pi [Fintype ι] (U V : ∀ i,Submodule (Ink p) (E i)):
  col (Submodule.pi Set.univ U) (Submodule.pi Set.univ V) = ∑ i,col (U i) (V i):=by
 simpa using col_pi_finset U V Finset.univ
lemma col_top_pi [Fintype ι] (V : ∀ i,Submodule (Ink p) (E i)):
  col ⊤ (Submodule.pi Set.univ V) = ∑ i,col ⊤ (V i):=by
 simpa using col_pi (fun _ => ⊤) V
end Pi
lemma col_slide {b:ℝ} (h:IsSMulRegular M (shade p b))
  (U V:Submodule (Ink p) M):
  col (slide b U) (slide b V)=col U V:=by
 unfold slide
 exact col_map_inj (by exact h) _ _
lemma col_top_slide {b:ℝ} (h:IsSMulRegular M (shade p b))
  (V:Submodule (Ink p) M):
  col ⊤ (slide b V)=col ⊤ (slide b (⊤:Submodule (Ink p) M))+col ⊤ V:=by
 rw [← col_slide h ⊤ V,col_top_add (slide_mono _ le_top)]
section Pair
variable {R:Type*} [CommRing R]
variable (p) [Algebra (Ink p) R]
def pair (a b:R):Submodule (Ink p) R:=
 (Ideal.span {a}⊔Ideal.span {b}:Ideal R).restrictScalars (Ink p)
lemma pair_comm (a b:R):pair p a b=pair p b a:=by
 unfold pair; rw [sup_comm]
@[simp] lemma pair_one (b:R):pair p 1 b=⊤:=by simp [pair]
variable {p} {a b c x:R}
lemma mem_pair:x∈pair p a b ↔ ∃ y,b∣x-a*y:=by
 rw [pair,Submodule.restrictScalars_mem,Submodule.mem_sup]
 simp only [Ideal.mem_span_singleton]
 constructor
 · rintro ⟨_,⟨y,rfl⟩,z,h,rfl⟩
   exact ⟨y,by simpa⟩
 · exact fun ⟨y,h⟩ => ⟨_,⟨y,rfl⟩,_,h,by abel⟩
lemma pair_le {a' b':R} (ha:a∈pair p a' b') (hb:b∈pair p a' b'):
  pair p a b≤pair p a' b':=
 Submodule.restrictScalars_mono _ (sup_le
  ((Ideal.span_singleton_le_iff_mem ..).mpr ha)
  ((Ideal.span_singleton_le_iff_mem ..).mpr hb))
lemma left_mem_pair (h:a∣x):x∈pair p a b:=by
 obtain ⟨y,rfl⟩:=h; exact mem_pair.mpr ⟨y,by simp⟩
lemma right_mem_pair (h:b∣x):x∈pair p a b:=by
 rw [pair_comm]; exact left_mem_pair h
lemma pair_mul (hx:x∈pair p a b) (y:R):y*x∈pair p a b:=
 show _∈(Ideal.span {a}⊔Ideal.span {b}:Ideal R) from Ideal.mul_mem_left _ _ hx
lemma mul_mem_pair_iff (h : ∀ x,c∣a*x → c∣x):
  a*x∈pair p (a*b) c ↔ x∈pair p b c:=by
 simp only [mem_pair,mul_assoc, ← mul_sub]
 exact exists_congr fun _ => ⟨h _,fun h' => dvd_mul_of_dvd_right h' _⟩
variable (p)
lemma col_pair_mul (a b c:R) (h : ∀ x,c∣a*x → c∣x):
  col ⊤ (pair p (a*b) c)=col ⊤ (pair p a c)+col ⊤ (pair p b c):=by
 let f:=LinearMap.mulLeft (Ink p) a
 have hf:f.range⊔pair p (a*b) c=pair p a c:=by
  apply le_antisymm
  · exact sup_le (by rintro _ ⟨x,rfl⟩; exact left_mem_pair ⟨x,rfl⟩)
     (pair_le (left_mem_pair (dvd_mul_right ..)) (right_mem_pair dvd_rfl))
  · intro x hx
    obtain ⟨y,hy⟩:=mem_pair.mp hx
    exact Submodule.mem_sup.mpr ⟨a*y,⟨y,rfl⟩,_,right_mem_pair hy,by abel⟩
 have hk:(pair p (a*b) c).comap f=pair p b c:=
  Submodule.ext fun _ => mul_mem_pair_iff h
 rw [← col_top_exact f,hf,hk]
lemma col_pair_pow (a b:R) (h : ∀ x,b∣a*x → b∣x) (k:ℕ):
  col ⊤ (pair p (a^k) b)=k*col ⊤ (pair p a b):=by
 induction k with
 | zero => simp
 | succ k ih =>
   rw [pow_succ',col_pair_mul p _ _ _ h,ih,Nat.cast_succ,add_mul,one_mul,add_comm]
end Pair
lemma panel_pair (p:Nat.Primes) (k:ℕ) (b:ℝ):
  panel p k b=pair p ((p:Ink p)^k) (shade p b):=by
 rw [pair_comm]; rfl
lemma shade_dvd_iff (b:ℝ) (x:Ink p):
  shade p b∣x ↔ ∀ k,Depth k b x:=by
 rw [Depth.all_count]
 exact exists_congr fun _ => eq_comm
lemma shade_dvd_of_p {b:ℝ} (x:Ink p) (h:shade p b∣(p:Ink p)*x):
  shade p b∣x:=by
 rw [shade_dvd_iff] at h ⊢
 exact fun _ => Depth.p_mul.mp (h _)
lemma col_panel (p:Nat.Primes) (k:ℕ) (b:ℝ):
  col ⊤ (panel p k b)=k*ENNReal.ofReal b:=by
 have h:=panel_pair p 1 b
 rw [pow_one] at h
 rw [panel_pair,col_pair_pow p _ _ shade_dvd_of_p, ← h,col_panel_one]
end
section
open Font
variable (p:Nat.Primes)
def xi (j:ℤ):Ink p:=(p:Ink p)-shade p (Real.log p/(p:ℝ)^j)
@[simp] lemma ghost_xi (j:ℤ):ghost j (xi p j)=0:=by
 have h:=div_pos (logp_pos p) (pz_pos p j)
 rw [xi,map_sub,map_natCast,ghost_shade,posPart_of_nonneg h.le,
  mul_div_cancel₀ _ (pz_pos p j).ne',hue_log,sub_self]
lemma lead_xi (j:ℤ):lead (xi p j) = -veil p (Real.log p/(p:ℝ)^j):=by
 rw [xi,map_sub,(lead_zero _).mpr dvd_rfl,lead_shade,zero_sub]
lemma xi_ne_zero (j:ℤ):xi p j≠0:=
 fun h => (neg_ne_zero.mpr (veil_ne_zero _ _)) ((lead_xi p j).symm.trans (by rw [h,map_zero]))
lemma phi_xi (i j:ℤ):phi i (xi p j)=xi p (j-i):=by
 rw [xi,map_sub,map_natCast,phi_shade,xi,zpow_sub₀ (p_pos p).ne',div_div_eq_mul_div]
 rw [mul_comm (Real.log p),mul_div_assoc]
variable {p}
lemma ker_dvd_of_adic {R S:Type*} [CommRing R] [CommRing S] (p:R)
  [IsAdicComplete (Ideal.span {p}) R] (e:R →+* S)
  (hp:IsLeftRegular (e p)) (g:R) (hg:e g=0)
  (h : ∀ x,e x=0 → ∃ y,p∣x-g*y) (x:R):
  g∣x ↔ e x=0:=by
 let f:R →ₗ[R] RingHom.ker e:=
  (LinearMap.mulLeft R g).codRestrict _ (fun y => RingHom.mem_ker.mpr (by
   rw [LinearMap.mulLeft_apply,map_mul,hg,zero_mul]))
 have surj:Function.Surjective f:=by
  have:IsHausdorff (Ideal.span {p}) (RingHom.ker e):=by
   refine AdicCompletion.of_injective_iff.mp fun a b hab => ?_
   apply (RingHom.ker e).subtype_injective
   apply AdicCompletion.of_injective (Ideal.span {p}) R
   rw [← AdicCompletion.map_of, ← AdicCompletion.map_of,hab]
  apply surjective_of_mkQ_comp_surjective (I:=Ideal.span {p})
  intro x
  obtain ⟨x,rfl⟩:=Submodule.mkQ_surjective _ x
  obtain ⟨y,z,he⟩:=h x x.property
  have hz:e z=0:=hp (by
   beta_reduce; rw [mul_zero, ← map_mul, ← he,map_sub,map_mul,hg,zero_mul,sub_zero]
   exact x.property)
  have he':x-f y=p•(⟨z,hz⟩:RingHom.ker e):=Subtype.ext he
  exact ⟨y,((Submodule.Quotient.eq _).mpr (he'.symm ▸
   Submodule.smul_mem_smul (Ideal.mem_span_singleton.mpr dvd_rfl) trivial)).symm⟩
 constructor
 · rintro ⟨y,rfl⟩; simp [hg]
 · intro hx; obtain ⟨y,hy⟩:=surj ⟨x,hx⟩; exact ⟨y,congrArg Subtype.val hy.symm⟩
lemma algebraMap_xi_dvd {A:Type*} [NormedCommRing A] [WNice A]
  [NormedAlgebra (CPlus p) A] [FontFrame p A] (j:ℤ) (x:Font p A):
  algebraMap _ _ (xi p j)∣x ↔ ghost j x=0:=by
 refine ker_dvd_of_adic (p:Font p A) _ ?_ _ ?_ ?_ x
 · rw [map_natCast, ← map_natCast (algebraMap (CPlus p) A)]
   exact ((isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr p.2.ne_zero)).map _).isRegular.1
 · rw [ghost_algebraMap,ghost_xi,map_zero]
 · intro y hy
   have hd:lead (algebraMap _ _ (xi p j))∣lead y:=by
    rw [lead_algebraMap,lead_xi,map_neg,neg_dvd,algebraMap_veil_dvd, ← deep_ghost y j,hy]
    · simp
    · rw [mul_div_cancel₀ _ (pz_pos p j).ne']
   obtain ⟨z,hz⟩:=hd
   obtain ⟨z,rfl⟩:=lead_surjective z
   exact ⟨z,by rw [← lead_zero,map_sub,map_mul,hz,sub_self]⟩
lemma xi_dvd (j:ℤ) (x:Ink p):
  xi p j∣x ↔ ghost j x=0:=algebraMap_xi_dvd ..
section Kernel
open scoped ENNReal
variable {R:Type*} [CommRing R] [Algebra (Ink p) R]
structure Die (j:ℤ) (e:R →+* CPlus p) (g:R):Prop where
 ink (x:Ink p):e (algebraMap _ _ x)=ghost j x
 bound (x:R) : ‖e x‖ ≤ 1
 ker (x:R):g∣x ↔ e x=0
 reg:IsRegular g
lemma xi_die (p:Nat.Primes) (j:ℤ):
  Die j (ghost j) (xi p j):=
 ⟨fun _ => rfl,fun _ => norm_ghost_le .., xi_dvd j,
  isRegular_iff_ne_zero.mpr (xi_ne_zero _ _)⟩
variable {j:ℤ} {e:R →+* CPlus p} {g:R}
 (h:Die j e g)
namespace Die
include h
lemma surj {x:CPlus p} (hx : ‖x‖ ≤ 1) : ∃ y,e y=x:=by
 obtain ⟨z,rfl⟩:=ghost_surj j x hx
 exact ⟨_,h.ink z⟩
lemma norm_shade (b:ℝ):
  ‖e (algebraMap _ _ (shade p b))‖ = Real.exp (-((p:ℝ)^j*b⁺)):=by
 rw [h.ink,norm_ghost_shade]
lemma mem (x y:R):x∈pair p g y ↔ ‖e x‖ ≤ ‖e y‖ := by
 rw [pair_comm,mem_pair]
 simp only [h.ker,map_sub,map_mul,sub_eq_zero]
 constructor
 · rintro ⟨z,hz⟩
   rw [hz,norm_mul]
   exact mul_le_of_le_one_right (norm_nonneg _) (h.bound z)
 · intro hx
   by_cases hy:e y=0
   · rw [hy,norm_zero,norm_le_zero_iff] at hx
     exact ⟨0,by simp [hx]⟩
   obtain ⟨z,hz⟩:=h.surj (x:=e x/e y) (by
    rw [norm_div,div_le_one (norm_pos_iff.mpr hy)]; exact hx)
   exact ⟨z,by rw [hz,mul_div_cancel₀ _ hy]⟩
lemma regular_l {y:R} (hy:e y≠0) (x) (hx:g∣y*x):g∣x:=by
 rw [h.ker,map_mul] at hx
 exact (h.ker _).mpr ((mul_eq_zero.mp hx).resolve_left hy)
lemma regular_r {y:R} (hy:e y≠0) (x) (hx:y∣g*x):y∣x:=by
 obtain ⟨z,hz⟩:=hx
 obtain ⟨z,rfl⟩:=h.regular_l hy z (by rw [← hz]; exact dvd_mul_right ..)
 exact ⟨z,h.reg.1 (hz.trans (mul_left_comm ..))⟩
lemma col_small (y:R) (b:ℝ) (hy : ‖e y‖ = Real.exp (-((p:ℝ)^j*b)))
  (hb:(p:ℝ)^j*b≤Real.log p):
  col ⊤ (pair p g y)=ENNReal.ofReal b:=by
 let f:=Algebra.linearMap (Ink p) R
 have hf:f.range⊔pair p g y=⊤:=by
  apply top_unique
  intro x _
  obtain ⟨z,hz⟩:=ghost_surj j _ (h.bound x)
  exact Submodule.mem_sup.mpr ⟨_,⟨z,rfl⟩,x-algebraMap _ _ z,
   left_mem_pair ((h.ker _).mpr (by rw [map_sub,h.ink,hz,sub_self])),
   by rw [Algebra.linearMap_apply,add_sub_cancel]⟩
 have hk:(pair p g y).comap f=panel p 1 b:=by
  ext x
  rw [Submodule.mem_comap,h.mem,hy,Algebra.linearMap_apply,h.ink,mem_panel,
   ← Depth.ghost j hb]
  rfl
 rw [← col_top_exact f,hf,hk,col_self,zero_add,col_panel_one]
lemma col_root (y:R) (b:ℝ) (hy : ‖e y‖ = Real.exp (-((p:ℝ)^j*b))):
  col ⊤ (pair p g y)=ENNReal.ofReal b:=by
 have hb:0≤b:=by
  have hh:=h.bound y
  rw [hy,Real.exp_le_one_iff,neg_nonpos,mul_nonneg_iff_of_pos_left (pz_pos ..)] at hh
  exact hh
 obtain ⟨n,hn⟩:=exists_nat_gt ((p:ℝ)^j*b/Real.log p)
 have hp:=logp_pos p
 have hpj:=pz_pos p j
 have hn0:(0:ℝ)<n:=lt_of_le_of_lt (by positivity) hn
 let x:=algebraMap _ R (shade p (b/n))
 have hx : ‖e x‖ = Real.exp (-((p:ℝ)^j*(b/n))):=by
  rw [h.norm_shade,posPart_of_nonneg (div_nonneg hb hn0.le)]
 have hn':(p:ℝ)^j*(b/n)≤Real.log p:=by
  rw [← mul_div_assoc,div_le_iff₀' hn0, ← div_le_iff₀ hp]
  exact hn.le
 have he:pair p g y=pair p g (x^n):=by
  ext
  rw [h.mem,h.mem,map_pow,norm_pow,hy,hx,← Real.exp_nat_mul,
   mul_neg,mul_left_comm (n:ℝ),mul_div_cancel₀ _ hn0.ne']
 have hx0:e x≠0:=norm_pos_iff.mp (by rw [hx]; positivity)
 rw [he,pair_comm,col_pair_pow _ _ _ (h.regular_l hx0),pair_comm,
  h.col_small x (b/n) hx hn', ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hn0.le,
  mul_div_cancel₀ _ hn0.ne']
lemma formula (m:ℕ) (y:R) (b:ℝ) (hy : ‖e y‖ = Real.exp (-((p:ℝ)^j*b))):
  col ⊤ (pair p (g^m) y)=m*ENNReal.ofReal b:=by
 have hy0:e y≠0:=norm_pos_iff.mp (by rw [hy]; positivity)
 rw [col_pair_pow p _ _ (h.regular_r hy0),h.col_root y b hy]
lemma col_shade (m:ℕ) (b:ℝ):
  col ⊤ (pair p (g^m) (algebraMap _ _ (shade p b)))=m*ENNReal.ofReal b:=by
 rw [h.formula _ _ _ (h.norm_shade b)]
 simp [posPart_def]
lemma col_p (m k:ℕ):
  col ⊤ (pair p (g^m) ((p:R)^k))=m*ENNReal.ofReal (k*(Real.log p/(p:ℝ)^j)):=by
 apply h.formula
 rw [map_pow,map_natCast,norm_pow,CPlus.norm_p,mul_left_comm,
  mul_div_cancel₀ _ (pz_pos ..).ne', ← mul_neg,Real.exp_nat_mul,exp_neg_logp]
end Die
end Kernel
lemma ghost_xi_ne (p:Nat.Primes) {i j:ℤ} (hne:i≠j):
  ghost i (xi p j)≠0:=by
 rw [xi,map_sub,map_natCast,Ne,sub_eq_zero]
 intro h
 have hp:=logp_pos p
 have hv:=div_pos hp (pz_pos p j)
 have:=congrArg norm h
 rw [CPlus.norm_p,← exp_neg_logp,norm_ghost_shade,posPart_of_nonneg hv.le,
  Real.exp_injective.eq_iff,neg_inj, ← mul_div_assoc,eq_div_iff (pz_pos ..).ne',
  mul_comm,mul_left_inj' hp.ne'] at this
 exact hne ((zpow_right_strictMono₀ (p_one_lt p)).injective this.symm)
lemma norm_ghost_xi (p : Nat.Primes) {i j : ℤ} (h : j < i) :
  ‖ghost i (xi p j)‖ = Real.exp (-Real.log p):=by
 have hp:=logp_pos p
 have hv:=div_pos hp (pz_pos p j)
 have ht : ‖-ghost i (shade p (Real.log p/(p:ℝ)^j))‖ < ‖(p:CPlus p)‖ := by
  rw [norm_neg,norm_ghost_shade,posPart_of_nonneg hv.le,CPlus.norm_p,← exp_neg_logp,
   Real.exp_lt_exp,neg_lt_neg_iff, ← mul_div_assoc,lt_div_iff₀ (pz_pos ..),
   mul_comm,mul_lt_mul_iff_left₀ hp]
  exact zpow_right_strictMono₀ (p_one_lt p) h
 rw [xi,map_sub,map_natCast,sub_eq_add_neg,
  IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm ht.ne',max_eq_left ht.le,
  CPlus.norm_p,exp_neg_logp]
variable {A:Type*} [NormedCommRing A] [WNice A] [NormedAlgebra (CPlus p) A] [FontFrame p A]
lemma xi_pow_dvd_of_mul {i:ℤ} (m:ℕ) {y:Ink p} (hy:ghost i y≠0) {x:Font p A}
  (h:algebraMap _ _ (xi p i)^m∣algebraMap _ _ y*x):
  algebraMap _ _ (xi p i)^m∣x:=by
 induction m generalizing x with
 | zero => simp
 | succ m ih =>
   rw [pow_succ'] at h ⊢
   have hx:=(algebraMap_xi_dvd _ _).mp (dvd_trans (dvd_mul_right ..) h)
   rw [map_mul,ghost_algebraMap] at hx
   have hreg:=((isUnit_iff_ne_zero.mpr hy).map (algebraMap _ A)).isRegular.1
   obtain ⟨z,rfl⟩:=(algebraMap_xi_dvd i x).mpr (hreg (hx.trans (mul_zero _).symm))
   apply mul_dvd_mul_left _ (ih ?_)
   obtain ⟨t,ht⟩:=h
   rw [mul_left_comm,mul_assoc,← Algebra.smul_def,← Algebra.smul_def (xi p i)] at ht
   exact ⟨t,IsSMulRegular.of_ne_zero (xi_ne_zero p i) ht⟩
lemma pow_mem_pair {R:Type*} [CommRing R] [Algebra (Ink p) R] {a b x:R}
  (h:x∈pair p a b) (m:ℕ):x^m∈pair p (a^m) b:=by
 obtain ⟨y,hy⟩:=mem_pair.mp h
 exact mem_pair.mpr ⟨y^m,by rw [← mul_pow]; exact dvd_trans hy (sub_dvd_pow_sub_pow ..)⟩
lemma panel_le_xi (m n:ℕ) {y:Ink p}
  (hy:Real.exp (-(n*Real.log p)) ≤ ‖ghost 0 y‖) {k:ℕ} (hk:m*n≤k):
  panel p k (k*Real.log p)≤pair p (xi p 0^m) y:=by
 apply (panel_mono hk (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk)
  (logp_pos p).le)).trans
 rw [panel_pair,Nat.cast_mul,mul_assoc,shade_nat_mul,mul_comm m n,pow_mul]
 apply pair_le <;> apply pow_mem_pair <;> rw [(xi_die p 0).mem] <;> apply le_trans _ hy
 · rw [map_pow,map_natCast,norm_pow,CPlus.norm_p,← mul_neg,Real.exp_nat_mul,exp_neg_logp]
 · rw [norm_ghost_shade,zpow_zero,one_mul,posPart_of_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (logp_pos p).le)]
end
section
open Font
open scoped ENNReal
variable {p:Nat.Primes}
 {M:Type*} [AddCommGroup M] [Module (Ink p) M]
 {N:Type*} [AddCommGroup N] [Module (Ink p) N]
variable {U V W U' V':Submodule (Ink p) M}
 {ι:Type*}
def len (U V:Submodule (Ink p) M):ℝ:=
 (col U V).toReal
def Thin (V:Submodule (Ink p) M):Prop:=col ⊤ V≠⊤
lemma Thin.ne (h:Thin V):col U V≠⊤:=
 ((col_mono (show U≤⊤ from le_top) le_rfl).trans_lt (lt_top_iff_ne_top.mpr h)).ne
lemma thin_of_le {c:ℝ≥0∞} (hle:col ⊤ V≤c) (hc:c ≠ ∞):Thin V:=
 (hle.trans_lt (lt_top_iff_ne_top.mpr hc)).ne
lemma Thin.mono (h:Thin V) (hle:V≤W):Thin W:=
 thin_of_le (col_mono le_rfl hle) h
@[simp] lemma thin_top:Thin (⊤:Submodule (Ink p) M):=by simp [Thin]
lemma Thin.sup (h:Thin V) (W:Submodule (Ink p) M):Thin (V⊔W):=
 h.mono le_sup_left
lemma Thin.inf (hv:Thin V) (hw:Thin W):Thin (V⊓W):=by
 rw [Thin,col_top_inf]
 exact ENNReal.add_ne_top.mpr ⟨hv,hw.ne⟩
@[simp] lemma thin_inf:Thin (V⊓W) ↔ Thin V∧Thin W:=
 ⟨fun h => ⟨h.mono inf_le_left,h.mono inf_le_right⟩,fun ⟨hv,hw⟩ => hv.inf hw⟩
lemma Thin.comap (h:Thin V) (f:N →ₗ[Ink p] M):Thin (V.comap f):=
 thin_of_le (col_top_comap_le f V) h
lemma thin_comap_surj {f:N →ₗ[Ink p] M} (hf:Function.Surjective f):
  Thin (V.comap f) ↔ Thin V:=by rw [Thin,Thin,col_top_comap_surj hf]
@[simp] lemma thin_prod {W:Submodule (Ink p) N}:
  Thin (V.prod W) ↔ Thin V∧Thin W:=by simp [Thin,col_top_prod]
lemma Thin.iInf_finset {s:Finset ι} {V:ι → Submodule (Ink p) M}
  (hv : ∀ i∈s,Thin (V i)):Thin (⨅ i∈s,V i):=
 thin_of_le (col_iInf_finset_le ..) (ENNReal.sum_ne_top.mpr hv)
lemma Thin.iInf [Finite ι] {V:ι → Submodule (Ink p) M}
  (hv : ∀ i,Thin (V i)):Thin (⨅ i,V i):=by
 cases nonempty_fintype ι
 exact thin_of_le (col_iInf_le ..) (ENNReal.sum_ne_top.mpr fun i _ => hv i)
@[simp] lemma thin_iInf [Finite ι] {V:ι → Submodule (Ink p) M}:
  Thin (⨅ i,V i) ↔ ∀ i,Thin (V i):=
 ⟨fun h i => h.mono (iInf_le _ i),Thin.iInf⟩
variable {E:ι → Type*} [∀ i,AddCommGroup (E i)] [∀ i,Module (Ink p) (E i)]
@[simp] lemma thin_pi [Finite ι] {V : ∀ i,Submodule (Ink p) (E i)}:
  Thin (Submodule.pi Set.univ V) ↔ ∀ i,Thin (V i):=by
 cases nonempty_fintype ι
 simp only [Thin,col_top_pi,ENNReal.sum_ne_top,Finset.mem_univ,forall_true_left]
@[simp] lemma thin_panel (p:Nat.Primes) (k:ℕ) (b:ℝ):Thin (panel p k b):=by
 rw [Thin,col_panel]
 exact ENNReal.mul_ne_top (by simp) (by simp)
lemma len_nonneg (U V:Submodule (Ink p) M):0≤len U V:=
 ENNReal.toReal_nonneg
lemma Thin.lt_ofReal (hv:Thin V) (U:Submodule (Ink p) M) {c:ℝ}:
  col U V<ENNReal.ofReal c ↔ len U V<c:=
 ENNReal.lt_ofReal_iff_toReal_lt hv.ne
lemma len_zero (h:U≤V):len U V=0:=by simp [len,col_zero h]
@[simp] lemma len_self:len U U=0:=len_zero le_rfl
@[simp] lemma len_top:len U ⊤=0:=len_zero le_top
@[simp] lemma len_bot:len ⊥ V=0:=len_zero bot_le
@[simp] lemma len_inf_right (U V:Submodule (Ink p) M):
  len U (V⊓U)=len U V:=by
 unfold len; rw [col_inf_right]
@[simp] lemma len_inf_left (U V:Submodule (Ink p) M):
  len U (U⊓V)=len U V:=by
 unfold len; rw [col_inf_left]
@[simp] lemma len_sup_right (U V:Submodule (Ink p) M):
  len (U⊔V) V=len U V:=by
 unfold len; rw [col_sup_right]
@[simp] lemma len_sup_left (U V:Submodule (Ink p) M):
  len (V⊔U) V=len U V:=by
 unfold len; rw [col_sup_left]
lemma len_map (f:M →ₗ[Ink p] N) (U:Submodule (Ink p) M) (V:Submodule (Ink p) N):
  len (U.map f) V=len U (V.comap f):=by
 unfold len; rw [col_map]
lemma len_range (f:M →ₗ[Ink p] N) (V:Submodule (Ink p) N):
  len f.range V=len ⊤ (V.comap f):=by
 unfold len; rw [col_range]
lemma len_comap_surj {f:M →ₗ[Ink p] N} (hf:Function.Surjective f) (U V:Submodule (Ink p) N):
  len (U.comap f) (V.comap f)=len U V:=by
 unfold len; rw [col_comap_surj hf]
lemma len_top_comap_surj {f:M →ₗ[Ink p] N} (hf:Function.Surjective f) (V:Submodule (Ink p) N):
  len ⊤ (V.comap f)=len ⊤ V:=by
 unfold len; rw [col_top_comap_surj hf]
lemma len_top_comap_equiv (e:M ≃ₗ[Ink p] N) (V:Submodule (Ink p) N):
  len ⊤ (V.comap (e:M →ₗ[Ink p] N))=len ⊤ V:=by
 unfold len; rw [col_top_comap_equiv]
lemma len_mono (h:Thin V') (hU:U≤U') (hV:V'≤V):
  len U V≤len U' V':=
 ENNReal.toReal_mono h.ne (col_mono hU hV)
lemma len_le_top (U:Submodule (Ink p) M) (hv:Thin V):
  len U V≤len ⊤ V:=len_mono hv le_top le_rfl
lemma len_comap_le (f:N →ₗ[Ink p] M) (U:Submodule (Ink p) M) (hv:Thin V):
  len (U.comap f) (V.comap f)≤len U V:=
 ENNReal.toReal_mono hv.ne (col_comap_le ..)
lemma len_add (hv:Thin V) (hV:V≤W) (hW:W≤U):
  len U W+len W V=len U V:=by
 unfold len
 rw [← ENNReal.toReal_add (hv.mono hV).ne hv.ne,col_add hV hW]
lemma len_top_add (hv:Thin V) (h:V≤W):
  len ⊤ W+len W V=len ⊤ V:=len_add hv h le_top
lemma len_inf_add (U:Submodule (Ink p) M) (hw:Thin W) (hv:Thin V):
  len U W+len (U⊓W) V=len U (W⊓V):=by
 unfold len
 rw [← ENNReal.toReal_add hw.ne hv.ne,col_inf_add]
lemma len_sup_add (U W:Submodule (Ink p) M) (hv:Thin V):
  len U (W⊔V)+len W V=len (U⊔W) V:=by
 unfold len
 rw [← ENNReal.toReal_add (hv.mono le_sup_right).ne hv.ne,col_sup_add]
lemma len_top_inf (hv:Thin V) (hw:Thin W):
  len ⊤ (V⊓W)=len ⊤ V+len V W:=by
 rw [← len_inf_add _ hv hw,top_inf_eq]
lemma len_swap (hv:Thin V) (hw:Thin W):
  len ⊤ V+len V W=len ⊤ W+len W V:=by
 rw [← len_top_inf hv hw, ← len_top_inf hw hv,inf_comm]
lemma len_sup_inf (hv:Thin V) (hw:Thin W):
  len ⊤ (V⊔W)+len ⊤ (V⊓W)=len ⊤ V+len ⊤ W:=by
 rw [len_top_inf hv hw,add_left_comm,len_sup_add _ _ hw,top_sup_eq]
lemma len_top_exact (f:N →ₗ[Ink p] M) (hv:Thin V):
  len ⊤ (f.range⊔V)+len ⊤ (V.comap f)=len ⊤ V:=by
 rw [← len_range,len_sup_add _ _ hv,top_sup_eq]
lemma len_triangle (U:Submodule (Ink p) M) (hw:Thin W) (hv:Thin V):
  len U V≤len U W+len W V:=by
 unfold len
 rw [← ENNReal.toReal_add hw.ne hv.ne]
 exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hw.ne,hv.ne⟩) (col_triangle ..)
lemma len_iInf_finset_le (U:Submodule (Ink p) M) {V:ι → Submodule (Ink p) M}
  {s:Finset ι} (hv : ∀ i∈s,Thin (V i)):
  len U (⨅ i∈s,V i) ≤ ∑ i∈s,len U (V i):=by
 unfold len
 rw [← ENNReal.toReal_sum (fun i hi => (hv i hi).ne)]
 exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun i hi => (hv i hi).ne)
  (col_iInf_finset_le ..)
lemma len_iInf_le [Fintype ι] (U:Submodule (Ink p) M)
  {V:ι → Submodule (Ink p) M} (hv : ∀ i,Thin (V i)):
  len U (⨅ i,V i) ≤ ∑ i,len U (V i):=by
 simpa using len_iInf_finset_le U (s:=Finset.univ) (fun i _ => hv i)
lemma len_iInf_iInf_le [Fintype ι] (U:ι → Submodule (Ink p) M)
  {V:ι → Submodule (Ink p) M} (hv : ∀ i,Thin (V i)):
  len (⨅ i,U i) (⨅ i,V i) ≤ ∑ i,len (U i) (V i):=
 (len_iInf_le _ hv).trans (Finset.sum_le_sum fun i _ => len_mono (hv i) (iInf_le _ i) le_rfl)
lemma len_prod (U:Submodule (Ink p) M) (U':Submodule (Ink p) N)
  (hv:Thin V) {V':Submodule (Ink p) N} (hv':Thin V'):
  len (U.prod U') (V.prod V')=len U V+len U' V':=by
 unfold len; rw [col_prod,ENNReal.toReal_add hv.ne hv'.ne]
lemma len_top_prod (hv:Thin V) {V':Submodule (Ink p) N} (hv':Thin V'):
  len ⊤ (V.prod V')=len ⊤ V+len ⊤ V':=by
 simpa using len_prod ⊤ ⊤ hv hv'
lemma len_pi [Fintype ι] (U : ∀ i,Submodule (Ink p) (E i))
  {V : ∀ i,Submodule (Ink p) (E i)} (hv : ∀ i,Thin (V i)):
  len (Submodule.pi Set.univ U) (Submodule.pi Set.univ V) = ∑ i,len (U i) (V i):=by
 unfold len; rw [col_pi,ENNReal.toReal_sum (fun i _ => (hv i).ne)]
lemma len_top_pi [Fintype ι] {V : ∀ i,Submodule (Ink p) (E i)}
  (hv : ∀ i,Thin (V i)):
  len ⊤ (Submodule.pi Set.univ V) = ∑ i,len ⊤ (V i):=by
 simpa using len_pi (fun _ => ⊤) hv
lemma len_panel (p:Nat.Primes) (k:ℕ) (b:ℝ):
  len ⊤ (panel p k b)=k*b⁺ := by
 simp [len,col_panel,ENNReal.toReal_ofReal',posPart_def]
lemma len_panel_panel (p:Nat.Primes) (k:ℕ) (a b:ℝ):
  len (panel p k a) (panel p k b)=k*(b⁺ - a⁺)⁺ := by
 rcases le_total a b with h | h
 · rw [posPart_of_nonneg (sub_nonneg.mpr (posPart_mono h)),
    mul_sub, ← len_panel p, ← len_panel p,
    ← len_top_add (thin_panel p k b) (panel_mono le_rfl h)]
   ring
 · rw [posPart_of_nonpos (sub_nonpos.mpr (posPart_mono h)),mul_zero]
   exact len_zero (panel_mono le_rfl h)
end
end CurveBSD.BSD.H.Ink
section
open Filter
namespace CurveBSD.BSD.H.Restrict.Move
open Filter Topology Finset
open scoped BigOperators
variable {α:Type}
structure Deck (u:Ultrafilter α) (β:α → Type) [∀ i,Fintype (β i)] where
 v:Ultrafilter (Sigma β)
 base:Tendsto (fun x:Sigma β => x.fst) v u
 vanish (f:Sigma β → ℝ):0≤f →
  Tendsto (fun i => 𝔼 j,f ⟨i,j⟩) u (𝓝 0) → Tendsto f v (𝓝 0)
namespace Deck
variable (u:Ultrafilter α) (β:α → Type) [∀ i,Fintype (β i)]
private def probable:Filter (Sigma β) where
 sets:={S | ∃ f:Sigma β → ℝ,0≤f ∧
  Tendsto (fun i => 𝔼 j,f ⟨i,j⟩) u (𝓝 0) ∧
  ∀ᶠ i in u, ∀ j,f ⟨i,j⟩<1 → (⟨i,j⟩:Sigma β)∈S}
 univ_sets:=⟨0,le_rfl,by simp, .of_forall fun _ _ _ => Set.mem_univ _⟩
 sets_of_superset:=fun ⟨f,h,t,m⟩ k =>
  ⟨f,h,t,m.mono fun _ i j b => k (i j b)⟩
 inter_sets:=fun ⟨f,h,t,m⟩ ⟨g,k,t',m'⟩ =>
  ⟨f+g,add_nonneg h k,
   by simpa [expect_add_distrib] using t.add t',
   (m.and m').mono fun _ i j b =>
    ⟨i.1 j ((le_add_of_nonneg_right (k _)).trans_lt b),
     i.2 j ((le_add_of_nonneg_left (h _)).trans_lt b)⟩⟩
variable [∀ i,Nonempty (β i)]
private local instance:(probable u β).NeBot:=by
 constructor
 intro k
 obtain ⟨f,h,t,m⟩ : ∅ ∈ probable u β:=k.symm ▸ mem_bot
 apply not_le.mpr (show (0:ℝ)<1 from zero_lt_one)
 exact ge_of_tendsto t (m.mono fun _ i => le_expect univ_nonempty fun j _ =>
  not_lt.mp (i j))
lemma exists_lift:Nonempty (Deck u β):=by
 refine ⟨Ultrafilter.of (probable u β), ?_,fun f h t => ?_⟩
 · intro s hs
   rw [Filter.mem_map]
   apply Ultrafilter.of_le
   exact ⟨0,le_rfl,by simp,(eventually_mem_set.mpr hs).mono fun _ i _ _ => i⟩
 · rw [tendsto_order]
   refine ⟨fun _ k => .of_forall fun _ => k.trans_le (h _),fun a ha => ?_⟩
   apply Ultrafilter.of_le
   refine ⟨fun x => f x/a,fun x => div_nonneg (h x) ha.le, ?_,
    .of_forall fun _ _ => (div_lt_one ha).mp⟩
   simpa only [div_eq_mul_inv, ← expect_mul,zero_mul] using t.mul_const a⁻¹
end Deck
end CurveBSD.BSD.H.Restrict.Move
end
namespace CurveBSD.BSD.Common
variable (K:Type) [Field K] [NumberField K] [Places K] (S:Finset Nat.Primes)
def Splaces:Set (Place K):={ v | match v with
 | .finite w => w.p∈S
 | .infinite _ => True }
abbrev SPlace := ↥(Splaces K S)
variable {K S}
@[simp]
lemma finite_mem_Splaces (v:FPlace K) : .finite v∈Splaces K S ↔ v.p∈S:=Iff.rfl
@[simp]
lemma infinite_mem_Splaces (v:IPlace K) : .infinite v∈Splaces K S:=trivial
lemma Splaces_mono {T:Finset Nat.Primes} (h:S⊆T):Splaces K S⊆Splaces K T
 | .finite _ => fun hx => h hx
 | .infinite _ => id
namespace SPlace
abbrev finite (v:FPlace K) (hv:v.p∈S):SPlace K S:=⟨.finite v,hv⟩
abbrev infinite (v:IPlace K):SPlace K S:=⟨.infinite v,trivial⟩
def cases {motive:SPlace K S → Sort*}
  (v:SPlace K S)
  (finite : ∀ w hw,motive (finite w hw))
  (infinite : ∀ w,motive (infinite w)):
  motive v:=
 match v with
 | ⟨.finite w,hw⟩ => finite w hw
 | ⟨.infinite w,_⟩ => infinite w
variable (K S) in
def equiv:{v:FPlace K // v.p∈S}⊕IPlace K ≃ SPlace K S where
 toFun
  | .inl v => finite v.1 v.2
  | .inr v => infinite v
 invFun
  | ⟨.finite w,hw⟩ => .inl ⟨w,hw⟩
  | ⟨.infinite w,_⟩ => .inr w
 left_inv:=by rintro (_|_) <;> rfl
 right_inv:=by rintro ⟨_|_,_⟩ <;> rfl
instance:Finite {v:FPlace K // v.p∈S}:=by
 suffices Set.Finite (FPlace.p ⁻¹' (S:Set Nat.Primes):Set (FPlace K)) from this
 have hf:(S:Set Nat.Primes)ᶜ∈Filter.cofinite:=
  S.finite_toSet.compl_mem_cofinite
 rw [← compl_compl (FPlace.p ⁻¹' _)]
 exact Filter.mem_cofinite.1 (FPlace.tendsto_p hf)
instance:Finite (SPlace K S):=Finite.of_equiv _ (equiv K S)
abbrev inclusion {T:Finset Nat.Primes} (h:S⊆T):SPlace K S ↪ SPlace K T:=
 Set.embeddingOfSubset _ _ (Splaces_mono h)
section Extension
variable (E:Type) [Field E] [NumberField E] [Places E] [Algebra E K]
lemma below_mem (v:Place K):
  v.below E∈Splaces E S ↔ v∈Splaces K S:=by
 cases v <;> simp [Place.below]
abbrev below (v:SPlace K S):SPlace E S:=
 ⟨v.val.below E,(below_mem E v.val).mpr v.prop⟩
end Extension
instance:Nonempty (SPlace K S):=
 ⟨infinite (IPlace.equivInfinite.symm (Classical.ofNonempty))⟩
abbrev rat (p:Nat.Primes) (hp:p∈S):SPlace ℚ S:=
 finite (ratPlace p) hp
abbrev arch (S:Finset Nat.Primes):SPlace ℚ S:=infinite ratInf
end SPlace
end CurveBSD.BSD.Common
end
