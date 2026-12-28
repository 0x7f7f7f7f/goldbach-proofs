import Conjectures.Goldbach.Bsd386Dispersion.Volume017
import Conjectures.Goldbach.Bsd386Dispersion.Volume025
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/- Adapted openai/math@0364b3e06d1c3b91010358658966a9ae79491f15 BSD, Apache-2.0.
Revised proofs, terms, names and dependencies. Source and licence in Bsd386Dispersion.
-/
noncomputable section
namespace CurveBSD.BSD.P2
section
open MeasureTheory
open scoped ENNReal
variable {F:Level}
namespace Level
lemma mass_smul (g:F.G) (v:Place F):F.mass (g•v)=F.mass v:=by
 rw [mass,mass,Place.localDegree_smul]
lemma mass_eq {v v':Place F} (h:v.below ℚ=v'.below ℚ):F.mass v=F.mass v':=by
 obtain ⟨g,rfl⟩:=Place.exists_smul_eq h
 rw [mass_smul]
lemma sum_mass_base (F:Level) (v:Place ℚ):
  ∑ w:{w:Place F // w.below ℚ=v},F.mass w.1=1:=by
 simp_rw [mass, ← Place.relDegree_rat]
 rw [← Finset.sum_div, ← Nat.cast_sum,v.sum_relDegree F]
 exact div_self (by exact_mod_cast F.degree_pos.ne')
lemma mass_eq_card (v:Place F):
  F.mass v=(Nat.card {w:Place F // w.below ℚ=v.below ℚ}:ℝ)⁻¹:=by
 let W:={w:Place F // w.below ℚ=v.below ℚ}
 apply eq_inv_of_mul_eq_one_left
 rw [mul_comm,Nat.card_eq_fintype_card, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
 exact (Finset.sum_congr rfl (fun (w:W) _ => mass_eq w.property.symm)).trans
  (F.sum_mass_base (v.below ℚ))
end Level
namespace PlaceOver
def μ (v:Place ℚ):Measure (PlaceOver v):=
 (TimeType.haarProb GQ).map (· • origin v)
variable {v:Place ℚ}
lemma measurePreserving_origin (v:Place ℚ):
  MeasurePreserving (· • origin v) (TimeType.haarProb GQ) (μ v):=
 ⟨(continuous_id'.smul continuous_const).measurable,rfl⟩
instance:IsProbabilityMeasure (μ v):=
 (Measure.isProbabilityMeasure_map_iff (measurePreserving_origin v).measurable.aemeasurable).mpr inferInstance
instance:SMulInvariantMeasure GQ _ (μ v) where
 measure_preimage_smul g _ hs:=
  ((measurePreserving_origin v).of_semiconj (measurePreserving_mul_left _ g)
   (fun _ => mul_smul g _ (origin v)) (measurable_const_smul g)).measure_preimage hs.nullMeasurableSet
lemma measurePreserving (x:PlaceOver v):
  MeasurePreserving (· • x) (TimeType.haarProb GQ) (μ v):=by
 obtain ⟨g,rfl⟩:=MulAction.exists_smul_eq GQ (origin v) x
 simpa only [Function.comp_def,mul_smul] using
  (measurePreserving_origin v).comp (measurePreserving_mul_right _ g)
instance:(μ v).IsOpenPosMeasure where
 open_pos U hU hne:=by
  obtain ⟨x,hx⟩:=hne
  rw [← (measurePreserving x).measure_preimage hU.measurableSet.nullMeasurableSet]
  exact ((hU.preimage (continuous_id'.smul continuous_const)).measure_pos _
   ⟨1,show (1:GQ)•x∈U by rwa [one_smul]⟩).ne'
lemma measureReal_res {w:Place F} (hw:w.below ℚ=v):
  (μ v).real {x | x.val.res F=w}=F.mass w:=by
 let W:={u:Place F // u.below ℚ=v}
 let S (u:W):={x:PlaceOver v | x.val.res F=u.val}
 have hd:Pairwise (Function.onFun Disjoint S):=
  fun _ _ h => Set.disjoint_left.mpr fun _ hx hx' => h (Subtype.ext (hx.symm.trans hx'))
 have hm (u:W):MeasurableSet (S u):=
  measurable_subtype_coe (AbsPlace.isClopen_res F u.1).isOpen.measurableSet
 have hun : ⋃ u,S u=Set.univ:=Set.eq_univ_of_forall fun x =>
  Set.mem_iUnion.mpr ⟨⟨_,(x.1.below F).trans x.2⟩,rfl⟩
 rw [Level.mass_eq_card,hw,Nat.card_eq_fintype_card]
 apply eq_inv_of_mul_eq_one_left
 rw [mul_comm, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const,
  ← probReal_univ (μ:=μ v), ← hun,measureReal_iUnion_fintype hd hm]
 refine Finset.sum_congr rfl fun u _ => ?_
 obtain ⟨g,hg⟩:=Place.exists_smul_eq (hw.trans u.property.symm)
 obtain ⟨σ,rfl⟩:=F.surjective_res g
 have e:{x:PlaceOver v | x.val.res F=w}=(σ • ·) ⁻¹' S u:=by
  ext x
  simp [S, ← hg]
 rw [e,measureReal_def,measureReal_def,measure_preimage_smul]
lemma measure_res {w:Place F} (hw:w.below ℚ=v):
  μ v {x | x.val.res F=w}=ENNReal.ofReal (F.mass w):=by
 rw [← measureReal_res hw,ofReal_measureReal]
lemma measurableEmbedding_val (v:Place ℚ):
  MeasurableEmbedding (Subtype.val:PlaceOver v → _):=
 MeasurableEmbedding.subtype_coe (AbsPlace.isClopen_base v).isOpen.measurableSet
end PlaceOver
namespace AbsPlace.AbsoluteImpl
lemma finite_base (F:Level) (v:Place ℚ):
  {w:Place F | w.below ℚ=v}.Finite:=
 Set.finite_coe_iff.mp (inferInstance:Finite {w:Place F // w.below ℚ=v})
def mass:Measure AbsPlace:=
 Measure.sum fun v => (PlaceOver.μ v).map Subtype.val
lemma mass_apply (s:Set AbsPlace):
  mass s = ∑' v,PlaceOver.μ v (Subtype.val ⁻¹' s):=by
 rw [mass,Measure.sum_apply_of_countable]
 exact tsum_congr fun v => (PlaceOver.measurableEmbedding_val v).map_apply _ _
lemma mass_subset_base {v:Place ℚ} {s:Set AbsPlace} (hs:s⊆{x | x.base=v}):
  mass s=PlaceOver.μ v (Subtype.val ⁻¹' s):=by
 rw [mass_apply,tsum_eq_single v]
 intro w hw
 have e:(Subtype.val ⁻¹' s:Set (PlaceOver w)) = ∅ :=
  Set.eq_empty_iff_forall_notMem.mpr fun x hx => hw (x.2.symm.trans (hs hx))
 rw [e,measure_empty]
lemma spec:MassSpec mass where
 measure_base v:=by
  have e:(Subtype.val ⁻¹' {x | x.base=v}:Set (PlaceOver v))=Set.univ:=
   Set.eq_univ_of_forall fun x => x.2
  rw [mass_subset_base Set.Subset.rfl,e,measure_univ]
 measure_res F w:=by
  have hs:{x:AbsPlace | x.res F=w}⊆{x | x.base=w.below ℚ}:=by
   rintro x (rfl:x.res F=w)
   exact (x.below F).symm
  rw [mass_subset_base hs]
  exact PlaceOver.measure_res rfl
lemma massSpec:MassSpec μ:=by
 have hex : ∃ ν,MassSpec ν:=⟨_,spec⟩
 rw [μ,dite_eq_left hex]
 exact hex.choose_spec
end AbsPlace.AbsoluteImpl
end
section
open MeasureTheory
variable {F L:Level}
lemma Level.mass_pos (F:Level) (v:Place F):0<F.mass v:=by
 refine div_pos ?_ (by exact_mod_cast F.degree_pos)
 norm_cast
 cases v with
 | finite v => exact Module.finrank_pos
 | infinite v => exact Module.finrank_pos
namespace AbsPlace
@[simp] lemma below_res (x:AbsPlace) (h:F≤L):
  Level.below h (x.res L)=x.res F:=by
 exact AbsoluteImpl.below_res x h
lemma massSpec:MassSpec μ:=by
 exact AbsoluteImpl.massSpec
end AbsPlace
lemma Level.finite_base (F:Level) (v:Place ℚ):
  {w:Place F | w.below ℚ=v}.Finite:=by
 exact AbsPlace.AbsoluteImpl.finite_base F v
end
section
open MeasureTheory
variable {F L M:Level}
namespace AbsPlace
@[simp] theorem measure_base (v:Place ℚ):μ {x | x.base=v}=1:=
 massSpec.measure_base v
@[simp] theorem measure_res (F:Level) (v:Place F):
  μ {x | x.res F=v}=ENNReal.ofReal (F.mass v):=massSpec.measure_res F v
lemma surjective_base:Function.Surjective base:=
 fun v => show {x:AbsPlace | x.base=v}.Nonempty from nonempty_of_measure_ne_zero <|
  (measure_base v).trans_ne one_ne_zero
lemma surjective_res (F:Level):Function.Surjective (fun x:AbsPlace => x.res F):=
 fun v => show {x:AbsPlace | x.res F=v}.Nonempty from nonempty_of_measure_ne_zero <|
  (measure_res F v).trans_ne (ENNReal.ofReal_pos.mpr (F.mass_pos v)).ne'
instance:Nonempty AbsPlace:=(surjective_base (.infinite ratInf)).nonempty
end AbsPlace
namespace Level
def above (F:Level) (v:Place F):AbsPlace:=(AbsPlace.surjective_res F v).choose
@[simp] lemma res_above (v:Place F):(F.above v).res F=v:=
 (AbsPlace.surjective_res F v).choose_spec
@[simp] lemma base_above (v:Place F):(F.above v).base=v.below ℚ:=by
 rw [← (F.above v).below F,res_above]
@[simp] lemma below_base (h:F≤L) (w:Place L):
  (below h w).below ℚ=w.below ℚ:=by
 obtain ⟨x,rfl⟩:=AbsPlace.surjective_res L w
 simp
@[simp] lemma below_rfl (h:F≤F) (w:Place F):below h w=w:=by
 obtain ⟨x,rfl⟩:=AbsPlace.surjective_res F w
 simp
@[simp] lemma below_trans (h:F≤L) (h':L≤M) (w:Place M):
  below h (below h' w)=below (h.trans h') w:=by
 obtain ⟨x,rfl⟩:=AbsPlace.surjective_res M w
 simp
lemma finite_below (h:F≤L) (v:Place F):
  {w | below h w=v}.Finite:=
 (L.finite_base (v.below ℚ)).subset (by rintro w (rfl:below h w=_); exact (below_base h w).symm)
open IntermediateField in
lemma primitive (F:Level) : ∃ x:Qbar,ℚ⟮x⟯ = F.toIntermediateField:=by
 obtain ⟨a,ha⟩:=Field.exists_primitive_element ℚ F.toIntermediateField
 have h:=congrArg IntermediateField.lift ha
 exact ⟨a,(lift_adjoin_simple ℚ F.toIntermediateField a).symm.trans (h.trans (lift_top ℚ _))⟩
instance:Countable Level:=by
 choose a ha using primitive
 have:Function.Injective a:=fun F L h => by
  have he:F.toIntermediateField=L.toIntermediateField:=by rw [← ha,h,ha]
  exact le_antisymm (le_iff.mpr he.le) (le_iff.mpr he.ge)
 exact this.countable
end Level
namespace Cell
variable (c:Cell) (F:Level) (v:Place F) (t:TimeCell)
@[simp] lemma place_F:(place F v).F=F:=rfl
@[simp] lemma time_F:(time t).F=t.F:=rfl
@[simp] lemma place_mass:(place F v).mass=F.mass v:=rfl
@[simp] lemma time_mass:(time t).mass=t.mass:=rfl
@[simp] lemma place_dur:(place F v).dur=0:=rfl
@[simp] lemma time_dur:(time t).dur=t.dur:=rfl
@[simp] lemma isPlace_place:(place F v).IsPlace:=trivial
@[simp] lemma isTime_time:(time t).IsTime:=trivial
@[simp] lemma not_isPlace_time : ¬(time t).IsPlace:=id
@[simp] lemma not_isTime_place : ¬(place F v).IsTime:=id
lemma mass_pos:0<c.mass:=by
 cases c with
 | place => apply Level.mass_pos
 | time t => exact t.mass_pos
@[simp] lemma inl_mem_place (x):Sum.inl x∈(place F v).set ↔ x.res F=v:=by
 simp [set]
@[simp] lemma inr_mem_place (z):Sum.inr z∉(place F v).set:=by simp [set]
@[simp] lemma inl_mem_time (x):Sum.inl x∉(time t).set:=by simp [set]
@[simp] lemma inr_mem_time (z):Sum.inr z∈(time t).set ↔ z∈t.set:=by simp [set]
def center:Cell → Label
 | place F v => .inl (F.above v)
 | time t => .inr t.center
@[simp] lemma center_mem:c.center∈c.set:=by
 cases c with
 | place => simp [center]
 | time t =>
   simp [center,TimeCell.mem_set,TimeCell.mid]
   constructor <;> linarith [t.lt]
open Classical in
lemma pole_apply (x):c.pole x=if x∈c.set then 1 else 0:=rfl
@[simp] lemma pole_apply_mem {x} (h:x∈c.set):c.pole x=1:=by simp [pole_apply,h]
@[simp] lemma pole_apply_notMem {x} (h:x∉c.set):c.pole x=0:=by simp [pole_apply,h]
@[simp] lemma pole_center:c.pole c.center=1:=by simp
lemma pole_nonneg:0≤c.pole:=by
 intro x
 simp only [Pole.zero_apply,pole_apply]
 split <;> simp
lemma pole_pos:0<c.pole:=lt_of_le_of_ne c.pole_nonneg fun h =>
 (zero_ne_one (α:=ℝ)) (by simpa using congrArg (Pole.eval c.center) h)
lemma atLevel:c.pole.AtLevel c.F:=by
 classical
 cases c
 · rw [place_F]
   constructor
   · intro x y h
     simp [pole_apply,h]
   · simp
 · rw [time_F]
   constructor
   · simp
   · intro x y h
     have ht:=congrArg TimeType.t h
     have hg:=congrArg TimeType.g h
     simp only [Level.resTime_t,Level.resTime_g] at ht hg
     simp [pole_apply,TimeCell.mem_set,ht,hg]
@[simp] lemma isPin_place:(place F v).pole.IsPin:=by intro z; simp
@[simp] lemma isAnchor_time:(time t).pole.IsAnchor:=by intro x; simp
open Classical in
lemma place_pole_inl (x):(place F v).pole (.inl x)=if x.res F=v then 1 else 0:=by
 simp [pole_apply]
@[simp] lemma refines_refl:c.Refines c:=⟨le_rfl,le_rfl⟩
@[simp] lemma time_refines (a b):(time a).Refines (time b) ↔ a.Refines b:=by
 simp [Refines,set,TimeCell.Refines,Set.image_subset_image_iff Sum.inr_injective]
end Cell
namespace TimeCell
variable (t:TimeCell)
lemma pole_eq:t.pole=(Cell.time t).pole:=rfl
lemma pole_nonneg:0≤t.pole:=(Cell.time t).pole_nonneg
lemma atLevel:t.pole.AtLevel t.F:=(Cell.time t).atLevel
@[simp] lemma isAnchor:t.pole.IsAnchor:=Cell.isAnchor_time t
@[simp] lemma pole_inl (x):t.pole (.inl x)=0:=t.isAnchor _
open Classical in
lemma pole_inr (z):t.pole (.inr z)=if z∈t.set then 1 else 0:=by
 simp [pole_eq,Cell.pole_apply]
end TimeCell
@[simp] lemma Label.inl_mem_baseSet (x v):Sum.inl x∈Label.baseSet v ↔ x.base=v:=by
 simp [Label.baseSet]
@[simp] lemma Label.inr_mem_baseSet (z v):Sum.inr z∉Label.baseSet v:=by
 simp [Label.baseSet]
namespace Pole
variable {p q:Pole}
lemma ext' (hx : ∀ x,p (.inl x)=q (.inl x)) (hz : ∀ z,p (.inr z)=q (.inr z)):p=q:=
 ext (Sum.rec hx hz)
lemma lt_iff:p<q ↔ p≤q ∧ ∃ x,p x<q x:=by
 rw [lt_iff_le_not_ge,q.le_iff]
 simp only [not_forall,not_le]
lemma apply_mono (h:p≤q) (x:Label):p x≤q x:=h x
@[simp] lemma ofFun_toFun (p:Pole):ofFun p=p:=by simp [ofFun,p.generated]
lemma ofFun_eq {f:Label → ℝ} (p:Pole) (h : ∀ x,p x=f x):ofFun f=p:=by
 rw [← funext h,ofFun_toFun]
namespace AtLevel
lemma mono (hp:p.AtLevel F) (h:F≤L):p.AtLevel L where
 place x y hxy:=hp.place (by simpa using congrArg (Level.below h) hxy)
 time _ _ ht:=hp.time (by simpa using congrArg (Level.restrTime h) ht)
lemma map₂ (hp:p.AtLevel F) (hq:q.AtLevel F) (f:ℝ → ℝ → ℝ) (hf):
  (p.map₂ f hf q).AtLevel F where
 place _ _ h:=by rw [map₂_apply,map₂_apply,hp.place h,hq.place h]
 time _ _ h:=by rw [map₂_apply,map₂_apply,hp.time h,hq.time h]
lemma pin (hp:p.AtLevel F):p.pin.AtLevel F:=⟨fun _ _ h => hp.place h,fun _ _ _ => rfl⟩
lemma anchor (hp:p.AtLevel F):p.anchor.AtLevel F:=⟨fun _ _ _ => rfl,fun _ _ h => hp.time h⟩
@[simp] lemma zero (F:Level):(0:Pole).AtLevel F:=⟨fun _ _ _ => rfl,fun _ _ _ => rfl⟩
variable (hp:p.AtLevel F) (hq:q.AtLevel F)
include hp
lemma map (f:ℝ → ℝ) (hf):(p.map f hf).AtLevel F:=hp.map₂ hp _ hf
lemma neg:(-p).AtLevel F:=hp.map _ neg_zero
lemma smul (a:ℝ):(a•p).AtLevel F:=hp.map _ (smul_zero _)
include hq
lemma add:(p+q).AtLevel F:=hp.map₂ hq _ (add_zero _)
lemma sub:(p-q).AtLevel F:=hp.map₂ hq _ (sub_zero _)
lemma mul:(p*q).AtLevel F:=hp.map₂ hq _ (mul_zero _)
lemma inf:(p⊓q).AtLevel F:=hp.map₂ hq _ (min_self _)
lemma sup:(p⊔q).AtLevel F:=hp.map₂ hq _ (max_self _)
omit hp hq
lemma sum {ι:Type*} {s:Finset ι} {f:ι → Pole} (h : ∀ i∈s,(f i).AtLevel F):
  (∑ i∈s,f i).AtLevel F:=
 Finset.sum_induction _ (fun x:Pole => x.AtLevel F) (fun _ _ => add) (zero F) h
end AtLevel
lemma down_eq (p:Pole) (F:Level) (v:Place F):
  p.down F v=p (.inl (F.above v)):=by
 simp [down,AbsPlace.surjective_res F v,Level.above]
@[simp] lemma AtLevel.down_res (hp:p.AtLevel F) (x:AbsPlace):
  p.down F (x.res F)=p (.inl x):=by rw [down_eq]; exact hp.place (Level.res_above _)
@[simp] lemma AtLevel.downTime_resTime (hp:p.AtLevel F) (z:TimeAxis):
  p.downTime F (F.resTime z)=p (.inr z):=
 hp.time (F.surjective_resTime _).choose_spec
lemma AtLevel.down_of_le (hp:p.AtLevel F) (h:F≤L) (w:Place L):
  p.down L w=p.down F (Level.below h w):=by
 obtain ⟨x,rfl⟩:=AbsPlace.surjective_res L w
 rw [(hp.mono h).down_res,AbsPlace.below_res,hp.down_res]
section base
variable (v:Place ℚ)
open Classical in
lemma atBase_apply (x):atBase v x=if x∈Label.baseSet v then 1 else 0:=rfl
open Classical in
lemma atBase_inl (x):atBase v (.inl x)=if x.base=v then 1 else 0:=by
 simp [atBase_apply]
@[simp] lemma atBase_inr (z):atBase v (.inr z)=0:=by simp [atBase_apply]
@[simp] lemma isPin_atBase:(atBase v).IsPin:=atBase_inr v
@[simp] lemma atLevel_atBase (F):(atBase v).AtLevel F where
 place x y h:=by
  classical
  have e:x.base=y.base:=by rw [← x.below F,h,AbsPlace.below]
  simp [atBase_inl,e]
 time _ _ _:=by simp
lemma atBase_nonneg:0≤atBase v:=by
 intro x
 rw [zero_apply,atBase_apply]
 split <;> simp
lemma atBase_pos:0<atBase v:=by
 obtain ⟨x,rfl⟩:=AbsPlace.surjective_base v
 exact lt_iff.mpr ⟨atBase_nonneg _, .inl x,by simp [atBase_inl]⟩
lemma H_nonneg:0≤H:=atBase_nonneg _
lemma H_pos:0<H:=atBase_pos _
@[simp] lemma isPin_H:H.IsPin:=isPin_atBase _
@[simp] lemma atLevel_H (F):H.AtLevel F:=atLevel_atBase _ F
end base
instance:Nontrivial Pole:=⟨0,H,H_pos.ne⟩
lemma induction_gen {motive:Pole → Prop}
  (zero:motive 0)
  (cell : ∀ c:Cell,motive c.pole)
  (base : ∀ v,motive (atBase v))
  (pin : ∀ p,motive p → motive p.pin)
  (anchor : ∀ p,motive p → motive p.anchor)
  (map₂ : ∀ f hf p q,motive p → motive q → motive (Pole.map₂ f hf p q))
  (p:Pole):motive p:=by
 suffices ∀ f,Generated f → ∀ h:Generated f,motive ⟨f,h⟩ from this p p.generated p.generated
 intro f h
 induction h with
 | zero => exact fun _ => zero
 | cell c => exact fun _ => cell c
 | base v => exact fun _ => base v
 | pin h ih => exact fun _ => pin _ (ih h)
 | anchor h ih => exact fun _ => anchor _ (ih h)
 | map₂ f hf h k ih ik => exact fun _ => map₂ f hf _ _ (ih h) (ik k)
lemma exists_atLevel (p:Pole) : ∃ F,p.AtLevel F:=by
 obtain ⟨F⟩:Nonempty Level:=inferInstance
 induction p using induction_gen with
 | zero => exact ⟨F, .zero F⟩
 | cell c => exact ⟨c.F,c.atLevel⟩
 | base v => exact ⟨F,atLevel_atBase v F⟩
 | pin _ ih => exact ⟨_,ih.choose_spec.pin⟩
 | anchor _ ih => exact ⟨_,ih.choose_spec.anchor⟩
 | map₂ f hf p q ih ik =>
   obtain ⟨F,h⟩:=ih
   obtain ⟨L,k⟩:=ik
   exact ⟨F⊔L,(h.mono le_sup_left).map₂ (k.mono le_sup_right) f hf⟩
lemma eventually_atLevel (p:Pole) : ∀ᶠ F in Filter.atTop,p.AtLevel F:=by
 obtain ⟨F,h⟩:=p.exists_atLevel
 exact (Filter.eventually_ge_atTop F).mono (fun _ => h.mono)
end Pole
namespace Label
lemma measurableEmbedding_inl:MeasurableEmbedding (Sum.inl:_ → Label):=
 ⟨Sum.inl_injective,measurable_inl,fun _ h => h.inl_image⟩
lemma measurableEmbedding_inr:MeasurableEmbedding (Sum.inr:_ → Label):=
 ⟨Sum.inr_injective,measurable_inr,fun _ h => h.inr_image⟩
open MeasureTheory in
lemma measure (s:Set Label):μ s=AbsPlace.μ (Sum.inl ⁻¹' s)+volume (Sum.inr ⁻¹' s):=by
 rw [μ,Measure.add_apply,measurableEmbedding_inl.map_apply,measurableEmbedding_inr.map_apply]
end Label
end
section
variable {F:Level} {s:Finset Cell}
structure Cell.Partition (s:Finset Cell) (F:Level):Prop where
 level : ∀ c∈s,c.F=F
 disjoint:(s:Set Cell).PairwiseDisjoint Cell.set
namespace Cell
def step (s:Finset Cell) (f:Cell → ℝ):Pole := ∑ c∈s,f c•c.pole
lemma step_outside (f) {x} (h : ∀ c∈s,x∉c.set):step s f x=0:=by
 rw [step,Pole.sum_apply]
 exact Finset.sum_eq_zero (fun c hc => by rw [Pole.smul_apply,pole_apply_notMem _ (h c hc),mul_zero])
namespace Partition
variable (hs:Partition s F)
include hs
lemma unique {c d:Cell} (hc:c∈s) (hd:d∈s) {x} (hx:x∈c.set) (hx':x∈d.set):
  c=d:=by
 by_contra hn
 exact Set.disjoint_left.mp (hs.disjoint hc hd hn) hx hx'
lemma step_apply (f) {c} (hc:c∈s) {x} (hx:x∈c.set):step s f x=f c:=by
 rw [step,Pole.sum_apply,Finset.sum_eq_single_of_mem c hc]
 · simp [hx]
 · intro d hd hn
   have h:x∉d.set:=fun h => hn (hs.unique hd hc h hx)
   simp [h]
end Partition
end Cell
namespace Pole
variable {p q:Pole}
structure Adapted (p:Pole) (s:Finset Cell):Prop where
 outside : ∀ {x},(∀ c∈s,x∉c.set) → p x=0
 constant : ∀ c∈s, ∀ x∈c.set,p x=p c.center
namespace Adapted
lemma expand (hp:p.Adapted s) (hs:Cell.Partition s F):
  p = ∑ c∈s,p c.center•c.pole:=by
 change p=Cell.step s (fun c => p c.center)
 apply Pole.ext; intro x
 by_cases h : ∃ c∈s,x∈c.set
 · obtain ⟨c,hc,hx⟩:=h
   rw [hs.step_apply _ hc hx,hp.constant c hc x hx]
 · push Not at h
   rw [Cell.step_outside _ h,hp.outside h]
lemma cover (hp:p.Adapted s) {x} (hx:p x≠0) : ∃ c∈s,x∈c.set:=by
 by_contra! h; exact hx (hp.outside h)
lemma range_subset (hp:p.Adapted s):
  Set.range p.toFun⊆insert 0 ((fun c:Cell => p c.center) '' s):=by
 rintro _ ⟨x,rfl⟩
 by_cases h:p x=0
 · exact Or.inl h
 obtain ⟨c,hc,hx⟩:=hp.cover h
 exact Or.inr ⟨c,hc,(hp.constant c hc x hx).symm⟩
@[simp] lemma zero (s:Finset Cell):(0:Pole).Adapted s:=
 ⟨fun _ => rfl,fun _ _ _ _ => rfl⟩
variable (hp:p.Adapted s) (hq:q.Adapted s)
include hp
include hq
omit hp hq
lemma le_iff (hp:p.Adapted s) (hq:q.Adapted s):
  p≤q ↔ ∀ c∈s,p c.center≤q c.center:=by
 refine ⟨fun h _ _ => h _, ?_⟩
 intro h x
 by_cases hout : ∀ c∈s,x∉c.set
 · rw [hp.outside hout,hq.outside hout]
 · push Not at hout
   obtain ⟨c,hc,hx⟩:=hout
   rw [hp.constant c hc x hx,hq.constant c hc x hx]
   exact h c hc
variable {d:Cell}
end Adapted
end Pole
namespace Cell.Partition
end Cell.Partition
end
namespace PartitionImpl
open MeasureTheory
lemma measurableSet (c:Cell):MeasurableSet c.set:=by
 cases c with
 | place F v => exact ((measurableSet_singleton v).preimage
    (AbsPlace.continuous_res F).measurable).inl_image
 | time c => exact c.measurableSet_set.inr_image
lemma measure_set (c:Cell):Label.μ c.set=ENNReal.ofReal c.mass:=by
 rw [Label.measure]
 cases c with
 | place F v =>
   simp [Cell.set,Sum.inl_injective.preimage_image]
 | time c =>
   simp [Cell.set,Sum.inr_injective.preimage_image,TimeCell.measure_set]
private structure Tests (F:Level) (p:Pole) (s:Finset (Place F)) (t:Finset TimeCell):Prop where
 place {x:AbsPlace}:x.res F∉s → p (.inl x)=0
 level : ∀ c∈t,c.F≤F
 time {z:TimeAxis}:(∀ c∈t,z∉c.set) → p (.inr z)=0
 const {z w:TimeAxis}:z.g=w.g → (∀ c∈t,z∈c.set ↔ w∈c.set) →
  p (.inr z)=p (.inr w)
private lemma exists_tests (F:Level) (p:Pole) : ∃ s t,Tests F p s t:=by
 classical
 induction p using Pole.induction_gen with
 | zero => exact ⟨∅,∅,fun _ => rfl,by simp,fun _ => rfl,fun _ _ => rfl⟩
 | cell c =>
   cases c with
   | place L v =>
     refine ⟨(F.finite_base (v.below ℚ)).toFinset, ∅, ?_,by simp,by simp,by simp⟩
     intro x hx
     have hn:x.res L≠v:=by
      rintro rfl
      exact hx (by simp)
     simp [hn]
   | time c =>
     let d (g:F.G):TimeCell:=⟨F,g,c.a,c.b,c.lt⟩
     refine ⟨∅, Finset.univ.image d,by simp,by simp [d], ?_, ?_⟩
     · intro z hz
       have hn:z∉c.set:=fun h =>
        hz (d (F.res z.g)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) ⟨h.1,rfl⟩
       simp [hn]
     · intro z w hg h
       have ht:=h (d (F.res w.g)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
       simp only [TimeCell.mem_set,d,hg,and_true] at ht
       simp [Cell.pole_apply,TimeCell.mem_set,hg,ht]
 | base v =>
   refine ⟨(F.finite_base v).toFinset, ∅, ?_,by simp,by simp,by simp⟩
   intro x hx
   simp at hx
   simp [Pole.atBase_inl,hx]
 | pin p ih =>
   obtain ⟨_,_,h⟩:=ih
   exact ⟨_,_,h.place,h.level,by simp,by simp⟩
 | anchor p ih =>
   obtain ⟨_,_,h⟩:=ih
   exact ⟨∅, _,by simp,h.level,h.time,h.const⟩
 | map₂ f hf p q ih ik =>
   obtain ⟨s,t,h⟩:=ih
   obtain ⟨s',t',k⟩:=ik
   refine ⟨s∪s',t∪t', ?_, ?_, ?_, ?_⟩
   · intro x hx
     simp only [Finset.mem_union,not_or] at hx
     rw [Pole.map₂_apply,h.place hx.1,k.place hx.2,hf]
   · intro c hc
     exact (Finset.mem_union.mp hc).elim (h.level c) (k.level c)
   · intro z hz
     rw [Pole.map₂_apply,h.time (fun c hc => hz c (Finset.mem_union_left _ hc)),
      k.time (fun c hc => hz c (Finset.mem_union_right _ hc)),hf]
   · intro z w hg hz
     rw [Pole.map₂_apply,Pole.map₂_apply,
      h.const hg (fun c hc => hz c (Finset.mem_union_left _ hc)),
      k.const hg (fun c hc => hz c (Finset.mem_union_right _ hc))]
lemma exists_partition_level (s:Finset Pole) (F:Level) (hs : ∀ p∈s,p.AtLevel F)
  {ε:ℝ} (hε:0<ε):
  ∃ t,Cell.Partition t F∧(∀ p∈s,p.Adapted t)∧(∀ c∈t,Cell.dur c≤ε):=by
 classical
 choose A B h using exists_tests F
 obtain ⟨t,ht,hd,hr,hc⟩:=TimeCell.exists_partition F (s.biUnion B) (by
  intro c h'
  obtain ⟨p,_,hp⟩:=Finset.mem_biUnion.mp h'
  exact (h p).level c hp) hε
 let u:=(s.biUnion A).image (Cell.place F)∪t.image Cell.time
 have mem (c):c∈u ↔
   (∃ v∈s.biUnion A,Cell.place F v=c)∨(∃ d∈t,Cell.time d=c):=by
  unfold u
  rw [Finset.mem_union,Finset.mem_image,Finset.mem_image]
 have uniq {c d:Cell} (hu:c∈u) (hu':d∈u) {x} (hx:x∈c.set) (hy:x∈d.set):
   c=d:=by
  cases x with
  | inl x =>
    rcases (mem _).mp hu with ⟨v,_,rfl⟩|⟨_,_,rfl⟩
    · rcases (mem _).mp hu' with ⟨w,_,rfl⟩|⟨_,_,rfl⟩
      · simp only [Cell.inl_mem_place] at hx hy
        rw [← hx, ← hy]
      · simp at hy
    · simp at hx
  | inr z =>
    rcases (mem _).mp hu with ⟨_,_,rfl⟩|⟨c,hc,rfl⟩
    · simp at hx
    rcases (mem _).mp hu' with ⟨_,_,rfl⟩|⟨d,hd',rfl⟩
    · simp at hy
    simp only [Cell.inr_mem_time] at hx hy
    have:c=d:=by_contra fun hn => Set.disjoint_left.mp (hd hc hd' hn) hx hy
    rw [this]
 refine ⟨u,⟨?_,fun _ h₁ _ h₂ hn =>
  Set.disjoint_left.mpr (fun _ hx hy => hn (uniq h₁ h₂ hx hy))⟩, ?_, ?_⟩
 · intro c hc'
   rcases (mem _).mp hc' with ⟨_,_,rfl⟩|⟨_,hd,rfl⟩
   · rfl
   · exact (ht _ hd).1
 · intro p hp
   have memB {c} (h:c∈B p):c∈s.biUnion B:=Finset.mem_biUnion.mpr ⟨p,hp,h⟩
   constructor
   · rintro (x|z) hout
     · exact (h p).place fun hx => hout (.place F (x.res F))
        ((mem _).mpr (.inl ⟨_,Finset.mem_biUnion.mpr ⟨p,hp,hx⟩,rfl⟩)) (by simp)
     · apply (h p).time
       intro c hc' hx
       obtain ⟨d,hd,hx⟩:=Set.mem_iUnion₂.mp (hc _ (memB hc') hx)
       exact hout (.time d) ((mem _).mpr (.inr ⟨_,hd,rfl⟩)) (by simpa)
   · intro d dh x hx
     rcases (mem _).mp dh with ⟨v,_,rfl⟩|⟨d,hd,rfl⟩
     · cases x with
       | inr => simp at hx
       | inl x =>
         apply (hs p hp).place
         simpa using hx
     cases x with
     | inl => simp at hx
     | inr z =>
       simp only [Cell.inr_mem_time] at hx
       let w:TimeAxis:=⟨d.mid,z.g⟩
       have hw:w∈d.set:=⟨d.center_mem.1,hx.2⟩
       refine ((h p).const (z:=z) (w:=w) rfl ?_).trans ((hs p hp).time ?_)
       · intro c hc'
         rcases hr c (memB hc') d hd with h | h
         · exact iff_of_false (Set.disjoint_left.mp h hx) (Set.disjoint_left.mp h hw)
         · exact iff_of_true (h.2 hx) (h.2 hw)
       · rw [← (ht d hd).1]
         exact TimeType.ext rfl (hw.2.trans d.res_center_g.symm)
 · intro c hc'
   rcases (mem _).mp hc' with ⟨_,_,rfl⟩|⟨_,hd,rfl⟩
   · exact hε.le
   · exact (ht _ hd).2.1
end PartitionImpl
section
open MeasureTheory
namespace Pole
lemma exists_partition_level (s:Finset Pole) (F:Level) (hs : ∀ p∈s,p.AtLevel F)
  {ε:ℝ} (hε:0<ε):
  ∃ t,Cell.Partition t F∧(∀ p∈s,p.Adapted t)∧(∀ c∈t,Cell.dur c≤ε):=by
 exact PartitionImpl.exists_partition_level s F hs hε
end Pole
lemma Cell.measurableSet (c:Cell):MeasurableSet c.set:=by
 exact PartitionImpl.measurableSet c
lemma Cell.measure_set (c:Cell):Label.μ c.set=ENNReal.ofReal c.mass:=by
 exact PartitionImpl.measure_set c
end
section
open MeasureTheory
namespace Pole
lemma exists_partition (s:Finset Pole):
  ∃ F t,Cell.Partition t F ∧ ∀ p∈s,p.Adapted t:=by
 obtain ⟨F,hF⟩:=((Filter.eventually_all_finset s).mpr (fun p _ => eventually_atLevel p)).exists
 obtain ⟨t,h,h',_⟩:=exists_partition_level s F hF zero_lt_one
 exact ⟨F,t,h,h'⟩
lemma exists_adapted (p:Pole) : ∃ F t,Cell.Partition t F∧p.Adapted t:=by
 simpa using exists_partition {p}
lemma exists_adapted₂ (p q:Pole) : ∃ F t,Cell.Partition t F∧p.Adapted t∧q.Adapted t:=by
 classical
 simpa using exists_partition {p,q}
lemma finite_range (p:Pole):(Set.range p.toFun).Finite:=by
 obtain ⟨_,t,_,h⟩:=p.exists_adapted
 exact ((t.finite_toSet.image _).insert _).subset h.range_subset
lemma induction {motive:Pole → Prop} (p:Pole) (zero:motive 0)
  (cell : ∀ (c:Cell) (r:ℝ),motive (r•c.pole))
  (add : ∀ p q,motive p → motive q → motive (p+q)):motive p:=by
 obtain ⟨_,t,hs,h⟩:=p.exists_adapted
 rw [h.expand hs]
 exact Finset.sum_induction _ motive add zero (fun _ _ => cell _ _)
lemma integrable (p:Pole):Integrable p Label.μ:=by
 induction p using induction with
 | zero => exact integrable_zero _ _ _
 | add p q hp hq => exact hp.add hq
 | cell c r =>
   apply Integrable.smul r (f:=c.pole.toFun)
   exact (integrable_indicator_iff c.measurableSet).mpr
    (integrableOn_const (by rw [c.measure_set]; simp))
lemma measurable (p:Pole):Measurable p:=by
 induction p using induction with
 | zero => exact measurable_const
 | add p q hp hq => exact hp.add hq
 | cell c r =>
   exact (measurable_const.indicator c.measurableSet).const_mul _
def widthLinear:Pole →ₗ[ℝ] ℝ where
 toFun:=width
 map_add' p q:=integral_add p.integrable q.integrable
 map_smul' c p:=integral_smul c p
@[simp] lemma widthLinear_apply (p:Pole):widthLinear p=p.width:=rfl
@[simp] lemma width_zero:width 0=0:=widthLinear.map_zero
@[simp] lemma width_add (p q:Pole):width (p+q)=p.width+q.width:=
 widthLinear.map_add _ _
@[simp] lemma width_neg (p:Pole):width (-p) = -p.width:=widthLinear.map_neg _
@[simp] lemma width_sub (p q:Pole):width (p-q)=p.width-q.width:=
 widthLinear.map_sub _ _
@[simp] lemma width_smul (r:ℝ) (p:Pole):width (r•p)=r*p.width:=
 widthLinear.map_smul _ _
@[simp] lemma width_sum {ι:Type*} (s:Finset ι) (f:ι → Pole):
  width (∑ i∈s,f i) = ∑ i∈s,width (f i):=map_sum widthLinear _ _
end Pole
@[simp] lemma Cell.width_pole (c:Cell):c.pole.width=c.mass:=
 (integral_indicator_one c.measurableSet).trans <| by
  rw [measureReal_def,c.measure_set,ENNReal.toReal_ofReal c.mass_pos.le]
@[simp] lemma TimeCell.width_pole (c:TimeCell):c.pole.width=c.mass:=
 (Cell.time c).width_pole
lemma Cell.width_step (s:Finset Cell) (f):
  (Cell.step s f).width = ∑ c∈s,f c*c.mass:=by simp [Cell.step]
namespace Pole
variable {p q:Pole}
lemma Adapted.width_eq {s F} (hp:p.Adapted s) (hs:Cell.Partition s F):
  p.width = ∑ c∈s,p c.center*c.mass:=
 (congrArg width (hp.expand hs)).trans (Cell.width_step _ _)
lemma strictMono_width:StrictMono width:=by
 intro p q hpq
 obtain ⟨F,s,hs,hp,hq⟩:=exists_adapted₂ p q
 have hw : ∃ c∈s,p c.center<q c.center:=by
  by_contra! hn
  exact hpq.not_ge ((hq.le_iff hp).mpr hn)
 obtain ⟨c,hc,hc'⟩:=hw
 rw [hp.width_eq hs,hq.width_eq hs]
 exact Finset.sum_lt_sum (fun d _ => mul_le_mul_of_nonneg_right (hpq.le _) d.mass_pos.le)
  ⟨c,hc,mul_lt_mul_of_pos_right hc' c.mass_pos⟩
lemma width_le_width (h:p≤q):p.width≤q.width:=strictMono_width.monotone h
lemma width_nonneg (h:0≤p):0≤p.width:=by simpa using width_le_width h
lemma width_pos (h:0<p):0<p.width:=by simpa using strictMono_width h
lemma eq_of_le_of_width_ge (h:p≤q) (hw:q.width≤p.width):p=q:=by
 by_contra hn
 exact (strictMono_width (lt_of_le_of_ne h hn)).not_ge hw
end Pole
namespace Pole
lemma width_eq_add (p:Pole):
  p.width=(∫ x,p (.inl x) ∂AbsPlace.μ) + ∫ z,p (.inr z):=by
 have h:=p.integrable
 rw [Label.μ,integrable_add_measure] at h
 rw [width,Label.μ,integral_add_measure h.1 h.2,
  Label.measurableEmbedding_inl.integral_map,Label.measurableEmbedding_inr.integral_map]
lemma anchor_width (p:Pole):p.anchor.width = ∫ z,p (.inr z):=by
 rw [width_eq_add]; simp
@[simp] lemma width_atBase (v:Place ℚ):(atBase v).width=1:=by
 have h:MeasurableSet (Label.baseSet v):=
  (measurableSet_singleton v |>.preimage AbsPlace.continuous_base.measurable).inl_image
 exact (integral_indicator_one h).trans (by
  simp [measureReal_def,Label.measure,Label.baseSet,Sum.inl_injective.preimage_image])
@[simp] lemma width_H:H.width=1:=width_atBase _
end Pole
end
namespace Pole
section
variable {p q:Pole}
lemma pin_add_anchor (p:Pole):p.pin+p.anchor=p:=by
 apply ext' <;> simp
@[simp] lemma isPin_pin (p:Pole):p.pin.IsPin:=fun _ => rfl
@[simp] lemma isAnchor_anchor (p:Pole):p.anchor.IsAnchor:=fun _ => rfl
lemma IsPin.pin_eq (h:p.IsPin):p.pin=p:=ext' (fun _ => rfl) (fun z => (h z).symm)
lemma IsAnchor.anchor_eq (h:p.IsAnchor):p.anchor=p:=
 ext' (fun x => (h x).symm) (fun _ => rfl)
lemma IsPin.anchor_eq (h:p.IsPin):p.anchor=0:=ext' (fun _ => rfl) (fun z => h z)
lemma IsAnchor.pin_eq (h:p.IsAnchor):p.pin=0:=ext' (fun x => h x) (fun _ => rfl)
namespace IsPin
@[simp] lemma zero:(0:Pole).IsPin:=fun _ => rfl
lemma map₂ (hp:p.IsPin) (hq:q.IsPin) (f hf):(p.map₂ f hf q).IsPin:=
 fun _ => by rw [map₂_apply,hp _,hq _,hf]
variable (hp:p.IsPin) (hq:q.IsPin)
include hp
lemma map (f:ℝ → ℝ) (hf):(p.map f hf).IsPin:=hp.map₂ hp _ hf
lemma neg:(-p).IsPin:=hp.map _ neg_zero
lemma smul (a:ℝ):(a•p).IsPin:=hp.map _ (smul_zero _)
include hq
lemma add:(p+q).IsPin:=hp.map₂ hq _ (add_zero _)
lemma sub:(p-q).IsPin:=hp.map₂ hq _ (sub_zero _)
lemma mul:(p*q).IsPin:=hp.map₂ hq _ (mul_zero _)
lemma inf:(p⊓q).IsPin:=hp.map₂ hq _ (min_self _)
lemma sup:(p⊔q).IsPin:=hp.map₂ hq _ (max_self _)
omit hp hq
lemma sum {ι:Type*} {s:Finset ι} {f:ι → Pole} (h : ∀ i∈s,(f i).IsPin):
  (∑ i∈s,f i).IsPin:=
 Finset.sum_induction _ (fun x:Pole => x.IsPin) (fun _ _ => add) zero h
end IsPin
namespace IsAnchor
@[simp] lemma zero:(0:Pole).IsAnchor:=fun _ => rfl
lemma map₂ (hp:p.IsAnchor) (hq:q.IsAnchor) (f hf):(p.map₂ f hf q).IsAnchor:=
 fun _ => by rw [map₂_apply,hp _,hq _,hf]
variable (hp:p.IsAnchor) (hq:q.IsAnchor)
include hp
lemma map (f:ℝ → ℝ) (hf):(p.map f hf).IsAnchor:=hp.map₂ hp _ hf
lemma smul (a:ℝ):(a•p).IsAnchor:=hp.map _ (smul_zero _)
include hq
lemma add:(p+q).IsAnchor:=hp.map₂ hq _ (add_zero _)
lemma sup:(p⊔q).IsAnchor:=hp.map₂ hq _ (max_self _)
omit hp hq
lemma sum {ι:Type*} {s:Finset ι} {f:ι → Pole} (h : ∀ i∈s,(f i).IsAnchor):
  (∑ i∈s,f i).IsAnchor:=
 Finset.sum_induction _ (fun x:Pole => x.IsAnchor) (fun _ _ => add) zero h
end IsAnchor
section
variable (p q)
@[simp] lemma pin_zero:(0:Pole).pin=0:=by apply ext' <;> simp
@[simp] lemma pin_neg:(-p).pin = -p.pin:=by apply ext' <;> simp
@[simp] lemma pin_smul (a:ℝ):(a•p).pin=a•p.pin:=by apply ext' <;> simp
@[simp] lemma pin_add:(p+q).pin=p.pin+q.pin:=by apply ext' <;> simp
@[simp] lemma pin_sub:(p-q).pin=p.pin-q.pin:=by apply ext' <;> simp
@[simp] lemma pin_mul:(p*q).pin=p.pin*q.pin:=by apply ext' <;> simp
@[simp] lemma pin_inf:(p⊓q).pin=p.pin⊓q.pin:=by apply ext' <;> simp
@[simp] lemma pin_sup:(p⊔q).pin=p.pin⊔q.pin:=by apply ext' <;> simp
@[simp] lemma pin_sum {ι:Type*} (s:Finset ι) (f:ι → Pole):
  (∑ i∈s,f i).pin = ∑ i∈s,(f i).pin:=by apply ext' <;> simp
@[simp] lemma pin_pin:p.pin.pin=p.pin:=by apply ext' <;> simp
@[simp] lemma anchor_pin:p.pin.anchor=0:=by apply ext' <;> simp
@[simp] lemma anchor_zero:(0:Pole).anchor=0:=by apply ext' <;> simp
@[simp] lemma anchor_neg:(-p).anchor = -p.anchor:=by apply ext' <;> simp
@[simp] lemma anchor_smul (a:ℝ):(a•p).anchor=a•p.anchor:=by apply ext' <;> simp
@[simp] lemma anchor_add:(p+q).anchor=p.anchor+q.anchor:=by apply ext' <;> simp
@[simp] lemma anchor_sub:(p-q).anchor=p.anchor-q.anchor:=by apply ext' <;> simp
@[simp] lemma anchor_mul:(p*q).anchor=p.anchor*q.anchor:=by apply ext' <;> simp
@[simp] lemma anchor_inf:(p⊓q).anchor=p.anchor⊓q.anchor:=by apply ext' <;> simp
@[simp] lemma anchor_sup:(p⊔q).anchor=p.anchor⊔q.anchor:=by apply ext' <;> simp
@[simp] lemma anchor_sum {ι:Type*} (s:Finset ι) (f:ι → Pole):
  (∑ i∈s,f i).anchor = ∑ i∈s,(f i).anchor:=by apply ext' <;> simp
@[simp] lemma pin_anchor:p.anchor.pin=0:=by apply ext' <;> simp
@[simp] lemma anchor_anchor:p.anchor.anchor=p.anchor:=by apply ext' <;> simp
end
lemma pin_mono:Monotone pin:=Monotone.of_map_inf pin_inf
lemma anchor_mono:Monotone anchor:=Monotone.of_map_inf anchor_inf
lemma pin_nonneg (hp:0≤p):0≤p.pin:=by simpa using pin_mono hp
lemma anchor_nonneg (hp:0≤p):0≤p.anchor:=by simpa using anchor_mono hp
lemma le_parts:p≤q ↔ p.pin≤q.pin∧p.anchor≤q.anchor:=
 ⟨fun h => ⟨pin_mono h,anchor_mono h⟩,fun ⟨hp,hq⟩ => by
  rw [← p.pin_add_anchor, ← q.pin_add_anchor]; exact add_le_add hp hq⟩
lemma pin_le (hp:0≤p):p.pin≤p:=le_parts.mpr (by simp [anchor_nonneg hp])
section down
variable (p q) (F:Level) (v:Place F)
lemma down_mono (h:p≤q):p.down F v≤q.down F v:=by
 rw [down_eq,down_eq]; apply h
@[simp] lemma down_zero:(0:Pole).down F v=0:=by rw [down_eq]; rfl
@[simp] lemma down_neg:(-p).down F v = -p.down F v:=by simp [down_eq]
@[simp] lemma down_add:(p+q).down F v=p.down F v+q.down F v:=by simp [down_eq]
@[simp] lemma down_sub:(p-q).down F v=p.down F v-q.down F v:=by simp [down_eq]
@[simp] lemma down_smul (r:ℝ):(r•p).down F v=r*p.down F v:=by simp [down_eq]
@[simp] lemma down_mul:(p*q).down F v=p.down F v*q.down F v:=by simp [down_eq]
@[simp] lemma down_inf:(p⊓q).down F v=p.down F v⊓q.down F v:=by simp [down_eq]
@[simp] lemma down_sup:(p⊔q).down F v=p.down F v⊔q.down F v:=by simp [down_eq]
@[simp] lemma down_sum {ι:Type*} (s:Finset ι) (f:ι → Pole):
  (∑ i∈s,f i).down F v = ∑ i∈s,(f i).down F v:=by simp [down_eq]
@[simp] lemma down_pin:p.pin.down F v=p.down F v:=by simp [down_eq]
@[simp] lemma down_anchor:p.anchor.down F v=0:=by simp [down_eq]
open Classical in
lemma down_atBase (w:Place ℚ):
  (atBase w).down F v=if v.below ℚ=w then 1 else 0:=by
 simp [down_eq,atBase_inl]
open Classical in
lemma down_place (w:Place F):
  (Cell.place F w).pole.down F v=if v=w then 1 else 0:=by
 simp [down_eq,Cell.place_pole_inl]
end down
lemma down_nonneg {F:Level} (hp:0≤p) (v:Place F):0≤p.down F v:=by
 rw [down_eq]; apply hp
section level
variable (F:Level) (f:Place F →₀ ℝ)
@[simp] lemma isPin_ofPlaces:(ofPlaces F f).IsPin:=
 IsPin.sum (fun _ _ => (Cell.isPin_place _ _).smul _)
@[simp] lemma atLevel_ofPlaces:(ofPlaces F f).AtLevel F:=
 AtLevel.sum (fun _ _ => (Cell.atLevel _).smul _)
@[simp] lemma width_ofPlaces:
  (ofPlaces F f).width=f.sum (fun v r => r*F.mass v):=by
 simp [ofPlaces,Finsupp.sum]
@[simp] lemma down_ofPlaces (v):(ofPlaces F f).down F v=f v:=by
 classical
 simp [ofPlaces,Finsupp.sum,down_place]
 exact Eq.symm
@[simp] lemma ofPlaces_inl (x):ofPlaces F f (.inl x)=f (x.res F):=by
 rw [← (atLevel_ofPlaces F f).down_res,down_ofPlaces]
@[simp] lemma ofPlaces_inr (z):ofPlaces F f (.inr z)=0:=isPin_ofPlaces F f z
@[simp] lemma ofPlaces_single (v:Place F) (r:ℝ):
  ofPlaces F (Finsupp.single v r)=r•(Cell.place F v).pole:=by
 simp [ofPlaces]
end level
section uniform
variable (f:Place ℚ →₀ ℝ)
@[simp] lemma isPin_uniform:(uniform f).IsPin:=
 IsPin.sum (fun _ _ => (isPin_atBase _).smul _)
@[simp] lemma atLevel_uniform (F):(uniform f).AtLevel F:=
 AtLevel.sum (fun _ _ => (atLevel_atBase _ _).smul _)
@[simp] lemma width_uniform:(uniform f).width=f.sum (fun _ r => r):=by
 simp [uniform,Finsupp.sum]
@[simp] lemma uniform_inl (x):uniform f (.inl x)=f x.base:=by
 classical
 simp [uniform,Finsupp.sum,atBase_inl]
 exact Eq.symm
@[simp] lemma uniform_inr (z):uniform f (.inr z)=0:=isPin_uniform f z
@[simp] lemma down_uniform (F:Level) (v:Place F):
  (uniform f).down F v=f (v.below ℚ):=by simp [down_eq]
@[simp] lemma uniform_single (v:Place ℚ) (r:ℝ):
  uniform (Finsupp.single v r)=r•atBase v:=by simp [uniform]
@[simp] lemma uniform_zero:uniform 0=0:=by simp [uniform]
variable (g:Place ℚ →₀ ℝ)
@[simp] lemma uniform_add:uniform (f+g)=uniform f+uniform g:=by apply ext' <;> simp
@[simp] lemma uniform_neg:uniform (-f) = -uniform f:=by apply ext' <;> simp
@[simp] lemma uniform_sub:uniform (f-g)=uniform f-uniform g:=by apply ext' <;> simp
@[simp] lemma uniform_smul (r:ℝ):uniform (r•f)=r•uniform f:=by apply ext' <;> simp
end uniform
def baseSupport (p:Pole):Set (Place ℚ):=
 AbsPlace.base '' {x | p (.inl x)≠0}
lemma mem_baseSupport {x} (h:p (.inl x)≠0):x.base∈p.baseSupport:=
 ⟨x,h,rfl⟩
lemma finite_baseSupport (p:Pole):p.baseSupport.Finite:=by
 induction p using induction with
 | zero => simp [baseSupport]
 | cell c r =>
   cases c with
   | time => simp [baseSupport]
   | place F v =>
     apply (Set.finite_singleton (v.below ℚ)).subset
     rintro _ ⟨x,hx,rfl⟩
     by_cases h:x.res F=v
     · subst v; simp
     · exact (hx (by simp [h])).elim
 | add p q hp hq =>
   apply (hp.union hq).subset
   rintro _ ⟨x,hx,rfl⟩
   by_cases h:p (.inl x)=0
   · right; exact mem_baseSupport (by simpa [h] using hx)
   · left; exact mem_baseSupport h
lemma finite_support_down (p:Pole) (F:Level):
  (Function.support (p.down F)).Finite:=by
 apply (p.finite_baseSupport.biUnion (fun v _ => F.finite_base v)).subset
 intro v hv
 have h:p (.inl (F.above v))≠0:=by rw [← down_eq]; exact hv
 exact Set.mem_biUnion (mem_baseSupport h) (by simp)
def downFinsupp (p:Pole) (F:Level):Place F →₀ ℝ:=
 Finsupp.ofSupportFinite _ (p.finite_support_down F)
@[simp] lemma downFinsupp_apply (p:Pole) (F:Level) (v):
  p.downFinsupp F v=p.down F v:=rfl
lemma AtLevel.pin_eq_ofPlaces {F} (hp:p.AtLevel F):
  p.pin=ofPlaces F (p.downFinsupp F):=by
 apply ext' <;> simp [hp.down_res]
lemma AtLevel.width_pin {F} (hp:p.AtLevel F):
  p.pin.width = ∑ᶠ v:Place F,p.down F v*F.mass v:=by
 rw [hp.pin_eq_ofPlaces,width_ofPlaces]
 rw [Finsupp.sum]
 simp only [downFinsupp_apply]
 refine (finsum_eq_sum_of_support_subset _ ?_).symm
 intro v hv
 rw [Finset.mem_coe,Finsupp.mem_support_iff,downFinsupp_apply]
 exact left_ne_zero_of_mul hv
end
section
lemma exists_bound (p:Pole) : ∃ B:ℝ,0≤B ∧ ∀ x, |p x| ≤ B:=by
 obtain ⟨B,h⟩:=((p.finite_range.image abs).insert 0).bddAbove
 exact ⟨B,h (Set.mem_insert _ _),fun x => h (Set.mem_insert_of_mem _ ⟨_,⟨x,rfl⟩,rfl⟩)⟩
lemma exists_timeBound (p:Pole):
  ∃ B:ℝ,0≤B ∧ ∀ z:TimeAxis,p (.inr z)≠0 → |z.t| < B:=by
 induction p using induction with
 | zero => exact ⟨0,le_rfl,by simp⟩
 | cell c r =>
   cases c with
   | place => exact ⟨0,le_rfl,by simp⟩
   | time t =>
     refine ⟨|t.a|+|t.b|+1,by positivity, ?_⟩
     intro z hz
     have h:z∈t.set:=by_contra fun hn => hz (by simp [hn])
     have ha:=abs_le.mp (le_refl |t.a|)
     have hb:=abs_le.mp (le_refl |t.b|)
     exact abs_lt.mpr ⟨by linarith [h.1.1],by linarith [h.1.2]⟩
 | add p q hp hq =>
   obtain ⟨B,hB,hp⟩:=hp
   obtain ⟨C,_,hq⟩:=hq
   refine ⟨max B C,hB.trans (le_max_left ..), ?_⟩
   intro z hz
   by_cases h:p (.inr z)=0
   · exact lt_max_of_lt_right (hq z (by simpa [h] using hz))
   · exact lt_max_of_lt_left (hp z h)
def band (a b:ℝ):Pole:=
 ofFun (Sum.elim (0:AbsPlace → ℝ) (fun z:TimeAxis => if z.t∈Set.Ico a b then 1 else 0))
lemma band_of_ge {a b} (h:b≤a):band a b=0:=by
 apply ofFun_eq
 rintro (x|z)
 · rfl
 · simp [Set.Ico_eq_empty_of_le h]
private lemma band_sum_aux (F:Level) {a b:ℝ} (h:a<b):
  ∀ x,(∑ᶠ g:F.G,TimeCell.pole ⟨F,g,a,b,h⟩) x =
   Sum.elim (0:AbsPlace → ℝ) (fun z:TimeAxis => if z.t∈Set.Ico a b then 1 else 0) x:=by
 classical
 let:=Fintype.ofFinite F.G
 rw [finsum_eq_sum_of_fintype]
 rintro (x|z)
 · simp
 · rw [sum_apply,Finset.sum_eq_single (F.res z.g)]
   · simp [TimeCell.pole_inr,TimeCell.mem_set]
   · intro g _ hn
     simp [TimeCell.pole_inr,TimeCell.mem_set,Ne.symm hn]
   · simp
lemma band_eq_sum (F:Level) {a b:ℝ} (h:a<b):
  band a b = ∑ᶠ g:F.G,TimeCell.pole ⟨F,g,a,b,h⟩:=
 ofFun_eq _ (band_sum_aux F h)
lemma band_apply (a b) (x):
  band a b x=Sum.elim (0:AbsPlace → ℝ) (fun z:TimeAxis => if z.t∈Set.Ico a b then 1 else 0) x:=by
 rcases le_or_gt b a with h|h
 · rw [band_of_ge h]
   cases x <;> simp [Set.Ico_eq_empty_of_le h]
 obtain ⟨F⟩:Nonempty Level:=inferInstance
 rw [band_eq_sum F h]
 exact band_sum_aux F h x
@[simp] lemma width_band (a b):(band a b).width=(b-a)⁺ := by
 rcases le_or_gt b a with h|h
 · rw [band_of_ge h,width_zero,posPart_eq_zero.mpr (sub_nonpos.mpr h)]
 obtain ⟨F⟩:Nonempty Level:=inferInstance
 let:=Fintype.ofFinite F.G
 rw [band_eq_sum F h,finsum_eq_sum_of_fintype,
   posPart_eq_self.mpr (sub_nonneg.mpr h.le)]
 simp [TimeCell.mass,TimeCell.dur, ← Nat.card_eq_fintype_card,F.card_G]
 exact mul_div_cancel₀ _ (by exact_mod_cast F.degree_pos.ne')
@[simp] lemma band_inl (a b x):band a b (.inl x)=0:=band_apply a b (.inl x)
lemma band_inr (a b z):
  band a b (.inr z)=if z.t∈Set.Ico a b then 1 else 0:=band_apply a b (.inr z)
@[simp] lemma isAnchor_band (a b):(band a b).IsAnchor:=band_inl a b
@[simp] lemma atLevel_band (a b F):(band a b).AtLevel F where
 place _ _ _:=by simp
 time _ _ h:=by
  have ht:=congrArg TimeType.t h
  simp only [Level.resTime_t] at ht
  simp [band_inr,ht]
end
end Pole
section
namespace Pole
variable {F:Level}
private lemma exists_growth_coe (a:F):
  ∃ f:Place F →₀ ℝ,growth a=ofPlaces F f ∧
  ∀ v,f v=Real.log ‖algebraMap F v.Completion a‖ := by
 let f:=Finsupp.ofSupportFinite _ (Place.hasFiniteSupport_log_norm a)
 refine ⟨f,ofFun_eq _ ?_,fun _ => rfl⟩
 rintro (x|z)
 · rw [ofPlaces_inl,Sum.elim_inl,AbsPlace.abs_coe]
   rfl
 · rw [ofPlaces_inr]
   rfl
lemma growth_inl (a) (x):growth a (.inl x)=Real.log (x.abs a):=by
 obtain ⟨F,a,rfl⟩:=Level.exists_coe a
 obtain ⟨_,h,hf⟩:=exists_growth_coe a
 rw [h,ofPlaces_inl,hf,x.abs_coe]
@[simp] lemma isPin_growth (a):(growth a).IsPin:=by
 obtain ⟨F,a,rfl⟩:=Level.exists_coe a
 obtain ⟨_,h,_⟩:=exists_growth_coe a
 rw [h]; apply isPin_ofPlaces
@[simp] lemma growth_inr (a z):growth a (.inr z)=0:=isPin_growth a z
lemma growth_atLevel (a:F):(growth a).AtLevel F:=by
 obtain ⟨_,h,_⟩:=exists_growth_coe a
 rw [h]; apply atLevel_ofPlaces
lemma down_growth (a:F) (v:Place F):
  (growth a).down F v=Real.log ‖algebraMap F v.Completion a‖ := by
 rw [down_eq,growth_inl,AbsPlace.abs_coe,Level.res_above]
@[simp] lemma width_growth (a):(growth a).width=0:=by
 obtain ⟨F,a,rfl⟩:=Level.exists_coe a
 rw [← (isPin_growth _).pin_eq,(growth_atLevel a).width_pin]
 simp_rw [down_growth,Level.mass, ← mul_div_assoc,mul_comm (Real.log _)]
 simp_rw [div_eq_mul_inv]
 rw [← finsum_mul,Place.product_formula_log,zero_mul]
@[simp] lemma growth_zero:growth 0=0:=by apply ext' <;> simp [growth_inl]
@[simp] lemma growth_one:growth 1=0:=by apply ext' <;> simp [growth_inl]
@[simp] lemma growth_neg (a):growth (-a)=growth a:=by apply ext' <;> simp [growth_inl]
lemma growth_mul {a b} (ha:a≠0) (hb:b≠0):growth (a*b)=growth a+growth b:=by
 apply ext'
 · intro x; simp [growth_inl,Real.log_mul,ha,hb]
 · simp
@[simp] lemma growth_inv (a):growth a⁻¹ = -growth a:=by apply ext' <;> simp [growth_inl]
lemma growth_div {a b} (ha:a≠0) (hb:b≠0):growth (a/b)=growth a-growth b:=by
 rw [div_eq_mul_inv,growth_mul ha (inv_ne_zero hb),growth_inv,sub_eq_add_neg]
lemma growth_pow (a) (n:ℕ):growth (a^n)=n•growth a:=by
 apply ext' <;> simp [growth_inl,Real.log_pow]
lemma growth_zpow (a) (n:ℤ):growth (a^n)=n•growth a:=by
 apply ext' <;> simp [growth_inl,Real.log_zpow]
lemma growth_eq_zero_of_pow_eq_one {a} {n:ℕ} (hn:n≠0) (h:a^n=1):
  growth a=0:=by
 have hh:=growth_pow a n
 rw [h,growth_one] at hh
 apply Pole.ext; intro x
 simpa [hn] using congrArg (eval x) hh.symm
open Classical in
lemma H_inl (x:AbsPlace):H (.inl x)=if x.IsArch then 1 else 0:=
 atBase_inl _ _
def Fits (p:Pole) (a:Qbar):Prop := ∀ x:AbsPlace,x.abs a≤Real.exp (p (.inl x))
variable {a b:Qbar} {p q:Pole}
lemma fits_iff (ha:a≠0):p.Fits a ↔ growth a≤p.pin:=by
 simp [Fits,le_iff,growth_inl,Real.log_le_iff_le_exp,AbsoluteValue.pos_iff,ha]
namespace Fits
@[simp] lemma zero (p):Fits p 0:=by intro; simp [Real.exp_nonneg]
lemma one:Fits 0 1:=by intro; simp
lemma self (a):Fits (growth a) a:=by
 rcases eq_or_ne a 0 with rfl|ha
 · exact zero _
 rw [fits_iff ha,(isPin_growth _).pin_eq]
lemma mono (h:p.Fits a) (hle:p≤q):q.Fits a:=
 fun x => (h x).trans (Real.exp_le_exp.mpr (hle _))
lemma neg (h:p.Fits a):p.Fits (-a):=fun x => by simpa using h x
lemma mul (h:p.Fits a) (k:q.Fits b):(p+q).Fits (a*b):=by
 intro x
 rw [map_mul,add_apply,Real.exp_add]
 exact mul_le_mul (h x) (k x) (x.abs.nonneg _) (Real.exp_nonneg _)
lemma pow (h:p.Fits a) (n:ℕ):(n•p).Fits (a^n):=by
 induction n with
 | zero => simpa using one
 | succ n ih => rw [pow_succ,succ_nsmul]; exact ih.mul h
lemma sum {ι:Type*} {s:Finset ι} {f:ι → Qbar} (h : ∀ i∈s,p.Fits (f i)):
  (p+Real.log s.card•H).Fits (∑ i∈s,f i):=by
 rcases s.eq_empty_or_nonempty with rfl|hs
 · rw [Finset.sum_empty]
   exact zero _
 intro x
 rw [add_apply,smul_apply,H_inl]
 split
 · rw [mul_one,Real.exp_add,Real.exp_log (by exact_mod_cast hs.card_pos),mul_comm]
   exact (x.abs.sum_le ..).trans (by simpa using Finset.sum_le_sum (fun i hi => h i hi x))
 · rename_i hx
   rw [mul_zero,add_zero]
   exact AbsPlace.abs_sum_le_of_not_isArch hx (Real.exp_nonneg _) (fun i hi => h i hi x)
lemma add (h:p.Fits a) (k:p.Fits b):(p+Real.log 2•H).Fits (a+b):=by
 let f:Fin 2 → Qbar:=fun i => if i=0 then a else b
 have hf : ∀ i∈Finset.univ,p.Fits (f i):=by
  intro i _
  unfold f; split; exact h; exact k
 simpa [f,Fin.sum_univ_two] using sum hf
lemma sub (h:p.Fits a) (k:p.Fits b):(p+Real.log 2•H).Fits (a-b):=by
 rw [sub_eq_add_neg]; exact h.add k.neg
lemma width_nonneg (h:p.Fits a) (ha:a≠0):0≤p.pin.width:=by
 simpa using width_le_width ((fits_iff ha).mp h)
lemma growth_le (h:p.Fits a) (hp:0≤p):growth a≤p:=by
 rcases eq_or_ne a 0 with rfl|ha
 · simpa
 exact ((fits_iff ha).mp h).trans (pin_le hp)
lemma hgt_le (h:p.Fits a) (hp:0≤p):hgt a≤p.width:=
 width_le_width (sup_le (h.growth_le hp) hp)
end Fits
lemma fits_posPart_growth (a):(growth a)⁺.Fits a:=(Fits.self a).mono le_sup_left
lemma posPart_growth_intCast (n:ℤ):
  (growth n)⁺ = Real.log |(n:ℝ)| • H:=by
 obtain rfl|hn:=eq_or_ne n 0
 · simp
 apply Pole.ext; rintro (x|z)
 · rw [posPart_apply,growth_inl,smul_apply,H_inl]
   split
   · rename_i hx
     rw [hx.abs_intCast,mul_one,posPart_eq_self]
     exact Real.log_nonneg (by exact_mod_cast Int.one_le_abs hn)
   · rename_i hx
     rw [mul_zero,posPart_eq_zero]
     exact Real.log_nonpos (x.abs.nonneg _) (AbsPlace.abs_intCast_le_one hx _)
 · simp [H]
lemma posPart_growth_natCast (n:ℕ):(growth n)⁺ = Real.log n•H:=by
 simpa using posPart_growth_intCast n
lemma fits_natCast (n:ℕ):(Real.log n•H).Fits n:=
 posPart_growth_natCast n ▸ fits_posPart_growth _
end Pole
open Pole
lemma hgt_nonneg (a):0≤hgt a:=width_nonneg (posPart_nonneg _)
@[simp] lemma hgt_zero:hgt 0=0:=by simp [hgt]
@[simp] lemma hgt_one:hgt 1=0:=by simp [hgt]
@[simp] lemma hgt_neg (a):hgt (-a)=hgt a:=by simp [hgt]
@[simp] lemma hgt_intCast (n:ℤ):hgt n=Real.log |(n:ℝ)| := by simp [hgt,posPart_growth_intCast]
@[simp] lemma hgt_natCast (n:ℕ):hgt n=Real.log n:=by simp [hgt,posPart_growth_natCast]
lemma hgt_eq_zero_of_pow_eq_one {a} {n:ℕ} (hn:n≠0) (h:a^n=1):hgt a=0:=by
 simp [hgt,growth_eq_zero_of_pow_eq_one hn h]
lemma width_negPart_growth (a):(growth a)⁻.width=hgt a:=by
 have h:=congrArg width (posPart_sub_negPart (growth a))
 rw [width_sub,width_growth] at h
 exact (sub_eq_zero.mp h).symm
@[simp] lemma hgt_inv (a):hgt a⁻¹=hgt a:=by
 rw [hgt,growth_inv,posPart_neg]
 exact width_negPart_growth a
lemma hgt_pow (a) (n:ℕ):hgt (a^n)=n*hgt a:=by
 have e:(growth (a^n))⁺ = (n:ℝ)•(growth a)⁺ := by
  apply Pole.ext; intro x
  simp [growth_pow,posPart_def,mul_max_of_nonneg _ _ (Nat.cast_nonneg n)]
 rw [hgt,hgt,e,width_smul]
lemma hgt_mul_le (a b):hgt (a*b)≤hgt a+hgt b:=by
 unfold hgt
 rw [← width_add]
 exact ((fits_posPart_growth a).mul (fits_posPart_growth b)).hgt_le
  (add_nonneg (posPart_nonneg _) (posPart_nonneg _))
lemma hgt_add_le (a b):hgt (a+b)≤hgt a+hgt b+Real.log 2:=by
 have ha:=fits_posPart_growth a
 have hb:=fits_posPart_growth b
 let p:=(growth a)⁺ + (growth b)⁺
 have hf:(p+Real.log 2•H).Fits (a+b):=
  (ha.mono (le_add_of_nonneg_right (posPart_nonneg _))).add
   (hb.mono (le_add_of_nonneg_left (posPart_nonneg _)))
 have hp:0≤p:=add_nonneg (posPart_nonneg _) (posPart_nonneg _)
 simpa [p,hgt] using hf.hgt_le (add_nonneg hp
  (smul_nonneg (Real.log_nonneg (by norm_num)) H_nonneg))
lemma AbsPlace.finite_range_abs (a:Qbar):(Set.range fun x:AbsPlace => x.abs a).Finite:=by
 rcases eq_or_ne a 0 with rfl|ha
 · simp
 apply ((growth a).finite_range.image Real.exp).subset
 rintro _ ⟨x,rfl⟩
 exact ⟨_,⟨.inl x,rfl⟩,by rw [growth_inl,Real.exp_log ((x.abs.pos_iff).mpr ha)]⟩
end
end BSD.P2
section
lemma BSD.P2.AbsPlace.IsArch.not_nonarch {v:BSD.P2.AbsPlace} (hv:v.IsArch):
  ¬ IsNonarchimedean v.abs:=by
 intro h
 have ht:v.abs (↑(2:ℕ))≤1:=h.apply_natCast_le_one (by simp) (map_one _)
 rw [hv.abs_natCast] at ht
 norm_num at ht
namespace BSD.P2.Sec
open Finset
open scoped Classical
variable {ι:Type} {P:ι → Pencil}
variable (v:AbsPlace)
def l1 (s:Sec P):ℝ:=
 if IsNonarchimedean v.abs then
  (insert (MMon.one P) s.support).sup' (insert_nonempty ..)
   (fun m => v.abs (s.coeff m))
 else ∑ m∈s.support,v.abs (s.coeff m)
lemma l1_eq_sum (hv : ¬IsNonarchimedean v.abs) (s:Sec P):
  s.l1 v = ∑ m∈s.support,v.abs (s.coeff m):=ite_eq_right hv
lemma l1_eq_sum_of_subset (hv : ¬IsNonarchimedean v.abs) (s:Sec P)
  {t:Finset _} (ht:s.support⊆t):
  s.l1 v = ∑ m∈t,v.abs (s.coeff m):=by
 rw [l1_eq_sum v hv]
 exact sum_subset ht (by simp [mem_support])
lemma exists_l1 (hv:IsNonarchimedean v.abs) (s:Sec P):
  ∃ m,s.l1 v=v.abs (s.coeff m):=by
 rw [l1,ite_eq_left hv]
 obtain ⟨m,_,h⟩:=exists_mem_eq_sup' (insert_nonempty (MMon.one P) s.support)
  (fun m => v.abs (s.coeff m))
 exact ⟨m,h⟩
lemma l1_nonneg (s : Sec P) : 0 ≤ s.l1 v := by
 by_cases hv:IsNonarchimedean v.abs
 · obtain ⟨_,h⟩:=exists_l1 v hv s
   rw [h]; exact v.abs.nonneg _
 · rw [l1_eq_sum v hv]
   exact sum_nonneg (fun _ _ => v.abs.nonneg _)
lemma abs_coeff_le (s : Sec P) (m) : v.abs (s.coeff m) ≤ s.l1 v := by
 by_cases hm:s.coeff m=0
 · rw [hm,map_zero]; exact s.l1_nonneg v
 replace hm:=(s.mem_support _).mpr hm
 rw [l1]; split
 · exact le_sup' (fun m => v.abs (s.coeff m)) (mem_insert_of_mem hm)
 · exact single_le_sum (f:=fun i => v.abs (s.coeff i)) (fun _ _ => v.abs.nonneg _) hm
lemma l1_le_iff (hv:IsNonarchimedean v.abs) {s:Sec P} {r:ℝ}:
  s.l1 v≤r ↔ ∀ m,v.abs (s.coeff m)≤r:=by
 obtain ⟨m,h⟩:=exists_l1 v hv s
 exact ⟨fun a i => (s.abs_coeff_le v i).trans a,fun a => h.trans_le (a m)⟩
@[simp] lemma l1_zero:l1 v (0:Sec P)=0:=by
 by_cases hv:IsNonarchimedean v.abs
 · obtain ⟨_,h⟩:=exists_l1 v hv (0:Sec P); simpa using h
 · simp [l1_eq_sum v hv]
@[simp] lemma l1_eq_zero (s:Sec P):s.l1 v=0 ↔ s=0:=by
 refine ⟨fun h => ?_,by rintro rfl; simp⟩
 apply Sec.ext; intro m; simpa [h] using s.abs_coeff_le v m
@[simp] lemma l1_smul (x:Qbar) (s:Sec P):(x•s).l1 v=v.abs x*s.l1 v:=by
 by_cases hv:IsNonarchimedean v.abs
 · apply le_antisymm
   · rw [l1_le_iff v hv]
     intro m
     simp only [coeff_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]
     exact mul_le_mul_of_nonneg_left (s.abs_coeff_le ..) (v.abs.nonneg _)
   · obtain ⟨m,h⟩:=exists_l1 v hv s
     simpa [h] using (x•s).abs_coeff_le v m
 · have hs:(x•s).support⊆s.support:=by intro m; simp [mem_support]
   rw [l1_eq_sum_of_subset v hv _ hs,l1_eq_sum v hv]; simp [mul_sum]
@[simp] lemma l1_neg (s:Sec P):(-s).l1 v=s.l1 v:=by
 simpa using l1_smul v (-1) s
lemma l1_nonarch (hv:IsNonarchimedean v.abs):IsNonarchimedean (l1 (P:=P) v):=by
 intro s t
 rw [l1_le_iff v hv]
 intro m
 simp only [coeff_add,Finsupp.add_apply]
 exact (hv _ _).trans (max_le_max (abs_coeff_le ..) (abs_coeff_le ..))
lemma l1_add_le (s t : Sec P) : (s+t).l1 v ≤ s.l1 v + t.l1 v := by
 by_cases hv:IsNonarchimedean v.abs
 · exact (l1_nonarch v hv s t).trans
    (max_le (le_add_of_nonneg_right (t.l1_nonneg v)) (le_add_of_nonneg_left (s.l1_nonneg v)))
 · have h:(s+t).support⊆s.support∪t.support:=by
    intro m; contrapose!; simp +contextual [mem_support]
   rw [l1_eq_sum_of_subset v hv _ h,
    l1_eq_sum_of_subset v hv s (subset_union_left (s₂:=t.support)),
    l1_eq_sum_of_subset v hv t (subset_union_right (s₁:=s.support)), ← sum_add_distrib]
   exact sum_le_sum fun i _ => by rw [coeff_add,Finsupp.add_apply]; exact v.abs.add_le ..
lemma l1_sum_le {I:Type*} (w:Finset I) (f:I → Sec P):
  l1 v (∑ i∈w,f i) ≤ ∑ i∈w,(f i).l1 v:=by
 induction w using Finset.induction with
 | empty => simp
 | @insert i w hi ih =>
   rw [sum_insert hi,sum_insert hi]
   exact (l1_add_le ..).trans (add_le_add le_rfl ih)
lemma l1_sum_le_of_nonarch (hv:IsNonarchimedean v.abs)
  {I:Type*} {w:Finset I} {f:I → Sec P} {r:ℝ} (hr:0≤r)
  (h : ∀ i∈w,(f i).l1 v≤r):
  l1 v (∑ i∈w,f i)≤r:=by
 induction w using Finset.induction with
 | empty => simpa
 | @insert i w hi ih =>
   rw [sum_insert hi]
   rw [forall_mem_insert] at h
   exact (l1_nonarch v hv _ _).trans (max_le h.1 (ih h.2))
lemma l1_map_le {κ:Type} {Q:κ → Pencil} (f:Sec P →ₗ[Qbar] Sec Q) (s:Sec P)
  {r:ℝ} (hr:0≤r) (h : ∀ m∈s.support,(f (ofMon P m)).l1 v≤r):
  (f s).l1 v≤r*s.l1 v:=by
 conv_lhs => rw [← s.sum_ofMon,map_sum]
 by_cases hv:IsNonarchimedean v.abs
 · apply l1_sum_le_of_nonarch v hv (mul_nonneg hr (s.l1_nonneg v))
   intro i hi
   rw [map_smul,l1_smul,mul_comm]
   exact mul_le_mul (h i hi) (abs_coeff_le ..) (v.abs.nonneg _) hr
 · rw [l1_eq_sum v hv s,mul_sum]
   refine (l1_sum_le ..).trans (sum_le_sum ?_)
   intro i hi
   rw [map_smul,l1_smul,mul_comm]
   exact mul_le_mul_of_nonneg_right (h i hi) (v.abs.nonneg _)
@[simp] lemma l1_ofMon (m:MMon P):(ofMon P m).l1 v=1:=by
 by_cases hv:IsNonarchimedean v.abs
 · apply le_antisymm
   · rw [l1_le_iff v hv]; intro i; by_cases h:i=m <;> simp [*]
   · simpa using (ofMon P m).abs_coeff_le v m
 · simp [l1_eq_sum v hv]
@[simp] lemma l1_one:l1 v (1:Sec P)=1:=l1_ofMon ..
variable [Finite ι]
lemma ofMon_shift (m:MMon P) (x y:ι → ℕ):
  ofMon P (fun i => (m i).shift (x i) (y i)) =
   ofMon P m*ofMon P (fun i => (P i).mOne.shift (x i) (y i)):=by
 let:=Fintype.ofFinite ι
 apply Sec.ext; intro n
 rw [coeff_ofMon_mul_ofMon]
 simp_rw [coeff_ofMon,Pencil.times_mOne_shift,Finsupp.single_apply]
 split
 next h => subst n; simp
 next h =>
  obtain ⟨i,h⟩:=Function.ne_iff.mp h
  exact (prod_eq_zero (mem_univ i) (ite_eq_right h)).symm
lemma l1_shift (s:Sec P) (x y:ι → ℕ):
  l1 v (s * ofMon P (fun i => (P i).mOne.shift (x i) (y i))) ≤ s.l1 v := by
 rw [← one_mul (s.l1 v)]
 apply l1_map_le v (LinearMap.mulRight Qbar _) s zero_le_one
 intro m _
 simp [← ofMon_shift]
private lemma drop_monomial (s:Sec P) (m:MMon P):
  (s*ofMon P m).l1 v≤(s*ofMon P (fun i => (P i).mGen (m i).gen)).l1 v:=by
 have e:=ofMon_shift (P:=P) (fun i => (P i).mGen (m i).gen)
  (fun i => (m i).x) (fun i => (m i).y)
 have em:_=m:=show (fun i => ((P i).mGen (m i).gen).shift (m i).x (m i).y)=m by
  funext i; simp [PencilMon.shift,PencilData.mGen]
 rw [em] at e
 rw [e, ← mul_assoc]
 exact l1_shift ..
private lemma l1_mul_core (s t:Sec P) {r:ℝ} (hr:0≤r)
  (h : ∀ m n:MMon P,(ofMon P m*ofMon P n).l1 v≤r):
  (s*t).l1 v≤r*s.l1 v*t.l1 v:=by
 apply l1_map_le v (LinearMap.mulLeft Qbar s) t (mul_nonneg hr (s.l1_nonneg v))
 intro n _
 exact l1_map_le v (LinearMap.mulRight Qbar (ofMon P n)) s hr fun m _ => h m n
omit [Finite ι] in
lemma Entire.l1_le_one (hv:IsNonarchimedean v.abs) {s:Sec P} (hs:s.Entire):
  s.l1 v≤1:=by
 rw [l1_le_iff v hv]
 intro m
 exact AbsPlace.abs_le_one (fun h => h.not_nonarch hv) (hs m)
lemma l1_mul_nonarch (hv:IsNonarchimedean v.abs) (s t:Sec P):
  (s*t).l1 v ≤ s.l1 v * t.l1 v := by
 rw [← one_mul (s.l1 v)]
 exact l1_mul_core v s t zero_le_one fun m n =>
  ((entire_ofMon P m).mul (entire_ofMon P n)).l1_le_one v hv
omit [Finite ι] in
lemma l1_bdd (s:Sec P) : ∃ r, ∀ v,s.l1 v≤r:=by
 have h (m) : ∃ r, ∀ v:AbsPlace,v.abs (s.coeff m)≤r:=by
  obtain ⟨r,h⟩:=(AbsPlace.finite_range_abs (s.coeff m)).bddAbove
  exact ⟨r,fun v => h (Set.mem_range_self _)⟩
 choose r hr using h
 refine ⟨∑ m∈s.support,r m,fun v => ?_⟩
 conv_lhs => rw [← s.sum_ofMon]
 refine (l1_sum_le ..).trans (sum_le_sum (fun m _ => ?_))
 simpa using hr m v
variable (P) in
private lemma exists_loss : ∃ r≥1, ∀ v (s t:Sec P),(s*t).l1 v≤r*s.l1 v*t.l1 v:=by
 let mon (g : ∀ i,(P i).Gen):MMon P:=fun i => (P i).mGen (g i)
 choose f hf using fun z:_×_ => l1_bdd (ofMon P (mon z.1)*ofMon P (mon z.2))
 obtain ⟨r,hr⟩:=(Set.finite_range f).bddAbove
 refine ⟨max 1 r,le_max_left .., fun v s t => l1_mul_core v s t (by positivity) ?_⟩
 intro m n
 refine (drop_monomial v _ n).trans ?_
 rw [mul_comm]
 exact (drop_monomial v _ m).trans
  ((hf (fun i => (n i).gen,fun i => (m i).gen) v).trans
   ((hr (Set.mem_range_self _)).trans (le_max_right ..)))
def loss (P:ι → Pencil):ℝ:=(exists_loss P).choose
lemma one_le_loss (P:ι → Pencil):1≤loss P:=(exists_loss P).choose_spec.1
lemma l1_mul_le (s t:Sec P):(s*t).l1 v≤loss P*s.l1 v*t.l1 v:=
 (exists_loss P).choose_spec.2 v s t
end BSD.P2.Sec
end
end CurveBSD
section
namespace CurveBSD.BSD.P2.Primary.Adapt
open NumberField
open scoped Classical
structure Shire where
 L:Level
 K:IntermediateField ℚ Qbar
 le:K≤L.toIntermediateField
namespace Shire
instance:CoeSort Shire Type:=⟨fun F ↦ F.K⟩
variable (F:Shire)
instance:NumberField F:=by
 have:=FiniteDimensional.of_injective (IntermediateField.inclusion F.le).toLinearMap
  (IntermediateField.inclusion F.le).injective
 exact NumberField.of_module_finite ℚ _
abbrev alg:Algebra F F.L:=(IntermediateField.inclusion F.le).toAlgebra
noncomputable local instance projection2000L36p1:BsdAux.TypeOf (@alg) := @alg
def sub (v:AbsPlace):Place F:=(v.res F.L).below F
lemma onto:Function.Surjective F.sub:=by
 intro w
 obtain ⟨u,rfl⟩:=Place.below_surjective F F.L w
 exact ⟨F.L.above u,by rw [sub,Level.res_above]⟩
lemma below (v:AbsPlace):(F.sub v).below ℚ=v.base:=by
 rw [sub,Place.below_below,AbsPlace.below]
lemma abs (v:AbsPlace) (a:F):
  v.abs a = ‖algebraMap F (F.sub v).Completion a‖ :=
 (v.abs_coe (algebraMap F F.L a)).trans ((v.res F.L).abs_algebraMap a)
def get (x:Qbar):F:=if h:x∈F.K then ⟨x,h⟩ else 0
variable {F} {v:AbsPlace}
lemma coe_get {x:Qbar} (h:x∈F.K):(F.get x:Qbar)=x:=by simp [get,h]
lemma nonarch {w} (h:F.sub v = .finite w) : ¬v.IsArch:=by
 rw [AbsPlace.IsArch, ← F.below v,h]
 exact nofun
lemma arch {w} (h:F.sub v = .infinite w):v.IsArch:=by
 rw [AbsPlace.IsArch, ← F.below v,h]
 exact congrArg Place.infinite (Subsingleton.elim ..)
lemma finite (F:Shire) (hv : ¬v.IsArch) : ∃ w,F.sub v = .finite w:=by
 cases e:F.sub v with
 | infinite => exact (hv (arch e)).elim
 | finite => exact ⟨_,rfl⟩
lemma infinite (F:Shire) (hv:v.IsArch) : ∃ w,F.sub v = .infinite w:=by
 cases e:F.sub v with
 | finite => exact (nonarch e hv).elim
 | infinite => exact ⟨_,rfl⟩
end CurveBSD.BSD.P2.Primary.Adapt.Shire
end
namespace CurveBSD.BSD.P2.Primary.Adapt
open Matrix Real
open scoped Classical
section
variable {F:IntermediateField ℚ Qbar} {v:AbsPlace} {I:Type} [DecidableEq I] [Fintype I]
def Defined (F:IntermediateField ℚ Qbar) (A:Matrix I I Qbar):Prop:=
 ∀ i j,A i j∈F
variable {A B:Matrix I I Qbar}
omit [DecidableEq I] in
lemma Defined.mul (h:Defined F A) (k:Defined F B):Defined F (A*B):=by
 intro i j; rw [Matrix.mul_apply]
 exact sum_mem fun _ _ ↦ mul_mem (h ..) (k ..)
lemma Defined.det (h:Defined F A):A.det∈F:=by
 rw [det_apply']
 exact sum_mem fun _ _ ↦ mul_mem (intCast_mem ..) (prod_mem fun _ _ ↦ h ..)
lemma Defined.inv (h:Defined F A):Defined F A⁻¹:=by
 intro i j
 rw [inv_apply]
 refine div_mem (Defined.det fun k l ↦ ?_) h.det
 rw [updateRow_apply,Pi.single_apply]
 split_ifs
 · exact one_mem _
 · exact zero_mem _
 · exact h ..
end
variable {F:Shire} {v:AbsPlace} {I:Type} [DecidableEq I] [Fintype I]
variable (A:Matrix I I Qbar) (key:I → ℕ)
private def extend (P:I → Prop) (f:I → I):Matrix I I Qbar:=
 of fun i ↦ if P i then A i else Pi.single (f i) 1
variable {A}
private lemma extend_ne (P:I → Prop) (hd:A.det≠0) : ∃ f,(extend A P f).det≠0:=by
 let u (i j):=if P i then (if j=i then 1 else 0) else A i j
 let g i j:=u i j•extend A P (fun _ ↦ j) i
 have e:(fun i ↦ A i)=fun i ↦ ∑ j,g i j:=by
  ext i k
  by_cases h:P i <;> simp [g,u,extend,h,Pi.single_apply,ite_apply]
 change detRowAlternating.toMultilinearMap (fun i ↦ A i)≠0 at hd
 rw [e,MultilinearMap.map_sum] at hd
 obtain ⟨f,_,hf⟩:=Finset.exists_ne_zero_of_sum_ne_zero hd
 erw [show (fun i ↦ g i (f i))=fun i ↦ u i (f i)•extend A P f i by rfl,
  MultilinearMap.map_smul_univ (c:=fun i ↦ u i (f i))] at hf
 exact ⟨f,right_ne_zero_of_smul hf⟩
private lemma extend_max (v:AbsPlace) (P:I → Prop) (hd:A.det≠0):
  ∃ f,(extend A P f).det≠0 ∧ ∀ i, ¬ P i → ∀ k,v.abs ((extend A P f)⁻¹ k i)≤1:=by
 obtain ⟨g,hg⟩:=extend_ne P hd
 have:Nonempty (I → I):=⟨id⟩
 obtain ⟨f,h⟩:=Finite.exists_max (fun f ↦ v.abs (extend A P f).det)
 have pos:=(v.abs.pos hg).trans_le (h g)
 refine ⟨f,v.abs.pos_iff.mp pos,fun i hi k ↦ ?_⟩
 rw [inv_apply,map_div₀,div_le_one pos,show
  (extend A P f).updateRow i (Pi.single k 1)=extend A P (Function.update f i k) from ?_]
 · exact h _
 ext j l
 by_cases e:j=i <;> simp [extend,updateRow_apply,e,hi]
private lemma project {P:I → Prop} {f:I → I} {B:Matrix I I Qbar}
  (eq : ∀ i,P i → A i=B i) (fill : ∀ i, ¬ P i → B i=Pi.single (f i) 1)
  (hd:B.det≠0) (h : ∀ i, ¬ P i → ∀ k,v.abs (B⁻¹ k i)≤1)
  (k j:I) [DecidablePred P]:
  v.abs (((fun i ↦ if P i then B⁻¹ k i else 0) ᵥ* A) j)≤1:=by
 let t (i:I):=if P i then B⁻¹ k i else 0
 let g i:=if P i∨j≠f i then 0 else B⁻¹ k i
 have e:(t ᵥ* A) j=(if k=j then 1 else 0) - ∑ i,g i:=by
  rw [eq_sub_iff_add_eq, ← Matrix.one_apply, ← nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hd)]
  unfold vecMul dotProduct
  rw [← Finset.sum_add_distrib,Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi:P i
  · simp [eq i hi,hi,t,g]
  by_cases hj:j=f i <;> simp [fill i hi,t,g,hi,hj]
 rw [e]
 have row i (hi : ¬ P i) l:B⁻¹ (f i) l=if i=l then 1 else 0:=by
  rw [← Matrix.one_apply, ← mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hd),Matrix.mul_apply,fill i hi]
  simp [Pi.single_apply]
 by_cases hc : ∃ i, ¬ P i∧j=f i
 · obtain ⟨i,hi,rfl⟩:=hc
   rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _),show g i=B⁻¹ k i by simp [g,hi]]
   · split
     · subst k; simp [row i hi]
     · simpa using h i hi k
   · intro l _ hn
     unfold g
     rw [ite_eq_left]
     by_contra! he
     obtain ⟨hl,he⟩:=he
     have:=row i hi i
     rw [he,row l hl] at this
     simp [hn] at this
 · have z (i):g i=0:=ite_eq_left (or_iff_not_imp_left.mpr (fun h e ↦ hc ⟨i,h,e⟩))
   rw [Finset.sum_eq_zero (fun i _ ↦ z i)]
   split <;> simp
variable (A)
structure Tip (F:Shire) (w:Place F) (i:I) (t:I → Qbar):Prop where
 mem (j):t j∈F.K
 low (j):key i<key j → t j=0
 ne:t i≠0
 bound (v:AbsPlace) (hv:F.sub v=w) (j):v.abs ((t ᵥ* A) j)≤1
 pivot (v:AbsPlace) (hv:F.sub v=w) : ∃ c:I → Qbar,
  (∀ j,v.abs (c j)≤1)∧(∀ j,key j<key i → (A *ᵥ c) j=0)∧(A *ᵥ c) i=(t i)⁻¹
variable {A}
private lemma fiber_abs {v':AbsPlace} (e:F.sub v=F.sub v')
  {x} (h:x∈F.K):v.abs x=v'.abs x:=by
 change v.abs ((⟨x,h⟩:F):Qbar)=v'.abs ((⟨x,h⟩:F):Qbar)
 rw [F.abs v,F.abs v',e]
private lemma tip (ho:Defined F.K A) (hd:A.det≠0) (i:I):
  ∃ s,Set.Finite s ∧ ∀ w:Place F, ∃ t∈s,Tip A key F w i t:=by
 let P j:=key j≤key i
 let pick (p:(I → I)×I) j:=if P j then (extend A P p.1)⁻¹ p.2 j else 0
 refine ⟨_,Set.finite_range pick,fun w ↦ ?_⟩
 obtain ⟨v,ev⟩:=F.onto w
 obtain ⟨f,d,h⟩:=extend_max v P hd
 let B:=extend A P f
 have eq j (hj:P j):A j=B j:=by ext; simp [B,extend,hj]
 have fill j (hj : ¬ P j):B j=Pi.single (f j) 1:=by ext; simp [B,extend,hj]
 have ov:Defined F.K B:=by
  intro j k
  by_cases hj:P j
  · rw [← eq j hj]; exact ho ..
  rw [fill j hj,Pi.single_apply]; split <;> simp
 let:Nonempty I:=⟨i⟩
 obtain ⟨k,hk⟩:=Finite.exists_max (fun k ↦ v.abs (B⁻¹ k i))
 let a:=B⁻¹ k i
 have col (j):(B *ᵥ fun l ↦ B⁻¹ l i) j=(1:Matrix I I Qbar) j i:=by
  change (B*B⁻¹) j i=_
  rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr d)]
 have ne:a≠0:=by
  intro hn
  have z:(fun l ↦ B⁻¹ l i)=0:=funext fun j ↦ by
   have hj:v.abs (B⁻¹ j i)≤v.abs a:=hk j
   rw [hn,map_zero] at hj
   exact (v.abs.eq_zero.mp (le_antisymm hj (v.abs.nonneg _)))
  simpa [z] using col i
 let c:=a⁻¹•(fun l ↦ B⁻¹ l i)
 let t j:=if P j then B⁻¹ k j else 0
 have ti:t i=a:=ite_eq_left le_rfl
 have vf {v':AbsPlace} (e:F.sub v'=w):F.sub v'=F.sub v:=
  e.trans ev.symm
 have mem j:t j∈F.K:=by
  unfold t
  split
  · exact ov.inv ..
  · exact zero_mem _
 refine ⟨t,⟨(f,k),rfl⟩,mem,fun j hj ↦ ite_eq_right hj.not_ge,ti.symm ▸ ne,
  fun v' e j ↦ ?_,fun v' e ↦ ?_⟩
 · rw [fiber_abs (vf e) (by exact sum_mem fun _ _ ↦ mul_mem (mem _) (ho ..))]
   exact project eq fill d h k j
 · have cg j (hj:P j):(A *ᵥ c) j=if j=i then a⁻¹ else 0:=by
    change A j ⬝ᵥ c=_
    rw [eq j hj]
    change (B *ᵥ c) j=_
    simp [c,mulVec_smul,col,Matrix.one_apply]
   refine ⟨c,fun j ↦ ?_,fun j hj ↦ (cg _ hj.le).trans
    (ite_eq_right (fun h ↦ hj.ne (congrArg _ h))),by rw [cg _ le_rfl,ti,ite_eq_left rfl]⟩
   rw [show c j=a⁻¹*B⁻¹ j i by rfl, ← div_eq_inv_mul,
    fiber_abs (vf e) (div_mem (ov.inv ..) (ov.inv ..)),map_div₀,div_le_one (v.abs.pos ne)]
   exact hk _
variable (A)
def Settle (F:Shire) (w:Place F) (T:Matrix I I Qbar):Prop:=
 ∀ i,Tip A key F w i (T i)
variable {A}
lemma settle (ho:Defined F.K A) (hd:A.det≠0):
  ∃ T,(Set.range T).Finite ∧ ∀ w,Settle A key F w (T w):=by
 choose s fin ht using tip key ho hd
 choose t mem h using ht
 refine ⟨fun w ↦ of fun i ↦ t i w,((Set.Finite.pi' fin).image of).subset ?_,fun w i ↦ h i w⟩
 rintro _ ⟨w,rfl⟩
 exact ⟨fun i ↦ t i w,fun i ↦ mem i w,rfl⟩
variable {key} {T:Matrix I I Qbar}
omit [DecidableEq I] in
lemma Settle.whole (h:Settle A key F (F.sub v) T):Whole v (T*A):=
 fun i j ↦ (h i).bound v rfl j
lemma Settle.det (h:Settle A key F (F.sub v) T) (hk:Function.Injective key)
  (hv : ¬v.IsArch):v.abs (T*A).det=1:=by
 choose c bound van lead using (fun i ↦ (h i).pivot v rfl)
 let C:=(of c)ᵀ
 have lt:Lower key T:=fun i ↦ (h i).low
 have lc:Lower key (A*C):=fun i j ↦ van j i
 have wc:Whole v C:=fun i j ↦ bound j i
 have e:(T*A*C).det=1:=by
  rw [Matrix.mul_assoc,det_mul,lt.det hk,lc.det hk, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [show (A*C) i i=_ from lead i]
  exact mul_inv_cancel₀ (h i).ne
 refine le_antisymm (h.whole.det hv) ?_
 rw [← v.abs.map_one, ← e,det_mul,map_mul]
 exact mul_le_of_le_one_right (v.abs.nonneg _) (wc.det hv)
end Primary.Adapt
section
open MeasureTheory
open scoped ENNReal
namespace AbsPlace
open MeasurableSpace
instance:SecondCountableTopology AbsPlace:=
 isEmbedding_res.secondCountableTopology
lemma measurable_eq_comap:
  (inferInstance:MeasurableSpace AbsPlace) = .comap res inferInstance:=by
 rw [BorelSpace.measurable_eq (α:=(F:Level) → Place F)]
 exact borel_comap
def cylinders:Set (Set AbsPlace):=
 {s | ∃ (F:Level) (u:Set (Place F)),{x:AbsPlace | x.res F∈u}=s}
lemma measurable_eq_generateFrom:
  (inferInstance:MeasurableSpace AbsPlace)=generateFrom cylinders:=by
 apply le_antisymm
 · rw [measurable_eq_comap]
   let:MeasurableSpace AbsPlace:=generateFrom cylinders
   rw [← measurable_iff_comap_le,measurable_pi_iff]
   exact fun F u _ => .basic _ ⟨F,u,rfl⟩
 · apply generateFrom_le
   rintro _ ⟨F,u,rfl⟩
   exact (continuous_res F).measurable (MeasurableSet.of_discrete (s:=u))
lemma isPiSystem_cylinders:IsPiSystem cylinders:=by
 rintro _ ⟨F,u,rfl⟩ _ ⟨L,t,rfl⟩ -
 refine ⟨F⊔L,Level.below le_sup_left ⁻¹' u∩Level.below le_sup_right ⁻¹' t, ?_⟩
 ext; simp
lemma μ_unique (ν:Measure AbsPlace)
  (h : ∀ (F:Level) (w:Place F),
   ν {x | x.res F=w}=ENNReal.ofReal (F.mass w)):
  μ=ν:=by
 obtain ⟨F⟩:=(inferInstance:Nonempty Level)
 let T:=Set.range fun w:Place F => {x:AbsPlace | x.res F=w}
 refine Measure.ext_of_generateFrom_of_cover_subset (T:=T) measurable_eq_generateFrom
  isPiSystem_cylinders ?_ (Set.countable_range _) ?_ ?_ ?_
 · rintro _ ⟨w,rfl⟩; exact ⟨F,{w},rfl⟩
 · exact Set.eq_univ_of_forall fun x => ⟨_,⟨x.res F,rfl⟩,rfl⟩
 · rintro _ ⟨w,rfl⟩
   rw [measure_res]
   exact ENNReal.ofReal_ne_top
 · rintro _ ⟨L,t,rfl⟩
   let f (x:AbsPlace):=x.res L
   have m:Measurable f:=(continuous_res L).measurable
   have he:μ.map f=ν.map f:=Measure.ext_of_singleton fun w => by
    rw [Measure.map_apply m (.singleton w),Measure.map_apply m (.singleton w)]
    exact (measure_res L w).trans (h L w).symm
   change μ (f ⁻¹' t)=ν (f ⁻¹' t)
   have ht:MeasurableSet t := .of_discrete
   rw [← Measure.map_apply m ht,he,Measure.map_apply m ht]
lemma μ_eq_sum:
  μ=Measure.sum fun v => (PlaceOver.μ v).map Subtype.val:=
 μ_unique _ AbsoluteImpl.spec.measure_res
lemma μ_apply (s:Set AbsPlace):
  μ s = ∑' v,PlaceOver.μ v (Subtype.val ⁻¹' s):=by
 rw [μ_eq_sum]; exact AbsoluteImpl.mass_apply s
instance:SMulInvariantMeasure GQ _ μ where
 measure_preimage_smul g s _:=by
  rw [μ_apply,μ_apply]
  exact tsum_congr fun v => measure_preimage_smul (PlaceOver.μ v) g (Subtype.val ⁻¹' s)
instance:IsLocallyFiniteMeasure μ where
 finiteAtNhds x:=
  ⟨_,(isClopen_base x.base).isOpen.mem_nhds rfl,by rw [measure_base]; simp⟩
instance:μ.IsOpenPosMeasure where
 open_pos U hU hne:=by
  obtain ⟨x,hx⟩:=hne
  rw [μ_apply]
  have hpos:=(hU.preimage continuous_subtype_val).measure_pos
   (PlaceOver.μ x.base) ⟨⟨x,rfl⟩,hx⟩
  exact (hpos.trans_le (ENNReal.le_tsum
   (f:=fun v => PlaceOver.μ v (Subtype.val ⁻¹' U)) x.base)).ne'
end AbsPlace
namespace PlaceOver
end PlaceOver
namespace AbsPlace
variable {E:Type*} [NormedAddCommGroup E]
variable [NormedSpace ℝ E]
end AbsPlace
end
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P2
open MeasureTheory Pole
lemma hgt_conjugate (g:GQ) (x:Qbar):hgt (g x)=hgt x:=by
 rw [hgt,hgt,width_eq_add,width_eq_add]
 congr 1
 · let h:=(measurePreserving_smul g AbsPlace.μ).integral_comp
    (measurableEmbedding_const_smul _)
    (fun v ↦ (growth (g x))⁺ (.inl v))
   rw [← h]
   simp only [posPart_apply,growth_inl,AbsPlace.abs_smul_apply]
 · simp
open IsDedekindDomain NumberField
lemma isIntegral_of_abs_le_one {a:Qbar} (ha : ∀ v:AbsPlace, ¬v.IsArch → v.abs a≤1):
  IsIntegral ℤ a:=by
 obtain ⟨F,x,rfl⟩:=Level.exists_coe a
 apply (isIntegral_algebraMap_iff (A:=F) (B:=Qbar)).mpr
 have h (p:HeightOneSpectrum (𝓞 F)):p.valuation F x≤1:=by
  obtain ⟨w,rfl⟩:=FPlace.equivPrime.surjective p
  apply (w.norm_le_one_iff x).mp
  obtain ⟨v,hv⟩:=AbsPlace.surjective_res F (.finite w)
  change v.res F=_ at hv
  have g:=ha v (AbsPlace.not_isArch_of_res hv)
  rw [AbsPlace.abs_coe,hv] at g
  exact g
 obtain ⟨y,hy⟩:=HeightOneSpectrum.mem_integers_of_valuation_le_one _ _ h
 rw [← hy]
 exact y.prop
end CurveBSD.BSD.P2
section
open Filter
namespace CurveBSD.BSD.P2.Assembly
open Finset Filter
open scoped Topology
noncomputable section
open scoped Classical
private lemma cube {ι G:Type*} [Finite ι] [AddCommGroup G] [HasUniqueDiv G]
  (d:ι → G) {ε:ℝ} (hε:0<ε):
  ∃ E C:Finset G,E.Nonempty∧C⊆E ∧
   (∀ y∈E,y∈Submodule.span ℤ (Set.range d)) ∧
   (∀ x∈C, ∀ i,x+d i∈E)∧(E.card:ℝ)≤(1+ε)*C.card:=by
 let D:=Submodule.span ℤ (Set.range d)
 have:Module.Finite ℤ D:=Module.Finite.span_of_finite _ (Set.finite_range d)
 let e:=(Module.finBasis ℤ D).equivFun
 let k:=Module.finrank ℤ D
 let j:(Fin k → ℤ) ↪ G:=⟨fun x => (e.symm x:G),
  fun _ _ h => e.symm.injective (Subtype.ext h)⟩
 let r (i):D:=⟨d i,Submodule.subset_span ⟨i,rfl⟩⟩
 obtain ⟨m,hm⟩:=(Set.finite_range
  (fun x:ι×Fin k => (e (r x.1) x.2).natAbs)).bddAbove
 have ht:Tendsto (fun n:ℕ => (1+(2:ℝ)*m/(n+1))^k) atTop (𝓝 1):=by
  simpa [div_eq_mul_inv] using ((tendsto_one_div_add_atTop_nhds_zero_nat.const_mul
   ((2:ℝ)*m)).const_add 1).pow k
 obtain ⟨n,hn⟩:=(ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε))).exists
 let E:=Fintype.piFinset (fun _:Fin k => Icc (-(m:ℤ)) ((n:ℤ)+m))
 let C:=Fintype.piFinset (fun _:Fin k => Icc (0:ℤ) n)
 refine ⟨E.map j,C.map j, ?_, ?_, ?_, ?_, ?_⟩
 · exact ⟨_,mem_map.mpr ⟨0,Fintype.mem_piFinset.mpr (fun _ => mem_Icc.mpr (by simp; omega)),rfl⟩⟩
 · intro x hx
   obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
   refine mem_map.mpr ⟨y,Fintype.mem_piFinset.mpr (fun i => mem_Icc.mpr ?_),rfl⟩
   have:=mem_Icc.mp (Fintype.mem_piFinset.mp hy i)
   omega
 · intro x hx
   obtain ⟨y,_,rfl⟩:=mem_map.mp hx
   exact (e.symm y).2
 · intro x hx i
   obtain ⟨y,hy,rfl⟩:=mem_map.mp hx
   refine mem_map.mpr ⟨y+e (r i),Fintype.mem_piFinset.mpr (fun t => mem_Icc.mpr ?_), ?_⟩
   · have:=mem_Icc.mp (Fintype.mem_piFinset.mp hy t)
     have b : (e (r i) t).natAbs ≤ m := hm ⟨(i,t),rfl⟩
     rw [Pi.add_apply]
     omega
   · change (e.symm (y+e (r i)):G)=(e.symm y:G)+d i
     rw [map_add,e.symm_apply_apply]
     rfl
 · simp [E,C,Fintype.card_piFinset,Int.card_Icc]
   rw [show ((n:ℤ)+m+1+m).toNat=n+1+2*m by omega]
   push_cast
   rw [← div_le_iff₀ (by positivity), ← div_pow,add_div,div_self (by positivity)]
   exact hn.le
section
abbrev Index (ι:Type):=ℕ×Finset {P:Pole // P.IsPin}×Finset ι
variable {ι:Type}
def small (t:Index ι) (w:ℝ):ℝ:=min w (t.1:ℝ)
def err (t:Index ι):ℝ:=1/(t.1+1:ℝ)
structure Window (t:Index ι) where
 W:ℕ
 pos:0<W
 E:Type
 [ne:Nonempty E]
 [fin:Fintype E]
 core:Finset E
 card_le:(Fintype.card E:ℝ)≤(1+err t)*core.card
 prior:ℝ → E → Pole
 big (w:ℝ) (e:E):0≤prior w e
 pin (w:ℝ) (e:E):(prior w e).IsPin
 width (w:ℝ) (e:E):(prior w e).width=W-small t w
 inj (w:ℝ):Function.Injective (prior w)
 step {p} (hp:p∈t.2.1) {w v:ℝ}
   (h:small t v=small t w+p.val.width)
   {e} (he:e∈core):
  ∃ f,prior w e=prior v f+p.val
noncomputable instance projection2720L99p1:BsdAux.TypeOf (@Window.ne) := @Window.ne
noncomputable instance projection2720L99p2:BsdAux.TypeOf (@Window.fin) := @Window.fin
lemma exists_window (t:Index ι):Nonempty (Window t):=by
 let P:=Pole.atBase (.finite (ratPlace ⟨2,Nat.prime_two⟩))
 have hp:P.IsPin:=Pole.isPin_atBase _
 have hw:P.width=1:=Pole.width_atBase _
 let d:=fun i:t.2.1 => i.1.1.width•P-i.1.1
 have:HasUniqueDiv Pole:=⟨fun n h x y e =>
  smul_right_injective _ (Nat.cast_ne_zero (R:=ℝ) |>.mpr h)
   (by simpa only [Nat.cast_smul_eq_nsmul] using e)⟩
 obtain ⟨E,C,he,sub,span,hit,hnum⟩:=cube d (show 0<err t by unfold err; positivity)
 have valid x (hx:x∈E):x.IsPin∧x.width=0:=
  Submodule.span_induction (p:=fun x _ => x.IsPin∧x.width=0)
   (by rintro _ ⟨i,rfl⟩; exact ⟨(hp.smul _).sub i.1.2,by simp [d,hw]⟩)
   ⟨.zero,by simp⟩
   (fun _ _ _ _ hu hv => ⟨hu.1.add hv.1,by simp [hu.2,hv.2]⟩)
   (fun a u _ hu => by
    rw [← Int.cast_smul_eq_zsmul ℝ]
    exact ⟨hu.1.smul _,by simp [hu.2]⟩)
   (span x hx)
 let B:=E.sup' he (fun x => x⁻)
 have pin:B.IsPin:=sup'_induction _ _ (fun _ h _ h' => h.sup h')
  (fun x hx => (valid x hx).1.neg.sup .zero)
 obtain ⟨W,hW⟩:=exists_nat_gt (max 0 (B.width+t.1))
 obtain ⟨pos,large⟩:=max_lt_iff.mp hW
 let A:=B+(W-B.width)•P
 let f:C ↪ E:=⟨fun x => ⟨x,sub x.2⟩,fun _ _ h =>
  Subtype.ext (congrArg (fun x:E => x.val) h)⟩
 have:Nonempty ↥E:=he.to_subtype
 refine ⟨{
  W:=W
  pos:=by exact_mod_cast pos
  E := ↥E
  core:=univ.map f
  card_le:=by simpa
  prior:=fun w e => A-small t w•P+e.val
  big := ?_
  pin:=fun w e => ((pin.add (hp.smul _)).sub (hp.smul _)).add (valid _ e.2).1
  width := ?_
  inj:=fun _ _ _ h => Subtype.ext (add_left_cancel h)
  step := ?_
 }⟩
 · intro w e
   rw [← neg_le_iff_add_nonneg]
   refine le_trans (show -e.val≤B from le_sup_left.trans (le_sup' (fun x => x⁻) e.2)) ?_
   rw [le_sub_iff_add_le]
   exact add_le_add le_rfl (smul_le_smul_of_nonneg_right
    ((min_le_right _ _).trans (le_sub_iff_add_le'.mpr large.le)) (Pole.atBase_nonneg _))
 · intro w e
   simp [A,hw,(valid _ e.2).2]
 · intro q hq w v hv e he'
   obtain ⟨x,_,rfl⟩:=mem_map.mp he'
   refine ⟨⟨_,hit x x.2 ⟨q,hq⟩⟩, ?_⟩
   simp only [hv,add_smul,f,d,Function.Embedding.coeFn_mk]
   abel
def route:Ultrafilter (Index ι):=Ultrafilter.of atTop
abbrev net (ι):Filter (Index ι):=(@route ι)
theorem eventually_ge (j : Index ι) : ∀ᶠ i in net ι, j ≤ i :=
 Ultrafilter.of_le _ (eventually_ge_atTop j)
lemma tendsto_stage:Tendsto Prod.fst (net ι) atTop:=
 tendsto_atTop.2 fun k => (eventually_ge (k,∅,∅)).mono fun _ h => h.1
lemma eventually_axis (j:ι) : ∀ᶠ i in net ι,j∈i.2.2:=
 (eventually_ge (0,∅,{j})).mono fun _ h => h.2.2 (mem_singleton_self _)
lemma eventually_has {P:Pole} (hp:P.IsPin):
  ∀ᶠ i in net ι,(⟨P,hp⟩:{P:Pole // P.IsPin})∈i.2.1:=
 (eventually_ge (0,{⟨P,hp⟩},∅)).mono fun _ h => h.2.1 (mem_singleton_self _)
lemma eventually_small (w:ℝ) : ∀ᶠ i in net ι,small i w=w:=by
 filter_upwards [(tendsto_natCast_atTop_atTop.comp tendsto_stage).eventually
  (eventually_ge_atTop w)] with i hi
 exact min_eq_left hi
lemma tendsto_err:Tendsto (fun i => err i) (net ι) (𝓝 0):=
 tendsto_one_div_add_atTop_nhds_zero_nat.comp tendsto_stage
lemma tendsto_core (Ω : ∀ i:Index ι,Window i):
  Tendsto (fun i => ((Ω i).core.card:ℝ)/Fintype.card (Ω i).E) (net ι) (𝓝 1):=by
 have h:Tendsto (fun i => 1/(1+err i)) (net ι) (𝓝 1):=by
  simpa only [add_zero,div_one] using! tendsto_const_nhds (x:=(1:ℝ)) |>.div
   (tendsto_err (ι:=ι) |>.const_add 1) (by simp)
 refine tendsto_of_tendsto_of_tendsto_of_le_of_le h tendsto_const_nhds ?_ ?_
 · intro i
   rw [div_le_div_iff₀ (by unfold err; positivity) (by positivity),one_mul,mul_comm]
   exact (Ω i).card_le
 · intro i
   rw [div_le_one (by positivity)]
   exact Nat.cast_le.mpr (card_le_univ _)
lemma eventually_step (Ω : ∀ i:Index ι,Window i)
  {w v:ℝ} {P:Pole} (hp:P.IsPin)
  (eqn:v=w+P.width):
  ∀ᶠ i in net ι, ∀ e∈(Ω i).core,
   ∃ f,(Ω i).prior w e=(Ω i).prior v f+P:=by
 filter_upwards [eventually_small w,eventually_small v,eventually_has hp] with i h₁ h₂ h₃
 intro e he
 exact (Ω i).step h₃ (by simpa only [h₁,h₂] using eqn) he
end
end
end CurveBSD.BSD.P2.Assembly
end
noncomputable section
section
open Filter
namespace CurveBSD.BSD.P2
namespace Pole
variable {ι:Type} [Fintype ι]
open Classical in
def vecGrowth (x:ι → Qbar):Pole:=
 let s:=Finset.univ.filter (fun i => x i≠0)
 if hs:s.Nonempty then s.sup' hs (fun i => growth (x i)) else 0
def contact (x y:ι → Qbar):Pole:=
 (vecGrowth x+vecGrowth y -
  vecGrowth (fun ij:ι×ι => x ij.1*y ij.2-x ij.2*y ij.1))⁺
end Pole
namespace Pencil
variable (P:Pencil)
def x0 (x:P.Point):Qbar:=(P.tX x).constantCoeff
def y0 (x:P.Point):Qbar:=(P.tY x).constantCoeff
def g0 (x:P.Point) (g:P.Gen):Qbar:=(P.tGen x g).constantCoeff
structure Based (x:P.Point) (F:Level):Prop where
 x0:P.x0 x∈F.toIntermediateField
 y0:P.y0 x∈F.toIntermediateField
 g0 (g:P.Gen):P.g0 x g∈F.toIntermediateField
def affineFiber (z:Qbar):Set P.Point:={x | P.y0 x=1∧P.x0 x=z}
def Clean (z:Qbar):Prop:=(P.affineFiber z).ncard=P.deg
def Regular (x:P.Point):Prop:=P.y0 x=1∧P.Clean (P.x0 x)
def ht (x:P.Point):ℝ:=hgt (P.x0 x)/P.deg
def very:ℕ:=2*(Finset.univ.sup P.start+1)
def embeddingVec (x:P.Point):P.HMon P.very → Qbar:=
 fun m => (P.term x m.1).constantCoeff
open Classical in
def depth (x y:P.Point):Pole:=
 if x=y then 0 else Pole.contact (P.embeddingVec x) (P.embeddingVec y)
def contact (v:AbsPlace) (x y:P.Point):ℝ:=P.depth x y (.inl v)
lemma mem_affineFiber {x:P.Point} {z:Qbar}:
  x∈P.affineFiber z ↔ P.y0 x=1∧P.x0 x=z:=Iff.rfl
lemma y0_cases (x:P.Point):P.y0 x=1∨(P.x0 x=1∧P.y0 x=0):=by
 unfold y0 x0
 rcases P.good.frame x with h | h
 · left; simp [h]
 · right; exact ⟨by simp [h.1],h.2⟩
lemma embeddingVec_eq (x:P.Point) (m:P.HMon P.very):
  P.embeddingVec x m=P.g0 x m.1.gen*P.x0 x^m.1.x*P.y0 x^m.1.y:=by
 simp [embeddingVec,PencilData.term,x0,y0,g0]
lemma depth_nonneg (x y:P.Point):0≤P.depth x y:=by
 unfold depth
 split
 · exact le_rfl
 · exact posPart_nonneg _
@[simp] lemma depth_self (x:P.Point):P.depth x x=0:=by simp [depth]
@[simp] lemma contact_self (v:AbsPlace) (x:P.Point):P.contact v x x=0:=by simp [contact]
lemma contact_nonneg (v:AbsPlace) (x y:P.Point):0≤P.contact v x y:=
 P.depth_nonneg x y _
lemma Based.mono {P:Pencil} {x:P.Point} {F L:Level} (h:P.Based x F)
  (hle:F≤L):P.Based x L:=
 let ht:=Level.le_iff.mp hle
 ⟨ht h.x0,ht h.y0,fun g => ht (h.g0 g)⟩
open Filter in
lemma eventually_based (x:P.Point) : ∀ᶠ F in atTop,P.Based x F:=by
 have aux (z:Qbar) : ∀ᶠ F:Level in atTop,z∈F.toIntermediateField:=by
  obtain ⟨F,hF⟩:=Level.exists_mem z
  exact (eventually_ge_atTop F).mono fun _ h => Level.le_iff.mp h hF
 filter_upwards [aux (P.x0 x),aux (P.y0 x),eventually_all.mpr (fun g => aux (P.g0 x g))]
  with F hx hy hg
 exact ⟨hx,hy,hg⟩
lemma Based.embeddingVec {P:Pencil} {x:P.Point} {F:Level} (h:P.Based x F)
  (m:P.HMon P.very):P.embeddingVec x m∈F.toIntermediateField:=by
 rw [embeddingVec_eq]
 exact mul_mem (mul_mem (h.g0 _) (pow_mem h.x0 _)) (pow_mem h.y0 _)
end Pencil
end CurveBSD.BSD.P2
end
namespace CurveBSD.BSD.P2
section
variable {P:Pencil}
namespace Sec
def zeros (s:P.USec):P.Point →₀ ℕ:=
 Classical.epsilon fun D => ∀ x, ↑(D x)=s.order () x
namespace Pure
variable {s:P.USec} {n:ℕ}
private lemma zeros_spec (hs:s.Pure (fun _ => n)) (hne:s≠0):
  (∀ x, ↑(s.zeros x)=s.order () x) ∧
  s.zeros.sum (fun _ k => k)=n*P.deg:=by
 obtain ⟨D,hD,hsum⟩:=P.good.divisor s.uni n ((s.pure_uni_iff n).mpr hs)
  (mt (uni_eq_zero s).mp hne)
 have h (x) : ↑(D x)=s.order () x:=by
  rw [P.order_unit,P.uExpansion_apply,hD]
 have h' : ∀ x, ↑(s.zeros x)=s.order () x:=
  Classical.epsilon_spec (show ∃ D:P.Point →₀ ℕ, ∀ x, ↑(D x)=s.order () x from ⟨D,h⟩)
 refine ⟨h',?_⟩
 have:s.zeros=D:=Finsupp.ext fun x => by exact_mod_cast (h' x).trans (h x).symm
 rw [this,hsum]
lemma zeros_eq (hs:s.Pure (fun _ => n)) (hne:s≠0) (x:P.Point):
  ↑(s.zeros x)=s.order () x:=
 (hs.zeros_spec hne).1 x
lemma zeros_sum (hs:s.Pure (fun _ => n)) (hne:s≠0):
  s.zeros.sum (fun _ k => k)=n*P.deg:=
 (hs.zeros_spec hne).2
lemma zeros_card_le (hs:s.Pure (fun _ => n)) (hne:s≠0):
  s.zeros.support.card≤n*P.deg:=by
 rw [← hs.zeros_sum hne]
 rw [show s.zeros.support.card = ∑ _x∈s.zeros.support,1 by simp]
 apply Finset.sum_le_sum
 intro x hx
 exact Nat.one_le_iff_ne_zero.mpr <| Finsupp.mem_support_iff.mp hx
lemma zeros_support_nonempty (hs:s.Pure (fun _ => n)) (hne:s≠0) (hn:0<n):
  s.zeros.support.Nonempty:=by
 by_contra! h
 have:0<s.zeros.sum (fun _ k => k):=by
  rw [hs.zeros_sum hne]; exact mul_pos hn P.deg_pos
 simp [Finsupp.sum,h] at this
lemma zeros_simple (hs:s.Pure (fun _ => n)) (hne:s≠0)
  (h:s.zeros.support.card=n*P.deg):
  ∀ x∈s.zeros.support,s.zeros x=1:=by
 have hle : ∀ x ∈ s.zeros.support, 1 ≤ s.zeros x :=
  fun _ hx => Nat.one_le_iff_ne_zero.mpr <| Finsupp.mem_support_iff.mp hx
 have heq : ∑ _x∈s.zeros.support,1 = ∑ x∈s.zeros.support,s.zeros x:=by
  simpa [Finsupp.sum,h] using (hs.zeros_sum hne).symm
 exact fun x hx => ((Finset.sum_eq_sum_iff_of_le hle).mp heq x hx).symm
lemma zeros_smul (hs:s.Pure (fun _ => n)) (hne:s≠0) {a:Qbar} (ha:a≠0):
  (a•s).zeros=s.zeros:=by
 ext x
 suffices ↑((a•s).zeros x)=(s.zeros x:ℕ∞) by exact_mod_cast this
 rw [hs.zeros_eq hne,(hs.smul a).zeros_eq (smul_ne_zero ha hne),s.order_smul ha]
lemma zeros_mul (hs:s.Pure (fun _ => n)) (hne:s≠0)
  {t:P.USec} {m:ℕ} (ht:t.Pure (fun _ => m)) (htne:t≠0):
  (s*t).zeros=s.zeros+t.zeros:=by
 ext x
 have hp:(s*t).Pure (fun _ => n+m):=hs.mul ht
 suffices ↑((s*t).zeros x)=(s.zeros x:ℕ∞) + ↑(t.zeros x) by
  rw [Finsupp.add_apply]
  exact_mod_cast this
 rw [hp.zeros_eq (mul_ne_zero hne htne),s.order_mul,hs.zeros_eq hne,ht.zeros_eq htne]
end Pure
end Sec
namespace Pencil
variable (P)
def uVal (x:P.Point):P.USec →ₐ[Qbar] Qbar:=
 AlgHom.comp { PowerSeries.constantCoeff with commutes':=by simp } (P.uExpansion x)
lemma order_ne_zero_iff (x:P.Point) (s:P.USec):s.order () x≠0 ↔ P.uVal x s=0:=by
 rw [P.order_unit,PowerSeries.order_ne_zero_iff_constCoeff_eq_zero]
 rfl
lemma uVal_eq (x:P.Point) (s:P.USec):
  P.uVal x s=(P.uExpansion x s).constantCoeff:=rfl
lemma uVal_uMon (x:P.Point) (m:P.Mon):
  P.uVal x (P.uMon m)=P.g0 x m.gen*P.x0 x^m.x*P.y0 x^m.y:=by
 simp [uVal_eq,PencilData.term,g0,x0,y0]
@[simp] lemma uVal_uX (x:P.Point):P.uVal x P.uX=P.x0 x:=by simp [uVal_eq,uX,x0]
@[simp] lemma uVal_uY (x:P.Point):P.uVal x P.uY=P.y0 x:=by simp [uVal_eq,uY,y0]
@[simp] lemma uVal_uGen (x:P.Point) (g:P.Gen):P.uVal x (P.uGen g)=P.g0 x g:=by
 simp [uVal_eq,uGen,g0]
lemma pure_uX:P.uX.Pure (fun _ => 1):=by simpa [uX] using P.pure_uMon P.mX
lemma pure_uY:P.uY.Pure (fun _ => 1):=by simpa [uY] using P.pure_uMon P.mY
lemma pure_uGen (g:P.Gen):(P.uGen g).Pure (fun _ => P.start g):=P.pure_uMon (P.mGen g)
def linearForm (z:Qbar):P.USec:=P.uX-z•P.uY
lemma pure_linearForm (z:Qbar):(P.linearForm z).Pure (fun _ => 1):=
 P.pure_uX.sub (P.pure_uY.smul z)
@[simp] lemma linearForm_ne_zero (z:Qbar):P.linearForm z≠0:=by
 intro hz
 have h:P.mY≠P.mX:=by simp [PencilData.mX,PencilData.mY]
 have h':=congrArg (fun s => s.uni P.mX) hz
 simp [linearForm,uX,uY,h] at h'
lemma order_linearForm_ne_zero (z:Qbar) (x:P.Point):
  (P.linearForm z).order () x≠0 ↔ x∈P.affineFiber z:=by
 rw [P.order_ne_zero_iff,mem_affineFiber]
 rcases P.y0_cases x with h | ⟨h1,h2⟩
 · simp [linearForm,h,sub_eq_zero]
 · simp [linearForm,h1,h2]
end Pencil
lemma Sec.Pure.mem_zeros {s:P.USec} {n} (hs:s.Pure (fun _ => n)) (hne:s≠0)
  (x:P.Point):
  x∈s.zeros.support ↔ s.order () x≠0:=by
 rw [Finsupp.mem_support_iff, ← hs.zeros_eq hne]
 simp
namespace Pencil
variable (P)
lemma zeros_linearForm_support (z:Qbar):
  ↑(P.linearForm z).zeros.support=P.affineFiber z:=
 Set.ext fun x =>
  ((P.pure_linearForm z).mem_zeros (P.linearForm_ne_zero z) x).trans (P.order_linearForm_ne_zero z x)
lemma finite_affineFiber (z:Qbar):(P.affineFiber z).Finite:=
 P.zeros_linearForm_support z ▸ Finset.finite_toSet _
lemma affineFiber_nonempty (z:Qbar):(P.affineFiber z).Nonempty:=by
 rw [← P.zeros_linearForm_support]
 exact Finset.coe_nonempty.mpr <|
  (P.pure_linearForm z).zeros_support_nonempty (P.linearForm_ne_zero z) Nat.one_pos
lemma ncard_affineFiber_le (z:Qbar):(P.affineFiber z).ncard≤P.deg:=by
 rw [← P.zeros_linearForm_support,Set.ncard_coe_finset]
 simpa using (P.pure_linearForm z).zeros_card_le (P.linearForm_ne_zero z)
end Pencil
end
namespace Pencil
variable (P:Pencil)
def root (v:AbsPlace) (s:P.USec):ℝ:=
 ⨅ m:s.uni.support, - Real.log (v.abs (s.uni m))
open Classical in
def cap (v:AbsPlace) (x y:P.Point) (t:ℝ):ℝ:=
 if x=y then t else min t (P.contact v x y)
def gauss (v:AbsPlace) (s:P.USec) (x:P.Point) (t:ℝ):ℝ:=
 P.root v s+s.zeros.sum (fun y n => n*P.cap v x y t)
@[simp] lemma cap_self (v:AbsPlace) (x:P.Point) (t:ℝ):P.cap v x x t=t:=
 ite_eq_left rfl
lemma cap_nonneg (v:AbsPlace) (x y:P.Point) {t:ℝ} (ht:0≤t):
  0≤P.cap v x y t:=by
 unfold cap
 split
 · exact ht
 · exact le_min ht (P.contact_nonneg v x y)
@[simp] lemma cap_zero (v:AbsPlace) (x y:P.Point):
  P.cap v x y 0=0:=by simp [cap,P.contact_nonneg v]
@[simp] lemma gauss_zero (v:AbsPlace) (s:P.USec) (x:P.Point):
  P.gauss v s x 0=P.root v s:=by simp [gauss]
lemma root_bound (v:AbsPlace) (s:P.USec) (m:P.Mon):
  v.abs (s.uni m)≤Real.exp (-P.root v s):=by
 by_cases hm:s.uni m=0
 · simp [hm,(Real.exp_pos _).le]
 rw [← Real.log_le_iff_le_exp (v.abs.pos hm),le_neg]
 exact ciInf_le (Set.finite_range _).bddBelow (⟨m,Finsupp.mem_support_iff.mpr hm⟩:s.uni.support)
lemma le_root_iff (v:AbsPlace) {s:P.USec} (h:s≠0) {t:ℝ}:
  t≤P.root v s ↔ ∀ m,v.abs (s.uni m)≤Real.exp (-t):=by
 refine ⟨fun h m => (P.root_bound v s m).trans (Real.exp_le_exp.mpr (neg_le_neg h)), ?_⟩
 have:Nonempty (s.uni.support:Type):=by rw [Finset.nonempty_coe_sort,Finsupp.support_nonempty_iff]; simpa using h
 intro h
 apply le_ciInf
 intro m
 rw [le_neg,Real.log_le_iff_le_exp (v.abs.pos (Finsupp.mem_support_iff.mp m.property))]
 exact h m
lemma root_nonneg_iff (v:AbsPlace) {s:P.USec} (h:s≠0):
  0≤P.root v s ↔ ∀ m,v.abs (s.uni m)≤1:=by
 simp [P.le_root_iff v h]
lemma root_smul (v:AbsPlace) {s:P.USec} (h:s≠0) {a:Qbar} (ha:a≠0):
  P.root v (a•s)=P.root v s-Real.log (v.abs a):=by
 apply eq_of_forall_le_iff
 intro r
 rw [le_sub_iff_add_le,P.le_root_iff v h,P.le_root_iff v (smul_ne_zero ha h)]
 simp_rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,
  neg_add',sub_eq_add_neg,Real.exp_add,Real.exp_neg,Real.exp_log (v.abs.pos ha),
  ← div_eq_mul_inv,le_div_iff₀' (v.abs.pos ha)]
lemma gauss_smul (v:AbsPlace) {s:P.USec} {n:ℕ} (hs:s.Pure (fun _ => n)) (h:s≠0)
  {a:Qbar} (ha:a≠0) (x:P.Point) (t:ℝ):
  P.gauss v (a•s) x t=P.gauss v s x t-Real.log (v.abs a):=by
 rw [gauss,P.root_smul v h ha,hs.zeros_smul h ha,gauss]
 abel
lemma le_gauss (v:AbsPlace) (s:P.USec) (x y:P.Point) {t:ℝ} (ht:0≤t):
  P.root v s+s.zeros y*P.cap v x y t≤P.gauss v s x t:=by
 rw [gauss]
 let g (z:P.Point) (n:ℕ):=n*P.cap v x z t
 have hg:0≤g:=fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (P.cap_nonneg v x _ ht)
 have h:=s.zeros.single_le_sum hg y
 rw [Finsupp.sum_single_index (by simp)] at h
 exact add_le_add le_rfl h
end CurveBSD.BSD.P2.Pencil
section
open Filter
namespace CurveBSD
open Filter
namespace BSD.P2.Pencil
variable (P:Pencil)
structure Primitive (v:AbsPlace) (n:ℕ) (s:P.USec):Prop where
 pure:s.Pure (fun _ => n)
 ne:s≠0
 root_eq:P.root v s=0
structure Prescribed (v:AbsPlace) (n:ℕ) (T:Finset P.Point) (D:P.Point →₀ ℕ)
  (s:P.USec):Prop extends P.Primitive v n s where
 eq (x):x∈T → s.zeros x=D x
 avoid (x):x∈T → ∀ y∈s.zeros.support,y∉T → P.contact v x y=0
def Interpolates (v:AbsPlace) (C:ℕ):Prop:=
 ∀ (n:ℕ) (T:Finset P.Point) (D:P.Point →₀ ℕ),
  D.support⊆T → D.sum (fun _ k => k)+C≤n*P.deg →
   ∃ s,P.Prescribed v n T D s
def WholeAt (v:AbsPlace) (s:P.USec):Prop:=
 ∀ m,v.abs (s.uni m)≤1
lemma Primitive.wholeAt {P:Pencil} {v:AbsPlace} {n:ℕ} {s:P.USec}
  (h:P.Primitive v n s):P.WholeAt v s:=
 (P.root_nonneg_iff v h.ne).mp (le_of_eq h.root_eq.symm)
section Pair
variable {P} {v:AbsPlace} {C:ℕ}
end Pair
end BSD.P2.Pencil
end CurveBSD
end
section
open Filter
namespace CurveBSD
namespace BSD.P2.Pencil
open Real Filter
open scoped Classical
variable (P:Pencil) (v:AbsPlace)
abbrev At (k:ℕ) (s:P.USec):=s.Pure (fun _ ↦ k)
def normalizer (x:P.Point):Qbar:=
 if 1<v.abs (P.x0 x) then P.x0 x else 1
lemma abs_normalizer (x:P.Point):
  v.abs (P.normalizer v x)=max 1 (v.abs (P.x0 x)):=by
 unfold normalizer
 split
 · exact (max_eq_right (le_of_lt ‹_›)).symm
 · rw [map_one,max_eq_left (not_lt.mp ‹_›)]
lemma normalizer_ne (x:P.Point):P.normalizer v x≠0:=by
 intro h
 have hn:=P.abs_normalizer v x
 rw [h,map_zero] at hn
 exact (lt_irrefl 0) ((lt_of_lt_of_le zero_lt_one (le_max_left ..)).trans_le hn.ge)
def nVal (k:ℕ) (x:P.Point):P.USec →ₗ[Qbar] Qbar:=
 (P.normalizer v x^k)⁻¹•(P.uVal x).toLinearMap
lemma nVal_eq (k:ℕ) (x:P.Point) (s:P.USec):
  P.nVal v k x s=(P.normalizer v x^k)⁻¹*P.uVal x s:=rfl
lemma nVal_eq_zero (k:ℕ) (x:P.Point) (s:P.USec):
  P.nVal v k x s=0 ↔ P.uVal x s=0:=by
 simp [nVal_eq,pow_ne_zero k (P.normalizer_ne v x)]
lemma nVal_mul (m n:ℕ) (x:P.Point) (s t:P.USec):
  P.nVal v (m+n) x (s*t)=P.nVal v m x s*P.nVal v n x t:=by
 simp only [nVal_eq,pow_add,map_mul,mul_inv_rev]
 ring
def chord (x y:P.Point):ℝ:=
 if x=y then 0 else exp (-P.contact v x y)
@[simp] lemma chord_self (x:P.Point):P.chord v x x=0:=ite_eq_left rfl
lemma chord_nonneg (x y:P.Point):0≤P.chord v x y:=by
 unfold chord; split <;> positivity
lemma chord_pos {x y:P.Point} (h:x≠y):0<P.chord v x y:=by
 rw [chord,ite_eq_right h]; positivity
lemma chord_le_one (x y:P.Point):P.chord v x y≤1:=by
 unfold chord; split
 · exact zero_le_one
 · exact exp_le_one_iff.mpr (neg_nonpos.mpr (P.contact_nonneg ..))
structure MetricLaws:Prop where
 nonarch : ¬ v.IsArch
 symm (x y:P.Point):P.contact v x y=P.contact v y x
 ultra (x y z : P.Point) : P.chord v x z ≤ max (P.chord v x y) (P.chord v y z)
 whole {k:ℕ} {s:P.USec} (h:P.At k s) (hs:P.WholeAt v s)
  (x:P.Point):v.abs (P.nVal v k x s)≤1
 lip {k:ℕ} {s:P.USec} (h:P.At k s) (hs:P.WholeAt v s)
  (x y:P.Point):v.abs (P.nVal v k x s-P.nVal v k y s)≤P.chord v x y
 separate (x y:P.Point):
  ∃ s:P.USec,P.At P.very s∧P.WholeAt v s∧P.uVal x s=0 ∧
   v.abs (P.nVal v P.very y s)=P.chord v x y
 pad (x:P.Point) (k:ℕ):
  ∃ s:P.USec,P.At k s∧P.WholeAt v s∧P.nVal v k x s=1
def ProdLaw:Prop:=
 ∀ ⦃n m:ℕ⦄ ⦃s t:P.USec⦄,P.Primitive v n s → P.Primitive v m t →
  P.Primitive v (n+m) (s*t)
def rootProd (s:P.USec) (y:P.Point):ℝ:=
 s.zeros.prod fun x j ↦ P.chord v x y^j
def Endpoint:Prop:=
 ∀ ⦃n:ℕ⦄ ⦃s:P.USec⦄,P.Primitive v n s → ∀ y:P.Point,
  v.abs (P.nVal v n y s)=P.rootProd v s y
lemma whole_zero:P.WholeAt v 0:=by intro; simp
lemma whole_one:P.WholeAt v 1:=by
 intro m; rw [Sec.uni_one,Finsupp.single_apply]
 split <;> simp
lemma whole_uMon (m:P.Mon):P.WholeAt v (P.uMon m):=by
 intro i; rw [Sec.uni_uMon,Finsupp.single_apply]
 split <;> simp
variable {P v} {s t:P.USec}
lemma WholeAt.add (hn : ¬ v.IsArch) (h:P.WholeAt v s) (k:P.WholeAt v t):
  P.WholeAt v (s+t):=by
 intro m
 rw [Sec.uni_add,Finsupp.add_apply]
 exact (AbsPlace.nonarch hn ..).trans (max_le (h m) (k m))
lemma WholeAt.neg (h:P.WholeAt v s):P.WholeAt v (-s):=by
 intro m
 rw [Sec.uni_neg,Finsupp.neg_apply,AbsoluteValue.map_neg]
 exact h m
lemma WholeAt.sub (hn : ¬ v.IsArch) (h:P.WholeAt v s) (k:P.WholeAt v t):
  P.WholeAt v (s-t):=by
 rw [sub_eq_add_neg]; exact h.add hn k.neg
lemma WholeAt.smul (h:P.WholeAt v s) {a:Qbar} (ha:v.abs a≤1):
  P.WholeAt v (a•s):=by
 intro m; rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul]
 exact le_trans (mul_le_of_le_one_left (v.abs.nonneg _) ha) (h m)
lemma whole_sum (hn : ¬ v.IsArch) {J:Type*} {z:Finset J} {f:J → P.USec}
  (h : ∀ i∈z,P.WholeAt v (f i)):P.WholeAt v (∑ i∈z,f i):=
 Finset.sum_induction f _ (fun _ _ ↦ WholeAt.add hn) (P.whole_zero v) h
lemma WholeAt.mul (hn : ¬ v.IsArch) (h:P.WholeAt v s) (k:P.WholeAt v t):
  P.WholeAt v (s*t):=by
 rw [← Sec.sum_uMon s, ← Sec.sum_uMon t,Finset.sum_mul]
 refine whole_sum hn fun m _ ↦ ?_
 rw [Finset.mul_sum]
 refine whole_sum hn fun u _ ↦ ?_
 rw [smul_mul_assoc,mul_smul_comm]
 refine WholeAt.smul (WholeAt.smul ?_ (k u)) (h m)
 intro i; rw [Sec.uni_uMon_mul_uMon]
 exact AbsPlace.abs_le_one hn (P.integral_times ..)
lemma WholeAt.pow (hn : ¬ v.IsArch) (h:P.WholeAt v s) (k:ℕ):P.WholeAt v (s^k):=by
 induction k with
 | zero => rw [pow_zero]; exact P.whole_one v
 | succ k ih => rw [pow_succ]; exact ih.mul hn h
variable {n:ℕ}
lemma primitive_of_coeff (h:P.At n s) (hw:P.WholeAt v s)
  (m:P.Mon) (hm:v.abs (s.uni m)=1):
  P.Primitive v n s:=by
 have hs:s≠0:=by rintro rfl; simp at hm
 refine ⟨h,hs,le_antisymm ?_ ((P.root_nonneg_iff v hs).mpr hw)⟩
 apply neg_nonneg.mp
 apply Real.one_le_exp_iff.mp
 rw [← hm]
 exact P.root_bound v s m
lemma factor_primitive (v:AbsPlace) (h:P.At n s) (hne:s≠0):
  ∃ (m:P.Mon) (u:P.USec),P.Primitive v n u ∧
   u.uni m=1∧s.uni m≠0∧s=s.uni m•u:=by
 have:s.uni.support.Nonempty:=by simpa [Finset.nonempty_iff_ne_empty] using hne
 obtain ⟨m,hm,hmx⟩:=Finset.exists_max_image _ (fun i ↦ v.abs (s.uni i)) this
 have ne:=Finsupp.mem_support_iff.mp hm
 let u:=(s.uni m)⁻¹•s
 have eq:u.uni m=1:=by
  rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,inv_mul_cancel₀ ne]
 have w:P.WholeAt v u:=by
  intro i
  rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,map_inv₀,
   inv_mul_le_iff₀ (v.abs.pos ne),mul_one]
  by_cases hi:s.uni i=0
  · rw [hi,map_zero]; exact v.abs.nonneg _
  exact hmx i (Finsupp.mem_support_iff.mpr hi)
 exact ⟨m,u,primitive_of_coeff (h.smul _) w m (by rw [eq,map_one]),
  eq,ne,(smul_inv_smul₀ ne s).symm⟩
lemma Primitive.root_scalar (h:P.Primitive v n s) {a:Qbar} (ha:a≠0):
  P.root v (a•s) = -log (v.abs a):=by
 rw [P.root_smul v h.ne ha,h.root_eq,zero_sub]
lemma Primitive.coeff (h:P.Primitive v n s) : ∃ m:P.Mon,v.abs (s.uni m)=1:=by
 obtain ⟨m,u,hu,_,ne,eq⟩:=factor_primitive v h.pure h.ne
 have e:=h.root_eq
 rw [eq,hu.root_scalar ne,neg_eq_zero] at e
 exact ⟨m,by rw [← Real.exp_log (v.abs.pos ne),e,Real.exp_zero]⟩
lemma Primitive.scalar_iff (h:P.Primitive v n s) (a:Qbar):
  P.Primitive v n (a•s) ↔ v.abs a=1:=by
 constructor
 · intro g
   have ne:a≠0:=by rintro rfl; simpa using g.ne
   have e:=g.root_eq
   rw [h.root_scalar ne,neg_eq_zero] at e
   rw [← Real.exp_log (v.abs.pos ne),e,Real.exp_zero]
 · intro e
   obtain ⟨m,hm⟩:=h.coeff
   refine primitive_of_coeff (h.pure.smul a) (h.wholeAt.smul e.le) m ?_
   rw [Sec.uni_smul,Finsupp.smul_apply,smul_eq_mul,map_mul,e,hm,mul_one]
lemma MetricLaws.chord_comm (h:P.MetricLaws v) (x y:P.Point):
  P.chord v x y=P.chord v y x:=by rw [chord,chord,eq_comm (a:=x),h.symm x y]
lemma MetricLaws.primitive_val (h:P.MetricLaws v)
  (hs:P.At n s) (hw:P.WholeAt v s)
  (x:P.Point) (he:v.abs (P.nVal v n x s)=1):
  P.Primitive v n s:=by
 obtain ⟨i,u,hu,_,_,eq⟩:=factor_primitive v hs (by rintro rfl; simp at he)
 rw [eq,map_smul,smul_eq_mul,map_mul] at he
 rw [eq,hu.scalar_iff]
 apply le_antisymm (hw i)
 have hle:=mul_le_of_le_one_right (v.abs.nonneg (s.uni i)) (h.whole hu.pure hu.wholeAt x)
 rwa [he] at hle
lemma very_pos (P:Pencil):0<P.very:=by unfold very; positivity
variable (P)
def supplyCost:=(∑ g,P.start g)
lemma supply (D:P.Point →₀ ℕ):
  ∃ (n:ℕ) (s:P.USec),
   n*P.deg≤D.sum (fun _ i ↦ i)+P.supplyCost ∧
   P.At n s ∧ s ≠ 0 ∧ D ≤ s.zeros := by
 have hdp:0<P.deg:=Fintype.card_pos_iff.mpr ⟨P.unit⟩
 let d:=D.sum fun _ i ↦ i
 let g := ∑ i,P.start i
 let n:=(d+g)/P.deg
 have hc:d<Fintype.card (P.HMon n):=by
  have h:d+g<(n+1)*P.deg:=(Nat.div_lt_iff_lt_mul hdp).mp (Nat.lt_succ_self n)
  exact Nat.lt_of_add_lt_add_right (h.trans_le (P.card_hMon_lower _))
 let I:=(x:D.support)×Fin (D x)
 have e:Fintype.card I=d:=by
  simp [I,d,Fintype.card_sigma,Finsupp.sum,Finset.sum_attach]
 let f:(P.HMon n → Qbar) →ₗ[Qbar] (I → Qbar):=
  LinearMap.pi fun i ↦ (LinearMap.proj i.2).comp (P.taylor i.1 n _).mulVecLin
 obtain ⟨z,hz,hne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=f) (by simpa [Module.finrank_pi,e] using hc))
 let s:=P.uEquiv.symm (P.inflate n z)
 have eq:s.uni=P.inflate n z:=P.uEquiv.apply_symm_apply _
 have hs:P.At n s:=by
  apply (s.pure_uni_iff n).mp; rw [eq]; exact P.pure_inflate n z
 have sn:s≠0:=by
  intro he; apply hne; apply P.inflate_injective n
  rw [← eq,he,Sec.uni_zero,map_zero]
 refine ⟨n,s,Nat.div_mul_le_self ..,hs,sn,?_⟩
 intro x
 by_cases hx:D x=0
 · rw [hx]; exact Nat.zero_le _
 have hk:(P.taylor x n (D x)).mulVec z=0:=
  funext fun i ↦ congrFun (LinearMap.mem_ker.mp hz) ⟨⟨x,Finsupp.mem_support_iff.mpr hx⟩,i⟩
 have hh:=(P.taylor_mulVec_eq_zero_iff ..).mp hk
 rw [← eq, ← P.uExpansion_apply, ← P.order_unit, ← hs.zeros_eq sn] at hh
 exact_mod_cast hh
end BSD.P2.Pencil
namespace BSD.P2.Pencil.Reduce
open scoped Classical
abbrev pt {α:Type} (x:α):=Finsupp.single x (1:ℕ)
lemma divisor_induction {α:Type} {motive:(α →₀ ℕ) → Prop} (D:α →₀ ℕ)
  (zero:motive 0) (step : ∀ x D,motive D → motive (pt x+D)):motive D:=by
 induction D using Finsupp.induction with
 | zero => exact zero
 | single_add x n D _ hn ih =>
   clear hn
   induction n with
   | zero => simpa
   | succ n ih' =>
     rw [add_comm n,Finsupp.single_add,add_assoc]
     exact step _ _ ih'
lemma pt_le_iff {α:Type} (x:α) (D:α →₀ ℕ):
  pt x≤D ↔ x∈D.support:=by
 rw [Finsupp.single_le_iff,Nat.one_le_iff_ne_zero,Finsupp.mem_support_iff]
end BSD.P2.Pencil.Reduce
end CurveBSD
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil}
open Grid
section Aux
variable {s t:P.USec} {k:ℕ}
lemma At.freq (hs:P.At k s) (hne:s≠0):
  ∀ᶠ x in cofinite,P.uVal x s≠0:=by
 filter_upwards [Finset.eventually_cofinite_notMem s.zeros.support] with x hx
 rwa [Ne, ← P.order_ne_zero_iff, ← hs.mem_zeros hne]
lemma At.sum (hs:P.At k s):
  ∑ m:P.HMon k,s.uni m.1•P.uMon m.1=s:=
 (assemble_eq_sum (row P k s)).symm.trans (assemble_row hs)
lemma At.ws (hs:P.At k s) {m} (hm:s.uni m≠0):P.weight m=k:=
 ((s.pure_uni_iff k).mpr hs) m hm
lemma At.times (hs:P.At k s) {l} (ht:P.At l t):P.At (k+l) (s*t):=hs.mul ht
lemma At.power (hs:P.At k s) (n:ℕ):P.At (n*k) (s^n):=hs.pow _
lemma At.power_one (hs:P.At 1 s) (n:ℕ):P.At n (s^n):=by simpa using hs.power n
variable (P)
lemma at_X_pow (n):P.At n (P.uX^n):=At.power_one P.pure_uX _
lemma at_Y_pow (n):P.At n (P.uY^n):=At.power_one P.pure_uY _
def uJet (x:P.Point) (i:ℕ):P.USec →ₗ[Qbar] Qbar:=
 PowerSeries.coeff i ∘ₗ (P.uExpansion x).toLinearMap
lemma uJet_zero (x:P.Point) (s:P.USec):P.uJet x 0 s=P.uVal x s:=by
  change PowerSeries.coeff 0 (P.uExpansion x s) = _
  simp [uVal_eq]
lemma le_order_iff (x:P.Point) (s:P.USec) (r:ℕ):
  ↑r ≤ s.order () x ↔ ∀ j < r, P.uJet x j s = 0 := by
 rw [P.order_unit]
 exact ⟨fun h j hj ↦ PowerSeries.coeff_of_lt_order _ ((Nat.cast_lt.mpr hj).trans_le h),
  PowerSeries.nat_le_order _ _⟩
lemma order_one_iff (x:P.Point) (s:P.USec):
  s.order () x=1 ↔ P.uVal x s=0∧P.uJet x 1 s≠0:=by
 rw [← P.uJet_zero]
 have e1:=P.le_order_iff x s 1
 have e2:=P.le_order_iff x s 2
 norm_num only [Nat.forall_lt_succ_right,Nat.not_lt_zero,IsEmpty.forall_iff,implies_true,true_and,and_true,Nat.cast_ofNat,Nat.cast_one] at e1 e2
 have:s.order () x<2 ↔ s.order () x≤1:=ENat.lt_natCast_add_one_iff (n:=1)
 rw [le_antisymm_iff, ← this, ← not_le,e2,e1]
 tauto
lemma uJet_one_mul (x:P.Point) (s t:P.USec):
  P.uJet x 1 (s*t)=P.uJet x 1 s*P.uVal x t+P.uJet x 1 t*P.uVal x s:=by
 change PowerSeries.coeff 1 (P.uExpansion x (s*t)) =
  PowerSeries.coeff 1 (P.uExpansion x s)*P.uVal x t +
  PowerSeries.coeff 1 (P.uExpansion x t)*P.uVal x s
 simp [uVal_eq,PowerSeries.coeff_one_mul]
def jetCost:=P.supplyCost+(Finset.univ.sup P.start)*P.deg
lemma le_very:2+P.jetCost≤P.very*P.deg:=by
 let b:=Finset.univ.sup P.start
 have h:P.supplyCost≤b*P.deg:=calc
  _ ≤ ∑ _:P.Gen,b:=Finset.sum_le_sum fun _ hg ↦ Finset.le_sup hg
  _=_:=by simp [PencilData.deg,mul_comm]
 have hp:=P.deg_pos
 unfold jetCost very
 rw [mul_assoc,add_mul,one_mul]
 unfold b at h
 omega
lemma card_hMon_add (k n:ℕ) (hk:Finset.univ.sup P.start≤k):
  Fintype.card (P.HMon (k+n))=Fintype.card (P.HMon k)+n*P.deg:=by
 rw [card_hMon,card_hMon,show n*P.deg = ∑ _:P.Gen,n by simp [PencilData.deg,mul_comm],
  ← Finset.sum_add_distrib]
 refine Finset.sum_congr rfl fun g hg ↦ ?_
 have:P.start g≤k:=(Finset.le_sup hg).trans hk
 omega
end Aux
lemma IsFull.interpolate (h:P.IsFull) (d:ℕ) (D:P.Point →₀ ℕ)
  (hd:D.sum (fun _ n ↦ n)+P.jetCost≤d*P.deg) (f:P.Point → ℕ → Qbar):
  ∃ s:P.USec,P.At d s ∧ ∀ x j,j<D x → P.uJet x j s=f x j:=by
 obtain ⟨n,t,hn,ht,ne,hD⟩:=P.supply D
 have hdn:Finset.univ.sup P.start+n≤d:=by
  apply (Nat.mul_le_mul_right_iff P.deg_pos).mp
  unfold jetCost at hd
  rw [add_mul]; omega
 obtain ⟨k,rfl⟩ : ∃ k,d=k+n:=⟨d-n,by omega⟩
 let I:=(x:t.zeros.support)×Fin (t.zeros x)
 have e:Fintype.card I=n*P.deg:=by
  simp [I,Fintype.card_sigma,Finset.sum_attach]
  exact ht.zeros_sum ne
 let F:(P.HMon (k+n) → Qbar) →ₗ[Qbar] I → Qbar:=
  LinearMap.pi fun i ↦ P.uJet i.1 i.2 ∘ₗ assemble P _
 let G:=row P (k+n) ∘ₗ LinearMap.mulRight Qbar t ∘ₗ assemble P k
 have ker:F.ker≤G.range:=by
  intro v hv
  have hvan (x):t.order () x≤(assemble P (k+n) v).order () x:=by
   rw [← ht.zeros_eq ne,P.le_order_iff]
   intro j hj
   exact congrFun (LinearMap.mem_ker.mp hv) ⟨⟨x,Finsupp.mem_support_iff.mpr (by omega)⟩,j,hj⟩
  simp_rw [P.order_unit] at hvan
  obtain ⟨s,hs,eq⟩:=h k n t _ ht (pure_assemble v) ne hvan
  refine ⟨row P k s, ?_⟩
  change row P _ (assemble P k (row P k s)*t)=v
  rw [assemble_row hs, ← eq,row_assemble]
 have surj:Function.Surjective F:=by
  apply LinearMap.range_eq_top.mp
  apply Submodule.eq_top_of_finrank_eq
  refine Nat.le_antisymm (Submodule.finrank_le _) ?_
  have h₁:=(Submodule.finrank_mono ker).trans G.finrank_range_le
  have h₂:=F.finrank_range_add_finrank_ker
  rw [Module.finrank_pi] at h₁ h₂ ⊢
  have:=P.card_hMon_add k n (by omega)
  omega
 obtain ⟨v,hv⟩:=surj fun i ↦ f i.1 i.2
 refine ⟨_,pure_assemble v,fun x j hj ↦ ?_⟩
 have hj':=hj.trans_le (hD x)
 exact congrFun hv ⟨⟨x,Finsupp.mem_support_iff.mpr (by omega)⟩,j,hj'⟩
lemma IsFull.jet_at (h:P.IsFull) {k:ℕ} (le:P.very≤k) (x:P.Point) (a b:Qbar):
  ∃ s:P.USec,P.At k s∧P.uVal x s=a∧P.uJet x 1 s=b:=by
 obtain ⟨s,hs,e⟩:=h.interpolate k (Finsupp.single x 2)
  (by simpa using P.le_very.trans (Nat.mul_le_mul_right _ le)) (fun _ j ↦ if j=0 then a else b)
 exact ⟨s,hs,by rw [← P.uJet_zero,e x 0 (by simp)]; simp,by rw [e x 1 (by simp)]; simp⟩
lemma IsFull.jet (h:P.IsFull) (x:P.Point) (a b:Qbar):
  ∃ s:P.USec,P.At P.very s∧P.uVal x s=a∧P.uJet x 1 s=b:=
 h.jet_at le_rfl x a b
lemma IsFull.separate_at (h:P.IsFull) {k:ℕ} (le:P.very≤k) {x y:P.Point} (hne:x≠y) (a b:Qbar):
  ∃ s:P.USec,P.At k s∧P.uVal x s=a∧P.uVal y s=b:=by
 obtain ⟨s,hs,e⟩:=h.interpolate k (Finsupp.single x 1+Finsupp.single y 1)
  (by rw [Finsupp.sum_add_index (by simp) (by simp)]; simpa using P.le_very.trans (Nat.mul_le_mul_right _ le))
  (fun z _ ↦ if x=z then a else b)
 simp only [← P.uJet_zero]
 exact ⟨s,hs,
  by rw [e x 0 (by simp [hne.symm]),ite_eq_left rfl],
  by rw [e y 0 (by simp [hne]),ite_eq_right hne]⟩
lemma IsFull.separate (h:P.IsFull) {x y:P.Point} (hne:x≠y) (a b:Qbar):
  ∃ s:P.USec,P.At P.very s∧P.uVal x s=a∧P.uVal y s=b:=
 h.separate_at le_rfl hne a b
structure Simple (P:Pencil) (k:ℕ) (s:P.USec):Prop where
 at_:P.At k s
 ne:s≠0
 order (x) (hx:P.uVal x s=0):s.order () x=1
variable {k:ℕ} {s:P.USec}
lemma At.mem_zeros_iff (hs:P.At k s) (hne:s≠0) (x):
  x∈s.zeros.support ↔ P.uVal x s=0:=by
 rw [hs.mem_zeros hne,P.order_ne_zero_iff]
lemma Simple.mem (h:P.Simple k s) (x):
  x∈s.zeros.support ↔ P.uVal x s=0:=
 h.at_.mem_zeros_iff h.ne x
lemma Simple.ones (h:P.Simple k s) {x} (hx:x∈s.zeros.support):s.zeros x=1:=by
 exact_mod_cast (h.at_.zeros_eq h.ne x).trans (h.order x ((h.mem x).mp hx))
lemma Simple.card (h:P.Simple k s):s.zeros.support.card=k*P.deg:=by
 rw [← h.at_.zeros_sum h.ne,Finsupp.sum]
 simpa using Finset.sum_congr (s₁:=s.zeros.support) rfl (fun _ hx ↦ (h.ones hx).symm)
lemma At.simple (hs : P.At k s) (hne : s ≠ 0) (h : k * P.deg ≤ s.zeros.support.card) :
  P.Simple k s:=by
 refine ⟨hs,hne,fun x hx ↦ ?_⟩
 rw [← hs.zeros_eq hne,hs.zeros_simple hne ((hs.zeros_card_le hne).antisymm h) x
  ((hs.mem_zeros_iff hne _).mpr hx),Nat.cast_one]
lemma At.zero (hs:P.At k s) (f:P.USec →ₗ[Qbar] Qbar)
  (h : ∀ m:P.HMon k,f (P.uMon m.1)=0):f s=0:=by
 rw [← hs.sum,map_sum]
 exact Finset.sum_eq_zero fun m _ ↦ by rw [map_smul,h,smul_zero]
lemma IsFull.ext (h:P.IsFull) (x y:P.Point) (a:Qbar)
  (he : ∀ m:P.HMon P.very,P.uVal x (P.uMon m.1)=a*P.uVal y (P.uMon m.1)):
  x=y:=by
 by_contra hn
 obtain ⟨s,hs,hx,hy⟩:=h.separate hn 1 0
 have e:=hs.zero ((P.uVal x).toLinearMap-a•(P.uVal y).toLinearMap)
  (fun m ↦ sub_eq_zero.mpr (he m))
 change P.uVal x s-a*P.uVal y s=0 at e
 simp [hx,hy] at e
lemma IsFull.point_ext (h:P.IsFull) {x y:P.Point}
  (hx:P.x0 x=P.x0 y) (hy:P.y0 x=P.y0 y) (hg : ∀ g,P.g0 x g=P.g0 y g):
  x=y:=
 h.ext x y 1 fun _ ↦ by rw [uVal_uMon,uVal_uMon,hx,hy,hg,one_mul]
lemma IsFull.jet_not_proportional (h:P.IsFull) (le:P.very≤k) (x:P.Point) (a:Qbar)
  (he : ∀ m:P.HMon k,P.uJet x 1 (P.uMon m.1)=a*P.uVal x (P.uMon m.1)):False:=by
 obtain ⟨s,hs,h0,h1⟩:=h.jet_at le x 0 1
 have e:P.uJet x 1 s=a*P.uVal x s:=by
  rw [← hs.sum,map_sum,map_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [map_smul,map_smul,he m,smul_eq_mul,smul_eq_mul]
  ring
 simp [h0,h1] at e
end CurveBSD.BSD.P2.Pencil
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil}
open Real
lemma At.map_l1 {s:P.USec} {k} (hs:P.At k s)
  (f:P.USec →ₗ[Qbar] P.USec) (v:AbsPlace)
  {M:ℝ} (hn:0≤M)
  (h : ∀ m:P.HMon k,(f (P.uMon m.1)).l1 v≤M):
  (f s).l1 v≤M*s.l1 v:=by
 apply Sec.l1_map_le _ _ _ hn
 intro m hm
 rw [P.ofMon_unit]
 exact h ⟨_,hs.ws (by rw [Sec.uni_apply]; exact Finsupp.mem_support_iff.mp hm)⟩
lemma At.linear_le {s:P.USec} {k} (hs:P.At k s)
  (f:P.USec →ₗ[Qbar] Qbar) (v:AbsPlace)
  {M:ℝ} (hn:0≤M)
  (h : ∀ m:P.HMon k,v.abs (f (P.uMon m.1))≤M):
  v.abs (f s)≤M*s.l1 v:=by
 have eq:=hs.map_l1 (f.smulRight 1) v hn
 simp only [LinearMap.smulRight_apply,Sec.l1_smul,Sec.l1_one,mul_one] at eq
 exact eq h
variable (P) (v:AbsPlace)
def lLoss:ℝ:=log (Sec.loss (fun _:Unit ↦ P))
def lFee:Pole:=P.lLoss•Pole.H
lemma lLoss_nonneg:0≤P.lLoss:=log_nonneg (Sec.one_le_loss _)
lemma lFee_nonneg:0≤P.lFee:=smul_nonneg P.lLoss_nonneg Pole.H_nonneg
lemma lFee_nonarch (hv : ¬ v.IsArch):P.lFee (.inl v)=0:=by simp [lFee,Pole.H_inl,hv]
lemma l1_mul (s t:P.USec):
  (s*t).l1 v≤exp (P.lFee (.inl v))*s.l1 v*t.l1 v:=by
 by_cases hv:v.IsArch
 · simpa [lFee,Pole.H_inl,hv,lLoss,exp_log (zero_lt_one.trans_le (Sec.one_le_loss _))]
    using s.l1_mul_le v t
 · rw [lFee_nonarch _ _ hv,exp_zero,one_mul]
   exact s.l1_mul_nonarch v (AbsPlace.nonarch hv) t
@[simp] lemma l1_uMon (m:P.Mon):(P.uMon m).l1 v=1:=Sec.l1_ofMon ..
lemma WholeAt.l1_le {P:Pencil} {v:AbsPlace} {s:P.USec} (h:P.WholeAt v s) (hv : ¬ v.IsArch):
  s.l1 v≤1:=
 (Sec.l1_le_iff _ (AbsPlace.nonarch hv)).mpr fun m ↦ by simpa only [Sec.uni_apply] using h (m ())
variable (x:P.Point)
def nX:=P.nVal v 1 x P.uX
def nY:=P.nVal v 1 x P.uY
def nG (g:P.Gen):=P.nVal v (P.start g) x (P.uGen g)
lemma nX_eq:P.nX v x=P.x0 x/P.normalizer v x:=by
 simp [nX,nVal_eq,div_eq_inv_mul]
lemma nY_eq:P.nY v x=P.y0 x/P.normalizer v x:=by
 simp [nY,nVal_eq,div_eq_inv_mul]
@[simp] lemma nG_unit:P.nG v x P.unit=1:=by simp [nG,nVal_eq]
lemma abs_nX:v.abs (P.nX v x)≤1:=by
 rw [nX_eq,map_div₀,div_le_one (v.abs.pos (P.normalizer_ne v x)),abs_normalizer]
 exact le_max_right ..
lemma abs_nY:v.abs (P.nY v x)≤1:=by
 rw [nY_eq,map_div₀,div_le_one (v.abs.pos (P.normalizer_ne v x)),abs_normalizer]
 rcases P.y0_cases x with h | ⟨_,h⟩
 · simp [h]
 · exact (by rw [h,map_zero]; exact zero_le_one.trans (le_max_left ..))
lemma chart:P.nY v x=1∨(P.nX v x=1∧v.abs (P.nY v x)<1):=by
 rw [nX_eq,nY_eq]
 rcases P.y0_cases x with h | ⟨hx,h⟩
 · by_cases hx:1<v.abs (P.x0 x)
   · right; constructor
     · rw [div_eq_one_iff_eq (P.normalizer_ne v x),normalizer,ite_eq_left hx]
     · rw [h,map_div₀,div_lt_one (v.abs.pos (P.normalizer_ne v x)),map_one,abs_normalizer]
       exact hx.trans_le (le_max_right ..)
   · left; simp [normalizer,hx,h]
 · right; simp [normalizer,hx,h]
lemma nVal_uMon {k} (m:P.HMon k):
  P.nVal v k x (P.uMon m.1) =
   P.nG v x m.1.gen*P.nX v x^m.1.x*P.nY v x^m.1.y:=by
 obtain ⟨m,rfl⟩:=m
 simp only [nX,nY,nG,nVal_eq,uVal_uMon,PencilData.weight,pow_add,uVal_uX,uVal_uY,uVal_uGen]
 simp only [pow_one,mul_pow,mul_inv_rev,inv_pow]
 ring
lemma nVal_uMon_le {k} (m:P.HMon k):
  v.abs (P.nVal v k x (P.uMon m.1))≤v.abs (P.nG v x m.1.gen):=by
 rw [nVal_uMon,mul_assoc,map_mul,map_mul,map_pow,map_pow]
 apply mul_le_of_le_one_right (v.abs.nonneg _)
 exact (mul_le_of_le_one_left (pow_nonneg (v.abs.nonneg _) _)
  (pow_le_one₀ (v.abs.nonneg _) (P.abs_nX v x))).trans
  (pow_le_one₀ (v.abs.nonneg _) (P.abs_nY v x))
lemma nG_le (g:P.Gen):
  v.abs (P.nG v x g)≤exp (P.lFee (.inl v)):=by
 obtain ⟨i,_,hi⟩:=Finset.exists_max_image Finset.univ (fun i ↦ v.abs (P.nG v x i))
  ⟨g,Finset.mem_univ _⟩
 apply (hi g (Finset.mem_univ _)).trans
 let M:=v.abs (P.nG v x i)
 have hp:0<M:=zero_lt_one.trans_le (by simpa using hi P.unit (Finset.mem_univ _))
 apply le_of_mul_le_mul_left _ hp
 let s:=P.uGen i
 have hs:P.At (P.start i+P.start i) (s*s):=
  (P.pure_uGen i).mul (P.pure_uGen i)
 have hn:=hs.linear_le (P.nVal v _ x) v hp.le fun m ↦
  (P.nVal_uMon_le v x m).trans (hi _ (Finset.mem_univ _))
 rw [nVal_mul,map_mul] at hn
 refine hn.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
 simpa [s,uGen] using P.l1_mul v s s
lemma nVal_le {k} {s:P.USec} (hs:P.At k s):
  v.abs (P.nVal v k x s)≤exp (P.lFee (.inl v))*s.l1 v:=
 hs.linear_le _ _ (exp_nonneg _) fun m ↦ (P.nVal_uMon_le v x m).trans (P.nG_le v x _)
lemma nVal_le_one (hv : ¬ v.IsArch) {k} {s:P.USec}
  (hs:P.At k s) (hw:P.WholeAt v s):
  v.abs (P.nVal v k x s)≤1:=by
 apply (P.nVal_le v x hs).trans
 rw [lFee_nonarch _ _ hv,exp_zero,one_mul]
 exact hw.l1_le hv
lemma abs_nG (hv : ¬ v.IsArch) (g):
  v.abs (P.nG v x g)≤1:=by
 simpa [P.lFee_nonarch v hv] using P.nG_le v x g
lemma nVal_pow (k n:ℕ) (s:P.USec):
  P.nVal v (n*k) x (s^n)=P.nVal v k x s^n:=by
 simp [nVal_eq,mul_pow,mul_comm n k,pow_mul]
lemma nVal_X_pow (k:ℕ):
  P.nVal v k x (P.uX^k)=P.nX v x^k:=by
 simpa only [mul_one,nX] using P.nVal_pow v x 1 k P.uX
lemma nVal_Y_pow (k:ℕ):
  P.nVal v k x (P.uY^k)=P.nY v x^k:=by
 simpa only [mul_one,nY] using P.nVal_pow v x 1 k P.uY
lemma nVal_bdd {s:P.USec} {k} (hs:P.At k s):
  ∃ C:ℝ,1≤C ∧ ∀ (v:AbsPlace) x,v.abs (P.nVal v k x s)≤C:=by
 obtain ⟨r,hr⟩:=s.l1_bdd
 refine ⟨_,le_max_left 1 (exp P.lLoss*r),fun v x ↦
  (P.nVal_le v x hs).trans (le_trans ?_ (le_max_right ..))⟩
 refine mul_le_mul (exp_le_exp.mpr ?_) (hr v) (s.l1_nonneg v) (exp_nonneg _)
 simp only [lFee,Pole.smul_apply,Pole.H_inl]
 split <;> simp [P.lLoss_nonneg]
def baseGrow:=(Pole.growth (P.x0 x))⁺
lemma baseGrow_nonneg:0≤P.baseGrow x:=posPart_nonneg _
lemma baseGrow_inl:P.baseGrow x (.inl v)=log (v.abs (P.normalizer v x)):=by
 rw [baseGrow,Pole.posPart_apply,Pole.growth_inl,abs_normalizer]
 rcases le_total (v.abs (P.x0 x)) 1 with h|h
 · rw [max_eq_left h,posPart_of_nonpos (log_nonpos (v.abs.nonneg _) h),log_one]
 · rw [max_eq_right h,posPart_of_nonneg (log_nonneg h)]
lemma ht_nonneg':0≤P.ht x:=div_nonneg (hgt_nonneg _) (Nat.cast_nonneg _)
lemma deg_mul_ht:P.deg*P.ht x=hgt (P.x0 x):=
 mul_div_cancel₀ _ (by exact_mod_cast P.deg_pos.ne')
lemma baseGrow_width:(P.baseGrow x).width=P.deg*P.ht x:=(P.deg_mul_ht x).symm
lemma lFee_width:P.lFee.width=P.lLoss:=by simp [lFee]
lemma uMon_fits {k} (m:P.HMon k):
  (P.lFee+(k:ℝ)•P.baseGrow x).Fits (P.uVal x (P.uMon m.1)):=by
 intro v
 have hn:=(P.nVal_uMon_le v x m).trans (P.nG_le v x _)
 rw [nVal_eq,map_mul,map_inv₀,inv_mul_le_iff₀ (v.abs.pos (pow_ne_zero k (P.normalizer_ne v x))),
  map_pow] at hn
 rwa [Pole.add_apply,Pole.smul_apply,baseGrow_inl,exp_add,exp_nat_mul,
  exp_log (v.abs.pos (P.normalizer_ne v x)),mul_comm]
lemma uMon_hgt {k} (m:P.HMon k):
  hgt (P.uVal x (P.uMon m.1))≤P.lLoss+k*(P.deg*P.ht x):=by
 simpa [lFee_width,baseGrow_width] using (P.uMon_fits x m).hgt_le (add_nonneg P.lFee_nonneg
  (smul_nonneg (Nat.cast_nonneg _) (P.baseGrow_nonneg _)))
lemma g0_hgt (g):
  hgt (P.g0 x g)≤P.lLoss+(P.start g)*(P.deg*P.ht x):=by
 rw [← uVal_uGen]
 exact P.uMon_hgt x ⟨P.mGen g,rfl⟩
def nLog (k:ℕ) (s:P.USec):Pole:=
 Pole.growth (P.uVal x s)-(k:ℝ)•P.baseGrow x
lemma nLog_inl (k) {s} (hne:P.uVal x s≠0):
  P.nLog x k s (.inl v)=log (v.abs (P.nVal v k x s)):=by
 rw [nVal_eq,map_mul,log_mul
   (v.abs.pos (inv_ne_zero (pow_ne_zero k (P.normalizer_ne v x)))).ne'
   (v.abs.pos hne).ne',
  map_inv₀,map_pow,log_inv,log_pow,nLog,Pole.sub_apply,Pole.growth_inl,Pole.smul_apply,
  baseGrow_inl]
 abel
lemma nLog_width (k) (s):(P.nLog x k s).width = -(k*(P.deg*P.ht x)):=by
 simp [nLog,baseGrow_width]
lemma baseGrow_pin:(P.baseGrow x).IsPin:=by intro; simp [baseGrow]
lemma nLog_pin (k) (s):(P.nLog x k s).IsPin:=by intro; simp [nLog,baseGrow]
end CurveBSD.BSD.P2.Pencil
end
section
open Filter
namespace CurveBSD.BSD.P2.Pencil
open Filter
open scoped Classical
variable {P:Pencil}
open Finset
structure Duo (P:Pencil) (w:ℕ) (s t:P.USec):Prop where
 large:P.very≤w
 left:P.At w s
 right:P.At w t
 left_ne:s≠0
 spot : ∃ x,P.uVal x s=0∧P.uVal x t≠0
namespace Duo
variable {w:ℕ} {s t:P.USec}
lemma right_ne (h:P.Duo w s t):t≠0:=by
 obtain ⟨_,_,ht⟩:=h.spot
 rintro rfl
 simp at ht
lemma sub_ne (h:P.Duo w s t) (z:Qbar):s-z•t≠0:=by
 obtain ⟨x,hs,ht⟩:=h.spot
 intro he
 obtain rfl:=sub_eq_zero.mp he
 simp [ht] at hs
 apply h.left_ne
 rw [hs,zero_smul]
lemma at_sub (h:P.Duo w s t) (z:Qbar):P.At w (s-z•t):=
 h.left.sub (h.right.smul z)
abbrev Pair (n:ℕ):=Fin n×Fin n
variable {n:ℕ}
def j (b:Pair n):=b.2.val
def mon (s t u:P.USec) (b:Pair n):P.USec:=
 (s^b.1.val*t^(n-b.1.val))*(u^j b*t^(n-j b))
def ev (s t u:P.USec):(Pair n → Qbar) →ₗ[Qbar] P.USec where
 toFun c := ∑ b,c b•mon s t u b
 map_add':=by simp [add_smul,sum_add_distrib]
 map_smul':=by simp [smul_sum,smul_smul]
def euler (c:Pair n → Qbar):Pair n → Qbar:=fun b ↦ j b*c b
structure Rel (P:Pencil) (s t u:P.USec) where
 n:ℕ
 c:Pair n → Qbar
 van:ev s t u c=0
 ne:ev s t u (euler c)≠0
variable {u:P.USec}
lemma at_mon (h:P.Duo w s t) (hu:P.At w u) (b:Pair n):
  P.At ((2*n)*w) (mon s t u b):=by
 unfold mon
 have eq:2*n=b.1.val+(n-b.1.val)+(j b+(n-j b)):=by unfold j; omega
 rw [eq,add_mul,add_mul,add_mul]
 exact ((h.left.power _).times (h.right.power _)).times
  ((hu.power _).times (h.right.power _))
lemma at_ev (h:P.Duo w s t) (hu:P.At w u) (c:Pair n → Qbar):
  P.At ((2*n)*w) (ev s t u c):=Sec.pure_sum fun _ _ ↦ (h.at_mon hu _).smul _
open Grid in
private lemma dep (h:P.Duo w s t) (hu:P.At w u):
  ∃ n,Set.Nonempty {c:Pair n → Qbar | c≠0∧ev s t u c=0}:=by
 let m:=(2*w+1)*P.deg
 let n:=m+1
 have lt:Fintype.card (P.HMon ((2*n)*w))<Fintype.card (Pair n):=by
  simp only [Fintype.card_prod,Fintype.card_fin]
  calc
   _≤_:=P.card_hMon_upper _
   _≤((2*n)*w+n)*P.deg:=by gcongr; exact Nat.one_le_iff_ne_zero.mpr (by simp [n])
   _=n*m:=by unfold m; ring
   _<n*n:=Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) (Nat.zero_lt_succ _)
 let f:=row P ((2*n)*w) ∘ₗ ev (n:=n) s t u
 obtain ⟨c,hc,ne⟩:=Submodule.exists_mem_ne_zero_of_ne_bot
  (LinearMap.ker_ne_bot_of_finrank_lt (f:=f) (by simpa [Module.finrank_pi] using lt))
 refine ⟨n,c,ne,?_⟩
 change row P _ (ev s t u c)=0 at hc
 rw [← assemble_row (h.at_ev hu c),hc,map_zero]
lemma relation (h:P.Duo w s t) (hu:P.At w u) (hne:u≠0):
  Nonempty (Rel P s t u):=by
 obtain ⟨n,H⟩:=h.dep hu
 let sp (c:Pair n → Qbar):=univ.filter fun b ↦ c b≠0
 have mem (c) (b):b∈sp c ↔ c b≠0:=by simp [sp]
 obtain ⟨c,⟨hc,he⟩,hmin⟩:=(measure (fun c ↦ (sp c).card)).wf.has_min _ H
 refine ⟨⟨n,c,he,?_⟩⟩
 intro bad
 have hsp:(sp c).Nonempty:=by
  by_contra h0
  exact hc (funext fun b ↦ by_contra fun ne ↦ h0 ⟨b,(mem c b).mpr ne⟩)
 obtain ⟨a,ha,hmi⟩:=exists_min_image _ (fun b ↦ b.1.val) hsp
 let d:=euler c-(j a:Qbar)•c
 have eq (b):d b=(j b-(j a:Qbar))*c b:=by simp [d,euler,sub_mul]
 have hd:d=0:=by
  by_contra ne
  apply hmin d ⟨ne,by rw [map_sub,map_smul,bad,he,smul_zero,sub_self]⟩
  apply card_lt_card
  rw [ssubset_iff_of_subset]
  · exact ⟨a,ha,by simp [mem,eq]⟩
  · intro b
    rw [mem,mem,eq]; exact right_ne_zero_of_mul
 have hj (b) (hb:c b≠0):j b=j a:=by
  have hv:=congrFun hd b
  rwa [eq,Pi.zero_apply,mul_eq_zero,or_iff_left hb,sub_eq_zero,Nat.cast_inj] at hv
 let f (b:Pair n):=s^(b.1.val-a.1.val)*t^(n-b.1.val)
 let r:=s^a.1.val*(u^j a*t^(n-j a))
 have van : ∑ b,c b•f b=0:=by
  have rn:r≠0:=mul_ne_zero (pow_ne_zero _ h.left_ne)
   (mul_ne_zero (pow_ne_zero _ hne) (pow_ne_zero _ h.right_ne))
  apply mul_left_cancel₀ rn
  rw [mul_sum,mul_zero,← he]
  apply sum_congr rfl
  intro b _
  by_cases hb:c b=0
  · simp [hb]
  rw [mul_smul_comm]
  unfold r f mon
  rw [hj b hb,mul_mul_mul_comm, ← pow_add,
   Nat.add_sub_of_le (hmi b ((mem c b).mpr hb))]
  ac_rfl
 obtain ⟨x,hx,ht⟩:=h.spot
 have hv:=congrArg (P.uVal x) van
 simp only [map_sum,map_smul,smul_eq_mul,f,map_mul,map_pow,hx,map_zero] at hv
 rw [sum_eq_single_of_mem a (mem_univ _)] at hv
 · simp [(mem c a).mp ha,ht] at hv
 · intro b _ hba
   by_cases hb:c b=0
   · simp [hb]
   have:b.1.val≠a.1.val:=fun eq ↦
    hba (Prod.ext (Fin.ext eq) (Fin.ext (hj b hb)))
   have:=hmi b ((mem c b).mpr hb)
   rw [zero_pow (by omega),zero_mul,mul_zero]
def Rel.der (r:Rel P s t u):=ev s t u (euler r.c)
lemma Rel.der_at (r:Rel P s t u) (h:P.Duo w s t) (hu:P.At w u):
  P.At ((2*r.n)*w) r.der:=h.at_ev hu _
lemma Rel.common (r:Rel P s t u) (x:P.Point)
  (hd:P.uVal x r.der≠0) (hu:P.uVal x u≠0)
  (a:Qbar)
  (hs:P.uJet x 1 s=a*P.uVal x s)
  (ht:P.uJet x 1 t=a*P.uVal x t):
  P.uJet x 1 u=a*P.uVal x u:=by
 let W (s:P.USec) (a:Qbar):=P.uJet x 1 s=a*P.uVal x s
 have mul {s t} {a b} (hs:W s a) (ht:W t b):W (s*t) (a+b):=by
  unfold W
  rw [P.uJet_one_mul,hs,ht,map_mul]
  ring
 have pow {s a} (hs:W s a) (n:ℕ):W (s^n) (n*a):=by
  induction n with
  | zero =>
    simp only [W,pow_zero,Nat.cast_zero,zero_mul]
    change PowerSeries.coeff 1 (P.uExpansion x 1)=0
    simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact mul ih hs
 let d:=P.uJet x 1 u/P.uVal x u-a
 have wu:W u (a+d):=by
  unfold W d; rw [add_sub_cancel,div_mul_cancel₀ _ hu]
 have mon' (b:Pair r.n):W (mon s t u b) (2*r.n*a+d*j b):=by
  have e:2*r.n*a+d*j b =
    (b.1.val*a + ↑(r.n-b.1.val)*a)+(j b*(a+d) + ↑(r.n-j b)*a):=by
   rw [Nat.cast_sub b.1.isLt.le,Nat.cast_sub (show j b≤r.n from b.2.isLt.le)]
   ring
  rw [e]
  exact mul (mul (pow hs _) (pow ht _)) (mul (pow wu _) (pow ht _))
 have e:
   P.uJet x 1 (ev s t u r.c)=2*r.n*a*P.uVal x (ev s t u r.c)+d*P.uVal x r.der:=by
  simp only [der,ev,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul,smul_eq_mul,mul_sum,
   ← sum_add_distrib,euler]
  refine sum_congr rfl fun b _ ↦ ?_
  rw [mon' b]
  ring
 rw [r.van,map_zero,map_zero,mul_zero,zero_add] at e
 have de:=(mul_eq_zero.mp e.symm).resolve_right hd
 rwa [de,add_zero] at wu
lemma eventually_simple (full:P.IsFull) (h:P.Duo w s t):
  ∀ᶠ x in cofinite, ∀ z:Qbar,P.uVal x (s-z•t)=0 →
   (s-z•t).order () x=1:=by
 have one (m:P.HMon w):
   ∀ᶠ x in cofinite, ∀ a:Qbar,
    P.uJet x 1 s=a*P.uVal x s →
    P.uJet x 1 t=a*P.uVal x t →
    P.uJet x 1 (P.uMon m.1)=a*P.uVal x (P.uMon m.1):=by
  have hm:P.At _ _:=Grid.uMon_pure m
  obtain ⟨r⟩:=h.relation hm (P.uMon_ne_zero _)
  filter_upwards [hm.freq (P.uMon_ne_zero _),(r.der_at h hm).freq r.ne]
   with x hu hd
  exact r.common x hd hu
 filter_upwards [h.right.freq h.right_ne,eventually_all.mpr one] with x ht hx
 intro z he
 refine (P.order_one_iff ..).mpr ⟨he,fun hn ↦ ?_⟩
 rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he hn
 let a:=P.uJet x 1 t/P.uVal x t
 apply full.jet_not_proportional h.large x a
 have ta:P.uJet x 1 t=a*P.uVal x t:=(div_mul_cancel₀ _ ht).symm
 exact fun m ↦ hx m a (by rw [he,hn,ta]; ring) ta
lemma vary_ne {a b:Qbar} (h:a≠0∨b≠0):
  ∀ᶠ z in cofinite,a-z*b≠0:=by
 by_cases hb:b=0
 · exact Eventually.of_forall fun _ ↦ by simpa [hb] using h
 filter_upwards [eventually_cofinite_ne (a/b)] with z hz
 rwa [sub_ne_zero,Ne, ← div_eq_iff hb,eq_comm]
lemma simple (full:P.IsFull) (h:P.Duo w s t)
  (hbase : ∀ x,P.uVal x s=0 → P.uVal x t=0 → P.uJet x 1 s≠0):
  ∀ᶠ z:Qbar in cofinite,P.Simple w (s-z•t):=by
 let good (x) (z:Qbar):=P.uVal x (s-z•t)=0 → (s-z•t).order () x=1
 have one (x) : ∀ᶠ z in cofinite,good x z:=by
  by_cases hn:P.uVal x s≠0∨P.uVal x t≠0
  · filter_upwards [vary_ne hn] with z he
    exact fun hx ↦ (he (by simpa using hx)).elim
  push Not at hn
  filter_upwards [vary_ne (b:=P.uJet x 1 t) (.inl (hbase x hn.1 hn.2))] with z hz
  exact fun e ↦ (P.order_one_iff ..).mpr ⟨e,by simpa⟩
 have fin:{x | ¬∀ z,good x z}.Finite:=eventually_cofinite.mp (h.eventually_simple full)
 filter_upwards [fin.eventually_all.mpr fun x _ ↦ one x] with z hz
 refine ⟨h.at_sub z,h.sub_ne z,fun x ↦ ?_⟩
 exact by_cases (p := ∀ z,good x z) (· z) (hz x)
end Duo
end CurveBSD.BSD.P2.Pencil
end
namespace CurveBSD.BSD.P2.Pencil
section
open PowerSeries Real
structure Disk (P:Pencil) (v:AbsPlace) (x:P.Point) where
 E:P.USec
 T:P.USec
 at_E:P.At 1 E
 at_T:P.At P.very T
 whole_E:P.WholeAt v E
 whole_T:P.WholeAt v T
 expansion (n:ℕ):P.USec →ₗ[Qbar] Qbar⟦X⟧
 mul (k n s t):expansion (k+n) (s*t)=expansion k s*expansion n t
 one:expansion 0 1=1
 expansion_E:expansion 1 E=1
 expansion_T:expansion P.very T=X
 constant (k s):constantCoeff (expansion k s)=P.nVal v k x s
 order (k s):(expansion k s).order=s.order () x
 integral {k s} (h:P.At k s) (hw:P.WholeAt v s) (j):
  v.abs (coeff j (expansion k s))≤1
 cost : ∃ (F:Level) (p:Pole),p.IsPin∧0≤p ∧
  ∀ (n j:ℕ) (m:P.HMon n) (w:AbsPlace),
   coeff j (expansion n (P.uMon m.1))∈F.toIntermediateField ∧
   w.abs (coeff j (expansion n (P.uMon m.1))) ≤
    exp (((n:ℝ)+j+1)*p (.inl w))
 val_E (y) (hy:P.chord v x y<1):P.nVal v 1 y E=1
 isometry {y z} (hy:P.chord v x y<1) (hz:P.chord v x z<1):
  v.abs (P.nVal v P.very y T-P.nVal v P.very z T)=P.chord v y z
 simple {y} (hy:P.chord v x y<1):
  (T-P.nVal v P.very y T•E^P.very).order () y=1
end
section
open Real
variable (P:Pencil) (v:AbsPlace)
structure Sound:Prop where
 full:P.IsFull
 metric:P.MetricLaws v
 prod:P.ProdLaw v
 disks (x:P.Point):Nonempty (P.Disk v x)
variable {P v} {x:P.Point}
def Sound.disk (h:P.Sound v) (x:P.Point):P.Disk v x:=(h.disks x).some
lemma Sound.nonarch (h:P.Sound v) : ¬ v.IsArch:=h.metric.nonarch
end
end CurveBSD.BSD.P2.Pencil
section
open Filter
namespace CurveBSD
open Filter Topology
open scoped ENNReal
namespace BSD.P2
structure Factorial where
 u:Ultrafilter ℕ
 toFilter_le:u.toFilter≤atTop
namespace Count
structure Scale where
 u:Ultrafilter ℕ
 k:ℕ → ℕ
 s:ℕ → ℝ
 k_pos (n:ℕ):0<k n
 s_pos (n:ℕ):0<s n
 k_top:Tendsto k u atTop
 s_top:Tendsto s u atTop
 slow:Tendsto (fun n => Real.log (s n)/k n) u (𝓝 0)
abbrev Scale.f (σ:Scale):Filter ℕ:=σ.u.toFilter
structure Index where
 val:ℕ → Type
 [fintype (n:ℕ):Fintype (val n)]
noncomputable instance projection1870L43p1:BsdAux.TypeOf (@Index.fintype) := @Index.fintype
instance:CoeFun Index (fun _ => ℕ → Type):=⟨Index.val⟩
def Index.card (I:Index) (n:ℕ):ℕ:=Fintype.card (I n)
section
variable (σ:Scale)
def rate (c:ℕ → ℕ):ℝ≥0∞ :=
 limUnder σ.f fun n => ENNReal.ofReal (Real.log (c n)/σ.s n)
def cost {A B:ℕ → Type} (x : ∀ n,A n → B n):ℝ≥0∞ :=
 rate σ (fun n => (Set.range (x n)).ncard)
def Index.volume (I:Index):ℝ:=
 limUnder σ.f (fun n => (σ.k n:ℝ)*I.card n/σ.s n)
def Index.Fits (I:Index):Prop:=
 Tendsto (fun n => (σ.k n:ℝ)*I.card n/σ.s n) σ.f (𝓝 (I.volume σ))
end
end BSD.P2.Count
end CurveBSD
end
end
