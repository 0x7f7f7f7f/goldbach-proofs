import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.GlobalPeriodToLocalGeneric
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Uniformizer
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.Cohomology.Adelic.Index
import Conjectures.EmberEdisonNumberTheory.NyllGeometry.Nyll.AlgebraicCurves.FunctionFields.Transcendence.CurveOver

section GRDegree

/-! Normalized additive orders on completed local fields, including every place.
The construction only needs equality of values, so it does not choose a chart. -/
namespace GRSingle.Order
open ResearchSupport.Defs.Ramanujan
noncomputable section
variable {F : Type} [Field F] (v : Place F)

abbrev value := Valued.v (R := LocalField v)

def lift (x : (LocalField v)ˣ) : F :=
  (v.val.valuation_surjective (value v x.val)).choose

theorem value_lift (x : (LocalField v)ˣ) : v.val.valuation (lift v x) = value v x.val :=
  (v.val.valuation_surjective (value v x.val)).choose_spec

theorem lift_ne (x : (LocalField v)ˣ) : lift v x ≠ 0 := by
  intro h
  apply x.ne_zero
  apply (Valuation.zero_iff (value v)).mp
  rw [← value_lift v x,h,map_zero]

variable (k : Type) [Field k] [Finite k] [Algebra k F]

def curve : AlgebraicCurve.Place k F := by
  let : IsDiscreteValuationRing v.val := v.property
  exact asCurvePlace k v.val

theorem same_ord {a b : F} (h : v.val.valuation a = v.val.valuation b) :
    (curve v k).ord a = (curve v k).ord b := by
  by_cases hb : b = 0
  · rw [hb,map_zero] at h
    rw [hb,(Valuation.zero_iff _).mp h]
  obtain ⟨u,hu⟩ := (v.val.valuation_eq_iff a b).mp h
  let u' : (curve v k).toValuationSubringˣ := u
  have hne : ((u' : (curve v k).toValuationSubring) : F) ≠ 0 :=
    fun h0 => u'.ne_zero (Subtype.ext h0)
  rw [← hu]
  exact ((curve v k).ord_mul hne hb).trans
    (by rw [(curve v k).ord_coe_unit u',zero_add])

def order : (LocalField v)ˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd ((curve v k).ord (lift v x))
  map_one' := by
    have h : v.val.valuation (lift v 1) = v.val.valuation 1 := by
      rw [value_lift,Units.val_one,map_one,map_one]
    rw [same_ord v k h,(curve v k).ord_one]
    rfl
  map_mul' x y := by
    have h : v.val.valuation (lift v (x*y)) = v.val.valuation (lift v x * lift v y) := by
      rw [value_lift,Units.val_mul,map_mul,map_mul,value_lift,value_lift]
    rw [same_ord v k h,(curve v k).ord_mul (lift_ne v x) (lift_ne v y)]
    rfl

theorem order_integral (x : (LocalField v)ˣ) :
    0 ≤ (order v k x).toAdd ↔ value v x.val ≤ 1 := by
  change 0 ≤ (curve v k).ord (lift v x) ↔ _
  rw [← (curve v k).mem_iff_ord_nonneg (lift_ne v x),← value_lift]
  exact (v.val.valuation_le_one_iff _).symm

def emb : F →+* LocalField v :=
  UniformSpace.Completion.coeRingHom.comp (WithVal.equiv v.val.valuation).symm.toRingHom

theorem emb_value (a : F) : value v (emb v a) = v.val.valuation a :=
  Valued.valuedCompletion_apply _

theorem order_emb (a : Fˣ) :
    (order v k (Units.map (emb v) a)).toAdd = (curve v k).ord a.val :=
  same_ord v k ((value_lift v _).trans (emb_value v _))

theorem order_surjective : Function.Surjective (order v k) := by
  obtain ⟨t,ht⟩ := (curve v k).exists_ord_eq_one
  have ht' : t ≠ 0 := by
    intro h
    rw [h,(curve v k).ord_zero] at ht
    exact zero_ne_one ht
  intro m
  let u := Units.mk0 t ht'
  refine ⟨Units.map (emb v) (u ^ m.toAdd),?_⟩
  apply Multiplicative.toAdd.injective
  rw [order_emb,Units.val_zpow_eq_zpow_val,(curve v k).ord_zpow,show u.val = t from rfl,ht,mul_one]

end
end GRSingle.Order

/-! Simultaneously split the integer degrees and extend a unitary character.
The degree image need not be saturated and a degree-one point is unnecessary. -/
namespace GRSingle.Degree
noncomputable section
open scoped Classical
variable {Z I : Type} [CommGroup Z]

theorem generator (U : Subgroup Z) (d : Z →* Multiplicative ℤ) :
    ∃ a ∈ U, (d a = 1 → a = 1) ∧ ∀ x ∈ U, ∃ m : ℤ, d x = d a ^ m := by
  obtain ⟨g,hg⟩ := (U.map d).isCyclic_iff_exists_zpowers_eq.mp inferInstance
  have h (x : Z) (hx : x ∈ U) : ∃ m : ℤ, d x = g ^ m := by
    obtain ⟨m,hm⟩ := Subgroup.mem_zpowers_iff.mp (show d x ∈ Subgroup.zpowers g by
      rw [hg]; exact ⟨x,hx,rfl⟩)
    exact ⟨m,hm.symm⟩
  by_cases he : g = 1
  · exact ⟨1,U.one_mem,fun _ => rfl,fun x hx => by rw [map_one,← he]; exact h x hx⟩
  obtain ⟨a,ha,heq⟩ := show g ∈ U.map d by rw [← hg]; exact Subgroup.mem_zpowers _
  exact ⟨a,ha,fun ht => (he (heq.symm.trans ht)).elim,fun x hx => by rw [heq]; exact h x hx⟩

theorem section_degrees (d : I → Z →* Multiplicative ℤ) (s : Finset I) (U : Subgroup Z) :
    ∃ L : Subgroup Z, L ≤ U ∧
      (∀ x ∈ L, (∀ i ∈ s, d i x = 1) → x = 1) ∧
      ∀ x ∈ U, ∃ a ∈ L, ∀ i ∈ s, d i a = d i x := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    exact ⟨⊥,bot_le,fun _ h _ => Subgroup.mem_bot.mp h,
      fun _ _ => ⟨1,Subgroup.one_mem _,fun i hi => (Finset.notMem_empty i hi).elim⟩⟩
  | @insert i s _ ih =>
    obtain ⟨a,ha,ha',hg⟩ := generator U (d i)
    let V := U ⊓ (d i).ker
    obtain ⟨L,hL,h0,h⟩ := ih V
    have hk {y} (hy : y ∈ L) : d i y = 1 := (hL hy).2
    refine ⟨Subgroup.zpowers a ⊔ L,
      sup_le (Subgroup.zpowers_le.mpr ha) (hL.trans inf_le_left),?_,?_⟩
    · intro x hx hz
      obtain ⟨_,ht,y,hy,rfl⟩ := Subgroup.mem_sup.mp hx
      obtain ⟨m,rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
      have him := hz i (Finset.mem_insert_self _ _)
      rw [map_mul,hk hy,mul_one,map_zpow] at him
      have he : a ^ m = 1 := by
        rcases IsMulTorsionFree.zpow_eq_one_iff.mp him with h₁|h₂
        · rw [ha' h₁,one_zpow]
        rw [h₂,zpow_zero]
      rw [he,one_mul] at hz ⊢
      exact h0 y hy fun j hj => hz j (Finset.mem_insert_of_mem hj)
    · intro x hx
      obtain ⟨m,hm⟩ := hg x hx
      have hv : (a^m)⁻¹ * x ∈ V := by
        refine ⟨U.mul_mem (U.inv_mem (U.zpow_mem ha m)) hx,?_⟩
        change d i ((a^m)⁻¹*x) = 1
        rw [map_mul,map_inv,map_zpow,← hm,inv_mul_cancel]
      obtain ⟨b,hb,hb'⟩ := h _ hv
      refine ⟨a^m*b,Subgroup.mul_mem_sup ⟨m,rfl⟩ hb,?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl|hj
      · rw [map_mul,hk hb,mul_one,map_zpow,← hm]
      rw [map_mul,hb' j hj,map_mul,map_inv,mul_inv_cancel_left]

theorem unit_root (x : ℂˣ) (hx : ‖(x : ℂ)‖ = 1) (m : ℤ) (h : m = 0 → x = 1) :
    ∃ z : ℂˣ, ‖(z : ℂ)‖ = 1 ∧ z ^ m = x := by
  have hp (n : ℕ) (hn : 0 < n) : ∃ z : ℂˣ, ‖(z : ℂ)‖ = 1 ∧ z ^ n = x := by
    obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (x : ℂ) hn
    have hne : a ≠ 0 := fun hz => x.ne_zero (by rw [← ha,hz,zero_pow hn.ne'])
    refine ⟨Units.mk0 a hne,?_,Units.ext ha⟩
    change ‖a‖ = 1
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg a) hn.ne').mp
    rw [← norm_pow,ha,hx]
  by_cases hm : m = 0
  · exact ⟨1,by simp,by rw [hm,h hm,zpow_zero]⟩
  obtain ⟨z,hz,hz'⟩ := hp m.natAbs (Int.natAbs_pos.mpr hm)
  rcases lt_or_gt_of_ne hm with hneg|hpos
  · refine ⟨z⁻¹,by simp [hz],?_⟩
    rw [inv_zpow,← zpow_neg,show -m = (m.natAbs : ℤ) by omega,zpow_natCast]
    exact hz'
  exact ⟨z,hz,by rw [show m = (m.natAbs : ℤ) by omega,zpow_natCast]; exact hz'⟩

variable {A : Type} [Group A]

def degreeTwist (d : I → A →* Multiplicative ℤ) (s : Finset I) (z : I → ℂˣ) : A →* ℂˣ where
  toFun x := ∏ i ∈ s, z i ^ (d i x).toAdd
  map_one' := by simp
  map_mul' x y := by simp only [map_mul,toAdd_mul,zpow_add,Finset.prod_mul_distrib]

theorem degreeTwist_norm (d : I → A →* Multiplicative ℤ) (s : Finset I) (z : I → ℂˣ)
    (hz : ∀ i, ‖(z i : ℂ)‖ = 1) (x : A) : ‖(degreeTwist d s z x : ℂ)‖ = 1 := by
  change ‖((∏ i ∈ s, z i ^ (d i x).toAdd : ℂˣ) : ℂ)‖ = 1
  rw [Units.coe_prod,norm_prod]
  exact Finset.prod_eq_one fun i _ => by rw [Units.val_zpow_eq_zpow_val,norm_zpow,hz,one_zpow]

theorem degreeTwist_insert (d : I → A →* Multiplicative ℤ) (s : Finset I) (z : I → ℂˣ)
    (i : I) (hi : i ∉ s) (w : ℂˣ) (x : A) :
    degreeTwist d (insert i s) (Function.update z i w) x =
      w ^ (d i x).toAdd * degreeTwist d s z x := by
  change (∏ j ∈ insert i s, Function.update z i w j ^ (d j x).toAdd) = _
  rw [Finset.prod_insert hi,Function.update_self]
  apply congrArg (w ^ (d i x).toAdd * ·)
  exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj hi)]

theorem finite_twist (d : I → Z →* Multiplicative ℤ) (s : Finset I) (U : Subgroup Z)
    (χ : Z →* ℂˣ) (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1)
    (hf : (χ '' {x | x ∈ U ∧ ∀ i ∈ s, d i x = 1}).Finite) :
    ∃ z : I → ℂˣ, (∀ i, ‖(z i : ℂ)‖ = 1) ∧
      (((degreeTwist d s z * χ) : Z →* ℂˣ) '' (U : Set Z)).Finite := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    refine ⟨fun _ => 1,fun _ => by simp,hf.subset ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,⟨hx,fun i hi => (Finset.notMem_empty i hi).elim⟩,by simp [degreeTwist]⟩
  | @insert i s hi ih =>
    let V := U ⊓ (d i).ker
    obtain ⟨z,hz,hz'⟩ := ih V (hf.subset (by
      rintro _ ⟨x,⟨hx,hx'⟩,rfl⟩
      exact ⟨x,⟨hx.1,(Finset.forall_mem_insert i s _).mpr ⟨hx.2,hx'⟩⟩,rfl⟩))
    obtain ⟨a,ha,ha',hg⟩ := generator U (d i)
    let θ := degreeTwist d s z * χ
    have hu : ‖(θ a : ℂ)‖ = 1 := by
      rw [show θ a = _ from MonoidHom.mul_apply (degreeTwist d s z) χ a,Units.val_mul,
        norm_mul,degreeTwist_norm d s z hz,hχ,one_mul]
    obtain ⟨w,hw,hw'⟩ := unit_root (θ a)⁻¹ (by simp [hu]) (d i a).toAdd (by
      intro h
      rw [ha' (Multiplicative.toAdd.injective h),map_one,inv_one])
    let f := degreeTwist d (insert i s) (Function.update z i w) * χ
    have he (x : Z) : f x = w ^ (d i x).toAdd * θ x := by
      unfold f θ
      rw [MonoidHom.mul_apply,MonoidHom.mul_apply,degreeTwist_insert d s z i hi,mul_assoc]
    have hfa : f a = 1 := by rw [he,hw',inv_mul_cancel]
    refine ⟨Function.update z i w,fun j => ?_,hz'.subset ?_⟩
    · by_cases h : j = i
      · rw [h,Function.update_self,hw]
      rw [Function.update_of_ne h,hz]
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨m,hm⟩ := hg x hx
    let b := (a^m)⁻¹*x
    have hb : d i b = 1 := by unfold b; rw [map_mul,map_inv,map_zpow,← hm,inv_mul_cancel]
    refine ⟨b,⟨U.mul_mem (U.inv_mem (U.zpow_mem ha m)) hx,hb⟩,?_⟩
    change θ b = f x
    calc
      _ = f b := by rw [he,hb,toAdd_one,zpow_zero,one_mul]
      _ = f x := by unfold b; rw [map_mul,map_inv,map_zpow,hfa,one_zpow,inv_one,one_mul]

end
end GRSingle.Degree

/-! A compact cover of the central degree kernel suffices both to normalize
the representation and to produce a period group in any finite-image kernel. -/
namespace GRSingle.Degree
noncomputable section
open scoped Classical Pointwise
open Subgroup
variable {A I : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  (Γ : Subgroup A) (d : I → A →* Multiplicative ℤ) (s : Finset I)

def JointKernel (d : I → A →* Multiplicative ℤ) (s : Finset I) : Subgroup A where
  carrier := {a | ∀ i ∈ s, d i a = 1}
  one_mem' i _ := map_one (d i)
  mul_mem' ha hb i hi := by rw [map_mul,ha i hi,hb i hi,one_mul]
  inv_mem' ha i hi := by rw [map_inv,ha i hi,inv_one]

def Cover (Γ : Subgroup A) (d : I → A →* Multiplicative ℤ) (s : Finset I) : Prop :=
  Γ ≤ JointKernel d s ∧ IsOpen (JointKernel d s : Set A) ∧
  ∃ C : Set A, IsCompact C ∧ ∀ z : center A, z.val ∈ JointKernel d s →
    ∃ a ∈ Γ, ∃ c ∈ C, z.val = a*c

def Period (Γ L : Subgroup A) : Prop :=
  L ≤ center A ∧ DiscreteTopology L ∧
  (∀ a : L, ∀ m : ℕ, 0 < m → a^m = 1 → a = 1) ∧ L ⊓ Γ = ⊥ ∧
  DiscreteTopology ↥(Γ ⊔ L) ∧
  ∃ C : Set A, IsCompact C ∧ ∀ z : center A,
    ∃ a ∈ Γ, ∃ b ∈ L, ∃ c ∈ C, z.val = a*b*c

theorem discrete_of_open (L : Subgroup A) {S : Set A} (ho : IsOpen S) (h1 : 1 ∈ S)
    (h : ∀ x ∈ L, x ∈ S → x = 1) : DiscreteTopology L := by
  apply discreteTopology_of_isOpen_singleton_one
  have he : (Subtype.val : L → A) ⁻¹' S = {1} := by
    ext x
    exact ⟨fun hx => Subtype.ext (h _ x.property hx),fun hx => by
      change x = 1 at hx
      rw [hx]
      exact h1⟩
  rw [← he]
  exact ho.preimage continuous_subtype_val

theorem discrete_join (Λ K : Subgroup A) [DiscreteTopology Γ] (hc : Λ ≤ center A)
    (ho : IsOpen (K : Set A)) (hg : Γ ≤ K) (h : ∀ x ∈ Λ, x ∈ K → x = 1) :
    DiscreteTopology ↥(Γ ⊔ Λ) := by
  let : Λ.Normal := normal_of_le_center hc
  obtain ⟨S,hS,he⟩ := isOpen_induced_iff.mp
    (show IsOpen ({1} : Set Γ) from isOpen_discrete _)
  have h1 : (1 : Γ) ∈ (Subtype.val : Γ → A) ⁻¹' S := by rw [he]; exact Set.mem_singleton _
  apply discrete_of_open _ (hS.inter ho) ⟨h1,K.one_mem⟩
  intro x hx hx'
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup_of_normal_right.mp hx
  have hb1 := h b hb ((K.mul_mem_cancel_left (hg ha)).mp hx'.2)
  have haS : a ∈ S := by
    have hm := hx'.1
    rwa [hb1,mul_one] at hm
  have ha1 : (⟨a,ha⟩ : Γ) ∈ (Subtype.val : Γ → A) ⁻¹' S := haS
  rw [he,Set.mem_singleton_iff] at ha1
  rw [hb1,mul_one]
  exact congrArg Subtype.val ha1

omit [TopologicalSpace A] [IsTopologicalGroup A] in
theorem representatives {B : Type} [Monoid B] (f : A →* B)
    (hf : (Set.range fun z : center A => f z.val).Finite) :
    ∃ S : Set A, S.Finite ∧ ∀ z : center A,
      ∃ a ∈ S, ∃ y : center A, f y.val = 1 ∧ z.val = y.val*a := by
  let R := Set.range fun z : center A => f z.val
  let : Finite R := hf.to_subtype
  choose b hb using (fun r : R => r.property)
  refine ⟨Set.range (fun r => (b r).val),Set.finite_range _,?_⟩
  intro z
  let r : R := ⟨f z.val,z,rfl⟩
  have he : f (b r).val = f z.val := hb r
  refine ⟨_,⟨r,rfl⟩,z * (b r)⁻¹,?_,?_⟩
  · change f (z.val * (b r).val⁻¹) = 1
    rw [map_mul,← he,← map_mul,mul_inv_cancel,map_one]
  exact (inv_mul_cancel_right z.val (b r).val).symm

set_option maxHeartbeats 1300000 in
theorem period_of_cover [DiscreteTopology Γ] (h : Cover Γ d s)
    {B : Type} [Monoid B] (f : A →* B) (hf : (Set.range fun z : center A => f z.val).Finite) :
    ∃ Λ : Subgroup A, Period Γ Λ ∧ Λ ≤ f.ker := by
  let : CommGroup (center A) := { (center A).toGroup with
    mul_comm x y := Subtype.ext (mem_center_iff.mp y.property x.val) }
  let U := f.ker.comap (center A).subtype
  let e (i : I) := (d i).comp (center A).subtype
  obtain ⟨L,hL,h0,hlift⟩ := section_degrees (Z := center A) e s U
  let Λ := L.map (center A).subtype
  have hz : Λ ≤ center A := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hk : Λ ≤ f.ker := by
    rintro _ ⟨x,hx,rfl⟩
    exact hL hx
  have hinj (a : A) (ha : a ∈ Λ) (hd : a ∈ JointKernel d s) : a = 1 := by
    obtain ⟨x,hx,rfl⟩ := ha
    exact congrArg Subtype.val (h0 x hx hd)
  refine ⟨Λ,⟨hz,discrete_of_open Λ h.2.1 (JointKernel d s).one_mem hinj,?_,?_,
    discrete_join Γ Λ _ hz h.2.1 h.1 hinj,?_⟩,hk⟩
  · intro a m hm ha
    apply Subtype.ext
    apply hinj _ a.property
    intro i _
    have he : (d i a.val)^m = 1 := by
      rw [← map_pow,← Subgroup.coe_pow,ha,Subgroup.coe_one,map_one]
    exact (pow_eq_one_iff_left hm.ne').mp he
  · exact le_bot_iff.mp fun x hx => Subgroup.mem_bot.mpr (hinj x hx.1 (h.1 hx.2))
  obtain ⟨C,hC,hcov⟩ := h.2.2
  obtain ⟨S,hS,hrep⟩ := representatives f hf
  refine ⟨C * S,hC.mul hS.isCompact,?_⟩
  intro z
  obtain ⟨a,ha,y,hy,he⟩ := hrep z
  obtain ⟨b,hb,hb'⟩ := hlift y hy
  have hz' : (b⁻¹*y : center A).val ∈ JointKernel d s := by
    intro i hi
    change e i (b⁻¹*y) = 1
    rw [map_mul,map_inv,hb' i hi,inv_mul_cancel]
  obtain ⟨γ,hγ,c,hc,hv⟩ := hcov (b⁻¹*y) hz'
  refine ⟨γ,hγ,b.val,⟨b,hb,rfl⟩,c*a,⟨c,hc,a,ha,rfl⟩,?_⟩
  change b.val⁻¹*y.val = γ*c at hv
  rw [he,← mul_assoc,← (mem_center_iff.mp b.property γ).symm,mul_assoc b.val γ c,
    ← hv,mul_inv_cancel_left]

theorem normalize_of_cover (h : Cover Γ d s)
    {V : Type} [AddCommGroup V] [Module ℂ V] (π : A →* Module.End ℂ V)
    (χ : center A →* ℂˣ) (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1)
    (hz : ∀ z : center A, ∀ x, π z.val x = (χ z : ℂ) • x)
    (ev : V →ₗ[ℂ] ℂ) (he : ∀ a ∈ Γ, ∀ x, ev (π a x) = ev x)
    (x : V) (hx : ev x ≠ 0) (ho : IsOpen {a | π a x = x}) :
    ∃ z : I → ℂˣ, (∀ i, ‖(z i : ℂ)‖ = 1) ∧
      Γ ≤ (degreeTwist d s z).ker ∧ IsOpen ((degreeTwist d s z).ker : Set A) ∧
      (Set.range fun a : center A => degreeTwist d s z a.val * χ a).Finite := by
  let : CommGroup (center A) := { (center A).toGroup with
    mul_comm x y := Subtype.ext (mem_center_iff.mp y.property x.val) }
  obtain ⟨C,hC,hcov⟩ := h.2.2
  let O (a : A) := {y | π (a⁻¹*y) x = x}
  have hO (a : A) : IsOpen (O a) := ho.preimage (continuous_const.mul continuous_id)
  obtain ⟨T,hT⟩ := hC.elim_finite_subcover O hO (by
    intro a _
    exact Set.mem_iUnion.mpr ⟨a,by simp [O]⟩)
  let e (i : I) := (d i).comp (center A).subtype
  have hf : (χ '' {a | a ∈ (⊤ : Subgroup (center A)) ∧ ∀ i ∈ s, e i a = 1}).Finite := by
    apply Set.Finite.of_finite_image (f := fun w : ℂˣ => (w : ℂ)*ev x) _
      (fun _ _ _ _ h => Units.ext (mul_right_cancel₀ hx h))
    apply (T.finite_toSet.image (fun t => ev (π t x))).subset
    rintro _ ⟨_,⟨a,ha,rfl⟩,rfl⟩
    obtain ⟨γ,hγ,c,hc,heq⟩ := hcov a ha.2
    obtain ⟨t,ht,hu⟩ := Set.mem_iUnion₂.mp (hT hc)
    have ht' : π (t⁻¹*c) x = x := hu
    refine ⟨t,ht,?_⟩
    have hev := congrArg ev (hz a x)
    rw [heq,map_mul,mul_apply_eq_comp,he γ hγ,map_smul,smul_eq_mul] at hev
    change ev (π t x) = (χ a : ℂ) * ev x
    rw [← hev]
    exact congrArg ev (by
      calc
        π t x = π t (π (t⁻¹*c) x) := congrArg (π t) ht'.symm
        _ = π c x := by rw [← mul_apply_eq_comp,← map_mul,mul_inv_cancel_left])
  obtain ⟨z,hz',hfin⟩ := finite_twist (Z := center A) e s ⊤ χ hχ hf
  have hk : JointKernel d s ≤ (degreeTwist d s z).ker := by
    intro a ha
    change (∏ i ∈ s, z i ^ (d i a).toAdd) = 1
    exact Finset.prod_eq_one fun i hi => by rw [ha i hi,toAdd_one,zpow_zero]
  refine ⟨z,hz',h.1.trans hk,?_,hfin.subset ?_⟩
  · apply (degreeTwist d s z).ker.isOpen_of_mem_nhds (g := 1)
    exact Filter.mem_of_superset (h.2.1.mem_nhds (JointKernel d s).one_mem) hk
  rintro _ ⟨a,rfl⟩
  exact ⟨a,mem_top _,rfl⟩

end
end GRSingle.Degree

end GRDegree

section GRScalar

/-! Uniform bounds for principal translates of degree-zero divisors,
and finiteness of the degree-zero class group over a finite base. -/
namespace GRSingle.Scalar
open AlgebraicCurve
open scoped Classical
noncomputable section
variable {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F] [IsCurveOver k F]

omit [Finite k] in
theorem order_support (x : F) : {v : Place k F | v.ord x ≠ 0}.Finite := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨D,hD,_⟩ := HasPrincipalDivisors.exists_divisor (K := k) _ hx
  exact D.support.finite_toSet.subset fun v hv => Finsupp.mem_support_iff.mpr
    (by rw [hD]; exact hv)

omit [Finite k] in
theorem deg_pos (v : Place k F) : 0 < v.deg := by
  let : Module.Finite k v.ResidueField := IsCurveOver.finite_residueField v
  exact Module.finrank_pos

theorem residue_order (v : Place k F) (t : F) (ht : t ∈ v.toValuationSubring) :
    t^(Nat.card k ^ v.deg) - t = 0 ∨ 0 < v.ord (t^(Nat.card k ^ v.deg) - t) := by
  let : Module.Finite k v.ResidueField := IsCurveOver.finite_residueField v
  let : Finite v.ResidueField := Module.finite_of_finite k
  let : Fintype v.ResidueField := Fintype.ofFinite _
  let r := IsLocalRing.residue v.toValuationSubring
  let a : v.toValuationSubring := ⟨t,ht⟩
  have hcard : Nat.card k ^ v.deg = Fintype.card v.ResidueField := by
    exact (Module.natCard_eq_pow_finrank (K := k) (V := v.ResidueField)).symm.trans
      Nat.card_eq_fintype_card
  apply (v.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos
    (v.toValuationSubring.sub_mem (v.toValuationSubring.pow_mem ht _) ht)).mp
  rw [← IsLocalRing.residue_eq_zero_iff]
  change r (a ^ (Nat.card k ^ v.deg) - a) = 0
  rw [map_sub,map_pow,hcard,FiniteField.pow_card,sub_self]

theorem bounded_places (w : Place k F) (r : ℕ) : {v : Place k F | v.deg ≤ r}.Finite := by
  obtain ⟨t,ht⟩ := w.exists_ord_eq_one
  let b (d : ℕ) := t^(Nat.card k ^ d) - t
  let s := Finset.range (r+1)
  have hS := s.finite_toSet.biUnion fun d _ => order_support (k := k) (b d)
  apply ((order_support (k := k) t).union hS).subset
  intro v hv
  by_cases h : v.ord t = 0
  · apply Or.inr
    refine Set.mem_iUnion₂.mpr ⟨v.deg,Finset.mem_range.mpr (Nat.lt_succ_of_le hv),?_⟩
    have hne : b v.deg ≠ 0 := by
      intro he
      have hpow : t^(Nat.card k ^ v.deg) = t := sub_eq_zero.mp he
      have hu := congrArg w.ord hpow
      rw [← zpow_natCast,w.ord_zpow,ht,mul_one] at hu
      have hnk : 1 < Nat.card k := by
        let : Fintype k := Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card]
        exact Fintype.one_lt_card
      have hl : 1 < Nat.card k ^ v.deg := one_lt_pow₀ hnk (deg_pos v).ne'
      omega
    have hv' := residue_order v t (v.mem_toValuationSubring_of_ord_nonneg h.ge)
    exact (hv'.resolve_left hne).ne'
  exact Or.inl h

omit [Finite k] [IsCurveOver k F] in
theorem degree_full (D : Divisor k F) :
    Divisor.degree D = ∑ v ∈ D.support, D v * (v.deg : ℤ) := by
  calc
    _ = Divisor.degree (∑ v ∈ D.support, Finsupp.single v (D v)) := by
      exact congrArg Divisor.degree (Finsupp.sum_single D).symm
    _ = _ := by rw [map_sum]; simp only [Divisor.degree_single]

omit [Finite k] [IsCurveOver k F] in
theorem nonnegative (D : Divisor k F) (h : ∀ v, 0 ≤ D v) : 0 ≤ Divisor.degree D := by
  rw [degree_full]
  exact Finset.sum_nonneg fun v _ => mul_nonneg (h v) (Int.natCast_nonneg _)

omit [Finite k] [IsCurveOver k F] in
theorem bound_one (D : Divisor k F) (h : ∀ v, 0 ≤ D v) (v : Place k F) :
    D v * (v.deg : ℤ) ≤ Divisor.degree D := by
  have hh := nonnegative (D - Finsupp.single v (D v)) (fun w => by
    rw [Finsupp.sub_apply]
    by_cases hw : w = v
    · rw [hw,Finsupp.single_eq_same,sub_self]
    rw [Finsupp.single_eq_of_ne hw,sub_zero]
    exact h w)
  rw [map_sub,Divisor.degree_single] at hh
  exact sub_nonneg.mp hh

theorem effective_bound (w : Place k F) (N : ℤ) :
    ∃ E : Divisor k F, ∀ D : Divisor k F, (∀ v, 0 ≤ D v) →
      Divisor.degree D ≤ N → ∀ v, D v ≤ E v := by
  let S := (bounded_places w N.toNat).toFinset
  let e (v : Place k F) : ℤ := if v ∈ S then N else 0
  refine ⟨Finsupp.onFinset S e (fun v hv => by
    by_contra h
    exact hv (ite_eq_right h)),?_⟩
  intro D h hd v
  have hv := (bound_one D h v).trans hd
  have hdv : 0 < (v.deg : ℤ) := by exact_mod_cast deg_pos v
  have hv' : D v ≤ N := (le_mul_of_one_le_right (h v) (by omega : 1 ≤ (v.deg : ℤ))).trans hv
  rw [Finsupp.onFinset_apply]
  unfold e
  split
  · exact hv'
  rename_i hn
  by_contra! hp
  have hle : (v.deg : ℤ) ≤ N := (le_mul_of_one_le_left hdv.le (by omega : 1 ≤ D v)).trans hv
  exact hn ((Set.Finite.mem_toFinset _).mpr (show v.deg ≤ N.toNat by omega))

theorem translated_bound (h : StichtenothGenusExists k F) :
    ∃ C E : Divisor k F, ∀ D : Divisor k F, Divisor.degree D = 0 →
      ∃ a : F, a ≠ 0 ∧ ∀ v : Place k F, -C v ≤ v.ord a - D v ∧ v.ord a - D v ≤ E v := by
  obtain ⟨⟨w⟩,_,γ,_,hγ⟩ := h
  let C : Divisor k F := Finsupp.single w (|γ|+1)
  have hC : γ < Divisor.degree C := by
    unfold C
    rw [Divisor.degree_single]
    have ha : 1 ≤ (w.deg : ℤ) := by have hpos := deg_pos w; omega
    exact lt_of_lt_of_le ((le_abs_self γ).trans_lt (by omega : |γ| < |γ| + 1))
      (le_mul_of_one_le_right (by positivity) ha)
  obtain ⟨B,hB⟩ := effective_bound w (Divisor.degree C)
  refine ⟨C,B-C,?_⟩
  intro D hd
  have hm := hγ.isMax (C-D)
  rw [map_sub,hd,sub_zero] at hm
  have hp : 0 < ell (C-D) := by omega
  let : Nontrivial (LSpace (C-D)) := Module.nontrivial_of_finrank_pos hp
  obtain ⟨a,ha⟩ := exists_ne (0 : LSpace (C-D))
  have hne : a.val ≠ 0 := fun hz => ha (Subtype.ext hz)
  have hlo := (mem_lSpace_iff_ord.mp a.property).resolve_left hne
  obtain ⟨P,hP,hpd⟩ := HasPrincipalDivisors.exists_divisor (K := k) a.val hne
  have hg (v) : 0 ≤ (P-D+C) v := by
    have hh := hlo v
    rw [Finsupp.sub_apply] at hh
    rw [Finsupp.add_apply,Finsupp.sub_apply,hP]
    omega
  have hb := hB _ hg (by rw [map_add,map_sub,hpd,hd,sub_zero,zero_add])
  refine ⟨a.val,hne,fun v => ?_⟩
  have h₁ := hg v
  have h₂ := hb v
  rw [Finsupp.add_apply,Finsupp.sub_apply,hP] at h₁ h₂
  rw [Finsupp.sub_apply]
  omega

theorem finite_pic_zero (h : StichtenothGenusExists k F) : Finite (Pic0 k F) := by
  obtain ⟨C,E,hCE⟩ := translated_bound h
  let Z := Divisor.degZero (K := k) (F := F)
  let S : Set Z := Subtype.val ⁻¹' Set.Icc (-E) C
  have hs : S.Finite := (Set.finite_Icc _ _).preimage Subtype.val_injective.injOn
  let : Finite S := hs.to_subtype
  apply Finite.of_surjective (fun s : S => Pic0.mk s.val)
  intro q
  obtain ⟨D,rfl⟩ := Pic0.mk_surjective q
  obtain ⟨a,ha,hab⟩ := hCE D.val D.property
  obtain ⟨P,hP,hpd⟩ := HasPrincipalDivisors.exists_divisor (K := k) a ha
  let U : Z := ⟨P,hpd⟩
  have hr : D - U ∈ S := by
    change -E ≤ D.val - P ∧ D.val - P ≤ C
    constructor <;> intro v <;> have h₁ := hab v <;>
      simp only [Finsupp.neg_apply,Finsupp.sub_apply,hP] <;> omega
  refine ⟨⟨D-U,hr⟩,?_⟩
  change Pic0.mk (D-U) = Pic0.mk D
  unfold Pic0.mk
  apply QuotientAddGroup.eq.mpr
  rw [show -(D-U)+D = U by abel]
  exact ⟨a,ha,hP⟩

end
end GRSingle.Scalar

end GRScalar

section GRPlace

/-! A separating coordinate and a place for arbitrary finite ground fields.
The original rational function field presentation may be inseparable. -/
noncomputable section
open IntermediateField IsDedekindDomain
open ResearchSupport.Defs.Ramanujan
open scoped Classical

namespace GRSingle.Parameter

variable (k F : Type) [Field k] [Field F] [Finite k] [Algebra k F]

theorem coordinate [Algebra (RatFunc k) F] [FunctionField k F]
    [IsScalarTower k (RatFunc k) F] :
    ∃ t : F, Transcendental k t ∧ FiniteDimensional k⟮t⟯ F ∧ Algebra.IsSeparable k⟮t⟯ F := by
  let : Algebra.EssFiniteType (Polynomial k) (RatFunc k) :=
    Algebra.EssFiniteType.of_isLocalization (RatFunc k) (nonZeroDivisors (Polynomial k))
  let : Algebra.EssFiniteType k (RatFunc k) :=
    Algebra.EssFiniteType.comp k (Polynomial k) (RatFunc k)
  let : Algebra.EssFiniteType (RatFunc k) F := inferInstance
  let : Algebra.EssFiniteType k F := Algebra.EssFiniteType.comp k (RatFunc k) F
  obtain ⟨s,hs,hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField k F
  have hn : Algebra.Transcendental k F := by
    refine ⟨algebraMap (RatFunc k) F RatFunc.X,?_⟩
    rw [transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective]
    exact RatFunc.transcendental_X
  obtain ⟨x⟩ := hs.nonempty_iff_transcendental.mpr hn
  have ht : Transcendental k x.val := hs.1.transcendental x
  have hf := FunctionField.finiteDimensional_of_adjoin_transcendental ht
  refine ⟨x.val,ht,hf,?_⟩
  have he : (s : Set F) = {x.val} := by
    apply Set.eq_singleton_iff_unique_mem.mpr
    refine ⟨x.property,fun y hy => ?_⟩
    by_contra hne
    let z : s := ⟨y,hy⟩
    have hz : z ∉ ({x} : Set s) := fun h => hne (congrArg Subtype.val (show z = x from h))
    have hc := hs.1.transcendental_adjoin hz
    rw [Set.image_singleton,← IntermediateField.transcendental_adjoin_iff] at hc
    exact hc (Algebra.IsAlgebraic.isAlgebraic _)
  rwa [he] at hsep

omit [Finite k] [Algebra k F] in
theorem exists_place_of_separable [Algebra (RatFunc k) F] [FunctionField k F]
    [Algebra.IsSeparable (RatFunc k) F] : Nonempty (Place F) := by
  let : Algebra (Polynomial k) F :=
    ((algebraMap (RatFunc k) F).comp (algebraMap (Polynomial k) (RatFunc k))).toAlgebra
  let : IsScalarTower (Polynomial k) (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let R := FunctionField.ringOfIntegers k F
  obtain ⟨M,hM⟩ := Ideal.exists_maximal R
  have hne := Ring.ne_bot_of_isMaximal_of_not_isField hM
    (FunctionField.ringOfIntegers.not_isField k F)
  let p : HeightOneSpectrum R := ⟨M,hM.isPrime,hne⟩
  exact ⟨⟨(p.valuation F).valuationSubring,inferInstance⟩⟩

omit [Finite k] in
theorem exists_place_of_coordinate (t : F) (ht : Transcendental k t)
    (hf : FiniteDimensional k⟮t⟯ F) (hs : Algebra.IsSeparable k⟮t⟯ F) : Nonempty (Place F) := by
  let g := RatFunc.algEquivOfTranscendental t ht
  let e := (algebraMap k⟮t⟯ F).comp g.toRingEquiv.toRingHom
  let _ : Algebra (RatFunc k) k⟮t⟯ := g.toRingEquiv.toRingHom.toAlgebra
  let _ : Algebra (RatFunc k) F := e.toAlgebra
  let _ : IsScalarTower (RatFunc k) k⟮t⟯ F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite (RatFunc k) k⟮t⟯ :=
    Module.Finite.of_surjective (Algebra.linearMap (RatFunc k) k⟮t⟯) g.surjective
  have : FunctionField k F := Module.Finite.trans k⟮t⟯ F
  have : Algebra.IsSeparable (RatFunc k) k⟮t⟯ := by
    constructor
    intro x
    obtain ⟨z,rfl⟩ := g.surjective x
    change IsSeparable (RatFunc k) (algebraMap (RatFunc k) k⟮t⟯ z)
    exact isSeparable_algebraMap _
  have : Algebra.IsSeparable (RatFunc k) F := Algebra.IsSeparable.trans (RatFunc k) k⟮t⟯ F
  exact exists_place_of_separable k F

theorem exists_place [Algebra (RatFunc k) F] [FunctionField k F]
    [IsScalarTower k (RatFunc k) F] : Nonempty (Place F) := by
  obtain ⟨t,ht,hf,hs⟩ := coordinate k F
  exact exists_place_of_coordinate k F t ht hf hs

end GRSingle.Parameter
end

end GRPlace

section GRIndex

/-! The index of an integral matrix lattice over a PID and over a curve DVR.
The argument generalizes the Smith basis calculation of
`Submodule.natAbs_det_equiv` in Mathlib. -/

namespace GRSingle.Index
open Module AlgebraicCurve
open scoped Classical
noncomputable section

section Principal
variable {R M : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
  [AddCommGroup M] [Module R M] [Module.Free R M] [Module.Finite R M]

def norm (R : Type*) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R] : R →* ℕ where
  toFun x := Ideal.absNorm (Ideal.span {x})
  map_one' := by simp
  map_mul' x y := by rw [← Ideal.span_singleton_mul_span_singleton,map_mul]

theorem card_equiv (N : Submodule R M) (e : M ≃ₗ[R] N) :
    Nat.card (M ⧸ N) = norm R (LinearMap.det (N.subtype ∘ₗ ↑e)) := by
  let b := Module.Free.chooseBasis R M
  have h : Module.finrank R N = Module.finrank R M := e.symm.finrank_eq
  let a := Submodule.smithNormalFormCoeffs b h
  let u := Submodule.smithNormalFormTopBasis b h
  let t := Submodule.smithNormalFormBotBasis b h
  let e' : M ≃ₗ[R] N := u.equiv t (Equiv.refl _)
  let g := N.subtype ∘ₗ (e' : M →ₗ[R] N)
  have ha (i) : g (u i) = a i • u i := by
    change (u.equiv t (Equiv.refl _) (u i)).val = _
    rw [u.equiv_apply,Equiv.refl_apply]
    exact Submodule.smithNormalFormBotBasis_def b h i
  have hd : LinearMap.toMatrix u u g = Matrix.diagonal a := by
    ext i j
    rw [LinearMap.toMatrix_apply,ha,map_smul,Basis.repr_self,Finsupp.smul_single,
      smul_eq_mul,mul_one]
    by_cases hij : i = j
    · rw [hij,Matrix.diagonal_apply_eq,Finsupp.single_eq_same]
    rw [Matrix.diagonal_apply_ne _ hij,Finsupp.single_eq_of_ne hij]
  calc
    _ = ∏ i, norm R (a i) := by
      rw [Nat.card_congr (N.quotientEquivPiSpan b h).toEquiv, Nat.card_pi]
      apply Finset.prod_congr rfl
      intro i _
      have hn : (Ideal.span {a i} : Ideal R) ≠ ⊥ :=
        mt Ideal.span_singleton_eq_bot.mp (Submodule.smithNormalFormCoeffs_ne_zero b h i)
      change Nat.card (R ⧸ Ideal.span {a i}) = Ideal.absNorm (Ideal.span {a i})
      rw [Ideal.absNorm_of_ne_bot hn, Submodule.cardQuot_apply]
    _ = norm R (LinearMap.det g) := by
      rw [← LinearMap.det_toMatrix u,hd,Matrix.det_diagonal,map_prod]
    _ = _ := congrArg Ideal.absNorm (Ideal.span_singleton_eq_span_singleton.mpr
      (LinearMap.associated_det_comp_equiv N.subtype e' e))

theorem card_range (f : M →ₗ[R] M) (hf : Function.Injective f) :
    Nat.card (M ⧸ LinearMap.range f) = norm R (LinearMap.det f) :=
  card_equiv _ (LinearEquiv.ofInjective f hf)

theorem card_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι R) (hA : A.det ≠ 0) :
    Nat.card ((ι → R) ⧸ LinearMap.range A.toLin') = norm R A.det := by
  rw [card_range A.toLin' (Matrix.mulVec_injective_of_det_ne_zero hA),LinearMap.det_toLin']

end Principal

variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsCurveOver k F]

theorem norm_ord (v : Place k F) (a : v.toValuationSubring) (ha : a ≠ 0) :
    norm v.toValuationSubring a = Nat.card k ^ ((v.ord (a : F)).toNat * v.deg) := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible v.toValuationSubring
  obtain ⟨n,u,rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hπ
  have hor : v.ord (((u : v.toValuationSubring) * π ^ n : v.toValuationSubring) : F) = n := by
    change v.ord (v.toValuationSubring.subtype ((u : v.toValuationSubring) * π ^ n)) = _
    rw [map_mul,map_pow,← zpow_natCast]
    exact v.ord_unit_smul_zpow u hπ (n : ℤ)
  have hu : norm v.toValuationSubring u = 1 := by
    change Ideal.absNorm (Ideal.span {(u : v.toValuationSubring)}) = 1
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit,Ideal.absNorm_top]
  have hp : norm v.toValuationSubring π = Nat.card k ^ v.deg := by
    let : Module.Finite k v.ResidueField := IsCurveOver.finite_residueField v
    change Ideal.absNorm (Ideal.span {π}) = _
    rw [← hπ.maximalIdeal_eq,
      Ideal.absNorm_of_ne_bot (IsDiscreteValuationRing.not_a_field _),Submodule.cardQuot_apply]
    exact Module.natCard_eq_pow_finrank (K := k) (V := v.ResidueField)
  rw [map_mul,hu,one_mul,map_pow,hp,hor,Int.toNat_natCast,← pow_mul,mul_comm v.deg n]

theorem local_index {ι : Type*} [Fintype ι] [DecidableEq ι] (v : Place k F)
    (A : Matrix ι ι v.toValuationSubring) (hA : A.det ≠ 0) :
    Nat.card ((ι → v.toValuationSubring) ⧸ LinearMap.range A.toLin') =
      Nat.card k ^ ((v.ord (A.det : F)).toNat * v.deg) := by
  rw [card_matrix A hA,norm_ord v A.det hA]

end
end GRSingle.Index

end GRIndex

section GRMinkowski

/-! A lattice pigeonhole principle over arbitrary one-variable function fields.
All matrices may vary independently at the finitely many bad places. -/

namespace GRSingle.Lattice
open AlgebraicCurve
open scoped Classical
noncomputable section
variable {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F]

omit [Finite k] in
theorem degree_sum_nat (D : Divisor k F) (hD : ∀ v, 0 ≤ D v) :
    ∑ v : D.support, (D v).toNat * v.val.deg = (Divisor.degree D).toNat := by
  rw [← Int.ofNat_inj,Int.toNat_of_nonneg (Scalar.nonnegative D hD),
    Scalar.degree_full, Nat.cast_sum]
  simp only [Nat.cast_mul,Int.toNat_of_nonneg (hD _)]
  exact Finset.sum_coe_sort _ fun v : Place k F => D v * (v.deg : ℤ)

theorem collision {n : ℕ} (E D : Divisor k F) (hD : ∀ v, 0 ≤ D v)
    (h : Divisor.degree D < (ell E : ℤ) * n)
    (T : Place k F → Type) (ht : ∀ v, Nat.card (T v) = Nat.card k ^ ((D v).toNat * v.deg))
    (f : ∀ v, (Fin n → LSpace E) → T v) :
    ∃ x y : Fin n → LSpace E, x ≠ y ∧ ∀ v, f v x = f v y := by
  have hk : 1 < Nat.card k := by
    let : Fintype k := Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hh := Scalar.nonnegative D hD
  have hlt : (Divisor.degree D).toNat < ell E * n := by
    rw [← Int.ofNat_lt,Int.toNat_of_nonneg hh,Int.natCast_mul]
    exact h
  have hp : 0 < ell E := by
    by_contra! h0
    rw [Nat.eq_zero_of_le_zero h0,zero_mul] at hlt
    omega
  have : Module.Finite k (LSpace E) := Module.finite_of_finrank_pos hp
  let B := ∀ v : D.support, T v.val
  have hb : Nat.card B = Nat.card k ^ (Divisor.degree D).toNat := by
    unfold B
    rw [Nat.card_pi]
    simp only [ht,Finset.prod_pow_eq_pow_sum, degree_sum_nat D hD]
  let : Finite B := Nat.finite_of_card_ne_zero (by rw [hb]; exact pow_ne_zero _ (by omega))
  let g (x : Fin n → LSpace E) : B := fun v => f v x
  have hne : ¬Function.Injective g := by
    intro hi
    have hs := Nat.card_le_card_of_injective g hi
    rw [hb,Nat.card_fun,Nat.card_fin,Module.natCard_eq_pow_finrank (K := k),← pow_mul] at hs
    exact (pow_lt_pow_right₀ hk hlt).not_ge hs
  unfold Function.Injective at hne
  push Not at hne
  obtain ⟨x,y,hxy,hne⟩ := hne
  refine ⟨x,y,hne,fun v => ?_⟩
  by_cases hv : v ∈ D.support
  · exact congrFun hxy ⟨v,hv⟩
  have hone : Nat.card (T v) = 1 := by
    have hz : D v = 0 := not_not.mp (mt Finsupp.mem_support_iff.mpr hv)
    simp [ht,hz]
  exact (Nat.card_eq_one_iff_unique.mp hone).1.elim _ _

omit [Finite k] in
theorem scaled_mem (E : Divisor k F) (v : Place k F) (a : F) (ha : a ≠ 0)
    (ha' : v.ord a = E v) (x : LSpace E) : a*x.val ∈ v.toValuationSubring := by
  rcases mem_lSpace_iff_ord.mp x.property with hx | hx
  · simp [hx]
  by_cases hz : x.val = 0
  · simp [hz]
  apply v.mem_toValuationSubring_of_ord_nonneg
  rw [v.ord_mul ha hz,ha']
  have := hx v
  omega

variable [IsCurveOver k F]

theorem small_vector {n : ℕ} (E D : Divisor k F)
    (a : Place k F → F) (ha : ∀ v, a v ≠ 0) (ha' : ∀ v, v.ord (a v) = E v)
    (B : ∀ v : Place k F, Matrix (Fin n) (Fin n) v.toValuationSubring)
    (hb : ∀ v, (B v).det ≠ 0) (hd : ∀ v, v.ord ((B v).det : F) = D v)
    (h : Divisor.degree D < (ell E : ℤ) * n) :
    ∃ y : Fin n → F, y ≠ 0 ∧ ∀ v : Place k F, ∃ z : Fin n → v.toValuationSubring,
      ∀ i, (((B v).mulVec z i) : F) = a v * y i := by
  let T (v : Place k F) := (Fin n → v.toValuationSubring) ⧸ LinearMap.range (B v).toLin'
  let L (v : Place k F) (x : Fin n → LSpace E) (i : Fin n) : v.toValuationSubring :=
    ⟨a v * (x i).val,scaled_mem E v (a v) (ha v) (ha' v) (x i)⟩
  let f (v : Place k F) (x : Fin n → LSpace E) : T v := Submodule.Quotient.mk (L v x)
  have hD (v : Place k F) : 0 ≤ D v := by
    rw [← hd v]
    exact v.ord_nonneg_of_mem (B v).det.property
  have ht (v : Place k F) : Nat.card (T v) = Nat.card k ^ ((D v).toNat * v.deg) := by
    rw [← hd v]
    exact Index.local_index v (B v) (hb v)
  obtain ⟨x,y,hne,hf⟩ := collision E D hD h T ht f
  refine ⟨fun i => (x i).val - (y i).val,?_,fun v => ?_⟩
  · intro he
    apply hne
    funext i
    exact Subtype.ext (sub_eq_zero.mp (congrFun he i))
  obtain ⟨z,hz⟩ := (Submodule.Quotient.eq (LinearMap.range (B v).toLin')).mp (hf v)
  refine ⟨z,fun i => ?_⟩
  rw [mul_sub]
  exact congrArg Subtype.val (congrFun hz i)

end
end GRSingle.Lattice

end GRMinkowski

section GRShort

/-! An adelic short-vector criterion in rational local coordinates. -/

namespace GRSingle.Lattice
open AlgebraicCurve
open scoped Classical
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}

theorem denominator (A : Place k F → Matrix (Fin n) (Fin n) F)
    (hA : {v | A v ≠ 1}.Finite) :
    ∃ E : Divisor k F, ∀ v i j, -E v ≤ v.ord (A v i j) := by
  let e (v : Place k F) : ℤ := ∑ i, ∑ j, |v.ord (A v i j)|
  refine ⟨Finsupp.onFinset hA.toFinset e ?_,?_⟩
  · intro v hv
    apply (Set.Finite.mem_toFinset _).mpr
    change A v ≠ 1
    intro hz
    apply hv
    unfold e
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [hz,Matrix.one_apply]
    split <;> simp
  intro v i j
  rw [Finsupp.onFinset_apply,neg_le]
  apply (neg_le_abs _).trans
  apply le_trans (Finset.single_le_sum (f := fun j => |v.ord (A v i j)|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ j))
  exact Finset.single_le_sum (f := fun i => ∑ j, |v.ord (A v i j)|)
    (fun i _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)

theorem order_value (v : Place k F) (m : ℤ) : ∃ a : F, a ≠ 0 ∧ v.ord a = m := by
  obtain ⟨t,ht⟩ := v.exists_ord_eq_one
  have h : t ≠ 0 := by
    intro h
    rw [h,v.ord_zero] at ht
    exact zero_ne_one ht
  exact ⟨t^m,zpow_ne_zero _ h,by rw [v.ord_zpow,ht,mul_one]⟩

variable [Finite k] [IsCurveOver k F]

set_option maxHeartbeats 1200000 in
theorem rational_vector (b : ℤ) (hb : ∀ E : Divisor k F, Divisor.degree E - (ell E : ℤ) ≤ b)
    (A : Place k F → Matrix (Fin n) (Fin n) F)
    (hA : {v | A v ≠ 1}.Finite) (hinv : ∀ v, (A v).det ≠ 0)
    (P : Divisor k F) (hP : ∀ v, v.ord (A v).det = P v)
    (hdeg : Divisor.degree P < -(n : ℤ)*b) :
    ∃ y : Fin n → F, y ≠ 0 ∧ ∀ v : Place k F, ∃ z : Fin n → v.toValuationSubring,
      (A v).mulVec (fun i => (z i : F)) = y := by
  obtain ⟨E,hE⟩ := denominator A hA
  choose a ha ha' using fun v : Place k F => order_value v (E v)
  have hint (v : Place k F) (i j) : a v * A v i j ∈ v.toValuationSubring := by
    by_cases hz : A v i j = 0
    · simp [hz]
    apply v.mem_toValuationSubring_of_ord_nonneg
    rw [v.ord_mul (ha v) hz,ha']
    have := hE v i j
    omega
  let B (v : Place k F) : Matrix (Fin n) (Fin n) v.toValuationSubring :=
    Matrix.of fun i j => ⟨_,hint v i j⟩
  have hmap (v : Place k F) : (B v).map v.toValuationSubring.subtype = a v • A v := rfl
  have hdet (v : Place k F) : ((B v).det : F) = (a v)^n * (A v).det := by
    rw [show ((B v).det : F) = v.toValuationSubring.subtype (B v).det from rfl,
      RingHom.map_det,RingHom.mapMatrix_apply,hmap,Matrix.det_smul,Fintype.card_fin]
  have hne (v : Place k F) : (B v).det ≠ 0 := by
    intro h
    have hz : ((B v).det : F) = 0 := by rw [h]; rfl
    exact (mul_ne_zero (pow_ne_zero n (ha v)) (hinv v)) ((hdet v).symm.trans hz)
  let D := n • E + P
  have hd (v : Place k F) : v.ord ((B v).det : F) = D v := by
    unfold D
    rw [hdet,v.ord_mul (pow_ne_zero _ (ha v)) (hinv v),← zpow_natCast,
      v.ord_zpow,ha',hP,Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul]
  have hlt : Divisor.degree D < (ell E : ℤ)*n := by
    unfold D
    rw [map_add,map_nsmul,nsmul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left (hb E) (Int.natCast_nonneg n)]
  obtain ⟨y,hy,hz⟩ := small_vector E D a ha ha' B hne hd hlt
  refine ⟨y,hy,fun v => ?_⟩
  obtain ⟨z,hz⟩ := hz v
  refine ⟨z,?_⟩
  funext i
  apply mul_left_cancel₀ (ha v)
  have he := hz i
  change v.toValuationSubring.subtype ((B v).mulVec z i) = _ at he
  rw [RingHom.map_mulVec,hmap,Matrix.smul_mulVec] at he
  exact he

end
end GRSingle.Lattice

end GRShort

section GRBasis

/-! Diagonal dominance in a single residue field gives a rational basis.
The order convention at zero is irrelevant in all the inequalities. -/

namespace GRSingle.Lattice
open AlgebraicCurve
open scoped Classical
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}

theorem diagonal_dominant (w : Place k F) (Z : Matrix (Fin n) (Fin n) F)
    (hd : ∀ j, Z j j ≠ 0) (hl : ∀ i j, i ≠ j → Z i j = 0 ∨ w.ord (Z j j) < w.ord (Z i j)) :
    Z.det ≠ 0 := by
  let u (j : Fin n) := (Z j j)⁻¹
  have h1 (j : Fin n) : Z j j * u j = 1 := mul_inv_cancel₀ (hd j)
  have hm (i j : Fin n) (hij : i ≠ j) :
      Z i j * u j = 0 ∨ 0 < w.ord (Z i j * u j) := by
    by_cases h : Z i j = 0
    · exact Or.inl (by rw [h,zero_mul])
    have hh := (hl i j hij).resolve_left h
    right
    rw [w.ord_mul h (inv_ne_zero (hd j)),w.ord_inv]
    omega
  have hint (i j : Fin n) : Z i j * u j ∈ w.toValuationSubring := by
    by_cases h : i = j
    · rw [h,h1]; exact one_mem _
    rcases hm i j h with hz|hp
    · rw [hz]; exact zero_mem _
    exact w.mem_toValuationSubring_of_ord_nonneg hp.le
  let U : Matrix (Fin n) (Fin n) w.toValuationSubring := Matrix.of fun i j => ⟨_,hint i j⟩
  let r := IsLocalRing.residue w.toValuationSubring
  have hr : r.mapMatrix U = 1 := by
    ext i j
    change r (U i j) = _
    by_cases h : i = j
    · rw [h,Matrix.one_apply_eq,show U j j = 1 from Subtype.ext (h1 j),map_one]
    rw [Matrix.one_apply_ne h]
    exact (IsLocalRing.residue_eq_zero_iff _).mpr
      ((w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos (hint i j)).mpr (hm i j h))
  have hu : U.det ≠ 0 := by
    intro hz
    apply zero_ne_one (α := w.ResidueField)
    rw [← map_zero r,← hz,RingHom.map_det,hr,Matrix.det_one]
  have he : w.toValuationSubring.subtype.mapMatrix U = Z * Matrix.diagonal u := by
    ext i j
    exact (Matrix.mul_diagonal u Z i j).symm
  intro hz
  apply hu
  apply Subtype.ext
  change w.toValuationSubring.subtype U.det = 0
  rw [RingHom.map_det,he,Matrix.det_mul,hz,zero_mul]

variable [Finite k] [IsCurveOver k F]

def budget (n : ℕ) (b m : ℤ) : ℤ := (n : ℤ)*m + (n : ℤ)*|b| + 1

set_option maxHeartbeats 1200000 in
theorem isolated_column (b : ℤ) (hb : ∀ E : Divisor k F, Divisor.degree E - (ell E : ℤ) ≤ b)
    (A : Place k F → Matrix (Fin n) (Fin n) F)
    (hA : {v | A v ≠ 1}.Finite) (hinv : ∀ v, (A v).det ≠ 0)
    (P : Divisor k F) (hP : ∀ v, v.ord (A v).det = P v)
    (hdeg : Divisor.degree P = 0) (w : Place k F) (m : ℤ) (hm : 0 ≤ m) (j : Fin n) :
    ∃ (y : Fin n → F) (z : Place k F → Fin n → F),
      y ≠ 0 ∧ (∀ v, (A v).mulVec (z v) = y) ∧
      (∀ v, v ≠ w → ∀ i, z v i ∈ v.toValuationSubring) ∧
      (∀ i, z w i = 0 ∨ m - budget n b m ≤ w.ord (z w i)) ∧
      ∀ i, i ≠ j → z w i = 0 ∨ m ≤ w.ord (z w i) := by
  let c := budget n b m
  have hc : 0 ≤ c := by unfold c budget; positivity
  obtain ⟨a,ha,ha'⟩ := order_value w m
  obtain ⟨u,hu,hu'⟩ := order_value w (-c)
  let s (i : Fin n) := a * (if i = j then u else 1)
  let B (v : Place k F) := if v = w then A v * Matrix.diagonal s else A v
  have hw : B w = A w * Matrix.diagonal s := ite_eq_left rfl
  have ho (v) (hv : v ≠ w) : B v = A v := ite_eq_right hv
  have hd : (B w).det = (A w).det * (a ^ n * u) := by
    rw [hw,Matrix.det_mul,Matrix.det_diagonal]
    unfold s
    rw [Finset.prod_mul_distrib]
    simp
  have hfin : {v | B v ≠ 1}.Finite := by
    apply (hA.insert w).subset
    intro v hv
    by_cases h : v = w
    · exact Or.inl h
    exact Or.inr (fun h' => hv ((ho v h).trans h'))
  have hne (v) : (B v).det ≠ 0 := by
    by_cases h : v = w
    · rw [h,hd]
      exact mul_ne_zero (hinv w) (mul_ne_zero (pow_ne_zero _ ha) hu)
    rw [ho v h]
    exact hinv v
  let D := P + Finsupp.single w ((n : ℤ)*m-c)
  have hdv (v : Place k F) : v.ord (B v).det = D v := by
    unfold D
    rw [Finsupp.add_apply]
    by_cases h : v = w
    · rw [h,Finsupp.single_eq_same,hd,w.ord_mul (hinv _) (mul_ne_zero (pow_ne_zero _ ha) hu),
        hP,w.ord_mul (pow_ne_zero _ ha) hu,← zpow_natCast,w.ord_zpow,ha',hu',sub_eq_add_neg]
    rw [ho v h,hP,Finsupp.single_eq_of_ne h,add_zero]
  have hlt : Divisor.degree D < -(n : ℤ)*b := by
    unfold D
    rw [map_add,hdeg,zero_add,Divisor.degree_single]
    have hdg : 1 ≤ (w.deg : ℤ) := by have := Scalar.deg_pos w; omega
    have he : 0 ≤ (n : ℤ)*|b| := by positivity
    have hh : (n : ℤ)*b ≤ (n : ℤ)*|b| := mul_le_mul_of_nonneg_left (le_abs_self _) (by omega)
    unfold c budget
    nlinarith [mul_nonneg (show 0 ≤ (n : ℤ)*|b| + 1 by omega) (sub_nonneg.mpr hdg)]
  obtain ⟨y,hy,hz⟩ := rational_vector b hb B hfin hne D hdv hlt
  choose q hq using hz
  let p (v : Place k F) (i : Fin n) : F := q v i
  let z (v : Place k F) (i : Fin n) := if v = w then s i * p v i else p v i
  have hew (i) : z w i = s i * p w i := ite_eq_left rfl
  have hs (i) (h : z w i ≠ 0) :
      (if i = j then m - c else m) ≤ w.ord (z w i) := by
    rw [hew] at h ⊢
    have hn := (mul_ne_zero_iff.mp h)
    have hp : 0 ≤ w.ord (p w i) := w.ord_nonneg_of_mem (q w i).property
    rw [w.ord_mul hn.1 hn.2]
    unfold s
    split
    · rw [w.ord_mul ha hu,ha',hu']; omega
    · rw [mul_one,ha']; omega
  refine ⟨y,z,hy,fun v => ?_,fun v hv i => ?_,fun i => ?_,fun i hij => ?_⟩
  · by_cases h : v = w
    · subst v
      have he : z w = (Matrix.diagonal s).mulVec (p w) := by
        funext i
        rw [hew,Matrix.mulVec_diagonal]
      rw [he,Matrix.mulVec_mulVec,← hw]
      exact hq w
    have he : z v = p v := funext fun _ => ite_eq_right h
    rw [he,← ho v h]
    exact hq v
  · unfold z
    rw [ite_eq_right hv]
    exact (q v i).property
  · apply or_iff_not_imp_left.mpr
    intro h
    have hh := hs i h
    change m - c ≤ _
    split at hh <;> omega
  · apply or_iff_not_imp_left.mpr
    intro h
    have hh := hs i h
    rwa [ite_eq_right hij] at hh

def NoDeep (A : Place k F → Matrix (Fin n) (Fin n) F) (w : Place k F) (m : ℤ) : Prop :=
  ∀ (y : Fin n → F) (z : Place k F → Fin n → F), y ≠ 0 →
    (∀ v, (A v).mulVec (z v) = y) →
    (∀ v, v ≠ w → ∀ i, z v i ∈ v.toValuationSubring) →
    (∀ i, z w i = 0 ∨ m ≤ w.ord (z w i)) → False

theorem rational_basis (b : ℤ) (hb : ∀ E : Divisor k F, Divisor.degree E - (ell E : ℤ) ≤ b)
    (A : Place k F → Matrix (Fin n) (Fin n) F)
    (hA : {v | A v ≠ 1}.Finite) (hinv : ∀ v, (A v).det ≠ 0)
    (P : Divisor k F) (hP : ∀ v, v.ord (A v).det = P v)
    (hdeg : Divisor.degree P = 0) (w : Place k F) (m : ℤ) (hm : 0 ≤ m)
    (hshort : NoDeep A w m) :
    ∃ (T : Matrix (Fin n) (Fin n) F) (Z : Place k F → Matrix (Fin n) (Fin n) F),
      T.det ≠ 0 ∧ (∀ v, A v * Z v = T) ∧
      (∀ v, v ≠ w → ∀ i j, Z v i j ∈ v.toValuationSubring) ∧
      (∀ i j, Z w i j = 0 ∨ m - budget n b m ≤ w.ord (Z w i j)) := by
  choose y z hn he ho hw hp using isolated_column b hb A hA hinv P hP hdeg w m hm
  let T := Matrix.of fun i j => y j i
  let Z (v : Place k F) := Matrix.of fun i j => z j v i
  have hd (j) : Z w j j ≠ 0 ∧ w.ord (Z w j j) < m := by
    have h : ¬(z j w j = 0 ∨ m ≤ w.ord (z j w j)) := by
      intro h
      apply hshort (y j) (z j) (hn j) (he j) (ho j)
      intro i
      by_cases hij : i = j
      · rwa [hij]
      exact hp j i hij
    exact ⟨(not_or.mp h).1,lt_of_not_ge (not_or.mp h).2⟩
  have hZ : (Z w).det ≠ 0 := by
    apply diagonal_dominant w _ (fun j => (hd j).1)
    intro i j hij
    exact (hp j i hij).imp_right ((hd j).2.trans_le ·)
  have hT (v : Place k F) : A v * Z v = T := by
    ext i j
    exact congrFun (he j v) i
  refine ⟨T,Z,?_,hT,fun v hv i j => ho j v hv i,fun i j => hw j i⟩
  rw [← hT w,Matrix.det_mul]
  exact mul_ne_zero (hinv w) hZ

end
end GRSingle.Lattice

/-! Uniform inverse bounds for degree-zero matrix families with bounded poles. -/
namespace GRSingle.Lattice
open AlgebraicCurve
open scoped Classical
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}

def Integral (v : Place k F) (X : Matrix (Fin n) (Fin n) F) : Prop :=
  ∀ i j, X i j ∈ v.toValuationSubring

theorem det_adjugate_integral (v : Place k F) (X : Matrix (Fin n) (Fin n) F)
    (h : Integral v X) : X.det ∈ v.toValuationSubring ∧ Integral v X.adjugate := by
  let B : Matrix (Fin n) (Fin n) v.toValuationSubring := Matrix.of fun i j => ⟨_,h i j⟩
  let φ := v.toValuationSubring.subtype
  have he : φ.mapMatrix B = X := rfl
  constructor
  · rw [← he,← RingHom.map_det]
    exact B.det.property
  intro i j
  rw [← he,← RingHom.map_adjugate]
  exact (B.adjugate i j).property

theorem det_times_inverse (X : Matrix (Fin n) (Fin n) F) (h : X.det ≠ 0) (a : F) :
    (a • X).det • X⁻¹ = a • (a • X).adjugate := by
  have he := congrArg (fun Y => X⁻¹ * Y) (Matrix.mul_adjugate (a • X))
  change X⁻¹ * (a • X * _) = X⁻¹ * (_ • (1 : Matrix (Fin n) (Fin n) F)) at he
  rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.nonsing_inv_mul_cancel_left X _
    (isUnit_iff_ne_zero.mpr h),Matrix.mul_smul,mul_one] at he
  exact he.symm

def Lower (v : Place k F) (m : ℤ) (x : F) : Prop := x = 0 ∨ m ≤ v.ord x

theorem lower_scaled (v : Place k F) {a : F} (ha : a ≠ 0) (x : F) :
    a * x ∈ v.toValuationSubring ↔ Lower v (-v.ord a) x := by
  by_cases hx : x = 0
  · simp [hx,Lower]
  rw [v.mem_iff_ord_nonneg (mul_ne_zero ha hx),v.ord_mul ha hx,Lower,or_iff_right hx]
  omega

theorem local_inverse (v : Place k F) (X : Matrix (Fin n) (Fin n) F)
    (h : X.det ≠ 0) (m : ℤ) (hm : 0 ≤ m) (hb : ∀ i j, Lower v (-m) (X i j)) :
    0 ≤ (n : ℤ)*m + v.ord X.det ∧
      ∀ i j, Lower v (-((n : ℤ)*m + v.ord X.det)) (X⁻¹ i j) := by
  obtain ⟨a,ha,ha'⟩ := order_value v m
  have hi : Integral v (a • X) := by
    intro i j
    apply (lower_scaled v ha _).mpr
    rw [ha']
    exact hb i j
  have hd : v.ord (a • X).det = (n : ℤ)*m + v.ord X.det := by
    rw [Matrix.det_smul,Fintype.card_fin,v.ord_mul (pow_ne_zero _ ha) h,← zpow_natCast,
      v.ord_zpow,ha']
  have hn : (a • X).det ≠ 0 := by
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha) h
  rw [← hd]
  obtain ⟨ht,hu⟩ := det_adjugate_integral v (a • X) hi
  refine ⟨v.ord_nonneg_of_mem ht,fun i j => ?_⟩
  apply (lower_scaled v hn _).mp
  change ((a • X).det • X⁻¹) i j ∈ _
  rw [det_times_inverse X h]
  exact mul_mem (v.mem_toValuationSubring_of_ord_nonneg (ha'.symm ▸ hm)) (hu i j)

variable [Finite k] [IsCurveOver k F]

theorem inverse_bound (w : Place k F) (D : Divisor k F) (hD : ∀ v, 0 ≤ D v) (n : ℕ) :
    ∃ E : Divisor k F, ∀ (Z : Place k F → Matrix (Fin n) (Fin n) F)
      (P : Divisor k F), (∀ v, (Z v).det ≠ 0) → (∀ v, v.ord (Z v).det = P v) →
      Divisor.degree P = 0 → (∀ v i j, Lower v (-D v) (Z v i j)) →
        ∀ v i j, Lower v (-E v) ((Z v)⁻¹ i j) := by
  obtain ⟨E,hE⟩ := Scalar.effective_bound w (n * Divisor.degree D)
  refine ⟨E,fun Z P hZ hP hp hz => ?_⟩
  let R := n • D + P
  have hr (v : Place k F) : 0 ≤ R v ∧ ∀ i j, Lower v (-R v) ((Z v)⁻¹ i j) := by
    unfold R
    rw [Finsupp.add_apply,Finsupp.smul_apply,nsmul_eq_mul,← hP v]
    exact local_inverse v _ (hZ v) _ (hD v) (hz v)
  have hle := hE R (fun v => (hr v).1) (by
    unfold R
    rw [map_add,map_nsmul,nsmul_eq_mul,hp,add_zero])
  intro v i j
  exact ((hr v).2 i j).imp_right ((neg_le_neg (hle v)).trans ·)

end
end GRSingle.Lattice

/-! Matrix reduction with a uniform bound both for the matrix and its inverse. -/
namespace GRSingle.Lattice
open AlgebraicCurve
open scoped Classical
noncomputable section
variable {k F : Type} [Field k] [Finite k] [Field F] [Algebra k F] [IsCurveOver k F]

set_option maxHeartbeats 1000000 in
theorem reduction (h : StichtenothGenusExists k F) (n : ℕ)
    (w : Place k F) (m : ℤ) (hm : 0 ≤ m) :
    ∃ D E : Divisor k F, ∀ (A : Place k F → Matrix (Fin n) (Fin n) F),
      {v | A v ≠ 1}.Finite → (∀ v, (A v).det ≠ 0) →
      (∃ P : Divisor k F, (∀ v, v.ord (A v).det = P v) ∧ Divisor.degree P = 0) →
      NoDeep A w m →
      ∃ (T : Matrix (Fin n) (Fin n) F) (Z : Place k F → Matrix (Fin n) (Fin n) F),
        T.det ≠ 0 ∧ (∀ v, A v * Z v = T) ∧
        (∀ v i j, Lower v (-D v) (Z v i j)) ∧ (∀ v i j, Lower v (-E v) ((Z v)⁻¹ i j)) := by
  obtain ⟨_,_,γ,_,hγ⟩ := h
  let b := γ-1
  let D : Divisor k F := Finsupp.single w (budget n b m)
  have hD (v : Place k F) : 0 ≤ D v := by
    unfold D
    by_cases hv : v = w
    · rw [hv,Finsupp.single_eq_same]
      unfold budget
      positivity
    rw [Finsupp.single_eq_of_ne hv]
  obtain ⟨E,hE⟩ := inverse_bound w D hD n
  refine ⟨D,E,?_⟩
  rintro A hA hi ⟨P,hP,hp⟩ hs
  obtain ⟨T,Z,hT,hZ,ho,hw⟩ := rational_basis b hγ.isMax A hA hi P hP hp w m hm hs
  have hz (v : Place k F) (i j) : Lower v (-D v) (Z v i j) := by
    unfold D
    by_cases hv : v = w
    · rw [hv,Finsupp.single_eq_same]
      exact (hw i j).imp_right fun h' => by omega
    rw [Finsupp.single_eq_of_ne hv,neg_zero]
    exact Or.inr (v.ord_nonneg_of_mem (ho v hv i j))
  refine ⟨T,Z,hT,hZ,hz,?_⟩
  obtain ⟨Q,hQ,hq⟩ := HasPrincipalDivisors.exists_divisor (K := k) T.det hT
  have he (v : Place k F) : (A v).det * (Z v).det = T.det := by
    rw [← Matrix.det_mul,hZ]
  have hn (v : Place k F) : (Z v).det ≠ 0 :=
    (mul_ne_zero_iff.mp ((he v).trans_ne hT)).2
  apply hE Z (Q-P) hn _ (by rw [map_sub,hq,hp,sub_zero]) hz
  intro v
  rw [Finsupp.sub_apply,hQ,← he v,v.ord_mul (hi v) (hn v),hP]
  omega

end
end GRSingle.Lattice

end GRBasis

section GRSuccessive

/-!
Successive minima over a finite constant field. Choose the FIRST index of
minimal order at w. Bound the attainable depth for each leading index,
then minimize their sum. Tightness and triangular reduction are automatic.
-/
noncomputable section
open AlgebraicCurve
open scoped Classical

namespace GRSingle.Lattice.Successive

variable {k F : Type} [Field k] [Field F] [Algebra k F] {n : ℕ}

def Leading (w : Place k F) (z : Fin n → F) (j : Fin n) (m : ℤ) : Prop :=
  z j ≠ 0 ∧ w.ord (z j) = m ∧
    (∀ i, z i = 0 ∨ m ≤ w.ord (z i)) ∧
    ∀ i, i < j → z i = 0 ∨ m < w.ord (z i)

theorem leading_exists (w : Place k F) {z : Fin n → F} (h : z ≠ 0) :
    ∃ j, Leading w z j (w.ord (z j)) := by
  let S := Finset.univ.filter (fun j => z j ≠ 0)
  have hm (i) : i ∈ S ↔ z i ≠ 0 := by simp [S]
  have hs : S.Nonempty := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    exact ⟨i,(hm i).mpr hi⟩
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => w.ord (z j)) hs
  let T := S.filter (fun j => w.ord (z j) = w.ord (z i))
  obtain ⟨j,hj,hfirst⟩ := T.exists_min_image id ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩⟩
  obtain ⟨hj',he⟩ := Finset.mem_filter.mp hj
  refine ⟨j,(hm j).mp hj',rfl,fun r => ?_,fun r hr => ?_⟩
  · by_cases hz : z r = 0
    · exact Or.inl hz
    exact Or.inr (he.le.trans (hmin r ((hm r).mpr hz)))
  · by_cases hz : z r = 0
    · exact Or.inl hz
    have hr' := (hm r).mpr hz
    right
    apply lt_of_le_of_ne (he.le.trans (hmin r hr'))
    intro eq
    exact hr.not_ge (hfirst r (Finset.mem_filter.mpr ⟨hr',eq.symm.trans he⟩))

def Reach (A : Place k F → Matrix (Fin n) (Fin n) F) (w : Place k F)
    (j : Fin n) (m : ℤ) : Prop :=
  ∃ (y : Fin n → F) (z : Place k F → Fin n → F),
    y ≠ 0 ∧ (∀ v, (A v).mulVec (z v) = y) ∧
      (∀ v, v ≠ w → ∀ i, z v i ∈ v.toValuationSubring) ∧ Leading w (z w) j m

def Cap (A : Place k F → Matrix (Fin n) (Fin n) F) (w : Place k F) (m : Fin n → ℤ) : Prop :=
  ∀ i t, Reach A w i t → t ≤ m i

theorem scaled_sum (v : Place k F) (A : Matrix (Fin n) (Fin n) F)
    (z : Fin n → F) (d m : ℤ) (hA : ∀ i j, -d ≤ v.ord (A i j))
    (hz : ∀ i, z i = 0 ∨ m ≤ v.ord (z i)) (j : Fin n) (hy : A.mulVec z j ≠ 0) :
    m - d ≤ v.ord (A.mulVec z j) := by
  obtain ⟨a,ha,ha'⟩ := order_value v (d-m)
  have hint : a * A.mulVec z j ∈ v.toValuationSubring := by
    rw [Matrix.mulVec,dotProduct,Finset.mul_sum]
    apply sum_mem
    intro i _
    by_cases h : A j i = 0
    · rw [h,zero_mul,mul_zero]; exact zero_mem _
    rcases eq_or_ne (z i) 0 with h' | h'
    · rw [h',mul_zero,mul_zero]; exact zero_mem _
    apply v.mem_toValuationSubring_of_ord_nonneg
    rw [v.ord_mul ha (mul_ne_zero h h'),v.ord_mul h h',ha']
    have := (hz i).resolve_left h'
    have := hA j i
    omega
  have he := v.ord_nonneg_of_mem hint
  rw [v.ord_mul ha hy,ha'] at he
  omega

variable [IsCurveOver k F]

theorem cap_exists (A : Place k F → Matrix (Fin n) (Fin n) F)
    (hA : {v | A v ≠ 1}.Finite) (w : Place k F) : ∃ m, Cap A w m := by
  obtain ⟨E,hE⟩ := denominator A hA
  refine ⟨fun _ => |Divisor.degree E|,?_⟩
  rintro i t ⟨y,z,hy,he,ho,hl⟩
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hy
  change y j ≠ 0 at hj
  obtain ⟨D,hD,hd⟩ := HasPrincipalDivisors.exists_divisor (K := k) _ hj
  have hint (v) : 0 ≤ (D + E - Finsupp.single w t) v := by
    have hn : (A v).mulVec (z v) j ≠ 0 := by rw [he]; exact hj
    rw [Finsupp.sub_apply,Finsupp.add_apply,hD]
    by_cases hv : v = w
    · subst v
      rw [Finsupp.single_eq_same]
      have hh := scaled_sum w _ _ _ _ (hE w) hl.2.2.1 j hn
      rw [he] at hh
      omega
    · rw [Finsupp.single_eq_of_ne hv]
      have hh := scaled_sum v _ _ _ 0 (hE v)
        (fun r => Or.inr (v.ord_nonneg_of_mem (ho v hv r))) j hn
      rw [he] at hh
      omega
  have hh := Scalar.nonnegative _ hint
  rw [map_sub,map_add,hd,zero_add,Divisor.degree_single] at hh
  have hw : 1 ≤ (w.deg : ℤ) := by have := Scalar.deg_pos w; omega
  by_cases ht : 0 ≤ t
  · have hle := le_mul_of_one_le_right ht hw
    exact (hle.trans (sub_nonneg.mp hh)).trans (le_abs_self _)
  · exact (le_of_not_ge ht).trans (abs_nonneg _)

omit [IsCurveOver k F] in
theorem ord_prod (w : Place k F) (t : Fin n → F) (ht : ∀ i, t i ≠ 0) (S : Finset (Fin n)) :
    w.ord (∏ i ∈ S, t i) = ∑ i ∈ S, w.ord (t i) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,
      w.ord_mul (ht a) (Finset.prod_ne_zero_iff.mpr fun i _ => ht i),ih]

variable [Finite k]

theorem cap_lower (b : ℤ) (hb : ∀ E : Divisor k F, Divisor.degree E - (ell E : ℤ) ≤ b)
    (A : Place k F → Matrix (Fin n) (Fin n) F)
    (hA : {v | A v ≠ 1}.Finite) (hinv : ∀ v, (A v).det ≠ 0)
    (P : Divisor k F) (hP : ∀ v, v.ord (A v).det = P v)
    (w : Place k F) (m : Fin n → ℤ) (hm : Cap A w m) :
    -(n : ℤ)*b - Divisor.degree P ≤ (∑ i, (m i + 1)) * (w.deg : ℤ) := by
  choose t ht ht' using fun i => order_value w (m i + 1)
  let B v := if v = w then A v * Matrix.diagonal t else A v
  have hw : B w = A w * Matrix.diagonal t := ite_eq_left rfl
  have ho (v) (hv : v ≠ w) : B v = A v := ite_eq_right hv
  have hfin : {v | B v ≠ 1}.Finite := by
    apply (hA.insert w).subset
    intro v hv
    by_cases h : v = w
    · exact Or.inl h
    exact Or.inr (fun h' => hv ((ho v h).trans h'))
  have hn : (∏ i, t i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ht i
  have hne (v) : (B v).det ≠ 0 := by
    by_cases h : v = w
    · rw [h,hw,Matrix.det_mul,Matrix.det_diagonal]
      exact mul_ne_zero (hinv w) hn
    rw [ho v h]
    exact hinv v
  let D := P + Finsupp.single w (∑ i, (m i + 1))
  have hd (v) : v.ord (B v).det = D v := by
    unfold D
    rw [Finsupp.add_apply]
    by_cases h : v = w
    · rw [h,Finsupp.single_eq_same,hw,Matrix.det_mul,Matrix.det_diagonal,
        w.ord_mul (hinv _) hn,hP,ord_prod w t ht]
      simp only [ht']
    rw [Finsupp.single_eq_of_ne h,ho v h,hP,add_zero]
  by_contra! h
  have hlt : Divisor.degree D < -(n : ℤ)*b := by
    unfold D
    rw [map_add,Divisor.degree_single]
    omega
  obtain ⟨y,hy,hz⟩ := rational_vector b hb B hfin hne D hd hlt
  choose q hq using hz
  let p (v : Place k F) (i : Fin n) : F := q v i
  let z (v : Place k F) (i : Fin n) := if v = w then t i * p v i else p v i
  have he (v) : (A v).mulVec (z v) = y := by
    by_cases hv : v = w
    · subst v
      have hu : z w = (Matrix.diagonal t).mulVec (p w) := by
        funext i
        rw [Matrix.mulVec_diagonal]
        exact ite_eq_left rfl
      rw [hu,Matrix.mulVec_mulVec,← hw]
      exact hq w
    rw [show z v = p v from funext fun _ => ite_eq_right hv,← ho v hv]
    exact hq v
  have hnz : z w ≠ 0 := by
    intro he'
    apply hy
    rw [← he w,he',Matrix.mulVec_zero]
  obtain ⟨i,hi⟩ := leading_exists w hnz
  have hle := hm i _ ⟨y,z,hy,he,fun v hv j => by
    rw [show z v j = p v j from ite_eq_right hv]; exact (q v j).property,hi⟩
  have htw : z w i = t i * p w i := ite_eq_left rfl
  have hpi : p w i ≠ 0 := (mul_ne_zero_iff.mp (htw ▸ hi.1)).2
  rw [htw,w.ord_mul (ht i) hpi,ht'] at hle
  have hnon : 0 ≤ w.ord (p w i) := w.ord_nonneg_of_mem (q w i).property
  omega

theorem tight_cap (b : ℤ) (hb : ∀ E : Divisor k F, Divisor.degree E - (ell E : ℤ) ≤ b)
    (A : Place k F → Matrix (Fin n) (Fin n) F)
    (hA : {v | A v ≠ 1}.Finite) (hinv : ∀ v, (A v).det ≠ 0)
    (P : Divisor k F) (hP : ∀ v, v.ord (A v).det = P v)
    (w : Place k F) :
    ∃ m : Fin n → ℤ, Cap A w m ∧ ∀ i, Reach A w i (m i) := by
  let score (m : Fin n → ℤ) := (∑ i, (m i + 1)) * (w.deg : ℤ)
  let good (d : ℤ) := ∃ m, Cap A w m ∧ score m = d
  have hbound : ∃ B, ∀ d, good d → B ≤ d := by
    refine ⟨-(n : ℤ)*b - Divisor.degree P,?_⟩
    rintro _ ⟨m,hm,rfl⟩
    exact cap_lower b hb A hA hinv P hP w m hm
  obtain ⟨l,hl⟩ := cap_exists A hA w
  obtain ⟨_,⟨m,hm,rfl⟩,hmin⟩ := Int.exists_least_of_bdd hbound ⟨_,l,hl,rfl⟩
  refine ⟨m,hm,fun i => ?_⟩
  by_contra hn
  let p (j : Fin n) := m j - if j = i then 1 else 0
  have hp : Cap A w p := by
    intro j t ht
    have he := hm j t ht
    unfold p
    split
    · rename_i h
      subst j
      have hne : t ≠ m i := fun e => hn (e ▸ ht)
      omega
    · omega
  have hd : score p = score m - w.deg := by
    have he (j : Fin n) : p j + 1 = m j + 1 - (if j = i then 1 else 0) := by
      unfold p
      ring
    unfold score
    simp only [he,Finset.sum_sub_distrib]
    simp [sub_mul]
  have hle := hmin _ ⟨p,hp,hd⟩
  have := Scalar.deg_pos w
  omega

omit [IsCurveOver k F] [Finite k] in
theorem pivot (w : Place k F) (Z : Matrix (Fin n) (Fin n) F) (m : Fin n → ℤ)
    (h : ∀ j, Leading w (fun i => Z i j) j (m j)) :
    ∃ t : Fin n → F, (∀ i, t i ≠ 0) ∧ (∀ i, w.ord (t i) = -m i) ∧
      Integral w (Z * Matrix.diagonal t) ∧ (Z * Matrix.diagonal t).det ≠ 0 := by
  let t (j : Fin n) := (Z j j)⁻¹
  have ht (j) : t j ≠ 0 := inv_ne_zero (h j).1
  have ho (j) : w.ord (t j) = -m j := by
    unfold t
    rw [w.ord_inv,(h j).2.1]
  have hint (i j) : Z i j * t j ∈ w.toValuationSubring := by
    have hh : Z i j = 0 ∨ m j ≤ w.ord (Z i j) := (h j).2.2.1 i
    rcases hh with hz|hl
    · rw [hz,zero_mul]; exact zero_mem _
    by_cases hn : Z i j = 0
    · rw [hn,zero_mul]; exact zero_mem _
    apply w.mem_toValuationSubring_of_ord_nonneg
    rw [w.ord_mul hn (ht j),ho]
    omega
  let V : Matrix (Fin n) (Fin n) w.toValuationSubring :=
    Matrix.of fun i j => ⟨_,hint i j⟩
  let r := IsLocalRing.residue w.toValuationSubring
  have hl : (r.mapMatrix V).IsLowerTriangular := by
    intro i j hij
    apply (IsLocalRing.residue_eq_zero_iff _).mpr
    apply (w.mk_mem_maximalIdeal_iff_eq_zero_or_ord_pos (hint i j)).mpr
    by_cases hn : Z i j = 0
    · exact Or.inl (by rw [hn,zero_mul])
    right
    rw [w.ord_mul hn (ht j),ho]
    have hs : m j < w.ord (Z i j) := ((h j).2.2.2 i hij).resolve_left hn
    omega
  have hd (j) : r.mapMatrix V j j = 1 := by
    change r (V j j) = 1
    rw [show V j j = 1 from Subtype.ext (mul_inv_cancel₀ (h j).1),map_one]
  have hv : V.det ≠ 0 := by
    intro he
    apply zero_ne_one (α := w.ResidueField)
    rw [← map_zero r,← he,RingHom.map_det,Matrix.det_of_isLowerTriangular _ hl]
    exact Finset.prod_eq_one (fun i _ => hd i)
  have he : w.toValuationSubring.subtype.mapMatrix V = Z * Matrix.diagonal t :=
    Matrix.ext fun i j => (Matrix.mul_diagonal t Z i j).symm
  refine ⟨t,ht,ho,fun i j => ?_,?_⟩
  · rw [Matrix.mul_diagonal]
    exact hint i j
  · rw [← he,← RingHom.map_det]
    exact fun hz => hv (Subtype.ext hz)

theorem frame (b : ℤ) (hb : ∀ E : Divisor k F, Divisor.degree E - (ell E : ℤ) ≤ b)
    (A : Place k F → Matrix (Fin n) (Fin n) F)
    (hA : {v | A v ≠ 1}.Finite) (hinv : ∀ v, (A v).det ≠ 0)
    (P : Divisor k F) (hP : ∀ v, v.ord (A v).det = P v)
    (w : Place k F) :
    ∃ (T : Matrix (Fin n) (Fin n) F) (t : Fin n → F)
      (Z : Place k F → Matrix (Fin n) (Fin n) F) (D : Divisor k F),
    T.det ≠ 0 ∧ (∀ i, t i ≠ 0) ∧
    (∀ v, A v * Z v = if v = w then T * Matrix.diagonal t else T) ∧
    (∀ v, Integral v (Z v)) ∧ (∀ v, (Z v).det ≠ 0) ∧
    (∀ v, v.ord (Z v).det = D v) ∧ Divisor.degree D ≤ n * (b + (w.deg : ℤ)) := by
  obtain ⟨m,hm,hr⟩ := tight_cap b hb A hA hinv P hP w
  choose y z _ he ho hl using hr
  let T := Matrix.of fun i j => y j i
  let X (v : Place k F) := Matrix.of fun i j => z j v i
  have hx (v) : A v * X v = T := Matrix.ext fun i j => congrFun (he j v) i
  obtain ⟨t,ht,ht',hi,hn⟩ := pivot w (X w) m hl
  let Z (v : Place k F) := if v = w then X v * Matrix.diagonal t else X v
  have hw : Z w = X w * Matrix.diagonal t := ite_eq_left rfl
  have heq (v) : A v * Z v = if v = w then T * Matrix.diagonal t else T := by
    unfold Z
    split
    · rw [← Matrix.mul_assoc,hx]
    exact hx v
  have hT : T.det ≠ 0 := by
    have hn' : (T * Matrix.diagonal t).det ≠ 0 := by
      rw [← hx w,Matrix.mul_assoc,Matrix.det_mul]
      exact mul_ne_zero (hinv w) hn
    rw [Matrix.det_mul] at hn'
    exact (mul_ne_zero_iff.mp hn').1
  have hz (v) : (Z v).det ≠ 0 := by
    by_cases h : v = w
    · rw [h,hw]; exact hn
    have he' : (A v * Z v).det ≠ 0 := by rw [heq,ite_eq_right h]; exact hT
    rw [Matrix.det_mul] at he'
    exact (mul_ne_zero_iff.mp he').2
  obtain ⟨Q,hQ,hq⟩ := HasPrincipalDivisors.exists_divisor (K := k) _ hT
  let D := Q - P + Finsupp.single w (∑ i, -m i)
  refine ⟨T,t,Z,D,hT,ht,heq,?_,hz,?_,?_⟩
  · intro v
    by_cases h : v = w
    · rw [h,hw]; exact hi
    rw [show Z v = X v from ite_eq_right h]
    exact fun i j => ho j v h i
  · intro v
    have hdet := congrArg (fun B : Matrix (Fin n) (Fin n) F => B.det) (heq v)
    have hd := congrArg v.ord hdet
    simp only [Matrix.det_mul,v.ord_mul (hinv v) (hz v),hP] at hd
    unfold D
    rw [Finsupp.add_apply,Finsupp.sub_apply,hQ]
    by_cases h : v = w
    · subst v
      have hne : (∏ i, t i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ht i
      rw [ite_eq_left rfl,Matrix.det_mul,Matrix.det_diagonal,w.ord_mul hT hne,ord_prod w t ht] at hd
      simp only [ht'] at hd
      rw [Finsupp.single_eq_same]
      omega
    rw [ite_eq_right h] at hd
    rw [Finsupp.single_eq_of_ne h]
    omega
  · have hs := cap_lower b hb A hA hinv P hP w m hm
    unfold D
    rw [map_add,map_sub,hq,Divisor.degree_single,Finset.sum_neg_distrib]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one] at hs
    linarith

end GRSingle.Lattice.Successive
end

end GRSuccessive

section GRLocal

/-! Replacement of a completed matrix lattice by an equal rational lattice. -/
namespace GRSingle.Approx
open ResearchSupport.Defs.Ramanujan
open Filter Topology
open scoped Classical
noncomputable section
variable {F K : Type} [Field F] [Field K] {n : ℕ}

def MatInt (O : ValuationSubring K) (A : Matrix (Fin n) (Fin n) K) : Prop :=
  ∀ i j, A i j ∈ O

def LatticeEq (O : ValuationSubring K) (A B : Matrix (Fin n) (Fin n) K) : Prop :=
  A.det ≠ 0 ∧ B.det ≠ 0 ∧ MatInt O (A⁻¹ * B) ∧ MatInt O (A⁻¹ * B)⁻¹

section
variable [TopologicalSpace K] [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K]

omit [IsTopologicalRing K] [ContinuousInv₀ K] [T1Space K] in
theorem open_integral (O : ValuationSubring K) (hO : IsOpen (O : Set K)) :
    IsOpen {X : Matrix (Fin n) (Fin n) K | MatInt O X} := by
  unfold MatInt
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    hO.preimage (continuous_id.matrix_elem i j)

theorem nearby (O : ValuationSubring K) (hO : IsOpen (O : Set K))
    (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    {B | LatticeEq O A B} ∈ 𝓝 A := by
  let f (B : Matrix (Fin n) (Fin n) K) := A⁻¹ * B
  have hf : Continuous f := continuous_const.mul continuous_id
  have h1 : f A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hi : ContinuousAt (fun B => (f B)⁻¹) A := by
    apply (continuousAt_matrix_inv (f A) _).comp hf.continuousAt
    rw [show (Ring.inverse : K → K) = Inv.inv from funext Ring.inverse_eq_inv]
    apply continuousAt_inv₀
    rw [h1,Matrix.det_one]
    exact one_ne_zero
  let S := {X : Matrix (Fin n) (Fin n) K | MatInt O X}
  have ho : IsOpen S := open_integral O hO
  have hI : (1 : Matrix (Fin n) (Fin n) K) ∈ S := by
    intro i j
    rw [Matrix.one_apply]
    split <;> simp
  have hfi : f A ∈ S := h1.symm ▸ hI
  have hff : (f A)⁻¹ ∈ S := by rw [h1,inv_one]; exact hI
  have hd : ∀ᶠ B in 𝓝 A, B.det ≠ 0 :=
    continuous_id.matrix_det.continuousAt.eventually_ne hA
  filter_upwards [hd,hf.continuousAt (ho.mem_nhds hfi),hi (ho.mem_nhds hff)] with B hB h1 h2
  exact ⟨hA,hB,h1,h2⟩

theorem replace (O : ValuationSubring K) (hO : IsOpen (O : Set K))
    (φ : F →+* K) (hφ : DenseRange φ) (A : Matrix (Fin n) (Fin n) K) (hA : A.det ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) F, B.det ≠ 0 ∧ LatticeEq O A (B.map φ) := by
  have hd : DenseRange (fun B : Matrix (Fin n) (Fin n) F => B.map φ) :=
    DenseRange.piMap fun _ => DenseRange.piMap fun _ => hφ
  obtain ⟨B,hB⟩ := hd.mem_nhds (nearby O hO A hA)
  refine ⟨B,?_,hB⟩
  intro hz
  apply hB.2.1
  rw [← RingHom.mapMatrix_apply,← RingHom.map_det,hz,map_zero]

end

theorem dense (v : Place F) : DenseRange (Order.emb v) :=
  UniformSpace.Completion.denseRange_coe.comp
    (WithVal.equiv v.val.valuation).symm.surjective.denseRange
    (UniformSpace.Completion.continuous_coe _)

theorem rational_local (v : Place F) (A : Matrix (Fin n) (Fin n) (LocalField v))
    (hA : A.det ≠ 0) :
    ∃ B : Matrix (Fin n) (Fin n) F, B.det ≠ 0 ∧
      LatticeEq (Order.value v).valuationSubring A (B.map (Order.emb v)) :=
  replace _ (Valued.isOpen_valuationSubring _) _ (dense v) A hA

theorem det_integral (O : ValuationSubring K) (A : Matrix (Fin n) (Fin n) K)
    (hA : MatInt O A) : A.det ∈ O := by
  let B : Matrix (Fin n) (Fin n) O := Matrix.of fun i j => ⟨_,hA i j⟩
  have he : O.subtype.mapMatrix B = A := rfl
  rw [← he,← RingHom.map_det]
  exact B.det.property

theorem identity_lattice (O : ValuationSubring K) (A : Matrix (Fin n) (Fin n) K)
    (hA : A.det ≠ 0) (ha : MatInt O A) (hb : MatInt O A⁻¹) :
    LatticeEq O A 1 := by
  refine ⟨hA,by rw [Matrix.det_one]; exact one_ne_zero,?_,?_⟩
  · rw [mul_one]; exact hb
  rw [mul_one,Matrix.nonsing_inv_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]
  exact ha

theorem rational_places
    (A : ∀ v : Place F, Matrix (Fin n) (Fin n) (LocalField v))
    (hA : ∀ v, (A v).det ≠ 0)
    (ha : ∀ᶠ v in cofinite, MatInt (Order.value v).valuationSubring (A v) ∧
      MatInt (Order.value v).valuationSubring (A v)⁻¹) :
    ∃ B : Place F → Matrix (Fin n) (Fin n) F,
      {v | B v ≠ 1}.Finite ∧ (∀ v, (B v).det ≠ 0) ∧
      (∀ v, LatticeEq (Order.value v).valuationSubring (A v) ((B v).map (Order.emb v))) := by
  let good (v : Place F) := MatInt (Order.value v).valuationSubring (A v) ∧
    MatInt (Order.value v).valuationSubring (A v)⁻¹
  choose C hc he using fun v => rational_local v (A v) (hA v)
  let B (v : Place F) := if good v then 1 else C v
  refine ⟨B,?_,fun v => ?_,fun v => ?_⟩
  · apply (eventually_cofinite.mp ha).subset
    exact fun v hv h => hv (ite_eq_left h)
  · unfold B
    split
    · rw [Matrix.det_one]; exact one_ne_zero
    exact hc v
  unfold B
  split
  · rename_i h
    rw [Matrix.map_one _ (map_zero _) (map_one _)]
    exact identity_lattice _ _ (hA v) h.1 h.2
  exact he v

theorem same_degree (v : Place F) (k : Type) [Field k] [Finite k] [Algebra k F]
    (A : Matrix (Fin n) (Fin n) (LocalField v)) (B : Matrix (Fin n) (Fin n) F)
    (ha : A.det ≠ 0) (hb : B.det ≠ 0)
    (h : LatticeEq (Order.value v).valuationSubring A (B.map (Order.emb v))) :
    (Order.order v k (Units.mk0 A.det ha)).toAdd = (Order.curve v k).ord B.det := by
  let Z := A⁻¹ * B.map (Order.emb v)
  let x := Units.mk0 A.det ha
  let y := Units.map (Order.emb v).toMonoidHom (Units.mk0 B.det hb)
  have hd : (x⁻¹*y).val = Z.det := by
    unfold Z
    rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv,
      ← RingHom.mapMatrix_apply,← RingHom.map_det]
    rw [Units.val_mul,Units.val_inv_eq_inv_val]
    rfl
  have h₁ : 0 ≤ (Order.order v k (x⁻¹*y)).toAdd := by
    rw [Order.order_integral,hd]
    exact det_integral _ _ h.2.2.1
  have h₂ : 0 ≤ (Order.order v k ((x⁻¹*y)⁻¹)).toAdd := by
    rw [Order.order_integral,Units.val_inv_eq_inv_val,hd,← Ring.inverse_eq_inv,← Matrix.det_nonsing_inv]
    exact det_integral _ _ h.2.2.2
  simp only [map_inv,map_mul,toAdd_inv,toAdd_mul] at h₁ h₂
  change (Order.order v k x).toAdd = _
  rw [show (Order.curve v k).ord B.det = (Order.order v k y).toAdd from
    (Order.order_emb v k (Units.mk0 B.det hb)).symm]
  omega

end
end GRSingle.Approx

/-! A closed monomial one-parameter family is either unrestricted or finite
over every extension field. No classification of algebraic groups is needed. -/
namespace GRSingle.Laurent
open Polynomial
open scoped Classical
noncomputable section
variable {F σ K : Type} [Field F] [Field K]

def coord (e : σ → Option ℤ) (x : Kˣ) (i : σ) : K :=
  match e i with
  | none => 0
  | some n => (x : K)^n

theorem clear (e : σ → Option ℤ) (p : MvPolynomial σ F) :
    ∃ (m : ℕ) (P : F[X]), ∀ (K : Type) [Field K] (φ : F →+* K) (x : Kˣ),
      (x : K)^m * MvPolynomial.eval₂ φ (coord e x) p = P.eval₂ φ (x : K) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    exact ⟨0,C a,fun _ _ _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨m,P,hP⟩ := hp
    obtain ⟨n,Q,hQ⟩ := hq
    refine ⟨m+n,X^n * P + X^m * Q,fun L _ φ x => ?_⟩
    rw [MvPolynomial.eval₂_add,eval₂_add,eval₂_mul,eval₂_mul,eval₂_pow,eval₂_pow,
      eval₂_X,← hP,← hQ,pow_add]
    ring
  | mul_X p i hp =>
    obtain ⟨m,P,hP⟩ := hp
    cases he : e i with
    | none =>
      refine ⟨0,0,fun L _ φ x => ?_⟩
      simp [coord,he]
    | some n =>
      refine ⟨m+(-n).toNat,P*X^n.toNat,fun L _ φ x => ?_⟩
      rw [MvPolynomial.eval₂_mul,MvPolynomial.eval₂_X,eval₂_mul,eval₂_pow,
        eval₂_X,← hP,pow_add]
      have hx : coord e x i = (x : L)^n := by simp [coord,he]
      have hz : (x : L)^(-n).toNat * (x : L)^n = (x : L)^n.toNat := by
        rw [← zpow_natCast,← zpow_add₀ x.ne_zero,← zpow_natCast]
        congr 1
        omega
      rw [hx,← hz]
      ring

theorem finite_zeros (e : σ → Option ℤ) (p : MvPolynomial σ F)
    (a : Fˣ) (ha : MvPolynomial.eval₂ (RingHom.id F) (coord e a) p ≠ 0)
    (φ : F →+* K) :
    {x : Kˣ | MvPolynomial.eval₂ φ (coord e x) p = 0}.Finite := by
  obtain ⟨m,P,hP⟩ := clear e p
  have hn : P ≠ 0 := by
    intro hz
    have h := hP F (RingHom.id F) a
    rw [hz,eval₂_zero] at h
    exact (mul_ne_zero (pow_ne_zero m a.ne_zero) ha) h
  have hmap : P.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).mpr hn
  apply ((Polynomial.finite_setOfPred_isRoot hmap).preimage Units.val_injective.injOn).subset
  intro x hx
  change (P.map φ).eval (x : K) = 0
  rw [eval_map,← hP]
  exact mul_eq_zero_of_right _ hx

theorem finite_family (e : σ → Option ℤ) (S : Set (MvPolynomial σ F))
    (h : ¬∀ a : Fˣ, ∀ p ∈ S, MvPolynomial.eval₂ (RingHom.id F) (coord e a) p = 0)
    (φ : F →+* K) :
    {x : Kˣ | ∀ p ∈ S, MvPolynomial.eval₂ φ (coord e x) p = 0}.Finite := by
  push Not at h
  obtain ⟨a,p,hp,ha⟩ := h
  exact (finite_zeros e p a ha φ).subset fun x hx => hx p hp

end
end GRSingle.Laurent

/-! Compact reduction of a central subgroup detected by one degree.
Rational lifts may realize a fixed multiple of the normalized orders. -/
namespace GRSingle.Scalar
open AlgebraicCurve
open scoped Pointwise Classical
noncomputable section
variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem degree_finsum (D : Divisor k F) :
    Divisor.degree D = ∑ᶠ v, (v.deg : ℤ) * D v := by
  let f (v : Place k F) := (v.deg : ℤ) * D v
  have hs : Function.support f ⊆ (D.support : Set _) := by
    intro v h
    exact Finsupp.mem_support_iff.mpr fun hz => h (by unfold f; rw [hz,mul_zero])
  rw [degree_full,finsum_eq_sum_of_support_subset _ hs]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem divided_divisor (n : ℤ) (hn : n ≠ 0) (f : Place k F → ℤ)
    (hs : (Function.support f).Finite) (hd : ∀ v, n ∣ f v)
    (hf : (∑ᶠ v : Place k F, (v.deg : ℤ) * f v) = 0) :
    ∃ D : Divisor.degZero (K := k) (F := F), ∀ v, f v = n * D.val v := by
  choose g hg using hd
  have hsub : (Function.support g).Finite :=
    hs.subset (fun v hv hz => hv (mul_eq_zero.mp ((hg v).symm.trans hz) |>.resolve_left hn))
  let D : Divisor k F := Finsupp.ofSupportFinite g hsub
  have he : Divisor.degree (n • D) = 0 := by
    rw [degree_finsum]
    refine Eq.trans (finsum_congr ?_) hf
    intro v
    rw [Finsupp.smul_apply,zsmul_eq_mul,hg]
    rfl
  rw [map_zsmul,zsmul_eq_mul] at he
  exact ⟨⟨D,(mul_eq_zero.mp he).resolve_left hn⟩,hg⟩

variable {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]

theorem compact_by_classes {X B : Type} [Finite B] (Γ U : Subgroup A)
    (hU : IsCompact (U : Set A)) (a : X → A) (q : X → B)
    (h : ∀ x y, q y = q x → ∃ γ ∈ Γ, γ⁻¹ * (a x * (a y)⁻¹) ∈ U) :
    ∃ C : Set A, IsCompact C ∧ ∀ x, ∃ γ ∈ Γ, ∃ c ∈ C, a x = γ*c := by
  let Y := Set.range q
  choose r hr using fun y : Y => y.property
  let S := Set.range (fun y : Y => a (r y))
  have hs : S.Finite := Set.finite_range _
  refine ⟨(U : Set A) * S,hU.mul hs.isCompact,fun x => ?_⟩
  let y : Y := ⟨q x,x,rfl⟩
  obtain ⟨γ,hγ,hg⟩ := h x (r y) (hr y)
  refine ⟨γ,hγ,_,Set.mul_mem_mul hg (show a (r y) ∈ S from ⟨y,rfl⟩),?_⟩
  group

variable [Finite k] [IsCurveOver k F]

theorem cover_by_orders (hg : StichtenothGenusExists k F) (Γ U H : Subgroup A)
    (hU : IsCompact (U : Set A)) (d : Place k F → A →* Multiplicative ℤ)
    (n : ℤ) (hn : n ≠ 0)
    (hs : ∀ z ∈ H, (Function.support (fun v => (d v z).toAdd)).Finite)
    (hd : ∀ z ∈ H, ∀ v, n ∣ (d v z).toAdd)
    (hz : ∀ z ∈ H, (∀ v, (d v z).toAdd = 0) → z ∈ U)
    (hΓ : ∀ a : F, a ≠ 0 → ∃ γ ∈ Γ, γ ∈ H ∧ ∀ v, (d v γ).toAdd = n * v.ord a) :
    ∃ C : Set A, IsCompact C ∧ ∀ z ∈ H,
      (∑ᶠ v : Place k F, (v.deg : ℤ) * (d v z).toAdd) = 0 →
      ∃ γ ∈ Γ, ∃ c ∈ C, z = γ*c := by
  let X := {z : A | z ∈ H ∧ (∑ᶠ v : Place k F, (v.deg : ℤ) * (d v z).toAdd) = 0}
  let : Finite (Pic0 k F) := finite_pic_zero hg
  choose D hD using fun z : X => divided_divisor n hn _ (hs z.val z.property.1)
    (hd z.val z.property.1) z.property.2
  let q (z : X) := Pic0.mk (D z)
  have hcl (x y : X) (he : q y = q x) :
      ∃ γ ∈ Γ, γ⁻¹ * (x.val * y.val⁻¹) ∈ U := by
    unfold q Pic0.mk at he
    obtain ⟨a,ha,hp⟩ := QuotientAddGroup.eq.mp he
    obtain ⟨γ,hγ,hH,heq⟩ := hΓ a ha
    refine ⟨γ,hγ,hz _ (H.mul_mem (H.inv_mem hH) (H.mul_mem x.property.1
      (H.inv_mem y.property.1))) (fun v => ?_)⟩
    have hv : -(D y).val v + (D x).val v = v.ord a := hp v
    simp only [map_mul,map_inv,toAdd_mul,toAdd_inv,heq,hD]
    rw [← hv]
    ring
  obtain ⟨C,hC,h⟩ := compact_by_classes Γ U hU (fun z : X => z.val) q hcl
  exact ⟨C,hC,fun z hz hdeg => h ⟨z,hz,hdeg⟩⟩

end
end GRSingle.Scalar

namespace GRSingle.Monomial
open Matrix
noncomputable section
variable {K : Type} [Field K]

def slots (n : ℕ) (s : Bool × Fin n × Fin n) : Option ℤ :=
  if s.2.1 = s.2.2 then some (if s.1 then 1 else -1) else none

def coordinates {n : ℕ} (g : GeneralLinearGroup (Fin n) K) (i : Bool × Fin n × Fin n) : K :=
  if i.1 then g.val i.2.1 i.2.2 else (g⁻¹).val i.2.1 i.2.2

theorem scalar_coord (n : ℕ) (a : Kˣ) :
    coordinates (GeneralLinearGroup.scalar (Fin n) a) = Laurent.coord (slots n) a := by
  funext s
  rcases s with ⟨b,i,j⟩
  cases b <;> by_cases h : i = j <;>
    simp [coordinates,Laurent.coord,slots,h,← map_inv,Matrix.scalar_apply]

theorem integral_scalar (n : ℕ) (a : Kˣ) (O : ValuationSubring K) (ha : a.val ∈ O) :
    ∀ i j, (GeneralLinearGroup.scalar (Fin n) a).val i j ∈ O := by
  intro i j
  change Matrix.scalar (Fin n) (a : K) i j ∈ O
  rw [Matrix.scalar_apply,Matrix.diagonal_apply]
  split
  · exact ha
  exact zero_mem _

theorem scalar_one (x : GeneralLinearGroup (Fin 1) K) :
    ∃ a : Kˣ, GeneralLinearGroup.scalar (Fin 1) a = x := by
  change x ∈ (GeneralLinearGroup.scalar (Fin 1)).range
  rw [← GeneralLinearGroup.center_eq_range_scalar,Subgroup.mem_center_iff]
  intro g
  apply Units.ext
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  subst j
  simp only [Units.val_mul,Matrix.mul_apply,Fintype.sum_unique]
  rw [Subsingleton.elim i (default : Fin 1),mul_comm]

theorem degree_scalar (n : ℕ) (a : Kˣ) (o : Kˣ →* Multiplicative ℤ) :
    (o (GeneralLinearGroup.det (GeneralLinearGroup.scalar (Fin n) a))).toAdd =
      (n : ℤ) * (o a).toAdd := by
  rw [GeneralLinearGroup.det_scalar,Fintype.card_fin,map_pow,toAdd_pow,
    nsmul_eq_mul]

end
end GRSingle.Monomial

end GRLocal
