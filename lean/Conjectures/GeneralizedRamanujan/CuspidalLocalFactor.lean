import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi

/-!
EDGE IV 04-temperedness, C3, local factors at arbitrary places (manuscript line 325).
The orbit sums below are finite by smoothness. No completion of the
representation space, local splitting, or assumption of unramifiedness is used.
-/

noncomputable section
open Filter
open scoped RestrictedProduct
namespace ResearchSupport.Defs.Ramanujan.C3.LocalExtraction
open GroupModel

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

section Algebra
variable {A : Type} [Group A] (ρ : A →* Module.End ℂ V)

theorem act (a b : A) (x : V) : ρ (a*b) x = ρ a (ρ b x) := by
  rw [map_mul]
  rfl

def stable (S : Submodule ℂ V) := ∀ a x, x ∈ S → ρ a x ∈ S

def cyclic (x : V) := Submodule.span ℂ (Set.range (fun a => ρ a x))

theorem self_cyclic (x : V) : x ∈ cyclic ρ x :=
  Submodule.subset_span ⟨1, by simp⟩

theorem stable_cyclic (x : V) : stable ρ (cyclic ρ x) := by
  intro a
  change cyclic ρ x ≤ (cyclic ρ x).comap (ρ a)
  apply Submodule.span_le.mpr
  rintro _ ⟨b,rfl⟩
  change ρ a (ρ b x) ∈ cyclic ρ x
  exact Submodule.subset_span ⟨a*b, act ρ a b x⟩

theorem cyclic_le {S : Submodule ℂ V} (hS : stable ρ S) {x : V} (hx : x ∈ S) :
    cyclic ρ x ≤ S := by
  apply Submodule.span_le.mpr
  rintro _ ⟨a,rfl⟩
  exact hS a x hx

def stab (x : V) : Subgroup A where
  carrier := {g | ρ g x = x}
  one_mem' := by change ρ 1 x = x; simp
  mul_mem' := by
    intro g h hg hh
    change ρ (g*h) x = x
    change ρ h x = x at hh
    rw [act, hh]
    exact hg
  inv_mem' := by
    intro g hg
    change ρ g x = x at hg
    change ρ g⁻¹ x = x
    calc
      _ = ρ g⁻¹ (ρ g x) := by rw [hg]
      _ = x := by rw [← act, inv_mul_cancel]; simp

/-- An invariant subspace of a cyclic unitary representation has a nonzero
coefficient against the cyclic generator unless it vanishes. -/
theorem sees_generator (hu : IsUnitaryAction ρ) {x : V} {S : Submodule ℂ V}
    (hS : stable ρ S) (hle : S ≤ cyclic ρ x) (hne : S ≠ ⊥) :
    ∃ y ∈ S, inner ℂ x y ≠ 0 := by
  by_contra! h
  apply hne
  apply eq_bot_iff.mpr
  intro y hy
  have hh : ∀ z ∈ cyclic ρ x, inner ℂ z y = 0 := by
    intro z hz
    unfold cyclic at hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a,rfl⟩ := hz
      rw [← hu a⁻¹, ← act, inv_mul_cancel, map_one]
      exact h _ (hS a⁻¹ y hy)
    | zero => exact inner_zero_left _
    | add u v _ _ hu' hv' => rw [inner_add_left,hu',hv',add_zero]
    | smul c z _ hz' => rw [inner_smul_left,hz',mul_zero]
  rw [Submodule.mem_bot]
  exact inner_self_eq_zero.mp (hh y (hle hy))

variable [TopologicalSpace A] [IsTopologicalGroup A]

theorem finite_orbit (hs : ∀ y, SmoothVector ρ y)
    (K : Subgroup A) (hc : IsCompact (K : Set A)) (y : V) :
    (Set.range (fun k : K => ρ k.val y)).Finite := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  apply IsLocallyConstant.range_finite
  apply IsLocallyConstant.iff_isOpen_fiber_apply.mpr
  intro a
  have c : Continuous (fun k : K => a.val⁻¹ * k.val) :=
    continuous_const.mul continuous_subtype_val
  have e : (fun k : K => ρ k.val y) ⁻¹' {ρ a.val y} =
      (fun k : K => a.val⁻¹ * k.val) ⁻¹' {g | ρ g y = y} := by
    ext k
    change ρ k.val y = ρ a.val y ↔ ρ (a.val⁻¹ * k.val) y = y
    rw [act]
    constructor
    · intro h
      rw [h, ← act, inv_mul_cancel]; simp
    · intro h
      calc
        _ = ρ a.val (ρ a.val⁻¹ (ρ k.val y)) := by rw [← act, mul_inv_cancel]; simp
        _ = _ := by rw [h]
  rw [e]
  exact IsOpen.preimage c (hs y)

theorem fixed_nonzero (hs : ∀ y, SmoothVector ρ y) (hu : IsUnitaryAction ρ)
    (K : Subgroup A) (hc : IsCompact (K : Set A))
    {x : V} (hx : x ∈ fixedSpace ρ K) {S : Submodule ℂ V}
    (hS : stable ρ S) (hle : S ≤ cyclic ρ x) (hne : S ≠ ⊥) :
    ∃ z ∈ S, z ∈ fixedSpace ρ K ∧ z ≠ 0 := by
  classical
  obtain ⟨y,hy,hxy⟩ := sees_generator ρ hu hS hle hne
  let D := (finite_orbit ρ hs K hc y).toFinset
  have hd (z : V) : z ∈ D ↔ ∃ a : K, ρ a.val y = z := Set.Finite.mem_toFinset _
  have hperm (a : A) (ha : a ∈ K) (z : V) (hz : z ∈ D) : ρ a z ∈ D := by
    obtain ⟨b,rfl⟩ := (hd z).mp hz
    exact (hd _).mpr ⟨⟨a * b.val, K.mul_mem ha b.property⟩, act ρ _ _ _⟩
  refine ⟨∑ z ∈ D, z, S.sum_mem ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨a,rfl⟩ := (hd z).mp hz
    exact hS a.val y hy
  · intro a ha
    rw [map_sum]
    refine Finset.sum_bij' (fun z _ => ρ a z) (fun z _ => ρ a⁻¹ z)
      (hperm a ha) (hperm a⁻¹ (K.inv_mem ha)) ?_ ?_ (by intros; rfl)
    · intro z _
      rw [← act, inv_mul_cancel]; simp
    · intro z _
      rw [← act, mul_inv_cancel]; simp
  · intro he
    have hdpos : 0 < D.card :=
      Finset.card_pos.mpr ⟨ρ (1 : K).val y, (hd _).mpr ⟨1,rfl⟩⟩
    have hsum : inner ℂ x (∑ z ∈ D, z) = (D.card : ℂ) * inner ℂ x y := by
      rw [inner_sum]
      calc
        _ = ∑ _z ∈ D, inner ℂ x y := by
          apply Finset.sum_congr rfl
          intro z hz
          obtain ⟨a,rfl⟩ := (hd z).mp hz
          have ht := hu a.val x y
          rw [hx a.val a.property] at ht
          exact ht
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
    rw [he, inner_zero_right] at hsum
    exact mul_ne_zero (by exact_mod_cast hdpos.ne' : (D.card : ℂ) ≠ 0) hxy hsum.symm

/-- Minimize the dimension of the K-fixed part, then pass to one cyclic vector. -/
theorem obtain_simple (hs : ∀ y, SmoothVector ρ y) (hu : IsUnitaryAction ρ)
    (Y : Submodule ℂ V) (hY : stable ρ Y)
    (K : Subgroup A) (hc : IsCompact (K : Set A))
    (hf : FiniteDimensional ℂ ↥(Y ⊓ fixedSpace ρ K : Submodule ℂ V))
    (he : ∃ x ∈ Y, x ∈ fixedSpace ρ K ∧ x ≠ 0) :
    ∃ S : Submodule ℂ V, S ≤ Y ∧ stable ρ S ∧ S ≠ ⊥ ∧
      ∀ T : Submodule ℂ V, stable ρ T → T ≤ S → T ≠ ⊥ → S ≤ T := by
  classical
  let B := fixedSpace ρ K
  let P (n : ℕ) := ∃ S : Submodule ℂ V, S ≤ Y ∧ stable ρ S ∧
    (∃ x ∈ S, x ∈ B ∧ x ≠ 0) ∧ Module.finrank ℂ ↥(S ⊓ B : Submodule ℂ V) = n
  have hex : ∃ n, P n := ⟨_,Y,le_rfl,hY,he,rfl⟩
  obtain ⟨S,hle,hst,⟨x,hx,hkx,hx0⟩,hd⟩ := Nat.find_spec hex
  have hcy := cyclic_le ρ hst hx
  refine ⟨cyclic ρ x, hcy.trans hle, stable_cyclic ρ x, ?_, ?_⟩
  · intro hbot
    have hh := self_cyclic ρ x
    rw [hbot, Submodule.mem_bot] at hh
    exact hx0 hh
  · intro T ht htc hne
    have hts := htc.trans hcy
    have hex' := fixed_nonzero ρ hs hu K hc hkx ht htc hne
    have hr : P (Module.finrank ℂ ↥(T ⊓ B : Submodule ℂ V)) :=
      ⟨T,hts.trans hle,ht,hex',rfl⟩
    let : FiniteDimensional ℂ ↥(Y ⊓ B : Submodule ℂ V) := hf
    let : FiniteDimensional ℂ ↥(S ⊓ B : Submodule ℂ V) :=
      Submodule.finiteDimensional_of_le
        (show S ⊓ B ≤ Y ⊓ B from inf_le_inf hle le_rfl)
    have ee : T ⊓ B = S ⊓ B :=
      Submodule.eq_of_le_of_finrank_le (inf_le_inf hts le_rfl)
        (hd.le.trans (Nat.find_min' hex hr))
    apply cyclic_le ρ ht
    have hm : x ∈ T ⊓ B := ee.symm ▸ (show x ∈ S ⊓ B from ⟨hx,hkx⟩)
    exact hm.1

def actOn (S : Submodule ℂ V) (hS : stable ρ S) : A →* Module.End ℂ S where
  toFun g := (ρ g).restrict (hS g)
  map_one' := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change ρ 1 x.val = x.val
    simp
  map_mul' a b := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact act ρ a b x.val

theorem restriction (hs : ∀ y, SmoothVector ρ y) (hu : IsUnitaryAction ρ)
    (hz : HasUnitaryCenter ρ)
    (Y : Submodule ℂ V) (hY : stable ρ Y)
    (hf : ∀ K : Subgroup A, IsOpen (K : Set A) → IsCompact (K : Set A) →
      FiniteDimensional ℂ ↥(Y ⊓ fixedSpace ρ K : Submodule ℂ V))
    (K : Subgroup A) (ho : IsOpen (K : Set A)) (hc : IsCompact (K : Set A))
    (he : ∃ x ∈ Y, x ∈ fixedSpace ρ K ∧ x ≠ 0) :
    ∃ (S : Submodule ℂ V) (hS : stable ρ S),
      SmoothAdmissibleUnitary (actOn ρ S hS) ∧ S.subtype ≠ 0 := by
  obtain ⟨S, hle, hS, hne, hmin⟩ := obtain_simple ρ hs hu Y hY K hc (hf K ho hc) he
  let : Nontrivial S := Submodule.nontrivial_iff_ne_bot.mpr hne
  refine ⟨S,hS,⟨⟨inferInstance,?_⟩,?_,?_,?_,?_⟩,?_⟩
  · intro T ht
    by_cases hb : T = ⊥
    · exact Or.inl hb
    right
    let U := T.map S.subtype
    have hU : stable ρ U := by
      rintro a _ ⟨x,hx,rfl⟩
      exact ⟨actOn ρ S hS a x, ht a x hx,rfl⟩
    have hUS : U ≤ S := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    have hUn : U ≠ ⊥ := by
      intro heq
      apply hb
      apply Submodule.map_injective_of_injective S.subtype_injective
      rw [Submodule.map_bot]
      exact heq
    apply top_unique
    intro x _
    obtain ⟨y,hy,heq⟩ := hmin U hU hUS hUn x.property
    exact (Subtype.ext heq : y = x) ▸ hy
  · intro x
    have ee : {g | actOn ρ S hS g x = x} = {g | ρ g x.val = x.val} := by
      ext g
      exact Subtype.ext_iff
    unfold SmoothVector
    rw [ee]
    exact hs x.val
  · intro g x y
    exact hu g x.val y.val
  · obtain ⟨χ,hχ,hz'⟩ := hz
    exact ⟨χ,hχ, fun z x => Subtype.ext (hz' z x.val)⟩
  · intro H hHo hHc
    let : FiniteDimensional ℂ ↥(Y ⊓ fixedSpace ρ H : Submodule ℂ V) := hf H hHo hHc
    let B := fixedSpace (actOn ρ S hS) H
    let f : B →ₗ[ℂ] V := S.subtype.comp B.subtype
    have hm (x : B) : f x ∈ Y ⊓ fixedSpace ρ H :=
      ⟨hle x.val.property, fun g hg => congrArg Subtype.val (x.property g hg)⟩
    apply FiniteDimensional.of_injective (f.codRestrict (Y ⊓ fixedSpace ρ H) hm)
    intro x y h
    have hval := congrArg Subtype.val h
    apply Subtype.ext
    apply Subtype.ext
    exact hval
  · intro heq
    obtain ⟨x,hx⟩ := exists_ne (0 : S)
    exact hx (Subtype.ext (DFunLike.congr_fun heq x))

end Algebra

section Adeles

variable {ι : Type} {A : ι → Type} [∀ i, Group (A i)] [∀ i, TopologicalSpace (A i)]
  [∀ i, IsTopologicalGroup (A i)] (K : ∀ i, Subgroup (A i)) [DecidableEq ι] (v : ι)

theorem continuous_atPlace : Continuous (atPlace K v) := by
  let B (i : ι) := (K i : Set (A i))
  let T : Set ι := {v}ᶜ
  have hT : (cofinite : Filter ι) ≤ Filter.principal T := by
    rw [Filter.le_principal_iff]
    simp [T]
  let f (x : A v) : RestrictedProduct A B (Filter.principal T) :=
    ⟨fun i => RestrictedProduct.mulSingle K v x i, by
      rw [Filter.eventually_principal]
      intro i hi
      change i ≠ v at hi
      change RestrictedProduct.mulSingle K v x i ∈ K i
      rw [RestrictedProduct.mulSingle_eq_of_ne K x hi]
      exact (K i).one_mem⟩
  change Continuous (RestrictedProduct.inclusion A B hT ∘ f)
  apply (RestrictedProduct.continuous_inclusion hT).comp
  apply RestrictedProduct.continuous_rng_of_principal_iff_forall.mpr
  intro i
  change Continuous (fun x : A v => RestrictedProduct.mulSingle K v x i)
  by_cases h : i = v
  · subst i
    simp only [RestrictedProduct.mulSingle_eq_same]
    exact continuous_id
  · simp only [RestrictedProduct.mulSingle_eq_of_ne K _ h]
    exact continuous_const

def fullLevel : Subgroup (AdelicGroup K) where
  carrier := {a | ∀ i, a i ∈ K i}
  one_mem' i := (K i).one_mem
  mul_mem' ha hb i := (K i).mul_mem (ha i) (hb i)
  inv_mem' ha i := (K i).inv_mem (ha i)

omit [∀ i, IsTopologicalGroup (A i)] [DecidableEq ι] in
theorem fullLevel_compact (hc : ∀ i, IsCompact (K i : Set (A i))) :
    IsCompact (fullLevel K : Set (AdelicGroup K)) := by
  let B (i : ι) := (K i : Set (A i))
  let : ∀ i, CompactSpace (B i) := fun i => isCompact_iff_compactSpace.mp (hc i)
  have h : Continuous (RestrictedProduct.structureMap A B cofinite) :=
    RestrictedProduct.isEmbedding_structureMap.continuous
  have he := isCompact_range h
  rw [RestrictedProduct.range_structureMap] at he
  exact he

def eval (v : ι) : AdelicGroup K →* A v where
  toFun a := a v
  map_one' := rfl
  map_mul' _ _ := rfl

def centerInclusion : Subgroup.center (A v) →* Subgroup.center (AdelicGroup K) :=
  ((atPlace K v).comp (Subgroup.center (A v)).subtype).codRestrict _ (by
    intro z
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply RestrictedProduct.ext
    intro i
    change a i * RestrictedProduct.mulSingle K v z.val i =
      RestrictedProduct.mulSingle K v z.val i * a i
    by_cases h : i = v
    · subst i
      rw [RestrictedProduct.mulSingle_eq_same]
      exact Subgroup.mem_center_iff.mp z.property _
    · rw [RestrictedProduct.mulSingle_eq_of_ne K z.val h,mul_one,one_mul])

variable (π : AdelicGroup K →* Module.End ℂ V)

/-- Fix the subgroup away from v that fixes a chosen vector. -/
def away (x : V) : Subgroup (AdelicGroup K) := stab π x ⊓ (eval K v).ker

omit [∀ i, IsTopologicalGroup (A i)] in
theorem away_stable (x : V) :
    stable (π.comp (atPlace K v)) (fixedSpace π (away K v π x)) := by
  intro g y hy a ha
  have ha1 : a v = 1 := ha.2
  have comm : a * atPlace K v g = atPlace K v g * a := by
    apply RestrictedProduct.ext
    intro i
    change a i * RestrictedProduct.mulSingle K v g i =
      RestrictedProduct.mulSingle K v g i * a i
    by_cases h : i = v
    · subst i; rw [ha1,one_mul,mul_one]
    · rw [RestrictedProduct.mulSingle_eq_of_ne K g h,mul_one,one_mul]
  change π a (π (atPlace K v g) y) = π (atPlace K v g) y
  rw [← act,comm,act,hy a ha]

theorem obtainFactor (hc : ∀ i, IsCompact (K i : Set (A i)))
    (ho : ∀ i, IsOpen (K i : Set (A i))) (hπ : SmoothAdmissibleUnitary π) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W)
      (τ : A v →* Module.End ℂ W), SmoothAdmissibleUnitary τ ∧ OccursAt K v π τ := by
  classical
  let : Fact (∀ i, IsOpen (K i : Set (A i))) := ⟨ho⟩
  obtain ⟨⟨hnt,_⟩,hs,hu,⟨χ,hχ,hz⟩,hf⟩ := hπ
  let : Nontrivial V := hnt
  obtain ⟨x,hx⟩ := exists_ne (0 : V)
  let ρ := π.comp (atPlace K v)
  have hs' (y : V) : SmoothVector ρ y := IsOpen.preimage (continuous_atPlace K v) (hs y)
  have hu' : IsUnitaryAction ρ := fun g => hu (atPlace K v g)
  have hz' : HasUnitaryCenter ρ :=
    ⟨χ.comp (centerInclusion K v), fun z => hχ _, fun z => hz (centerInclusion K v z)⟩
  let Y := fixedSpace π (away K v π x)
  have hY := away_stable K v π x
  have hfin (H : Subgroup (A v)) (hH : IsOpen (H : Set (A v)))
      (_hcH : IsCompact (H : Set (A v))) :
      FiniteDimensional ℂ ↥(Y ⊓ fixedSpace ρ H : Submodule ℂ V) := by
    let U := stab π x ⊓ (H ⊓ stab ρ x).comap (eval K v)
    have ce : Continuous (eval K v) := RestrictedProduct.continuous_eval v
    have oU : IsOpen (U : Set (AdelicGroup K)) :=
      IsOpen.inter (hs x) (IsOpen.preimage ce (IsOpen.inter hH (hs' x)))
    let D := fullLevel K ⊓ U
    have oL : IsOpen (fullLevel K : Set (AdelicGroup K)) :=
      RestrictedProduct.isOpen_forall_mem (R := A) (A := fun i => (K i : Set (A i))) ho
    have oD : IsOpen (D : Set (AdelicGroup K)) := oL.inter oU
    have cD : IsCompact (D : Set (AdelicGroup K)) :=
      (fullLevel_compact K hc).inter_right (U.isClosed_of_isOpen oU)
    let : FiniteDimensional ℂ (fixedSpace π D) := hf D oD cD
    apply Submodule.finiteDimensional_of_le (S₂ := fixedSpace π D)
    intro y hy a ha
    have hv : a v ∈ H := ha.2.2.1
    have hb : atPlace K v (a v) ∈ stab π x := ha.2.2.2
    let b := a * (atPlace K v (a v))⁻¹
    have hba : b ∈ away K v π x := by
      refine ⟨(stab π x).mul_mem ha.2.1 ((stab π x).inv_mem hb), ?_⟩
      change a v * (RestrictedProduct.mulSingle K v (a v) v)⁻¹ = 1
      rw [RestrictedProduct.mulSingle_eq_same, mul_inv_cancel]
    have hyy : π (atPlace K v (a v)) y = y := hy.2 _ hv
    calc
      π a y = π (b * atPlace K v (a v)) y := by simp [b]
      _ = y := by rw [act,hyy]; exact hy.1 b hba
  let J := K v ⊓ stab ρ x
  have oJ : IsOpen (J : Set (A v)) := IsOpen.inter (ho v) (hs' x)
  have cJ : IsCompact (J : Set (A v)) :=
    (hc v).inter_right ((stab ρ x).isClosed_of_isOpen (hs' x))
  have ex : ∃ z ∈ Y, z ∈ fixedSpace ρ J ∧ z ≠ 0 :=
    ⟨x, fun _ ha => ha.1, fun _ ha => ha.2, hx⟩
  obtain ⟨S,hS,hτ,hinc⟩ := restriction ρ hs' hu' hz' Y hY hfin J oJ cJ ex
  exact ⟨S, inferInstance, inferInstance, actOn ρ S hS, hτ, S.subtype, hinc, fun _ _ => rfl⟩

end Adeles
end ResearchSupport.Defs.Ramanujan.C3.LocalExtraction
end

/- Book IV, C3. The integral subgroup in each factor is compact and open.
   First use the finite residue field on the original curve. The image of
   its valuation ring is dense in the open integral ball in the completion.
   Both coordinates of GL are then restricted to compact sets, and the
   model equations cut out a closed subgroup. -/

namespace ResearchSupport.Defs.Ramanujan.C3.GroupModel

open UniformSpace
open scoped Valued

private theorem level_completion_compact {L Γ : Type} [Field L]
    [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]
    [hd : IsDiscreteValuationRing 𝒪[L]] [hf : Finite 𝓀[L]] :
    IsCompact ((Valued.v (R := Completion L)).valuationSubring : Set (Completion L)) := by
  haveI : IsDiscreteValuationRing (Valued.v (R := L)).valuationSubring := hd
  haveI : (Valued.v (R := L)).IsRankOneDiscrete :=
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := L))).isRankOneDiscrete_iff.mpr
      (ValuationSubring.isRankOneDiscrete_valuation _)
  letI : (Valued.v (R := L)).RankOne :=
    Valuation.IsRankOneDiscrete.rankOne _ (e := 2) (by norm_num)
  have ht : TotallyBounded (Set.univ (α := 𝒪[L])) :=
    Valued.integer.totallyBounded_iff_finite_residueField.mpr hf
  let j : 𝒪[L] → Completion L := fun x => ((x : L) : Completion L)
  have hj : UniformContinuous j :=
    (Completion.uniformContinuous_coe L).comp uniformContinuous_subtype_val
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨(ht.image hj).closure.subset ?_, (Valued.isClosed_valuationSubring (Completion L)).isComplete⟩
  intro x hx
  apply mem_closure_iff.mpr
  intro U hU hxU
  obtain ⟨y, hyU, hy⟩ := Completion.denseRange_coe.exists_mem_open
    (hU.inter (Valued.isOpen_valuationSubring (Completion L))) ⟨x, hxU, hx⟩
  have hyo : y ∈ 𝒪[L] := by
    change Valued.v (y : Completion L) ≤ 1 at hy
    rw [Valued.valuedCompletion_apply] at hy
    exact hy
  exact ⟨(y : Completion L), hyU, ⟨⟨y, hyo⟩, Set.mem_univ _, rfl⟩⟩

private noncomputable def level_integer_equiv {F : Type} [Field F] (A : ValuationSubring F) :
    𝒪[WithVal A.valuation] ≃+* A where
  toFun x := ⟨WithVal.equiv A.valuation x.val, A.mem_of_valuation_le_one _ x.property⟩
  invFun x := ⟨WithVal.toVal A.valuation x.val, A.valuation_le_one x⟩
  left_inv x := Subtype.ext ((WithVal.equiv A.valuation).symm_apply_apply x.val)
  right_inv x := Subtype.ext ((WithVal.equiv A.valuation).apply_symm_apply x.val)
  map_mul' x y := Subtype.ext ((WithVal.equiv A.valuation).map_mul x.val y.val)
  map_add' x y := Subtype.ext ((WithVal.equiv A.valuation).map_add x.val y.val)

theorem compact_localIntegers (k : Type) [Field k] [Finite k] {F : Type} [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : Ramanujan.Place F) :
    IsCompact (LocalIntegers v : Set (LocalField v)) := by
  letI : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  letI : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsDiscreteValuationRing v.val := v.property
  let w := asCurvePlace k v.val
  obtain ⟨_, htr, hfd, hsep⟩ := coordinateFromLocalParameter w
  haveI := AlgebraicCurve.isCurveOver_of_transcendental htr hfd hsep
  haveI : Module.Finite k w.ResidueField := AlgebraicCurve.IsCurveOver.finite_residueField w
  haveI : Finite (IsLocalRing.ResidueField v.val) :=
    show Finite w.ResidueField from Module.finite_of_finite k
  let e := level_integer_equiv v.val
  haveI : IsDiscreteValuationRing 𝒪[WithVal v.val.valuation] :=
    IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e.symm
  haveI : Finite 𝓀[WithVal v.val.valuation] :=
    Finite.of_injective _ (IsLocalRing.ResidueField.mapEquiv e).injective
  exact level_completion_compact (L := WithVal v.val.valuation)

theorem closed_localPoints {F : Type} [Field F] {n : ℕ} (G : GroupModel F n)
    (v : Ramanujan.Place F) : IsClosed (G.localPoints v : Set (MatGroup n (LocalField v))) := by
  letI : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  have he : Continuous (fun x : MatGroup n (LocalField v) => entriesInv x) := by
    apply continuous_pi
    rintro ⟨b, i, j⟩
    cases b
    · have h : Continuous (fun x : MatGroup n (LocalField v) => (x⁻¹).val) :=
        Units.continuous_coe_inv
      exact h.matrix_elem i j
    · have h : Continuous (fun x : MatGroup n (LocalField v) => x.val) := Units.continuous_val
      exact h.matrix_elem i j
  have hset : (G.localPoints v : Set (MatGroup n (LocalField v))) =
      {x | ∀ p ∈ G.equations, MvPolynomial.eval (entriesInv x)
        (MvPolynomial.map (algebraMap F (LocalField v)) p) = 0} := by
    ext x
    change x ∈ G.points (LocalField v) ↔ ∀ p ∈ G.equations,
      MvPolynomial.eval (entriesInv x) (MvPolynomial.map (algebraMap F (LocalField v)) p) = 0
    simp only [← MvPolynomial.eval₂_eq_eval_map]
    exact G.cut (LocalField v) x
  rw [hset]
  simp only [Set.ofPred_forall]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((MvPolynomial.continuous_eval
    (MvPolynomial.map (algebraMap F (LocalField v)) p)).comp he) continuous_const

theorem level_compact_open (k : Type) [Field k] [Finite k] {F : Type} [Field F]
    [Algebra (RatFunc k) F] [FunctionField k F] {n : ℕ}
    (G : GroupModel F n) (v : Ramanujan.Place F) :
    IsCompact (G.level v : Set (G.localPoints v)) ∧ IsOpen (G.level v : Set (G.localPoints v)) := by
  let S := {m : Matrix (Fin n) (Fin n) (LocalField v) | ∀ i j, m i j ∈ LocalIntegers v}
  have hO : IsOpen (LocalIntegers v : Set (LocalField v)) := (localOpen F).out v
  have hM : IsOpen S := by
    simp only [S, Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => ?_
    exact hO.preimage (continuous_id.matrix_elem i j)
  have hG : IsOpen (integralGL (LocalIntegers v) n : Set (MatGroup n (LocalField v))) :=
    (hM.preimage Units.continuous_val).inter (hM.preimage Units.continuous_coe_inv)
  refine ⟨?_, hG.preimage (continuous_subtype_val (p := fun x => x ∈ G.localPoints v))⟩
  have hc := compact_localIntegers k v
  have hS : IsCompact S := by
    change IsCompact {m : Fin n → Fin n → LocalField v | ∀ i j, m i j ∈ LocalIntegers v}
    exact isCompact_pi_infinite (s := fun _ : Fin n =>
      {r : Fin n → LocalField v | ∀ j, r j ∈ LocalIntegers v}) fun _ =>
        isCompact_pi_infinite (s := fun _ : Fin n => (LocalIntegers v : Set (LocalField v)))
          fun _ => hc
  have hp : IsCompact (S ×ˢ (MulOpposite.unop ⁻¹' S)) :=
    hS.prod (MulOpposite.opHomeomorph.symm.isCompact_preimage.mpr hS)
  have hi : IsCompact (integralGL (LocalIntegers v) n : Set (MatGroup n (LocalField v))) :=
    Units.isClosedEmbedding_embedProduct.isCompact_preimage hp
  exact (closed_localPoints G v).isClosedEmbedding_subtypeVal.isCompact_preimage hi

end ResearchSupport.Defs.Ramanujan.C3.GroupModel

theorem Conjectures.GeneralizedRamanujan.CuspidalLocalFactor : (by
  classical
  exact ∀ (k F : Type) [Field k] [Finite k] [Field F] [Algebra (RatFunc k) F] [FunctionField k F] (n : ℕ) (G : ResearchSupport.Defs.Ramanujan.C3.QuasiSplitModel F n) (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (π : G.group.adelic →* Module.End ℂ V), ResearchSupport.Defs.Ramanujan.C3.GenericUnitaryCusp G k π → ∀ v : ResearchSupport.Defs.Ramanujan.Place F, ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℂ W) (τ : G.group.localPoints v →* Module.End ℂ W), ResearchSupport.Defs.Ramanujan.C3.LocalFactor G π v τ) := by
  classical
  intro k F _ _ _ _ _ n G V _ _ π hπ v
  have hlev := ResearchSupport.Defs.Ramanujan.C3.GroupModel.level_compact_open k G.group
  exact ResearchSupport.Defs.Ramanujan.C3.LocalExtraction.obtainFactor
    G.group.level v π (fun i => (hlev i).1) (fun i => (hlev i).2) hπ.1
