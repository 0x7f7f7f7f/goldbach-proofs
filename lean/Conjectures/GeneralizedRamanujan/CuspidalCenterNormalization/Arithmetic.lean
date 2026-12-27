import Mathlib
import Conjectures.GeneralizedRamanujan.AdelicCharacterEverywhere.Diagonal
import Conjectures.GeneralizedRamanujan.GeometricFrobeniusLift
import Conjectures.GeneralizedRamanujan.NeutralHeckeEmbedding.HeckeEmbedding
import Conjectures.GeneralizedRamanujan.SmoothInductionReciprocity.StandardLevi

section
/- SPDX-License-Identifier: Apache-2.0
Conditional reduction of both central-character questions in volume IV, C3.
The compact covering input is established in the Cover module.
Use the registered Place and GroupModel definitions and Nyll's degree
formula, with residue finiteness from GeometricFrobeniusLift.
-/
section
/- SPDX-License-Identifier: Apache-2.0
   A uniformizer in the original DVR still generates the value group
   of the completion. We normalize its additive value to one. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan

theorem orderAtPlace {F : Type} [Field F] (v : Place F) :
    ∃ o : (LocalField v)ˣ →* Multiplicative ℤ, Function.Surjective o ∧
      ∀ x, 0 ≤ (o x).toAdd ↔ x.val ∈ LocalIntegers v := by
  have : IsDiscreteValuationRing v.val := v.property
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible v.val
  have ht0 : (t : F) ≠ 0 := fun he => ht.ne_zero (Subtype.ext he)
  have hi : 0 < v.val.valuation t := v.val.valuation.pos_iff.mpr ht0
  have hl : v.val.valuation t < 1 :=
    (v.val.valuation_le_one t).lt_of_ne fun he =>
      ht.not_isUnit ((v.val.valuation_eq_one_iff t).mpr he)
  have ex (x : (LocalField v)ˣ) : ∃ n : ℤ, Valued.v x.val = v.val.valuation t ^ n := by
    obtain ⟨a,ha⟩ := v.val.valuation_surjective (Valued.v x.val)
    have ha0 : a ≠ 0 := by
      intro h
      rw [h, map_zero] at ha
      exact (Valued.v.pos_iff.mpr x.ne_zero).ne ha
    obtain ⟨n,u,hu⟩ :=
      IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible ht ha0
    refine ⟨n, ?_⟩
    rw [← ha,hu,Units.smul_def,Algebra.smul_def,map_mul,map_zpow₀]
    change v.val.valuation (u : F) * v.val.valuation (t : F)^n = _
    rw [v.val.valuation_unit, one_mul]
  choose d hd using ex
  have hi' : Function.Injective (fun n : ℤ => v.val.valuation t ^ n) :=
    zpow_right_injective₀ hi hl.ne
  let o : (LocalField v)ˣ →* Multiplicative ℤ :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (d x)) (by
      intro x y
      change d (x*y) = d x + d y
      apply hi'
      dsimp only
      rw [zpow_add₀ hi.ne', ← hd, ← hd, ← hd, Units.val_mul,map_mul])
  refine ⟨o, ?_, ?_⟩
  · intro n
    let a := Units.mk0 (embedLocal v t) ((map_ne_zero_iff _ (embedLocal v).injective).mpr ht0)
    have hval : Valued.v a.val = v.val.valuation t := by
      change Valued.v (↑(WithVal.toVal v.val.valuation t) : LocalField v) = _
      rw [Valued.valuedCompletion_apply]
      rfl
    refine ⟨a ^ n.toAdd, ?_⟩
    change d (a ^ n.toAdd) = n.toAdd
    apply hi'
    dsimp only
    rw [← hd, Units.val_zpow_eq_zpow_val, map_zpow₀, hval]
  · intro x
    change 0 ≤ d x ↔ Valued.v x.val ≤ 1
    rw [hd, zpow_le_one_iff_right_of_lt_one₀ hi hl]

theorem orders (F : Type) [Field F] :
    Nonempty (ResearchSupport.Defs.Ramanujan.C3.NormalizedOrders F) := by
  choose o ho hi using fun v : Place F => orderAtPlace v
  exact ⟨⟨o,ho,hi⟩⟩

end GRNormalization
end

section
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3 Filter
namespace GRNormalization
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)

def delta (i j : Fin n) (v : ResearchSupport.Defs.Ramanujan.Place F) (x : H.localPoints v) :=
  x.val.val i j - (1 : Matrix (Fin n) (Fin n) (LocalField v)) i j

theorem delta_int (i j : Fin n) : ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite,
    Set.MapsTo (delta H i j v) (H.level v) (LocalIntegers v) := by
  filter_upwards with v
  intro x hx
  have h1 := (H.level v).one_mem
  exact sub_mem (hx.1 i j) (h1.1 i j)

def coord (i j : Fin n) : H.adelic → Adeles F :=
  RestrictedProduct.mapAlong (fun v => ↥(H.localPoints v)) LocalField id tendsto_id
    (delta H i j) (delta_int H i j)

theorem coord_cont (i j : Fin n) : Continuous (coord H i j) := by
  refine RestrictedProduct.mapAlong_continuous _ _ id tendsto_id _ (delta_int H i j) ?_
  intro v
  have h : Continuous (fun g : H.localPoints v => g.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  exact (h.matrix_elem i j).sub continuous_const

variable (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

theorem coord_diag (i j : Fin n) (x : H.points F) :
    coord H i j (H.diagonal k x) =
    globalDiagonal k (x.val.val i j - (1 : Matrix (Fin n) (Fin n) F) i j) := by
  apply RestrictedProduct.ext
  intro v
  change embedLocal v (x.val.val i j) - (1 : Matrix (Fin n) (Fin n) (LocalField v)) i j =
    embedLocal v (x.val.val i j - (1 : Matrix (Fin n) (Fin n) F) i j)
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem diagonal_discrete : DiscreteTopology (H.diagonal k).range := by
  let _ := Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n H
  apply discreteTopology_of_isOpen_singleton_one
  rcases isEmpty_or_nonempty (ResearchSupport.Defs.Ramanujan.Place F) with h|hv
  · have hall : ({1} : Set (H.diagonal k).range) = Set.univ := by
      ext x
      simp only [Set.mem_singleton_iff,Set.mem_univ,iff_true]
      apply Subtype.ext
      apply RestrictedProduct.ext
      exact fun w => isEmptyElim w
    rw [hall]
    exact isOpen_univ
  obtain ⟨v⟩ := hv
  have eq : ({1} : Set (H.diagonal k).range) =
      ⋂ i, ⋂ j, (fun x : (H.diagonal k).range => coord H i j x.val) ⁻¹'
        (smallAdeles v : Set (Adeles F)) := by
    ext x
    simp only [Set.mem_singleton_iff,Set.mem_iInter,Set.mem_preimage]
    constructor
    · rintro rfl i j
      have hh : coord H i j (1 : H.adelic) = 0 := by
        apply RestrictedProduct.ext
        intro w
        exact sub_self _
      exact hh.symm ▸ (smallAdeles v).zero_mem
    · intro h
      obtain ⟨g,hg⟩ := x.property
      have eqg : g = 1 := by
        apply Subtype.ext
        apply Units.ext
        apply Matrix.ext
        intro i j
        have hij := h i j
        rw [← hg,coord_diag] at hij
        exact sub_eq_zero.mp (diagonalSmall v k _ hij)
      exact Subtype.ext (hg.symm.trans (by rw [eqg,map_one]; rfl))
  rw [eq]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (smallIsOpen v).preimage ((coord_cont H i j).comp continuous_subtype_val)

end
end GRNormalization
end

section
open ResearchSupport.Defs.Ramanujan
namespace GRNormalization
noncomputable section
variable {F : Type} [Field F] (k : Type) [Field k] [Finite k] [Algebra k F]

def placeIso : Place F ≃ AlgebraicCurve.Place k F where
  toFun v := by
    have : IsDiscreteValuationRing v.val := v.property
    exact asCurvePlace k v.val
  invFun w := ⟨w.toValuationSubring,inferInstance⟩
  left_inv v := Subtype.ext rfl
  right_inv w := AlgebraicCurve.Place.ext rfl

theorem normalized_value (o : C3.NormalizedOrders F) (v : Place F)
    (x : (LocalField v)ˣ) (hx : Valued.v x.val = 1) : (o.ord v x).toAdd = 0 := by
  have hlo := (o.integral v x).mpr (show Valued.v x.val ≤ 1 from hx.le)
  have hhi := (o.integral v x⁻¹).mpr (show Valued.v (x⁻¹).val ≤ 1 by
    rw [Units.val_inv_eq_inv_val,map_inv₀,hx,inv_one])
  rw [map_inv,toAdd_inv] at hhi
  exact le_antisymm (neg_nonneg.mp hhi) hlo

theorem on_rational (o : C3.NormalizedOrders F) (v : Place F) (x : Fˣ) :
    (o.ord v (Units.map (embedLocal v).toMonoidHom x)).toAdd =
      (placeIso (F := F) k v).ord x.val := by
  let w := placeIso (F := F) k v
  let d := (o.ord v).comp (Units.map (embedLocal v).toMonoidHom)
  have pos (a : Fˣ) : 0 ≤ (d a).toAdd ↔ 0 ≤ w.ord a.val := by
    rw [← w.mem_iff_ord_nonneg a.ne_zero]
    change 0 ≤ (o.ord v _).toAdd ↔ _
    rw [o.integral]
    change Valued.v (embedLocal v a.val) ≤ 1 ↔ a.val ∈ v.val
    rw [localValue,ValuationSubring.valuation_le_one_iff]
  have ordzero (a : Fˣ) (he : w.ord a.val = 0) : (d a).toAdd = 0 := by
    have h₁ := (pos a).mpr he.ge
    have h₂ := (pos a⁻¹).mpr (by rw [Units.val_inv_eq_inv_val, w.ord_inv,he,neg_zero])
    rw [map_inv,toAdd_inv] at h₂
    exact le_antisymm (neg_nonneg.mp h₂) h₁
  obtain ⟨t,ht⟩ := w.exists_ord_eq_one
  have ht0 : t ≠ 0 := fun e => by rw [e,w.ord_zero] at ht;contradiction
  let u := Units.mk0 t ht0
  have hmul (a : Fˣ) : (d a).toAdd = w.ord a.val * (d u).toAdd := by
    have e := ordzero (a * (u ^ (w.ord a.val))⁻¹) (by
      rw [Units.val_mul,w.ord_mul a.ne_zero (Units.ne_zero _),Units.val_inv_eq_inv_val,
        w.ord_inv, Units.val_zpow_eq_zpow_val, w.ord_zpow,show u.val = t from rfl,ht]
      ring)
    simpa only [map_mul,map_inv,map_zpow,toAdd_mul,toAdd_inv,
      toAdd_zpow,zsmul_eq_mul, Int.cast_id,← sub_eq_add_neg,sub_eq_zero] using e
  obtain ⟨y,hy⟩ := o.onto v (Multiplicative.ofAdd 1)
  obtain ⟨a,ha⟩ := v.val.valuation_surjective (Valued.v y.val)
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha
    exact (Valued.v.pos_iff.mpr y.ne_zero).ne ha
  let b := Units.mk0 a ha0
  let j := Units.map (embedLocal v).toMonoidHom b
  have ev : Valued.v j.val = Valued.v y.val := (localValue v a).trans ha
  have ez := normalized_value o v (j * y⁻¹) (by
    rw [Units.val_mul,map_mul,ev,Units.val_inv_eq_inv_val,map_inv₀,
      mul_inv_cancel₀ (Valued.v.pos_iff.mpr y.ne_zero).ne'])
  rw [map_mul,map_inv,hy,toAdd_mul,toAdd_inv] at ez
  change (d b).toAdd + -(1:ℤ) = 0 at ez
  have he : w.ord b.val * (d u).toAdd = 1 := by rw [← hmul];omega
  have hu := (pos u).mpr (show 0 ≤ w.ord t by rw [ht]; decide)
  have hdiv : (d u).toAdd ∣ 1 := ⟨_, he.symm.trans (mul_comm _ _)⟩
  have hd : (d u).toAdd = 1 := by
    have := Int.le_of_dvd (by decide : (0:ℤ) < 1) hdiv
    have := ne_zero_of_dvd_ne_zero (one_ne_zero (α:=ℤ)) hdiv
    omega
  exact (hmul x).trans (by rw [hd,mul_one])

variable [Algebra (RatFunc k) F] [FunctionField k F]

theorem degree_at_place (v : Place F) :
    C3.placeDegree k v = (placeIso (F := F) k v).deg := by
  let w := placeIso (F := F) k v
  let _ : Finite w.ResidueField := C3.FrobWork.residue_finite F k v
  let _ := Fintype.ofFinite k
  let _ := Fintype.ofFinite w.ResidueField
  change Nat.log (Nat.card k) (Nat.card w.ResidueField) = Module.finrank k w.ResidueField
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := k) (V := w.ResidueField),Nat.log_pow Fintype.one_lt_card]

theorem principal_product [IsScalarTower k (RatFunc k) F] (o : C3.NormalizedOrders F) (x : Fˣ) :
    ∑ᶠ v : Place F, (C3.placeDegree k v : ℤ) *
      (o.ord v (Units.map (embedLocal v).toMonoidHom x)).toAdd = 0 := by
  classical
  rcases isEmpty_or_nonempty (Place F) with h|hv
  · rw [finsum_eq_sum_of_support_subset _ (s := ∅) (by intro i; exact isEmptyElim i), Finset.sum_empty]
  obtain ⟨v⟩ := hv
  obtain ⟨t,htr,hfd,hsep⟩ := coordinateFromLocalParameter (placeIso k v)
  let _ := AlgebraicCurve.isCurveOver_of_transcendental htr hfd hsep
  obtain ⟨D,hD,h0⟩ := AlgebraicCurve.HasPrincipalDivisors.exists_divisor (K := k) x.val x.ne_zero
  calc
    _ = ∑ᶠ w : AlgebraicCurve.Place k F, D w * (w.deg:ℤ) := by
      refine finsum_eq_of_bijective (placeIso k) (placeIso k).bijective (fun v => ?_)
      rw [degree_at_place, on_rational k, hD, mul_comm]
    _ = AlgebraicCurve.Divisor.degree D := by
      rw [finsum_eq_sum_of_support_subset _ (s := D.support),AlgebraicCurve.Divisor.degree,
        Finsupp.liftAddHom_apply]
      · rfl
      · intro w hw
        exact Finsupp.mem_support_iff.mpr (fun e => hw (by simp [e]))
    _ = 0 := h0

omit [Algebra k F] in
theorem rational_degree {n : ℕ} (H : C3.GroupModel F n) (o : C3.NormalizedOrders F)
    (c : C3.RationalCharacter H) (x : H.points F) :
    C3.characterDegree k o c (H.diagonal k x) = 0 := by
  let _ : Algebra k F := Algebra.compHom F (algebraMap k (RatFunc k))
  let _ : IsScalarTower k (RatFunc k) F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have e (v : Place F) : (c.component v (H.atLocal v x)) =
      Units.map (embedLocal v).toMonoidHom (c.χ F x) := by
    let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    apply Units.ext
    change ((c.χ (LocalField v) (H.atLocal v x)).val) = embedLocal v (c.χ F x).val
    refine (c.value (LocalField v) (H.atLocal v x)).trans ?_
    rw [c.value F x]
    have h : C3.entriesInv (H.atLocal v x).val = (embedLocal v) ∘ C3.entriesInv x.val := by
      funext i
      unfold C3.entriesInv
      rw [Function.comp_apply]
      split
      · rfl
      · rw [show (H.atLocal v x).val = Matrix.GeneralLinearGroup.map (embedLocal v) x.val from rfl, ← map_inv]
        rfl
    rw [h]
    exact (MvPolynomial.eval₂_comp_left (embedLocal v) (algebraMap F F) (C3.entriesInv x.val) c.p).symm
  unfold C3.characterDegree C3.orderAt
  change (∑ᶠ v, (C3.placeDegree k v:ℤ)*(o.ord v (c.component v (H.atLocal v x))).toAdd) = 0
  simp_rw [e]
  exact principal_product k o (c.χ F x)

end
end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3
open Filter MvPolynomial

variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
    (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]

include k in
/-- The exceptional set depends only on the polynomial, not on the level element. -/
theorem level_integral (p : Reg n F) :
    ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite,
      ∀ x ∈ H.level v, eval₂ (embedLocal v) (entriesInv x.val) p ∈ LocalIntegers v := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [integralAlmostEverywhere k a] with v hv
    intro x _
    rw [eval₂_C]
    exact hv
  | add p q hp hq =>
    filter_upwards [hp,hq] with v hv hw
    intro x hx
    rw [eval₂_add]
    exact add_mem (hv x hx) (hw x hx)
  | mul_X p i hp =>
    filter_upwards [hp] with v hv
    intro x hx
    rw [eval₂_mul,eval₂_X]
    refine mul_mem (hv x hx) ?_
    unfold entriesInv
    split
    · exact hx.1 _ _
    · exact hx.2 _ _

include k in
theorem level_order_zero (o : NormalizedOrders F) (c : RationalCharacter H) :
    ∀ᶠ v : ResearchSupport.Defs.Ramanujan.Place F in cofinite,
      ∀ x ∈ H.level v, (o.ord v (c.component v x)).toAdd = 0 := by
  filter_upwards [level_integral H k c.p] with v hv
  have h (x : H.localPoints v) (hx : x ∈ H.level v) :
      0 ≤ (o.ord v (c.component v x)).toAdd := by
    apply (o.integral v _).mpr
    let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
    change (c.χ (LocalField v) x : LocalField v) ∈ LocalIntegers v
    rw [c.value (LocalField v) x]
    exact hv x hx
  intro x hx
  have hi := h _ ((H.level v).inv_mem hx)
  rw [map_inv, map_inv] at hi
  change 0 ≤ -(o.ord v (c.component v x)).toAdd at hi
  exact le_antisymm (neg_nonneg.mp hi) (h x hx)

include k in
theorem finite_support (o : NormalizedOrders F) (c : RationalCharacter H) (g : H.adelic) :
    (Function.support (orderAt o c g)).Finite := by
  have h : ∀ᶠ v in cofinite, orderAt o c g v = 0 := by
    filter_upwards [level_order_zero H k o c, g.property] with v hv hg
    exact hv _ hg
  exact eventually_cofinite.mp h

theorem orderAt_mul (o : NormalizedOrders F) (c : RationalCharacter H)
    (g h : H.adelic) (v : ResearchSupport.Defs.Ramanujan.Place F) :
    orderAt o c (g * h) v = orderAt o c g v + orderAt o c h v := by
  change (o.ord v (c.component v (g v * h v))).toAdd = _
  rw [map_mul, map_mul]
  rfl

open scoped RestrictedProduct

theorem open_everywhere {ι : Type} {R : ι → Type} [∀ i, TopologicalSpace (R i)]
    (D E : ∀ i, Set (R i)) (ho : ∀ i, IsOpen (E i))
    (he : ∀ᶠ i in cofinite, D i ⊆ E i) :
    IsOpen {g : Πʳ i, [R i, D i] | ∀ i, g i ∈ E i} := by
  simp_rw +instances [RestrictedProduct.topologicalSpace_eq_iSup cofinite,
    isOpen_iSup_iff, isOpen_coinduced]
  intro S hS
  have h : ∀ᶠ i in cofinite, i ∈ S ∧ D i ⊆ E i :=
    (show ∀ᶠ i in cofinite, i ∈ S from le_principal_iff.mp hS).and he
  let B := {i | ¬ (i ∈ S ∧ D i ⊆ E i)}
  have hB : B.Finite := eventually_cofinite.mp h
  convert (isOpen_set_pi hB (fun i _ => ho i)).preimage
    (RestrictedProduct.continuous_coe (R := R) (A := D) (𝓕 := 𝓟 S)) using 1
  ext g
  constructor
  · intro hg i _
    exact hg i
  · intro hg i
    by_cases hi : i ∈ S ∧ D i ⊆ E i
    · exact hi.2 (g.property hi.1)
    · exact hg i hi

include k in
theorem open_order_kernel (o : NormalizedOrders F) (c : RationalCharacter H)
    (hlocal : ∀ v, IsOpen {g : H.localPoints v | o.ord v (c.component v g) = 1}) :
    IsOpen {g : H.adelic | ∀ v, orderAt o c g v = 0} := by
  apply open_everywhere (fun v => (H.level v : Set (H.localPoints v)))
    (fun v => {g : H.localPoints v | o.ord v (c.component v g) = 1}) hlocal
  filter_upwards [level_order_zero H k o c] with v hv
  exact fun x hx => hv x hx

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The continuity argument for matrix coordinates follows closed_localPoints
in Conjectures.GeneralizedRamanujan.CuspidalLocalFactor. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3

variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)
  (o : NormalizedOrders F) (c : RationalCharacter H)
  (v : ResearchSupport.Defs.Ramanujan.Place F)

theorem component_val_continuous :
    Continuous (fun g : H.localPoints v => (c.component v g).val) := by
  let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  have he : Continuous (fun g : H.localPoints v => entriesInv g.val) := by
    apply continuous_pi
    rintro ⟨b, i, j⟩
    cases b
    · have hc : Continuous (fun g : H.localPoints v => (g.val⁻¹).val) :=
        Units.continuous_coe_inv.comp continuous_subtype_val
      exact hc.matrix_elem i j
    · have hc : Continuous (fun g : H.localPoints v => g.val.val) :=
        Units.continuous_val.comp continuous_subtype_val
      exact hc.matrix_elem i j
  have h := (MvPolynomial.continuous_eval
    (MvPolynomial.map (algebraMap F (LocalField v)) c.p)).comp he
  apply h.congr
  intro g
  rw [Function.comp_apply, ← MvPolynomial.eval₂_eq_eval_map]
  exact (c.value (LocalField v) g).symm

theorem component_continuous : Continuous (c.component v) := by
  have h := component_val_continuous H c v
  refine Units.continuous_iff.mpr ⟨h, ?_⟩
  simpa only [Function.comp_def, map_inv] using h.comp
    (continuous_inv : Continuous fun g : H.localPoints v => g⁻¹)

theorem local_order_open :
    IsOpen {g : H.localPoints v | o.ord v (c.component v g) = 1} := by
  have ho : IsOpen (LocalIntegers v : Set (LocalField v)) := Valued.isOpen_valuationSubring _
  have h := component_continuous H c v
  have h₁ := ho.preimage (Units.continuous_val.comp h)
  have h₂ := ho.preimage (Units.continuous_coe_inv.comp h)
  convert h₁.inter h₂ using 1
  ext g
  change o.ord v (c.component v g) = 1 ↔
    (c.component v g).val ∈ LocalIntegers v ∧ ((c.component v g)⁻¹).val ∈ LocalIntegers v
  rw [← o.integral, ← o.integral, map_inv]
  change (o.ord v (c.component v g)).toAdd = 0 ↔
    0 ≤ (o.ord v (c.component v g)).toAdd ∧ 0 ≤ -(o.ord v (c.component v g)).toAdd
  omega

theorem orderAt_locallyConstant :
    IsLocallyConstant (fun g : H.adelic => orderAt o c g v) := by
  rw [IsLocallyConstant.iff_isOpen_fiber_apply]
  intro x
  have hx : Continuous (fun g : H.adelic => g v * (x v)⁻¹) :=
    (show Continuous (fun g : H.adelic => g v) from
      RestrictedProduct.continuous_eval v).mul continuous_const
  convert (local_order_open H o c v).preimage hx using 1
  ext g
  change (o.ord v (c.component v (g v))).toAdd = (o.ord v (c.component v (x v))).toAdd ↔
    o.ord v (c.component v (g v * (x v)⁻¹)) = 1
  rw [map_mul, map_inv, map_mul, map_inv, mul_inv_eq_one, Multiplicative.toAdd.injective.eq_iff]

theorem finite_order_open (s : Finset (ResearchSupport.Defs.Ramanujan.Place F)) :
    IsOpen {g : H.adelic | ∀ w ∈ s, orderAt o c g w = 0} := by
  simp only [Set.ofPred_forall]
  refine isOpen_biInter_finset fun w _ => ?_
  exact (IsLocallyConstant.iff_isOpen_fiber.mp (orderAt_locallyConstant H o c w)) 0

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   The central image in a free finite rank lattice is a free submodule.
   Choose a section on the image, without assuming full rank. -/
namespace GRNormalization

theorem sections {A : Type} [Group A] {d : ℕ}
    (φ : A →* Multiplicative (Fin d → ℤ)) :
    ∃ L : Subgroup A, L ≤ Subgroup.center A ∧
      (∀ a ∈ L, φ a = 1 → a = 1) ∧
      ∀ z ∈ Subgroup.center A, ∃ a ∈ L, φ a = φ z := by
  let _ : CommGroup (Subgroup.center A) :=
    { (inferInstance : Group (Subgroup.center A)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val) }
  let f : Additive (Subgroup.center A) →+ (Fin d → ℤ) :=
    { toFun := fun x => (φ x.toMul.val).toAdd
      map_zero' := congrArg Multiplicative.toAdd (map_one φ)
      map_add' := fun x y =>
        congrArg Multiplicative.toAdd (map_mul φ x.toMul.val y.toMul.val) }
  let F : Additive (Subgroup.center A) →ₗ[ℤ] (Fin d → ℤ) := f.toIntLinearMap
  obtain ⟨s,hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let e : Multiplicative (LinearMap.range F) →* A := MonoidHom.mk'
    (fun x => (s x.toAdd).toMul.val)
    (fun x y => congrArg (fun a : Additive (Subgroup.center A) => a.toMul.val)
      (s.map_add x.toAdd y.toAdd))
  have he (x : LinearMap.range F) : (φ (e (Multiplicative.ofAdd x))).toAdd = x.val :=
    congrArg Subtype.val (DFunLike.congr_fun hs x)
  refine ⟨e.range, ?_, ?_, ?_⟩
  · rintro _ ⟨x,rfl⟩
    exact (s x.toAdd).toMul.property
  · rintro _ ⟨x,rfl⟩ h
    have hz : x.toAdd = 0 := Subtype.ext ((he x.toAdd).symm.trans
      (congrArg Multiplicative.toAdd h))
    rw [show x = 1 from congrArg Multiplicative.ofAdd hz, map_one]
  · intro z hz
    let x := F.rangeRestrict (Additive.ofMul (⟨z,hz⟩ : Subgroup.center A))
    exact ⟨e (Multiplicative.ofAdd x), ⟨_,rfl⟩, congrArg Multiplicative.ofAdd (he x)⟩

end GRNormalization
end

section
namespace GRNormalization

/-- A central subgroup detected by an open-kernel homomorphism can be
adjoined to a discrete subgroup of its kernel without losing discreteness. -/
theorem mixed_discrete {A D : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [Group D] (Γ L : Subgroup A) (φ : A →* D)
    (hd : DiscreteTopology Γ) (ho : IsOpen (φ.ker : Set A)) (hΓ : Γ ≤ φ.ker)
    (hL : L ≤ Subgroup.center A) (hL' : ∀ a ∈ L, φ a = 1 → a = 1) :
    DiscreteTopology ↥(Γ ⊔ L) := by
  let : L.Normal := Subgroup.normal_of_le_center hL
  rw [discreteTopology_iff_isOpen_singleton_one, isOpen_induced_iff] at hd ⊢
  obtain ⟨W, hW, hw⟩ := hd
  have iso (a : A) (ha : a ∈ Γ) : a ∈ W ↔ a = 1 := by
    have he := Set.ext_iff.mp hw (⟨a, ha⟩ : Γ)
    simpa only [Set.mem_preimage, Set.mem_singleton_iff, Subtype.ext_iff,
      Subgroup.coe_one] using he
  refine ⟨W ∩ φ.ker, hW.inter ho, ?_⟩
  ext ⟨a, ha⟩
  simp only [Set.mem_preimage, Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker,
    Set.mem_singleton_iff, Subtype.ext_iff, Subgroup.coe_one]
  constructor
  · rintro ⟨hW', hk⟩
    obtain ⟨g, hg, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp ha
    rw [map_mul, show φ g = 1 from hΓ hg, one_mul] at hk
    rw [hL' z hz hk, mul_one] at hW' ⊢
    exact (iso g hg).mp hW'
  · rintro rfl
    exact ⟨(iso 1 Γ.one_mem).mpr rfl, map_one φ⟩

end GRNormalization
end

section
open ResearchSupport.Defs.Ramanujan.C3
open scoped Pointwise
namespace GRNormalization

lemma discrete_sub {A : Type} [Group A] [TopologicalSpace A] {B C : Subgroup A}
    (h : B ≤ C) (hc : DiscreteTopology C) : DiscreteTopology B := by
  have c : IsDiscrete (C : Set A) := isDiscrete_iff_discreteTopology.mpr hc
  exact isDiscrete_iff_discreteTopology.mp (c.mono (show (B : Set A) ⊆ C from h))

/-- Only a finite set of translates of the old compact set is needed. -/
lemma compact_after_kernel {A M : Type} [Group A] [TopologicalSpace A] [ContinuousMul A]
    [Monoid M] (R B : Subgroup A) (χ : A →* M)
    (fin : Set.Finite (χ '' (B : Set A)))
    (cover : ∃ C : Set A, IsCompact C ∧ ∀ z : Subgroup.center A,
      ∃ r ∈ R, ∃ b ∈ B, ∃ c ∈ C, z.val = r * b * c) :
    ∃ C : Set A, IsCompact C ∧ ∀ z : Subgroup.center A,
      ∃ r ∈ R, ∃ b ∈ B ⊓ χ.ker, ∃ c ∈ C, z.val = r * b * c := by
  obtain ⟨C,hC,hcov⟩ := cover
  obtain ⟨D,hD,hfin,hd⟩ := fin.exists_subset_finite_image_eq (Set.Subset.refl _)
  refine ⟨D*C, hfin.isCompact.mul hC, fun z => ?_⟩
  obtain ⟨r,hr,b,hb,c,hc,hz⟩ := hcov z
  obtain ⟨d,hd',e⟩ := (show χ b ∈ χ '' D from hd.symm ▸ Set.mem_image_of_mem χ hb)
  refine ⟨r,hr,b*d⁻¹,⟨B.mul_mem hb (B.inv_mem (hD hd')),?_⟩,d*c,
    ⟨d,hd',c,hc,rfl⟩,?_⟩
  · change χ (b*d⁻¹) = 1
    rw [map_mul, ← e, ← map_mul, mul_inv_cancel, map_one]
  · simp only [hz,mul_assoc,inv_mul_cancel_left]

variable {F : Type} [Field F] {k : Type} [Field k] [Finite k] [Algebra (RatFunc k) F]
  [FunctionField k F] {n : ℕ} {H : GroupModel F n}

theorem shrink [IsTopologicalGroup H.adelic] (L : CenterLattice H k)
    (mixed : DiscreteTopology ↥((H.diagonal k).range ⊔ L.subgroup))
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : H.adelic →* Module.End ℂ V) (h : FiniteCenterAction π) :
    ∃ K : CenterLattice H k, K.subgroup ≤ π.ker ∧
      DiscreteTopology ↥((H.diagonal k).range ⊔ K.subgroup) := by
  have hf : Set.Finite (π '' (L.subgroup : Set H.adelic)) := by
    refine Set.Finite.subset h ?_
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨⟨b,L.central hb⟩,rfl⟩
  let D := L.subgroup ⊓ π.ker
  have sub : D ≤ L.subgroup := inf_le_left
  refine ⟨⟨D, sub.trans L.central, discrete_sub sub L.discrete, ?_, ?_,
    compact_after_kernel _ _ π hf L.cocompact⟩, inf_le_right,
      discrete_sub (sup_le_sup_left sub _) mixed⟩
  · intro a m hm ha
    let i := Subgroup.inclusion sub
    apply Subtype.ext
    have ht : i a ^ m = 1 := by rw [← map_pow, ha, map_one]
    exact congrArg (fun b : L.subgroup => b.val) (L.torsionFree (i a) m hm ht)
  · exact le_bot_iff.mp ((inf_le_inf_right _ sub).trans L.separated.le)

theorem periods (L : CenterLattice H k)
    (mixed : DiscreteTopology ↥((H.diagonal k).range ⊔ L.subgroup))
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : H.adelic →* Module.End ℂ V) (η : H.adelic →* ℂˣ) (h : CenterNormalization k π η) :
    ∃ K : CenterLattice H k, K.subgroup ≤ (twistAction π η).ker ∧
      DiscreteTopology ↥((H.diagonal k).range ⊔ K.subgroup) := by
  let _ := Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n H
  exact shrink L mixed (twistAction π η) h.2

end GRNormalization
end

section
open ResearchSupport.Defs.Ramanujan.C3
namespace GRNormalization
noncomputable section

/-- No choice of integral basis of the character lattice is part of these data. -/
def DegreeWitness {F : Type} [Field F] {n : ℕ} (H : GroupModel F n) (k : Type)
    [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F] : Prop :=
  ∃ (d : ℕ) (φ : H.adelic →* Multiplicative (Fin d → ℤ)),
    IsOpen (φ.ker : Set H.adelic) ∧ (H.diagonal k).range ≤ φ.ker ∧
    ∃ C : Set H.adelic, IsCompact C ∧ ∀ z ∈ Subgroup.center H.adelic, φ z = 1 →
      ∃ a ∈ (H.diagonal k).range, ∃ c ∈ C, z = a*c

theorem lattice_of_degree {F : Type} [Field F] {n : ℕ} (H : GroupModel F n) (k : Type)
    [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (h : DegreeWitness H k) :
    ∃ L : CenterLattice H k, DiscreteTopology ↥((H.diagonal k).range ⊔ L.subgroup) := by
  let _ := Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n H
  obtain ⟨d,φ,ho,hΓ,C,hC,cover⟩ := h
  obtain ⟨L,hL,inj,full⟩ := sections φ
  have hd := mixed_discrete (H.diagonal k).range L φ (diagonal_discrete H k) ho hΓ hL inj
  refine ⟨⟨L,hL,discrete_sub le_sup_right hd,?_,?_,?_⟩,hd⟩
  · intro a m hm ha
    apply Subtype.ext
    apply inj _ a.property
    have e : (φ a.val)^m = 1 := by
      rw [← map_pow, ← L.coe_pow, ha, Subgroup.coe_one, map_one]
    exact (pow_left_injective hm.ne') (e.trans (one_pow _).symm)
  · apply le_bot_iff.mp
    intro x hx
    exact (Subgroup.mem_bot).mpr (inj _ hx.1 (hΓ hx.2))
  · refine ⟨C,hC,fun z => ?_⟩
    obtain ⟨b,hb,eb⟩ := full z.val z.property
    have hmem := (Subgroup.center H.adelic).mul_mem z.property
      ((Subgroup.center H.adelic).inv_mem (hL hb))
    have hz : φ (z.val*b⁻¹) = 1 := by rw [map_mul,map_inv,eb,mul_inv_cancel]
    obtain ⟨a,ha,c,hc,e⟩ := cover _ hmem hz
    refine ⟨a,ha,b,hb,c,hc,?_⟩
    calc
      z.val = a*c*b := (mul_inv_eq_iff_eq_mul.mp e)
      _ = a*b*c := by rw [mul_assoc,Subgroup.mem_center_iff.mp (hL hb) c,mul_assoc]

theorem periods_of_degree {F : Type} [Field F] {n : ℕ} (H : GroupModel F n) (k : Type)
    [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
    (h : DegreeWitness H k)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : H.adelic →* Module.End ℂ V) (η : H.adelic →* ℂˣ) (he : CenterNormalization k π η) :
    ∃ L : CenterLattice H k, L.subgroup ≤ (twistAction π η).ker ∧
      DiscreteTopology ↥((H.diagonal k).range ⊔ L.subgroup) := by
  obtain ⟨L,hd⟩ := lattice_of_degree H k h
  exact periods L hd π η he

end
end GRNormalization
end

section
open ResearchSupport.Defs.Ramanujan.C3
open scoped Topology
namespace GRNormalization
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n) (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F]

theorem degree_mul (o : NormalizedOrders F) (c : RationalCharacter H) (g h : H.adelic) :
    characterDegree k o c (g*h) = characterDegree k o c g + characterDegree k o c h := by
  have fin (x : H.adelic) : (Function.support fun v =>
      (placeDegree k v : ℤ) * orderAt o c x v).Finite := by
    refine (finite_support H k o c x).subset ?_
    intro v hv e
    exact hv (by simp [e])
  unfold characterDegree
  simp_rw [orderAt_mul H, mul_add]
  exact finsum_add_distrib (fin g) (fin h)

def degreeMap (o : NormalizedOrders F) {d : ℕ} (c : Fin d → RationalCharacter H) :
    H.adelic →* Multiplicative (Fin d → ℤ) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd (fun i => characterDegree k o (c i) x))
    (fun g h => congrArg Multiplicative.ofAdd (funext fun i => degree_mul H k o (c i) g h))

lemma degree_open (o : NormalizedOrders F) {d : ℕ} (c : Fin d → RationalCharacter H) :
    IsOpen ((degreeMap H k o c).ker : Set H.adelic) := by
  let _ := Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n H
  have ho := isOpen_iInter_of_finite (fun i : Fin d =>
    open_order_kernel H k o (c i) (local_order_open H o (c i)))
  apply (degreeMap H k o c).ker.isOpen_of_mem_nhds (g := 1)
  refine Filter.mem_of_superset (ho.mem_nhds ?_) ?_
  · refine Set.mem_iInter.mpr (fun i v => ?_)
    change (o.ord v ((c i).component v 1)).toAdd = 0
    rw [map_one,map_one]
    rfl
  · intro x hx
    change Multiplicative.ofAdd (fun i => characterDegree k o (c i) x) = Multiplicative.ofAdd 0
    apply congrArg Multiplicative.ofAdd
    funext i
    have hh : ∀ v, orderAt o (c i) x v = 0 := Set.mem_iInter.mp hx i
    simp [characterDegree,hh]

lemma kills_diagonal (o : NormalizedOrders F) {d : ℕ} (c : Fin d → RationalCharacter H) :
    (H.diagonal k).range ≤ (degreeMap H k o c).ker := by
  rintro _ ⟨x,rfl⟩
  exact congrArg Multiplicative.ofAdd (funext fun i => rational_degree k H o (c i) x)

def CompactKernel (o : NormalizedOrders F) {d : ℕ} (c : Fin d → RationalCharacter H) : Prop :=
  ∃ C : Set H.adelic, IsCompact C ∧ ∀ z ∈ Subgroup.center H.adelic,
    (∀ i, characterDegree k o (c i) z = 0) →
      ∃ a ∈ (H.diagonal k).range, ∃ b ∈ C, z = a*b

theorem enough (o : NormalizedOrders F) {d : ℕ} (c : Fin d → RationalCharacter H)
    (h : CompactKernel H k o c) : DegreeWitness H k := by
  obtain ⟨C,hC,cover⟩ := h
  refine ⟨d,degreeMap H k o c, degree_open H k o c, kills_diagonal H k o c,C,hC,?_⟩
  intro z hz e
  apply cover z hz
  exact fun i => congrArg (fun g : Multiplicative (Fin d → ℤ) => g.toAdd i) e
end
end GRNormalization
end

section
open ResearchSupport.Defs.Ramanujan.C3
namespace GRNormalization
noncomputable section

def singleGen {d : ℕ} (i : Fin d) : Multiplicative (Fin d → ℤ) :=
  Multiplicative.ofAdd (Pi.single i 1)

lemma build_from_values {d : ℕ} (e : Multiplicative (Fin d → ℤ) →* ℂˣ) (a : Fin d → ℤ) :
    e (Multiplicative.ofAdd a) = ∏ i, e (singleGen i) ^ a i := by
  simp_rw [← map_zpow]
  rw [← map_prod]
  apply congrArg e
  apply Multiplicative.toAdd.injective
  rw [toAdd_prod]
  funext j
  simp [singleGen,Finset.sum_apply,toAdd_zpow, Pi.single_apply]

variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n) (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F]

theorem mk_degree_twist (o : NormalizedOrders F) {d : ℕ} (c : Fin d → RationalCharacter H)
    (e : Multiplicative (Fin d → ℤ) →* ℂˣ) (he : ∀ a, ‖(e a : ℂ)‖ = 1) :
    UnitaryDegreeCharacter (H := H) k (e.comp (degreeMap H k o c)) := by
  let _ := Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n H
  have sub : (degreeMap H k o c).ker ≤ (e.comp (degreeMap H k o c)).ker := by
    intro x hx
    rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp hx,map_one]
  exact ⟨(kills_diagonal H k o c).trans sub, Subgroup.isOpen_mono sub (degree_open H k o c),
    o,d,c,fun i => e (singleGen i),fun i => he _,fun i => finite_support H k o (c i),
    fun g => build_from_values e (fun i => characterDegree k o (c i) g)⟩

end
end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan

theorem compact_char {A V : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (π : A →* Module.End ℂ V) (χ : Subgroup.center A →* ℂˣ)
    (hc : ∀ z x, π z.val x = (χ z : ℂ) • x) (hs : ∀ x, SmoothVector π x)
    (e : V →ₗ[ℂ] ℂ) (he : e ≠ 0)
    (Γ : Subgroup A) (hr : ∀ a ∈ Γ, ∀ x, e (π a x) = e x)
    (C : Set A) (hC : IsCompact C) :
    (χ '' {z : Subgroup.center A | ∃ a ∈ Γ, ∃ b ∈ C, z.val = a*b}).Finite := by
  obtain ⟨x,hx⟩ : ∃ x, e x ≠ 0 := by
    by_contra! h
    exact he (LinearMap.ext h)
  let K : Subgroup A := {
    carrier := {u | π u x = x}
    one_mem' := by change π 1 x = x; rw [map_one]; rfl
    mul_mem' := by
      intro a b ha hb
      change π a x = x at ha
      change π b x = x at hb
      change π (a*b) x = x
      rw [map_mul, mul_apply_eq_comp, hb, ha]
    inv_mem' := by
      intro a ha
      change π a x = x at ha
      change π a⁻¹ x = x
      calc
        π a⁻¹ x = π a⁻¹ (π a x) := congrArg (π a⁻¹) ha.symm
        _ = x := by rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl
  }
  obtain ⟨s,hfin,hcover⟩ := C3.finiteCosetCover K (hs x) hC
  apply Set.Finite.of_finite_image (f := fun z : ℂˣ => z.val * e x) _
    (fun _ _ _ _ h => Units.ext (mul_right_cancel₀ hx h))
  apply (hfin.image (fun t => e (π t x))).subset
  rintro _ ⟨_,⟨z,⟨a,ha,b,hb,hab⟩,rfl⟩,rfl⟩
  obtain ⟨t,ht,u,hu,rfl⟩ := hcover b hb
  change π u x = x at hu
  refine ⟨t,ht,?_⟩
  change e (π t x) = (χ z : ℂ) * e x
  rw [← smul_eq_mul, ← map_smul, ← hc, hab, map_mul, mul_apply_eq_comp,
    hr a ha, map_mul, mul_apply_eq_comp, hu]

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The image of the center is a free submodule, with no saturation assumption.
Extend its character by divisibility of the circle, then invert the extension. -/
namespace GRNormalization

theorem extend_unitary {A : Type} [Group A] {d : ℕ}
    (φ : A →* Multiplicative (Fin d → ℤ)) (χ : Subgroup.center A →* ℂˣ)
    (hχ : ∀ a, ‖(χ a : ℂ)‖ = 1) :
    ∃ e : Multiplicative (Fin d → ℤ) →* ℂˣ, (∀ a, ‖(e a : ℂ)‖ = 1) ∧
      ∀ z : Subgroup.center A, ∃ y : Subgroup.center A,
        φ y.val = 1 ∧ e (φ z.val) * χ z = χ y := by
  let _ : CommGroup (Subgroup.center A) :=
    { (inferInstance : Group (Subgroup.center A)) with
      mul_comm := fun x y => Subtype.ext (Subgroup.mem_center_iff.mp y.property x.val) }
  let f : Additive (Subgroup.center A) →+ (Fin d → ℤ) :=
    (φ.comp (Subgroup.center A).subtype).toAdditiveLeft
  let F := f.toIntLinearMap
  obtain ⟨s, hs⟩ := F.rangeRestrict.exists_rightInverse_of_surjective F.range_rangeRestrict
  let χc : Subgroup.center A →* Circle :=
    MonoidHom.mk' (fun a => (⟨(χ a : ℂ), mem_sphere_zero_iff_norm.mpr (hχ a)⟩ : Circle))
      (fun a b => Circle.ext (congrArg Units.val (map_mul χ a b)))
  have hsur : Function.Surjective Circle.expHom := by
    intro a
    obtain ⟨x,hx⟩ := Circle.exp_surjective a.toMul
    exact ⟨x, congrArg Additive.ofMul hx⟩
  let _ : DivisibleBy (Additive Circle) ℤ :=
    hsur.divisibleBy _ (fun x n => Circle.expHom.map_zsmul n x)
  let g : F.range →+ Additive Circle := χc.toAdditive.comp s.toAddMonoidHom
  obtain ⟨u, hu⟩ := (Module.Baer.of_divisible (Additive Circle)).extension_property_addMonoidHom
    F.range.subtype.toAddMonoidHom F.range.subtype_injective g
  let ξ : Multiplicative (Fin d → ℤ) →* ℂˣ := Circle.toUnits.comp u.toMultiplicativeLeft
  refine ⟨ξ⁻¹, ?_, ?_⟩
  · intro a
    change ‖((ξ a)⁻¹ : ℂˣ).val‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, show ‖(ξ a : ℂ)‖ = 1 from
      Circle.norm_coe (u a.toAdd).toMul, inv_one]
  · intro z
    let m := F.rangeRestrict (Additive.ofMul z)
    let t := (s m).toMul
    have hφ : φ t.val = φ z.val :=
      congrArg Multiplicative.ofAdd (congrArg Subtype.val (DFunLike.congr_fun hs m))
    have he : ξ (φ z.val) = χ t :=
      (congrArg (fun w : Additive Circle => Circle.toUnits w.toMul)
        (DFunLike.congr_fun hu m)).trans (Units.ext rfl)
    refine ⟨t⁻¹ * z, ?_, ?_⟩
    · rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, hφ, inv_mul_cancel]
    · change (ξ (φ z.val))⁻¹ * χ z = χ (t⁻¹ * z)
      rw [he, map_mul, map_inv]

end GRNormalization
end

section
open ResearchSupport.Defs.Ramanujan.C3
namespace GRNormalization
noncomputable section
variable {F : Type} [Field F] {n : ℕ} (G : QuasiSplitModel F n) (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  (π : G.group.adelic →* Module.End ℂ V)

theorem normalize (o : NormalizedOrders F) {d : ℕ} (c : Fin d → RationalCharacter G.group)
    (h0 : CompactKernel G.group k o c) (hπ : GenericUnitaryCusp G k π) :
    ∃ η : G.group.adelic →* ℂˣ, CenterNormalization k π η := by
  let _ := Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n G.group
  obtain ⟨⟨_,smooth,_,⟨χ,hu,hc⟩,_⟩,e,he,hr,_⟩ := hπ
  obtain ⟨C,hC,cover⟩ := h0
  let φ := degreeMap G.group k o c
  obtain ⟨θ,hθ,ht⟩ := extend_unitary φ χ hu
  refine ⟨θ.comp φ,mk_degree_twist G.group k o c θ hθ,?_⟩
  have fin := compact_char π χ hc smooth e he (G.group.diagonal k).range hr C hC
  refine (fin.image (fun w : ℂˣ => (w:ℂ) • (1 : Module.End ℂ V))).subset ?_
  rintro _ ⟨z,rfl⟩
  obtain ⟨y,hy,eq⟩ := ht z
  have dz (i) : characterDegree k o (c i) y.val = 0 :=
    congrArg (fun a : Multiplicative (Fin d → ℤ) => a.toAdd i) hy
  refine ⟨χ y, ⟨y,cover _ y.property dz,rfl⟩, ?_⟩
  apply LinearMap.ext
  intro v
  change (χ y : ℂ) • v = (θ (φ z.val) : ℂ) • π z.val v
  rw [hc z v, smul_smul,← Units.val_mul,eq]

def CoversCenter : Prop :=
  ∃ (o : NormalizedOrders F) (d : ℕ) (c : Fin d → RationalCharacter G.group), CompactKernel G.group k o c

theorem normalization_of_cover (h : CoversCenter G k) (hπ : GenericUnitaryCusp G k π) :
    ∃ η : G.group.adelic →* ℂˣ, CenterNormalization k π η := by
  obtain ⟨o,d,c,h⟩ := h
  exact normalize G k π o c h hπ

theorem lattice_of_cover (h : CoversCenter G k) (η : G.group.adelic →* ℂˣ)
    (hn : CenterNormalization k π η) :
    ∃ Λ : CenterLattice G.group k, Λ.subgroup ≤ (twistAction π η).ker ∧
      DiscreteTopology ↥((G.group.diagonal k).range ⊔ Λ.subgroup) := by
  obtain ⟨o,d,c,h⟩ := h
  exact periods_of_degree G.group k (enough G.group k o c h) π η hn

end
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Distinct geometric characters are linearly independent. The evaluation of
degree-bounded polynomials therefore yields only finitely many characters.
The extension of vanishing identities uses the geometric ideal argument
from geometricInclusion in SmoothInductionReciprocity.StandardLevi.
-/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3 MvPolynomial

variable {F : Type} [Field F] {n : ℕ} (H : GroupModel F n)

noncomputable def geometric_character (c : RationalCharacter H) :
    H.geom →* AlgebraicClosure F :=
  (Units.coeHom _).comp (c.χ (AlgebraicClosure F))

def bounded_characters (D : ℕ) : Set (H.geom →* AlgebraicClosure F) :=
  {f | ∃ c : RationalCharacter H, c.p.totalDegree ≤ D ∧ geometric_character H c = f}

theorem finite_geometric_characters (D : ℕ) : (bounded_characters H D).Finite := by
  classical
  let S := bounded_characters H D
  let P := restrictTotalDegree (MatrixSlot n) F D
  let ev : Reg n F →ₗ[F] (H.geom → AlgebraicClosure F) :=
    LinearMap.pi fun g => (MvPolynomial.aeval (entriesInv g.val)).toLinearMap
  choose c hc he using fun f : S => (show ∃ c : RationalCharacter H,
    c.p.totalDegree ≤ D ∧ geometric_character H c = f.val from f.property)
  let p : S → P := fun f => ⟨(c f).p, (mem_restrictTotalDegree _ _ _).mpr (hc f)⟩
  have hg : (ev.comp P.subtype) ∘ p = (fun f : S => ⇑f.val) := by
    funext f g
    change MvPolynomial.aeval (entriesInv g.val) (c f).p = f.val g
    rw [aeval_def, ← (c f).value (AlgebraicClosure F) g]
    exact DFunLike.congr_fun (he f) g
  have hi : LinearIndependent F p := by
    apply LinearIndependent.of_comp (ev.comp P.subtype)
    rw [hg]
    exact ((linearIndependent_monoidHom H.geom (AlgebraicClosure F)).comp
      (fun f : S => f.val) Subtype.val_injective).restrict_scalars' F
  exact Set.finite_coe_iff.mp hi.finite

theorem eval_vanishes (p : Reg n F)
    (hp : ∀ g : H.geom, eval₂ (algebraMap F (AlgebraicClosure F)) (entriesInv g.val) p = 0)
    (K : Type) [Field K] [Algebra F K] (x : H.points K) :
    eval₂ (algebraMap F K) (entriesInv x.val) p = 0 := by
  let L := AlgebraicClosure K
  let f : AlgebraicClosure F →ₐ[F] L := IsAlgClosed.lift
  let i : K →ₐ[F] L := IsScalarTower.toAlgHom F K L
  let y := Matrix.GeneralLinearGroup.map i.toRingHom x.val
  have hy : y ∈ H.points L := (modelBaseChange H i x.val).mpr x.property
  let ev := eval₂Hom f.toRingHom (entriesInv y)
  have he (q : Reg n F) : ev (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) q) =
      eval₂ (algebraMap F L) (entriesInv y) q := by
    unfold ev
    rw [eval₂Hom_map_hom,show f.toRingHom.comp (algebraMap F (AlgebraicClosure F)) =
      algebraMap F L from RingHom.ext fun a => f.commutes a]
    rfl
  have hi : Ideal.span (MvPolynomial.map (algebraMap F (AlgebraicClosure F)) '' H.equations)
      ≤ RingHom.ker ev := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q,hq,rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker,he]
    exact (H.cut L y).mp hy q hq
  have hv : eval₂ (algebraMap F L) (entriesInv y) p = 0 := by
    rw [← he, ← RingHom.mem_ker]
    apply hi
    apply H.geometricIdeal
    intro g hg
    rw [← eval₂_eq_eval_map]
    exact hp ⟨g,hg⟩
  have hen : entriesInv y = i.toRingHom ∘ entriesInv x.val := by
    funext j
    unfold entriesInv y
    rw [← map_inv,Function.comp_apply]
    split <;> rfl
  apply i.injective
  rw [map_zero]
  change i.toRingHom _ = _
  rw [eval₂_comp_right, eval₂_map,
    show i.toRingHom.comp (algebraMap F K) = algebraMap F L from RingHom.ext i.commutes,
    ← hen]
  exact hv

theorem equal_characters {c e : RationalCharacter H}
    (hc : geometric_character H c = geometric_character H e)
    (K : Type) [Field K] [Algebra F K] : c.χ K = e.χ K := by
  apply MonoidHom.ext
  intro x
  apply Units.ext
  rw [c.value K x, e.value K x]
  have h := eval_vanishes H (c.p - e.p) (fun g => by
    rw [eval₂_sub, sub_eq_zero, ← c.value (AlgebraicClosure F) g,
      ← e.value (AlgebraicClosure F) g]
    exact DFunLike.congr_fun hc g) K x
  rwa [eval₂_sub, sub_eq_zero] at h

theorem finite_character_tests (D : ℕ) :
    ∃ (d : ℕ) (c : Fin d → RationalCharacter H), ∀ χ : RationalCharacter H,
      χ.p.totalDegree ≤ D → ∃ i, ∀ v, χ.component v = (c i).component v := by
  classical
  let S := bounded_characters H D
  let _ : Fintype S := (finite_geometric_characters H D).fintype
  let e := Fintype.equivFin S
  choose c hc he using fun f : S => (show ∃ c : RationalCharacter H,
    c.p.totalDegree ≤ D ∧ geometric_character H c = f.val from f.property)
  refine ⟨Fintype.card S, fun i => c (e.symm i), ?_⟩
  intro χ hχ
  let f : S := ⟨geometric_character H χ, χ, hχ, rfl⟩
  refine ⟨e f, fun v => ?_⟩
  simp only [e.symm_apply_apply]
  let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  exact equal_characters H (c := χ) (e := c f) (he f).symm (LocalField v)

end GRNormalization
end

section
open ResearchSupport.Defs.Ramanujan.C3
namespace GRNormalization

variable {F : Type} [Field F] {n : ℕ} (G : QuasiSplitModel F n) (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F]

def BoundedKernel (o : NormalizedOrders F) (D : ℕ) : Prop :=
  ∃ C : Set G.group.adelic, IsCompact C ∧ ∀ z ∈ Subgroup.center G.group.adelic,
    (∀ χ : RationalCharacter G.group, χ.p.totalDegree ≤ D → characterDegree k o χ z = 0) →
      ∃ a ∈ (G.group.diagonal k).range, ∃ b ∈ C, z = a*b

theorem bounded_to_cover {o : NormalizedOrders F} {D : ℕ}
    (bounded : BoundedKernel G k o D) :
    CoversCenter G k := by
  obtain ⟨d,c,hc⟩ := finite_character_tests G.group D
  obtain ⟨C,hC,h⟩ := bounded
  refine ⟨o,d,c,C,hC,?_⟩
  intro z hz zero
  apply h z hz
  intro χ hχ
  obtain ⟨i,hi⟩ := hc χ hχ
  have he : orderAt o χ z = orderAt o (c i) z := by
    funext v
    unfold orderAt
    rw [hi v]
  simpa only [characterDegree,he] using zero i

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Only finitely many rational orbit points are needed on a fixed compact set.
The orbit map has right cosets G b as fibers, so the compact representatives
lie inside the stabilizer and the multiplier belongs to the intersection. -/

namespace GRNormalization
open scoped Pointwise

theorem compact_fiber_cover {A X : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [TopologicalSpace X]
    (Γ G : Subgroup A) (f : A → X) (hf : Continuous f)
    (hfib : ∀ a b, f a = f b ↔ a * b⁻¹ ∈ G)
    (hG : IsClosed (G : Set A))
    (hclosed : IsClosed (f '' (Γ : Set A))) (hdisc : IsDiscrete (f '' (Γ : Set A)))
    (K : Set A) (hK : IsCompact K) :
    ∃ C : Set G, IsCompact C ∧ ∀ g : G, g.val ∈ (Γ : Set A) * K →
      ∃ δ : G, δ.val ∈ Γ ∧ ∃ c ∈ C, g = δ * c := by
  classical
  let T := (f '' K⁻¹) ∩ (f '' (Γ : Set A))
  have ht : T.Finite :=
    ((hK.inv.image hf).inter_right hclosed).finite (hdisc.mono Set.inter_subset_right)
  let _ : Finite T := ht
  have ex (x : T) : ∃ a ∈ Γ, f a = x.val := x.property.2
  choose rep hrep heq using ex
  let C : Set G := (Subtype.val : G → A) ⁻¹' (Set.range rep * K)
  have hc : IsCompact C := hG.isClosedEmbedding_subtypeVal.isCompact_preimage
    ((Set.finite_range rep).isCompact.mul hK)
  refine ⟨C, hc, ?_⟩
  rintro g ⟨a, ha, k, hk, hak⟩
  change a * k = g.val at hak
  have hmatch : f a = f k⁻¹ :=
    (hfib a k⁻¹).mpr (by rw [inv_inv, hak]; exact g.property)
  let x : T := ⟨f a, ⟨k⁻¹, by simpa using hk, hmatch.symm⟩, a, ha, rfl⟩
  have hδ : a * (rep x)⁻¹ ∈ G := (hfib _ _).mp (heq x).symm
  let δ : G := ⟨a * (rep x)⁻¹, hδ⟩
  refine ⟨δ, Γ.mul_mem ha (Γ.inv_mem (hrep x)), δ⁻¹ * g, ?_, (mul_inv_cancel_left δ g).symm⟩
  change (a * (rep x)⁻¹)⁻¹ * g.val ∈ Set.range rep * K
  refine ⟨rep x, Set.mem_range_self x, k, hk, ?_⟩
  rw [← hak, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left]

theorem compact_stabilizer_cover {A X : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [TopologicalSpace X] [T1Space X]
    [MulAction A X] [ContinuousSMul A X] (Γ : Subgroup A) (x : X)
    (hclosed : IsClosed (MulAction.orbit Γ x)) (hdisc : IsDiscrete (MulAction.orbit Γ x))
    (K : Set A) (hK : IsCompact K) :
    let G := MulAction.stabilizer A x
    ∃ C : Set G, IsCompact C ∧ ∀ g : G, g.val ∈ (Γ : Set A) * K →
      ∃ δ : G, δ.val ∈ Γ ∧ ∃ c ∈ C, g = δ * c := by
  let f (a : A) := a⁻¹ • x
  have hf : Continuous f := continuous_inv.smul continuous_const
  have he : f '' (Γ : Set A) = MulAction.orbit Γ x := by
    ext u
    rw [MulAction.mem_orbit_iff]
    constructor
    · rintro ⟨a, ha, rfl⟩
      exact ⟨⟨a⁻¹, Γ.inv_mem ha⟩, rfl⟩
    · rintro ⟨a, rfl⟩
      exact ⟨a.val⁻¹, Γ.inv_mem a.property, by unfold f; rw [inv_inv]; rfl⟩
  have hG : IsClosed (MulAction.stabilizer A x : Set A) :=
    (isClosed_singleton (x := x)).preimage
      (continuous_id.smul continuous_const : Continuous fun a : A => a • x)
  refine compact_fiber_cover Γ (MulAction.stabilizer A x) f hf ?_ hG
    (by rw [he]; exact hclosed) (by rw [he]; exact hdisc) K hK
  intro a b
  rw [MulAction.mem_stabilizer_iff, mul_smul]
  exact inv_smul_eq_iff.trans eq_comm

end GRNormalization
end

section
namespace GRNormalization
open scoped Pointwise
open ResearchSupport.Defs.Ramanujan.C3
variable {F : Type} [Field F] {n : ℕ} (G : QuasiSplitModel F n) (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F]

theorem ambient_to_cover {A X : Type} [Group A] [TopologicalSpace A]
    [IsTopologicalGroup A] [TopologicalSpace X]
    (ρ : G.group.adelic →* A) (emb : Topology.IsClosedEmbedding ρ)
    (Γ : Subgroup A) (diag : Γ.comap ρ = (G.group.diagonal k).range)
    (f : A → X) (cont : Continuous f)
    (fib : ∀ a b, f a = f b ↔ a * b⁻¹ ∈ ρ.range)
    (cl : IsClosed (f '' (Γ : Set A))) (disc : IsDiscrete (f '' (Γ : Set A)))
    (o : NormalizedOrders F) (D : ℕ) (K : Set A) (hK : IsCompact K)
    (bounded : ∀ z ∈ Subgroup.center G.group.adelic,
      (∀ χ : RationalCharacter G.group, χ.p.totalDegree ≤ D → characterDegree k o χ z = 0) →
      ρ z ∈ (Γ : Set A) * K) :
    CoversCenter G k := by
  have closed : IsClosed (ρ.range : Set A) := emb.isClosed_range
  obtain ⟨C,hC,cover⟩ := compact_fiber_cover Γ ρ.range f cont fib closed cl disc K hK
  apply bounded_to_cover G k (o := o) (D := D)
  refine ⟨ρ ⁻¹' (Subtype.val '' C),emb.isCompact_preimage (hC.image continuous_subtype_val),?_⟩
  intro z hz dz
  obtain ⟨δ,hδ,c,hc,e⟩ := cover ⟨ρ z,z,rfl⟩ (bounded z hz dz)
  obtain ⟨a,ha⟩ := δ.property
  obtain ⟨b,hb⟩ := c.property
  refine ⟨a,?_,b,⟨c,hc,hb.symm⟩,?_⟩
  · rw [← diag, Subgroup.mem_comap,ha]
    exact hδ
  · apply emb.injective
    rw [map_mul,ha,hb]
    exact congrArg Subtype.val e
end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
   An embedding at each place that reflects integrality is an embedding
   on restricted products. We work on one cofinite chart at a time.
   The level openness argument follows the two coordinate projections
   used in GeneralizedRamanujan.AdelicGroupTopology. -/
namespace GRNormalization
open Filter Topology
open scoped RestrictedProduct
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3

theorem restricted_embedding {ι : Type} {R S : ι → Type}
    [∀ i, TopologicalSpace (R i)] [∀ i, TopologicalSpace (S i)]
    (A : ∀ i, Set (R i)) (B : ∀ i, Set (S i)) (hB : ∀ i, IsOpen (B i))
    (f : ∀ i, R i → S i) (hf : ∀ i, IsEmbedding (f i))
    (hint : ∀ i x, f i x ∈ B i ↔ x ∈ A i)
    (F : (Πʳ i, [R i, A i]) → (Πʳ i, [S i, B i]))
    (hF : ∀ x i, F x i = f i (x i)) :
    IsEmbedding F := by
  have fc : Continuous F := by
    have ha : ∀ᶠ i in cofinite, Set.MapsTo (f i) (A i) (B i) :=
      Eventually.of_forall fun i x hx => (hint i x).mpr hx
    have e : F = RestrictedProduct.mapAlong R S id tendsto_id f ha := by
      funext x
      apply RestrictedProduct.ext
      intro i
      exact hF x i
    rw [e]
    exact RestrictedProduct.mapAlong_continuous R S id tendsto_id f ha
      (fun i => (hf i).continuous)
  refine IsEmbedding.mk' F ?_ ?_
  · intro x y e
    apply RestrictedProduct.ext
    intro i
    exact (hf i).injective ((hF x i).symm.trans
      ((congrArg (fun z : Πʳ i, [S i, B i] => z i) e).trans (hF y i)))
  intro x
  refine le_antisymm ?_ (show Tendsto F (𝓝 x) (𝓝 (F x)) from fc.continuousAt).le_comap
  let U := {i | x i ∈ A i}
  have hu : cofinite ≤ 𝓟 U := le_principal_iff.mpr x.property
  let j := RestrictedProduct.inclusion R A hu
  let k := RestrictedProduct.inclusion S B hu
  let y : Πʳ i, [R i, A i]_[𝓟 U] := ⟨x.val, fun _ hi => hi⟩
  have hj : IsEmbedding j := RestrictedProduct.isEmbedding_inclusion_principal hu
  have hk : IsOpen (Set.range k) :=
    (RestrictedProduct.isOpenEmbedding_inclusion_principal hB hu).isOpen_range
  have he : F ⁻¹' Set.range k = Set.range j := by
    unfold j k
    rw [RestrictedProduct.range_inclusion, RestrictedProduct.range_inclusion]
    ext t
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, hF, hint]
  have hjm : Set.range j ∈ comap F (𝓝 (F x)) := by
    have hmem : F x ∈ Set.range k :=
      show x ∈ F ⁻¹' Set.range k from he.symm ▸ (show x ∈ Set.range j from ⟨y,rfl⟩)
    rw [← he]
    exact preimage_mem_comap (hk.mem_nhds hmem)
  have hcomp : IsEmbedding (F ∘ j) := by
    refine IsEmbedding.of_comp (fc.comp hj.continuous)
      (RestrictedProduct.continuous_coe (R := S) (A := B) (𝓕 := cofinite)) ?_
    have eq : (fun z : Πʳ i, [S i, B i] => z.val) ∘ (F ∘ j) =
        Pi.map f ∘ (fun z : Πʳ i, [R i, A i]_[𝓟 U] => z.val) := by
      funext t i
      exact hF (j t) i
    change IsEmbedding ((fun z : Πʳ i, [S i, B i] => z.val) ∘ (F ∘ j))
    rw [eq]
    exact (IsEmbedding.piMap hf).comp RestrictedProduct.isEmbedding_coe_of_principal
  apply (comap_le_comap_iff hjm).mp
  rw [comap_comap]
  exact le_of_eq ((hcomp.isInducing.nhds_eq_comap y).symm.trans (hj.isInducing.nhds_eq_comap y))

private theorem gr_level_open {F : Type} [Field F] {n : ℕ} (G : GroupModel F n)
    (v : ResearchSupport.Defs.Ramanujan.Place F) :
    IsOpen (G.level v : Set (G.localPoints v)) := by
  have hO : IsOpen (LocalIntegers v : Set (LocalField v)) := Valued.isOpen_valuationSubring _
  have hval : Continuous (fun a : G.localPoints v => a.val.val) :=
    Units.continuous_val.comp continuous_subtype_val
  have hinv : Continuous (fun a : G.localPoints v => (a.val⁻¹).val) :=
    Units.continuous_coe_inv.comp continuous_subtype_val
  change IsOpen ({g : G.localPoints v | ∀ i j, g.val.val i j ∈ LocalIntegers v} ∩
    {g : G.localPoints v | ∀ i j, (g.val⁻¹).val i j ∈ LocalIntegers v})
  simp only [Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hO.preimage (hval.matrix_elem i j)).inter
    (isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      hO.preimage (hinv.matrix_elem i j))

theorem isEmbedding_adelicMap {F : Type} [Field F] {n : ℕ} {H G : GroupModel F n}
    (h : H.geom ≤ G.geom) : Topology.IsEmbedding (GroupModel.adelicMap h) := by
  refine restricted_embedding (fun v => (H.level v : Set (H.localPoints v)))
    (fun v => (G.level v : Set (G.localPoints v))) (gr_level_open G)
    (fun v => GroupModel.localMap h v) ?_ (fun _ _ => Iff.rfl) _ (fun _ _ => rfl)
  intro v
  refine IsEmbedding.of_comp ?_ (continuous_subtype_val (p := fun a => a ∈ G.localPoints v))
    IsEmbedding.subtypeVal
  exact continuous_subtype_val.subtype_mk _

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The local polynomial argument follows closed_localPoints from
Conjectures.GeneralizedRamanujan.CuspidalLocalFactor. We pull each
equation back along adelic evaluation and intersect over all places. -/

namespace GRNormalization
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3

variable {F : Type} [Field F] {n : ℕ} {H G : GroupModel F n}

theorem mem_range_adelicMap (h : H.geom ≤ G.geom) (g : G.adelic) :
    g ∈ Set.range (GroupModel.adelicMap h) ↔
      ∀ v : ResearchSupport.Defs.Ramanujan.Place F, (g v).val ∈ H.localPoints v := by
  constructor
  · rintro ⟨y, rfl⟩ v
    exact (y v).property
  · intro hg
    let y : H.adelic := ⟨fun v => ⟨(g v).val, hg v⟩, by
      filter_upwards [g.property] with v hv
      exact hv⟩
    refine ⟨y, ?_⟩
    apply RestrictedProduct.ext
    intro v
    exact Subtype.ext rfl

theorem closed_range_adelicMap (h : H.geom ≤ G.geom) :
    IsClosed (Set.range (GroupModel.adelicMap h)) := by
  have eq : Set.range (GroupModel.adelicMap h) =
      ⋂ v : ResearchSupport.Defs.Ramanujan.Place F,
        {g : G.adelic | (g v).val ∈ H.localPoints v} := by
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_range_adelicMap h]
  rw [eq]
  refine isClosed_iInter fun v => ?_
  let : Algebra F (LocalField v) := (embedLocal v).toAlgebra
  have hv : Continuous (fun g : G.adelic => (g v).val) :=
    continuous_subtype_val.comp (RestrictedProduct.continuous_eval v)
  have he : Continuous (fun g : G.adelic => entriesInv (g v).val) := by
    apply continuous_pi
    rintro ⟨b, i, j⟩
    cases b
    · exact (Units.continuous_coe_inv.comp hv).matrix_elem i j
    · exact (Units.continuous_val.comp hv).matrix_elem i j
  have eqv : {g : G.adelic | (g v).val ∈ H.localPoints v} =
      ⋂ p ∈ H.equations, {g : G.adelic | MvPolynomial.eval (entriesInv (g v).val)
        (MvPolynomial.map (algebraMap F (LocalField v)) p) = 0} := by
    ext g
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, ← MvPolynomial.eval₂_eq_eval_map]
    exact H.cut (LocalField v) (g v).val
  rw [eqv]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((MvPolynomial.continuous_eval
    (MvPolynomial.map (algebraMap F (LocalField v)) p)).comp he) continuous_const

end GRNormalization
end

section
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan

theorem rat_disc {F : Type} [Field F] (k : Type) [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] (v : ResearchSupport.Defs.Ramanujan.Place F)
    {m : ℕ} (S : Set (Fin m → Adeles F))
    (rat : ∀ x ∈ S, ∀ i, ∃ a : F, globalDiagonal k a = x i) :
    IsClosed S ∧ IsDiscrete S := by
  let D := (globalDiagonal k (F := F)).toAddMonoidHom.range
  let _ : DiscreteTopology D := diagonalDiscrete v k
  have hD : IsClosed (D : Set (Adeles F)) := AddSubgroup.isClosed_of_discreteTopology
  let f := Pi.map (fun _ : Fin m => (Subtype.val : D → Adeles F))
  have he : Topology.IsClosedEmbedding f :=
    Topology.IsClosedEmbedding.piMap (fun i => hD.isClosedEmbedding_subtypeVal)
  have eq : f '' (f ⁻¹' S) = S := by
    refine Set.image_preimage_eq_of_subset ?_
    intro x hx
    exact ⟨fun i => ⟨x i,rat x hx i⟩,rfl⟩
  rw [← eq]
  exact ⟨he.isClosedMap _ (isClosed_discrete _),
    (show IsDiscrete (f ⁻¹' S) from isDiscrete_iff_discreteTopology.mpr inferInstance).image he.isInducing⟩
end GRNormalization
end

section
namespace GRNormalization
open scoped Pointwise
open ResearchSupport.Defs.Ramanujan ResearchSupport.Defs.Ramanujan.C3
variable {F : Type} [Field F] {n : ℕ} (G : QuasiSplitModel F n) (k : Type) [Field k] [Finite k]
  [Algebra (RatFunc k) F] [FunctionField k F]

theorem algebraic_cover {A : GroupModel F n} (h : G.group.geom ≤ A.geom)
    {m : ℕ} (f : A.adelic → Fin m → Adeles F) (cont : Continuous f)
    (fib : ∀ a b, f a = f b ↔ a * b⁻¹ ∈ (GroupModel.adelicMap h).range)
    (rat : ∀ g : A.points F, ∀ i, ∃ a : F, globalDiagonal k a = f (A.diagonal k g) i)
    (o : NormalizedOrders F) (D : ℕ) (K : Set A.adelic) (hK : IsCompact K)
    (bounded : ∀ z ∈ Subgroup.center G.group.adelic,
      (∀ χ : RationalCharacter G.group, χ.p.totalDegree ≤ D → characterDegree k o χ z = 0) →
      GroupModel.adelicMap h z ∈ ((A.diagonal k).range : Set A.adelic) * K) :
    CoversCenter G k := by
  rcases isEmpty_or_nonempty (ResearchSupport.Defs.Ramanujan.Place F) with h0|hv
  · apply bounded_to_cover G k (o := o) (D := D)
    refine ⟨{1},isCompact_singleton,fun z _ _ => ⟨1,Subgroup.one_mem _,1,rfl,?_⟩⟩
    apply RestrictedProduct.ext
    intro w
    exact isEmptyElim w
  obtain ⟨v⟩ := hv
  let _ := Conjectures.GeneralizedRamanujan.AdelicGroupTopology F n A
  have emb : Topology.IsClosedEmbedding (GroupModel.adelicMap h) :=
    ⟨isEmbedding_adelicMap h,closed_range_adelicMap h⟩
  have hd := rat_disc k v (f '' ((A.diagonal k).range : Set A.adelic)) (by
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩ i
    exact rat x i)
  exact ambient_to_cover G k _ emb _ (GroupModel.preimage_diagonal k h v)
    f cont fib hd.1 hd.2 o D K hK bounded
end GRNormalization
end
end

section
/- SPDX-License-Identifier: Apache-2.0
A rational character takes values in the ideles. The common integral
level is supplied by GRNormalization.level_integral. Passing from the ring to
its units uses the inverse of the input adelic group element. -/
namespace GRNormalization
open ResearchSupport.Defs.Ramanujan Filter

variable {F : Type} [Field F] {n : ℕ} (H : C3.GroupModel F n)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (χ : C3.RationalCharacter H)

noncomputable def charIdele : H.adelic →* (Adeles F)ˣ :=
  let E : H.adelic →* Adeles F :=
    { toFun := fun g => ⟨fun v => (χ.component v (g v)).val, by
        filter_upwards [level_integral H k χ.p, g.property] with v hv hg
        let _ : Algebra F (LocalField v) := (embedLocal v).toAlgebra
        change (χ.χ (LocalField v) (g v) : LocalField v) ∈ LocalIntegers v
        rw [χ.value (LocalField v) (g v)]
        exact hv _ hg⟩
      map_one' := by
        apply RestrictedProduct.ext
        intro v
        change (χ.component v 1).val = 1
        rw [map_one, Units.val_one]
      map_mul' := by
        intro g h
        apply RestrictedProduct.ext
        intro v
        change (χ.component v (g v * h v)).val =
          (χ.component v (g v)).val * (χ.component v (h v)).val
        rw [map_mul, Units.val_mul] }
  E.toHomUnits

theorem charIdele_component (g : H.adelic) (v : Place F) :
    Units.map (RestrictedProduct.evalRingHom (B := LocalIntegers) LocalField v).toMonoidHom
      (charIdele H k χ g) = χ.component v (g v) :=
  Units.ext rfl

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
The row coordinates have a right inverse over the ground field.
Testing every ground-field functional suffices after scalar extension. -/
namespace GRNormalization
open scoped Matrix

theorem row_frame {F ι : Type} [Field F] [Fintype ι] (S : Submodule F (ι → F)) :
    ∃ (m : ℕ) (R : Matrix (Fin m) ι F) (B : Matrix ι (Fin m) F),
      R * B = 1 ∧ (∀ i, R i ∈ S) ∧ ∀ r ∈ S, r ᵥ* B ᵥ* R = r := by
  let m := Module.finrank F S
  let b := Module.finBasis F S
  let R : Matrix (Fin m) ι F := Matrix.of fun i => (b i).val
  have hR : LinearIndependent F R.row :=
    b.linearIndependent.map' S.subtype S.ker_subtype
  obtain ⟨B, hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hR.mulVec_surjective
  refine ⟨m, R, B, hB, fun i => (b i).property, ?_⟩
  have he : (R.vecMulLinear.comp B.vecMulLinear).comp S.subtype = S.subtype := by
    apply b.ext
    intro i
    change ((R * B) * R) i = R i
    rw [hB, Matrix.one_mul]
  exact fun r hr => DFunLike.congr_fun he ⟨r, hr⟩

theorem linear_comp_vecMul_map {F K ι κ : Type} [Field F] [Field K] [Algebra F K]
    [Fintype ι] (ℓ : K →ₗ[F] F) (r : ι → K) (M : Matrix ι κ F) :
    ℓ ∘ (r ᵥ* M.map (algebraMap F K)) = (ℓ ∘ r) ᵥ* M := by
  funext j
  simp only [Function.comp_apply, Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

theorem row_descend {F ι : Type} [Field F] [Fintype ι] {m : ℕ}
    (R : Matrix (Fin m) ι F) (B : Matrix ι (Fin m) F) {K : Type}
    [Field K] [Algebra F K] (r : ι → K)
    (h : ∀ ℓ : K →ₗ[F] F, (ℓ ∘ r) ᵥ* B ᵥ* R = (ℓ ∘ r)) :
    r ᵥ* B.map (algebraMap F K) ᵥ* R.map (algebraMap F K) = r := by
  funext j
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff F _).mp
  intro ℓ
  rw [map_sub, sub_eq_zero]
  have he : ℓ ∘ (r ᵥ* B.map (algebraMap F K) ᵥ* R.map (algebraMap F K)) = ℓ ∘ r := by
    rw [linear_comp_vecMul_map, linear_comp_vecMul_map, h]
  exact congrFun he j

end GRNormalization
end

section
/- SPDX-License-Identifier: Apache-2.0
Apply a base-linear functional separately to each monomial coefficient.
Linearity over the base polynomial ring yields ideal descent. -/
namespace GRNormalization
open MvPolynomial

variable {σ F K : Type} [Field F] [Field K] [Algebra F K] (ℓ : K →ₗ[F] F)

noncomputable def coefficientMap : MvPolynomial σ K →ₗ[F] MvPolynomial σ F :=
  (basisMonomials σ F).repr.symm.toLinearMap ∘ₗ
    Finsupp.mapRange.linearMap ℓ ∘ₗ
      (basisMonomials σ K).repr.toLinearMap.restrictScalars F

theorem coeff_coefficientMap (q : MvPolynomial σ K) (m : σ →₀ ℕ) :
    (coefficientMap ℓ q).coeff m = ℓ (q.coeff m) := rfl

theorem coefficientMap_C (a : K) :
    coefficientMap (σ := σ) ℓ (C a) = C (ℓ a) := by
  classical
  ext m
  rw [coeff_coefficientMap, coeff_C, coeff_C]
  split <;> simp

theorem coefficientMap_mul_map (q : MvPolynomial σ K) (p : MvPolynomial σ F) :
    coefficientMap ℓ (q * MvPolynomial.map (algebraMap F K) p) = coefficientMap ℓ q * p := by
  classical
  ext m
  rw [coeff_coefficientMap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [coeff_map, coeff_coefficientMap, mul_comm, ← Algebra.smul_def,
    map_smul, smul_eq_mul, mul_comm]

theorem coefficientMap_C_mul_map (a : K) (p : MvPolynomial σ F) :
    coefficientMap ℓ (C a * MvPolynomial.map (algebraMap F K) p) = C (ℓ a) * p := by
  rw [coefficientMap_mul_map, coefficientMap_C]

theorem coefficientMap_mem_span {s : Set (MvPolynomial σ F)} {q : MvPolynomial σ K}
    (hq : q ∈ Ideal.span (MvPolynomial.map (algebraMap F K) '' s)) :
    coefficientMap ℓ q ∈ Ideal.span s := by
  suffices h : ∀ r : MvPolynomial σ K, coefficientMap ℓ (r * q) ∈ Ideal.span s by
    simpa using h 1
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨p, hp, rfl⟩ := hp
    intro r
    rw [coefficientMap_mul_map]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span hp)
  | zero => intro r; simp
  | add p q _ _ hp hq =>
    intro r
    rw [mul_add, map_add]
    exact add_mem (hp _) (hq _)
  | smul a p _ hp =>
    intro r
    rw [smul_eq_mul, ← mul_assoc]
    exact hp _

end GRNormalization
end
