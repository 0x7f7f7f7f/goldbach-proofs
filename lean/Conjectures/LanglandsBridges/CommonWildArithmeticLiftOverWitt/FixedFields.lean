import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.CoefficientRings
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ConstantDescent
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.NewtonOrbits
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.TameTests

section WLSeriesOrbit

/-! Orbits of algebraic elements are periodic. All members of such
an orbit have the same valuation when the action preserves the integer ring. -/

namespace WL
open Polynomial in

theorem alg_period {F C : Type} [Field F] [Field C] [Algebra F C] [Algebra.IsAlgebraic F C]
    (σ : Gal(C/F)) (x : C) : ∃ n : ℕ, 2 ≤ n ∧ (σ^n) x = x := by
  have hx (i : ℕ) : (σ^i) x ∈ (minpoly F x).rootSet C := by
    rw [mem_rootSet_of_ne (minpoly.ne_zero (Algebra.IsIntegral.isIntegral _))]
    change aeval ((σ^i).toAlgHom x) (minpoly F x) = _
    rw [aeval_algHom_apply,minpoly.aeval,map_zero]
  obtain ⟨a,b,hab,he⟩ := ((minpoly F x).rootSet_finite C).exists_lt_map_eq_of_forall_mem hx
  have h : (σ^(b-a)) x = x := by
    apply (σ^a).injective
    rw [← AlgEquiv.mul_apply,← pow_add,Nat.add_sub_of_le hab.le,he]
  exact ⟨b-a+(b-a),by omega,by rw [pow_add,AlgEquiv.mul_apply,h,h]⟩

namespace Constants

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [ValuationRing (O W C)] [IsFractionRing (O W C) C]
    [Algebra k₀ (Res W C)] {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem φ_ratio {a : C} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) (he : (c.φ^n) a = a) :
    IsIntegral W (c.φ a / a) := by
  have hi {x : C} (h : IsLocalization.IsInteger (O W C) x) : IsIntegral W x := by
    obtain ⟨u,rfl⟩ := h
    exact u.2
  rcases ValuationRing.isInteger_or_isInteger (O W C) (c.φ a / a) with h|h
  · exact hi h
  rw [inv_div] at h
  have ht (i : ℕ) : IsIntegral W (a / (c.φ^i) a) := by
    induction i with
    | zero => rw [pow_zero,AlgEquiv.one_apply,div_self ha]; exact isIntegral_one
    | succ i ih =>
      have ht := (c.φ_integral_iff _).mpr ih
      rw [map_div₀] at ht
      have hm := (hi h).mul ht
      rw [div_mul_div_cancel₀ ((map_ne_zero c.φ).mpr ha)] at hm
      rw [pow_succ',AlgEquiv.mul_apply]
      exact hm
  have hs := (c.φ_integral_iff _).mpr (ht (n-1))
  rwa [map_div₀,← AlgEquiv.mul_apply,← pow_succ',Nat.sub_add_cancel hn,he] at hs

theorem φ_pow_ratio {a : C} (ha : a ≠ 0) {n : ℕ} (hn : 0 < n) (he : (c.φ^n) a = a)
    (i : ℕ) : IsIntegral W ((c.φ^i) a / a) := by
  induction i with
  | zero => rw [pow_zero,AlgEquiv.one_apply,div_self ha]; exact isIntegral_one
  | succ i ih =>
    have ht := (c.φ_integral_iff _).mpr ih
    rw [map_div₀] at ht
    have hm := ht.mul (c.φ_ratio ha hn he)
    rw [div_mul_div_cancel₀ ((map_ne_zero c.φ).mpr ha)] at hm
    rw [pow_succ',AlgEquiv.mul_apply]
    exact hm

end Constants
end WL

end WLSeriesOrbit

section WLSeriesAverage

/-! A finite orbit sum with a root-of-unity weight gives a fixed
representative of each value. The powers of the weight form an invertible
Vandermonde matrix modulo the maximal ideal. -/

namespace WL
open IsLocalRing

theorem orbit_sum_fixed {F C : Type} [Field F] [Field C] [Algebra F C] (σ : Gal(C/F))
    {n : ℕ} {x : C} (hx : (σ^n) x = x) :
    σ (∑ i : Fin n, (σ^i.val) x) = ∑ i : Fin n, (σ^i.val) x := by
  rw [Fin.sum_univ_eq_sum_range (fun i => (σ^i) x),map_sum]
  simp only [← AlgEquiv.mul_apply,← pow_succ']
  have h := (Finset.sum_range_succ' (fun i => (σ^i) x) n).symm.trans
    (Finset.sum_range_succ (fun i => (σ^i) x) n)
  rw [pow_zero,AlgEquiv.one_apply,hx] at h
  exact add_right_cancel h

theorem vandermonde_unit {A : Type} [CommRing A] [IsLocalRing A] {n : ℕ}
    (v f : Fin n → A) (hv : ∃ i, IsUnit (v i))
    (hf : Function.Injective (fun i => residue A (f i))) :
    ∃ m : ℕ, IsUnit (∑ i, v i * f i ^ m) := by
  by_contra! h
  have ht (j : Fin n) : ∑ i, residue A (v i) * residue A (f i) ^ j.val = 0 := by
    have he := not_not.mp ((residue_ne_zero_iff_isUnit _).not.mpr (h j.val))
    simpa only [map_sum,map_mul,map_pow] using he
  have he := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero
    (v := fun i => residue A (v i)) hf ht
  obtain ⟨i,hi⟩ := hv
  exact (residue_ne_zero_iff_isUnit _).mpr hi (congrFun he i)

theorem unit_ratio {W C : Type} [CommRing W] [Field C] [Algebra W C]
    {a b : C} {u : O W C} (hu : IsUnit u) (he : (u : C) = b / a) :
    b ≠ 0 ∧ a / b ∈ integralClosure W C ∧ b / a ∈ integralClosure W C := by
  have hn : b / a ≠ 0 := he ▸ (hu.map (algebraMap (O W C) C)).ne_zero
  refine ⟨fun hb => hn (by rw [hb,zero_div]),?_,he ▸ u.2⟩
  obtain ⟨v,hv⟩ := hu
  have h : ((↑v⁻¹ : O W C) : C) = a / b := by
    rw [← inv_div,← he,← hv]
    exact (map_units_inv (algebraMap (O W C) C) v)
  exact h ▸ (↑v⁻¹ : O W C).2

namespace Constants

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [ValuationRing (O W C)] [IsFractionRing (O W C) C]
    [Algebra k₀ (Res W C)] {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem fixed_value [Finite k₀] [CharZero C] [IsAlgClosed C] [Algebra.IsAlgebraic F C]
    (a : C) (ha : a ≠ 0) :
    ∃ b : C, c.φ b = b ∧ b ≠ 0 ∧ a / b ∈ integralClosure W C ∧ b / a ∈ integralClosure W C := by
  obtain ⟨n,hn,he⟩ := alg_period c.φ a
  obtain ⟨z,hz,hi⟩ := c.periodic_lift hn
  let v (i : Fin n) : O W C :=
    ⟨(c.φ^i.val) a / a,c.φ_pow_ratio ha (by omega : 0 < n) he i.val⟩
  have hv : ∃ i, IsUnit (v i) := by
    refine ⟨⟨0,by omega⟩,?_⟩
    have h : v ⟨0,by omega⟩ = 1 := by
      apply Subtype.ext
      change (c.φ^0) a / a = 1
      rw [pow_zero,AlgEquiv.one_apply,div_self ha]
    rw [h]
    exact isUnit_one
  obtain ⟨m,hm⟩ := vandermonde_unit v (fun i => (c.Φ^i.val) z) hv hi
  let x := a * (z : C)^m
  have hx : (c.φ^n) x = x := by
    unfold x
    rw [map_mul,map_pow,he,← c.Φ_pow,hz]
  refine ⟨_,orbit_sum_fixed c.φ hx,unit_ratio hm ?_⟩
  change algebraMap (O W C) C _ = _
  rw [map_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,map_pow]
  change (c.φ^i.val) a / a * ((c.Φ^i.val) z : C)^m = _
  unfold x
  rw [c.Φ_pow,map_mul,map_pow,div_mul_eq_mul_div]

end Constants
end WL

end WLSeriesAverage

section WLSeriesScale

/-! The valuation and extended reduction map attached to the common
constant field give the data for the Newton calculation. -/

noncomputable section
namespace WL
open IsLocalRing

def red (W C : Type) [CommRing W] [Field C] [Algebra W C] [IsLocalRing (O W C)] (x : C) :
    Res W C := by
  classical
  exact if hx : x ∈ integralClosure W C then residue (O W C) ⟨x,hx⟩ else 0

theorem red_coe {W C : Type} [CommRing W] [Field C] [Algebra W C] [IsLocalRing (O W C)]
    (x : O W C) : red W C x = residue (O W C) x := by
  unfold red
  exact dite_eq_left x.2

abbrev constantVal (W C : Type) [CommRing W] [Field C] [Algebra W C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C] :=
  ValuationRing.valuation (O W C) C

section
variable {W C : Type} [CommRing W] [Field C] [Algebra W C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C]

theorem constantVal_le_one (x : C) : constantVal W C x ≤ 1 ↔ x ∈ integralClosure W C := by
  constructor
  · intro h
    obtain ⟨y,rfl⟩ := (ValuationRing.mem_integer_iff (O W C) C x).mp h
    exact y.2
  · exact fun h => (ValuationRing.integers (O W C) C).map_le_one ⟨x,h⟩

theorem constantVal_unit (x : O W C) : constantVal W C x = 1 ↔ IsUnit x :=
  (ValuationRing.integers (O W C) C).isUnit_iff_valuation_eq_one.symm

theorem red_unit (x : C) (hx : constantVal W C x = 1) : red W C x ≠ 0 := by
  let y : O W C := ⟨x,(constantVal_le_one _).mp hx.le⟩
  rw [show x = (y : C) from rfl,red_coe,residue_ne_zero_iff_isUnit]
  exact (constantVal_unit y).mp hx

theorem red_sub (x y : C) (hx : constantVal W C x ≤ 1) (hy : constantVal W C y ≤ 1) :
    red W C (x-y) = red W C x - red W C y := by
  let a : O W C := ⟨x,(constantVal_le_one _).mp hx⟩
  let b : O W C := ⟨y,(constantVal_le_one _).mp hy⟩
  change red W C ((a-b : O W C) : C) = red W C a - red W C b
  rw [red_coe,red_coe,red_coe,map_sub]

theorem red_pow (x : C) (hx : constantVal W C x ≤ 1) (n : ℕ) :
    red W C (x^n) = red W C x ^ n := by
  let a : O W C := ⟨x,(constantVal_le_one _).mp hx⟩
  change red W C ((a^n : O W C) : C) = red W C a ^ n
  rw [red_coe,red_coe,map_pow]

theorem same_value {a b : C} (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a / b ∈ integralClosure W C) (hb' : b / a ∈ integralClosure W C) :
    constantVal W C b = constantVal W C a := by
  have h (x y : C) (hy : y ≠ 0) (ht : x / y ∈ integralClosure W C) :
      constantVal W C x ≤ constantVal W C y := by
    rw [← constantVal_le_one,Valuation.map_div,div_le_one₀ ((constantVal W C).pos_iff.mpr hy)] at ht
    exact ht
  exact le_antisymm (h b a ha hb') (h a b hb ha')

end

namespace Constants

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [ValuationRing (O W C)] [IsFractionRing (O W C) C]
    [Algebra k₀ (Res W C)] {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem red_frob (x : C) (hx : constantVal W C x ≤ 1) (i : ℕ) :
    red W C ((c.φ^i) x) = red W C x ^ (Nat.card k₀ ^ i) := by
  let a : O W C := ⟨x,(constantVal_le_one _).mp hx⟩
  rw [show x = (a : C) from rfl,← c.Φ_pow,red_coe,red_coe,c.frob_pow]

def scale {p : ℕ} [Finite k₀] [CharP k₀ p] [CharZero C] [IsAlgClosed C] [Algebra.IsAlgebraic F C] :
    Scale p (Nat.card k₀) c.φ (constantVal W C) (Res W C) where
  qbig := by
    let := Fintype.ofFinite k₀
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  exponent := by
    let := Fintype.ofFinite k₀
    obtain ⟨s,_,hs⟩ := FiniteField.card k₀ p
    exact ⟨s,s.2,Nat.card_eq_fintype_card.trans hs⟩
  rep a ha := by
    obtain ⟨b,hb,hb',h₁,h₂⟩ := c.fixed_value a ha
    exact ⟨b,hb,same_value ha hb' h₁ h₂⟩
  red := WL.red W C
  sub := red_sub
  pow := red_pow
  unit := red_unit
  frob := c.red_frob

end Constants
end WL

end

end WLSeriesScale

section WLSeriesRank

/-! The value group is multiplicatively Archimedean. Both elements
in an Archimedean comparison lie in a finite subextension, where powers
of any nonunit clear all denominators. -/

namespace WL
open IsLocalRing

theorem clear_dvr {D : Type} [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    {E : Type} [Field E] [Algebra D E] [IsFractionRing D E] (x y : E)
    (hx : ¬ IsLocalization.IsInteger D x) : ∃ n : ℕ, IsLocalization.IsInteger D (y / x^n) := by
  obtain ⟨w,hw⟩ := (ValuationRing.isInteger_or_isInteger D x).resolve_left hx
  have hn : ¬ IsUnit w := by
    rintro ⟨u,rfl⟩
    exact hx ⟨↑u⁻¹,by rw [map_units_inv,hw,inv_inv]⟩
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hπw : π ∣ w := by
    rw [← Ideal.mem_span_singleton,← (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ]
    exact hn
  obtain ⟨a,b,hb,rfl⟩ := IsFractionRing.div_surjective D y
  obtain ⟨n,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible
    (nonZeroDivisors.ne_zero hb) hπ
  have h : b ∣ w^n := by
    rw [hu]
    exact ((mul_dvd_right_iff_isUnit (pow_ne_zero n hπ.ne_zero)).mpr u.isUnit).trans
      (pow_dvd_pow_of_dvd hπw _)
  obtain ⟨c,hc⟩ := h
  have hb' : algebraMap D E b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  refine ⟨n,a*c,?_⟩
  rw [map_mul,div_eq_mul_inv _ (x^n),← inv_pow,← hw,← map_pow,hc,map_mul,← mul_assoc,
    div_mul_cancel₀ _ hb']

section
variable {W : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
    (F C : Type) [Field F] [Algebra W F] [IsFractionRing W F]
    [Field C] [Algebra F C] [Algebra W C] [IsScalarTower W F C] [Algebra.IsAlgebraic F C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C]

include F in
theorem power_bound (I : Ideal W) [IsAdicComplete I W] [Finite (W ⧸ I)] (x y : C)
    (hx : 1 < constantVal W C x) :
    ∃ n : ℕ, constantVal W C y ≤ constantVal W C x ^ n := by
  let E := IntermediateField.adjoin F ({x,y} : Set C)
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin
    fun _ _ => Algebra.IsIntegral.isIntegral _
  have := integer_dvr F I E
  have := integer_fraction W F E
  let X : E := ⟨x,IntermediateField.subset_adjoin F {x,y} (by simp)⟩
  let Y : E := ⟨y,IntermediateField.subset_adjoin F {x,y} (by simp)⟩
  have hi {z : E} (hz : IsLocalization.IsInteger (O W E) z) :
      constantVal W C (z : C) ≤ 1 := by
    obtain ⟨a,rfl⟩ := hz
    exact (constantVal_le_one _).mpr
      ((show IsIntegral W (a : E) from a.2).map (E.val.restrictScalars W))
  obtain ⟨n,hn⟩ := clear_dvr (D := O W E) X Y fun h => hx.not_ge (hi h)
  have hm : constantVal W C (y / x^n) ≤ 1 := hi hn
  rw [Valuation.map_div,map_pow,div_le_one₀ (pow_pos (zero_lt_one.trans hx) _)] at hm
  exact ⟨n,hm⟩

include F in
theorem constant_arch (I : Ideal W) [IsAdicComplete I W] [Finite (W ⧸ I)] :
    MulArchimedean (ValuationRing.ValueGroup (O W C) C) := by
  constructor
  rintro ⟨y⟩ ⟨x⟩ hx
  exact power_bound F C I x y hx

end
end WL

end WLSeriesRank

section WLSeriesNorm

/-! A real-valued norm on the common constants. The field operations
are definitionally those of the original constant field. -/

noncomputable section
namespace WL
open IsLocalRing

section
variable {C Γ : Type} [Field C] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation C Γ) (h : Nonempty v.RankOne)

abbrev normOfRank : NontriviallyNormedField C :=
  let V := Valued.mk' v
  let _ : V.v.RankOne := h.some
  Valued.toNontriviallyNormedField C Γ

theorem normOfRank_le_one (x : C) :
    let := normOfRank v h
    ‖x‖ ≤ 1 ↔ v x ≤ 1 := by
  let V := Valued.mk' v
  let hv : V.v.RankOne := h.some
  exact @Valued.toNormedField.norm_le_one_iff C _ Γ _ V hv x

theorem normOfRank_lt_one (x : C) :
    let := normOfRank v h
    ‖x‖ < 1 ↔ v x < 1 := by
  let V := Valued.mk' v
  let hv : V.v.RankOne := h.some
  exact @Valued.toNormedField.norm_lt_one_iff C _ Γ _ V hv x

theorem normOfRank_add (x y : C) :
    let := normOfRank v h
    ‖x+y‖ ≤ max ‖x‖ ‖y‖ := by
  let _ := h.some
  exact v.norm_add_le x y

end

section
variable {p : ℕ} {W k₀ : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CharZero W] [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀] [Finite k₀]
    (F C : Type) [Field F] [Algebra W F] [IsFractionRing W F]
    [Field C] [Algebra F C] [Algebra W C] [IsScalarTower W F C] [Algebra.IsAlgebraic F C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C]
    {r₀ : W →+* k₀} (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})

include F hr₀ hk₀ in
open MonoidWithZeroHom.ValueGroup₀ in
theorem constant_rank : Nonempty (constantVal W C).RankOne := by
  have : IsAdicComplete (RingHom.ker r₀) W := by rw [hk₀]; infer_instance
  have : Finite (W ⧸ RingHom.ker r₀) :=
    Finite.of_injective _ (RingHom.quotientKerEquivOfSurjective hr₀).injective
  have := constant_arch F C (RingHom.ker r₀)
  have hint : (algebraMap W (O W C)).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have : IsLocalHom (algebraMap W (O W C)) := hint.isLocalHom (integer_injective W F C)
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hn : ¬ IsUnit (algebraMap W (O W C) a) := map_nonunit _ _ ha.not_isUnit
  have hv : (constantVal W C).IsNontrivial := by
    refine ⟨algebraMap W C a,(map_ne_zero _).mpr ?_,fun h => hn ((constantVal_unit _).mp h)⟩
    exact (map_ne_zero_iff _ (field_injective W F C)).mpr ha.ne_zero
  exact Valuation.nonempty_rankOne_iff_mulArchimedean.mpr
    (MulArchimedean.comap embedding.toMonoidHom embedding_strictMono)

abbrev constantNorm := normOfRank (constantVal W C) (constant_rank F C hr₀ hk₀)

theorem constantNorm_le_one (x : C) :
    let := constantNorm F C hr₀ hk₀
    ‖x‖ ≤ 1 ↔ x ∈ integralClosure W C :=
  (normOfRank_le_one _ (constant_rank F C hr₀ hk₀) x).trans (constantVal_le_one x)

theorem constantNorm_lt_one (x : C) :
    let := constantNorm F C hr₀ hk₀
    ‖x‖ < 1 ↔ constantVal W C x < 1 :=
  normOfRank_lt_one _ (constant_rank F C hr₀ hk₀) x

theorem constantNorm_add (x y : C) :
    let := constantNorm F C hr₀ hk₀
    ‖x+y‖ ≤ max ‖x‖ ‖y‖ :=
  normOfRank_add _ (constant_rank F C hr₀ hk₀) x y

end
end WL

end

end WLSeriesNorm

section WLSeriesNormLaws

/-! Residue laws for the norm on the common constant field, and the
induced nontrivial norm on any intermediate field. -/

noncomputable section
namespace WL
open IsLocalRing

section
variable {W C : Type} [CommRing W] [NontriviallyNormedField C] [Algebra W C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C]

theorem laws_of_norm_le
    (hu : ∀ x y : C, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (hl : ∀ x : C, ‖x‖ ≤ 1 ↔ x ∈ integralClosure W C)
    (ht : ∀ x : C, ‖x‖ < 1 ↔ constantVal W C x < 1) :
    ResidueLaws (red W C) := by
  refine ⟨hu,?_,?_,?_⟩
  · intro x hx
    let y : O W C := ⟨x,(hl x).mp hx⟩
    have he : red W C x ≠ 0 ↔ constantVal W C x = 1 := by
      rw [show x = (y : C) from rfl,red_coe,residue_ne_zero_iff_isUnit,constantVal_unit]
    rw [ht,lt_iff_le_and_ne,and_iff_right ((constantVal_le_one _).mpr (hl x |>.mp hx)),← not_iff_not]
    exact he.trans not_not.symm
  · intro x y hx hy
    let a : O W C := ⟨x,(hl x).mp hx⟩
    let b : O W C := ⟨y,(hl y).mp hy⟩
    change red W C ((a+b : O W C) : C) = red W C a + red W C b ∧
      red W C ((a*b : O W C) : C) = red W C a * red W C b
    rw [red_coe,red_coe,red_coe,red_coe,map_add,map_mul]
    exact ⟨rfl,rfl⟩
  · intro z
    obtain ⟨x,rfl⟩ := residue_surjective (R := O W C) z
    exact ⟨x,(hl _).mpr x.2,red_coe x⟩

end

section
variable {p : ℕ} {W k₀ : Type} [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CharZero W] [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀] [Finite k₀]
    (F C : Type) [Field F] [Algebra W F] [IsFractionRing W F]
    [Field C] [Algebra F C] [Algebra W C] [IsScalarTower W F C] [Algebra.IsAlgebraic F C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C]
    {r₀ : W →+* k₀} (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})

theorem constant_laws :
    let := constantNorm F C hr₀ hk₀
    ResidueLaws (red W C) := by
  let := constantNorm F C hr₀ hk₀
  exact laws_of_norm_le (constantNorm_add F C hr₀ hk₀)
    (constantNorm_le_one F C hr₀ hk₀) (constantNorm_lt_one F C hr₀ hk₀)

theorem subfield_large (M : IntermediateField F C) :
    let := constantNorm F C hr₀ hk₀
    ∃ x : M, 1 < ‖(x : C)‖ := by
  let := constantNorm F C hr₀ hk₀
  have hint : (algebraMap W (O W C)).IsIntegral := algebraMap_isIntegral_iff.mpr inferInstance
  have : IsLocalHom (algebraMap W (O W C)) := hint.isLocalHom (integer_injective W F C)
  obtain ⟨a,ha⟩ := IsDiscreteValuationRing.exists_irreducible W
  have hn : ¬ IsUnit (algebraMap W (O W C) a) := map_nonunit _ _ ha.not_isUnit
  have he : constantVal W C (algebraMap W C a) ≠ 1 :=
    fun h => hn ((constantVal_unit _).mp h)
  have ha' : ‖algebraMap W C a‖ < 1 :=
    (constantNorm_lt_one F C hr₀ hk₀ _).mpr (lt_of_le_of_ne
      ((constantVal_le_one _).mpr isIntegral_algebraMap) he)
  have ha0 := (map_ne_zero_iff _ (field_injective W F C)).mpr ha.ne_zero
  have hM : algebraMap W C a ∈ M := by
    rw [IsScalarTower.algebraMap_apply W F C]
    exact M.algebraMap_mem _
  refine ⟨⟨_,M.inv_mem hM⟩,?_⟩
  change 1 < ‖(algebraMap W C a)⁻¹‖
  rw [norm_inv,one_lt_inv₀ (norm_pos_iff.mpr ha0)]
  exact ha'

abbrev subfieldNorm (M : IntermediateField F C) : NontriviallyNormedField M :=
  let := constantNorm F C hr₀ hk₀
  { SubfieldClass.toNormedField M with non_trivial := subfield_large F C hr₀ hk₀ M }

end
end WL

end

end WLSeriesNormLaws

section WLSeriesSubfield

/-! Restriction of the common reduction to a Frobenius fixed field.
Surjectivity follows from the embedded unramified coefficient ring. -/

noncomputable section
namespace WL

theorem restrict_laws {M C k K : Type} [NontriviallyNormedField M] [NontriviallyNormedField C]
    [Field k] [Field K] {res : C → K} (h : ResidueLaws res)
    (j : M →+* C) (hn : ∀ x, ‖j x‖ = ‖x‖)
    (κ : k →+* K) (r : M → k) (hr : ∀ x, ‖x‖ ≤ 1 → κ (r x) = res (j x))
    (hs : ∀ a, ∃ x, ‖x‖ ≤ 1 ∧ res (j x) = κ a) : ResidueLaws r := by
  have hu (x y : M) : ‖x+y‖ ≤ max ‖x‖ ‖y‖ := by
    rw [← hn,← hn,← hn,map_add]
    exact h.ultrametric _ _
  refine ⟨hu,?_,?_,?_⟩
  · intro x hx
    rw [← map_eq_zero κ,hr x hx,h.zero_iff _ (by rwa [hn]),hn]
  · intro x y hx hy
    have ha : ‖x+y‖ ≤ 1 := (hu _ _).trans (max_le hx hy)
    have hm : ‖x*y‖ ≤ 1 := by
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans hy
    rw [← κ.injective.eq_iff (a := r (x+y)),← κ.injective.eq_iff (a := r (x*y)),
      map_add,map_mul,hr _ ha,hr _ hm,hr _ hx,hr _ hy,map_add,map_mul]
    exact h.operations _ _ (by rwa [hn]) (by rwa [hn])
  · intro a
    obtain ⟨x,hx,he⟩ := hs a
    exact ⟨x,hx,κ.injective ((hr x hx).trans he)⟩

open IsLocalRing
section
variable {W k₀ F C k : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    [Field k] [Algebra k₀ k]

def subred (M : IntermediateField F C) (κ : k →ₐ[k₀] Res W C) (x : M) : k :=
  Function.invFun κ (red W C (x : C))

theorem Constants.subfield_red [Finite k₀] [Finite k] {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)
    (M : IntermediateField F C) (hm : ∀ x : C, x ∈ M ↔ (c.φ ^ Module.finrank k₀ k) x = x)
    (κ : k →ₐ[k₀] Res W C) (x : M) (hx : (x : C) ∈ integralClosure W C) :
    κ (subred M κ x) = red W C (x : C) := by
  let y : O W C := ⟨x,hx⟩
  apply Function.invFun_eq
  exact (red_coe y).symm ▸ c.fixed_residue_ext κ y ((hm x).mp x.2)

theorem subfield_onto {B : Type} [CommRing B] [Algebra W B] {r : B →+* k}
    (hr : Function.Surjective r) (M : IntermediateField F C)
    (ι : B →ₐ[W] C) (κ : k →ₐ[k₀] Res W C)
    (hικ : ∀ b : B, ∃ h : ι b ∈ integralClosure W C, residue (O W C) ⟨ι b,h⟩ = κ (r b))
    (hι : ∀ b, ι b ∈ M) (a : k) :
    ∃ x : M, (x : C) ∈ integralClosure W C ∧ red W C (x : C) = κ a := by
  obtain ⟨b,rfl⟩ := hr a
  obtain ⟨h,he⟩ := hικ b
  exact ⟨⟨ι b,hι b⟩,h,(red_coe (⟨ι b,h⟩ : O W C)).trans he⟩

end

theorem Constants.subfield_laws {p : ℕ} {W k₀ F C k : Type}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CharZero W] [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀] [Finite k₀]
    [Field F] [Algebra W F] [IsFractionRing W F] [Field C] [Algebra F C] [Algebra W C]
    [IsScalarTower W F C] [Algebra.IsAlgebraic F C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)
    (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})
    [Field k] [Finite k] [Algebra k₀ k] {B : Type} [CommRing B] [Algebra W B] {r : B →+* k}
    (hr : Function.Surjective r) (M : IntermediateField F C)
    (hm : ∀ x : C, x ∈ M ↔ (c.φ ^ Module.finrank k₀ k) x = x)
    (ι : B →ₐ[W] C) (κ : k →ₐ[k₀] Res W C)
    (hικ : ∀ b : B, ∃ h : ι b ∈ integralClosure W C, residue (O W C) ⟨ι b,h⟩ = κ (r b))
    (hιφ : ∀ b, (c.φ ^ Module.finrank k₀ k) (ι b) = ι b) :
    let := subfieldNorm F C hr₀ hk₀ M
    ResidueLaws (subred M κ) := by
  let := constantNorm F C hr₀ hk₀
  let := subfieldNorm F C hr₀ hk₀ M
  have hl (x : M) : ‖x‖ ≤ 1 ↔ (x : C) ∈ integralClosure W C :=
    constantNorm_le_one F C hr₀ hk₀ x
  apply restrict_laws (constant_laws F C hr₀ hk₀) M.val.toRingHom (fun _ => rfl) κ.toRingHom
  · exact fun x hx => c.subfield_red M hm κ x ((hl x).mp hx)
  · intro a
    obtain ⟨x,hx,he⟩ := subfield_onto hr M ι κ hικ (fun b => (hm _).mpr (hιφ b)) a
    exact ⟨x,(hl x).mpr hx,he⟩

end WL

end

end WLSeriesSubfield

section WLSeriesCommon

/-! A single ramified base accommodates any finite family of finite
sets of fixed constants. -/

namespace WL.Constants

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Finite k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem common_base {p : ℕ} [IsDomain W] [IsDiscreteValuationRing W] [CharZero W]
    [IsAdicComplete (Ideal.span {(p : W)}) W] [Algebra W F] [IsFractionRing W F]
    [IsScalarTower W F C] [Algebra.IsAlgebraic F C] {I : Type} [Finite I]
    (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})
    (S₀ : I → Finset C) (hS₀ : ∀ i, ∀ x ∈ S₀ i, c.φ x = x) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra W R) (j : R →ₐ[W] C),
      CommonBase p W R ∧ Function.Injective j ∧ (∀ x : R, c.φ (j x) = j x) ∧
        (∀ i, ∀ x ∈ S₀ i, ∃ u v : R, v ≠ 0 ∧ x = j u / j v) := by
  classical
  let := Fintype.ofFinite I
  let S := Finset.univ.biUnion S₀
  have hs : ∀ x ∈ S, c.φ x = x := by
    intro x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hx
    exact hS₀ i x hi
  obtain ⟨R,hc,hd,ha,j,hR,hj,hf,hr⟩ := c.fixed_base hr₀ hk₀ S hs
  exact ⟨R,hc,hd,ha,j,hR,hj,hf,
    fun i x hx => hr x (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩)⟩

end WL.Constants

end WLSeriesCommon

section WLSeriesFrobField

/-! The fixed fields of Frobenius powers, and elements with any prescribed
positive period. -/

namespace WL
open IsLocalRing

abbrev frobField {F C : Type} [Field F] [Field C] [Algebra F C] (σ : Gal(C/F)) (m : ℕ) :
    IntermediateField F C := FixedBy.intermediateField F C (σ^m)

theorem mem_frobField {F C : Type} [Field F] [Field C] [Algebra F C] (σ : Gal(C/F))
    (m : ℕ) (x : C) : x ∈ frobField σ m ↔ (σ^m) x = x := Iff.rfl

theorem period_mod {F C : Type} [Field F] [Field C] [Algebra F C]
    (σ : Gal(C/F)) {n : ℕ} (hn : 0 < n) (x : C) (hx : (σ^n) x = x)
    (hi : Function.Injective (fun i : Fin n => (σ^i.val) x)) (i j : ℕ) :
    (σ^i) x = (σ^j) x ↔ Nat.ModEq n i j := by
  have h (k : ℕ) : (σ^k) x = (σ^(k % n)) x := by
    conv_lhs => rw [← Nat.mod_add_div k n,pow_add,pow_mul,AlgEquiv.mul_apply,fixed_pow hx]
  rw [h i,h j]
  exact ⟨fun he => congrArg Fin.val
    (hi (a₁ := ⟨i % n,Nat.mod_lt _ hn⟩) (a₂ := ⟨j % n,Nat.mod_lt _ hn⟩) he),
      fun he => congrArg (fun r : ℕ => (σ^r) x) he⟩

namespace Constants

variable {W k₀ F C : Type} [CommRing W] [Field k₀] [Field F] [Field C]
    [Algebra F C] [Algebra W C] [IsLocalRing (O W C)] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)

theorem exact_period [Finite k₀] [IsAlgClosed C] [CharZero C] (n : ℕ) (hn : 0 < n) :
    ∃ x : C, ∀ i j : ℕ, (c.φ^i) x = (c.φ^j) x ↔ Nat.ModEq n i j := by
  by_cases h : n = 1
  · exact ⟨0,fun i j => by simp [h,Nat.ModEq,Nat.mod_one]⟩
  obtain ⟨z,hz,hi⟩ := c.periodic_lift (by omega : 2 ≤ n)
  refine ⟨z,period_mod c.φ hn z ?_ ?_⟩
  · rw [← c.Φ_pow,hz]
  · intro i j he
    apply hi
    apply congrArg (residue (O W C))
    exact Subtype.ext ((c.Φ_pow i.val z).trans (he.trans (c.Φ_pow j.val z).symm))

end Constants
end WL

end WLSeriesFrobField

section WLSeriesDescendFixed

/-! Descend a finite set from a fixed field to a tensor realization
with simultaneous control of all integral elements in the set. -/

namespace WL.Constants
open IsLocalRing
open scoped TensorProduct

variable {p : ℕ} {W k₀ F C k : Type}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CharZero W] [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀] [Finite k₀]
    [Field F] [Algebra W F] [IsFractionRing W F] [Field C] [Algebra F C] [Algebra W C]
    [IsScalarTower W F C] [Algebra.IsAlgebraic F C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)
    (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})
    [Field k] [Finite k] [Algebra k₀ k]

theorem reduced_fixed (M : IntermediateField F C)
    (hm : ∀ x : C, x ∈ M ↔ (c.φ ^ Module.finrank k₀ k) x = x)
    (κ : k →ₐ[k₀] Res W C) (x : M) {y : C} (hy : (x : C) = y) {a : k}
    (h : ∃ h : y ∈ integralClosure W C, residue (O W C) ⟨y,h⟩ = κ a) :
    let := subfieldNorm F C hr₀ hk₀ M
    ‖x‖ ≤ 1 ∧ subred M κ x = a := by
  subst y
  obtain ⟨hx,he⟩ := h
  exact ⟨(constantNorm_le_one F C hr₀ hk₀ x).mpr hx,
    κ.injective ((c.subfield_red M hm κ x hx).trans
      ((red_coe (⟨x,hx⟩ : O W C)).trans he))⟩

theorem descend_fixed [Fact p.Prime] [CharP k₀ p]
    {B : Type} [CommRing B] [IsDomain B] [CharZero B] [IsDiscreteValuationRing B] [Algebra W B]
    [IsAdicComplete (Ideal.span {(p : B)}) B] {r : B →+* k}
    (hr : Function.Surjective r ∧ RingHom.ker r = Ideal.span {(p : B)} ∧
      ∀ w, r (algebraMap W B w) = algebraMap k₀ k (r₀ w))
    (ι : B →ₐ[W] C) (κ : k →ₐ[k₀] Res W C)
    (hικ : ∀ b : B, ∃ h : ι b ∈ integralClosure W C, residue (O W C) ⟨ι b,h⟩ = κ (r b))
    (hιφ : ∀ b, (c.φ ^ Module.finrank k₀ k) (ι b) = ι b)
    (S : Finset (frobField c.φ (Module.finrank k₀ k))) :
    let M := frobField c.φ (Module.finrank k₀ k)
    let := subfieldNorm F C hr₀ hk₀ M
    ∃ S₀ : Finset C, (∀ x ∈ S₀, c.φ x = x) ∧
      ∀ (R : Type) [CommRing R] [IsDomain R] [Algebra W R] (j : R →ₐ[W] C),
        CommonBase p W R → Function.Injective j → (∀ x : R, c.φ (j x) = j x) →
        (∀ x ∈ S₀, ∃ u v : R, v ≠ 0 ∧ x = j u / j v) →
        Nonempty (TensorRealization W R r (subred M κ) S) := by
  classical
  let M := frobField c.φ (Module.finrank k₀ k)
  let := subfieldNorm F C hr₀ hk₀ M
  let S' := S.image M.val
  have hm (x : C) : x ∈ M ↔ (c.φ ^ Module.finrank k₀ k) x = x := Iff.rfl
  have hS' : ∀ x ∈ S', (c.φ ^ Module.finrank k₀ k) x = x := by
    intro x hx
    obtain ⟨y,_,rfl⟩ := Finset.mem_image.mp hx
    exact (hm _).mp y.2
  obtain ⟨S₀,h₀,h⟩ := c.descend hr₀ hr ι κ hικ hιφ S' hS'
  refine ⟨S₀,h₀,?_⟩
  intro R _ _ _ j hR hj hj' hR'
  obtain ⟨ψ,hi,ht,hfix,hfrac⟩ := h R j hj hj' hR'
  have hleft (b : B) : ψ (algebraMap B (B ⊗[W] R) b) = ι b := by
    change ψ (b ⊗ₜ[W] (1 : R)) = _
    rw [ht,map_one,mul_one]
  obtain ⟨s,hb,hs,hc,hl,hz,hd,_,hψ⟩ := tensor_compatible hr₀ hr hR ι κ hικ ψ hi hleft
  obtain ⟨f,hfi,hfw,hfe,hff⟩ := restrict_tensor M S ψ hi (fun t => (hm _).mpr (hfix t))
    (fun x hx => hfrac x (Finset.mem_image.mpr ⟨x,hx,rfl⟩))
  have : CharZero R := charZero_of_injective_algebraMap hR.2.2.2.1
  have : CharP k p := charP_of_injective_algebraMap (algebraMap k₀ k).injective p
  have hred := c.subfield_laws hr₀ hk₀ hr.1 M hm ι κ hικ hιφ
  exact tensor_realize hr.2.1 hR hred S s f hb hs hc hl hd hz hfi hfw
    (fun t => c.reduced_fixed hr₀ hk₀ M hm κ (f t) (hfe t) (hψ t)) hff

end WL.Constants

end WLSeriesDescendFixed

section WLSeriesFamily

/-! A common ramified base for simultaneous finite descent. -/

namespace WL.Constants
open IsLocalRing

variable {p : ℕ} {W k₀ F C : Type}
    [CommRing W] [IsDomain W] [IsDiscreteValuationRing W]
    [CharZero W] [IsAdicComplete (Ideal.span {(p : W)}) W] [Field k₀] [Finite k₀]
    [Field F] [Algebra W F] [IsFractionRing W F] [Field C] [Algebra F C] [Algebra W C]
    [IsScalarTower W F C] [Algebra.IsAlgebraic F C]
    [ValuationRing (O W C)] [IsFractionRing (O W C) C] [Algebra k₀ (Res W C)]
    {r₀ : W →+* k₀} (c : Constants W k₀ F C r₀)
    (hr₀ : Function.Surjective r₀) (hk₀ : RingHom.ker r₀ = Ideal.span {(p : W)})

theorem realize_family [Fact p.Prime] [CharP k₀ p] {I : Type} [Finite I] {k B : I → Type}
    [∀ i, Field (k i)] [∀ i, Finite (k i)] [∀ i, Algebra k₀ (k i)]
    [∀ i, CommRing (B i)] [∀ i, IsDomain (B i)] [∀ i, CharZero (B i)]
    [∀ i, IsDiscreteValuationRing (B i)] [∀ i, Algebra W (B i)]
    [∀ i, IsAdicComplete (Ideal.span {(p : B i)}) (B i)] {r : ∀ i, B i →+* k i}
    (hr : ∀ i, Function.Surjective (r i) ∧ RingHom.ker (r i) = Ideal.span {(p : B i)} ∧
      ∀ w, r i (algebraMap W (B i) w) = algebraMap k₀ (k i) (r₀ w))
    (ι : ∀ i, B i →ₐ[W] C) (κ : ∀ i, k i →ₐ[k₀] Res W C)
    (hικ : ∀ i, ∀ b : B i, ∃ h : ι i b ∈ integralClosure W C, residue (O W C) ⟨ι i b,h⟩ = κ i (r i b))
    (hιφ : ∀ i b, (c.φ ^ Module.finrank k₀ (k i)) (ι i b) = ι i b)
    (S : ∀ i, Finset (frobField c.φ (Module.finrank k₀ (k i)))) :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra W R),
      CommonBase p W R ∧ ∀ i,
        let M := frobField c.φ (Module.finrank k₀ (k i))
        let := subfieldNorm F C hr₀ hk₀ M
        Nonempty (TensorRealization W R (r i) (subred M (κ i)) (S i)) := by
  choose S₀ hS₀ hS using fun i =>
    c.descend_fixed hr₀ hk₀ (hr i) (ι i) (κ i) (hικ i) (hιφ i) (S i)
  obtain ⟨R,hc,hd,ha,j,hR,hj,hf,hj'⟩ := c.common_base hr₀ hk₀ S₀ hS₀
  exact ⟨R,hc,hd,ha,hR,fun i => hS i R j hR hj hf (hj' i)⟩

end WL.Constants

end WLSeriesFamily
