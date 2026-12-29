import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.NewtonOrbits
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ScalarObstructions

section WLRatFrob

noncomputable section
open scoped Classical
namespace WL

/-! Transport a coefficient automorphism to the geometric rational line.
Monicity of the denominator lets us read off its fixed subfield. -/

open Polynomial IntermediateField

variable {C L : Type} [Field C] [Field L]

def coeffAut (s : C ≃+* C) : RatFunc C ≃+* RatFunc C :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv s)

theorem coeffAut_poly (s : C ≃+* C) (f : Polynomial C) :
    coeffAut s (algebraMap (Polynomial C) (RatFunc C) f) =
      algebraMap (Polynomial C) (RatFunc C) (f.map (s : C →+* C)) := by
  rw [coeffAut,IsFractionRing.ringEquivOfRingEquiv_algebraMap,mapEquiv_apply]

theorem coeffAut_X (s : C ≃+* C) :
    coeffAut s RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X,coeffAut_poly,map_X]

theorem coeffAut_C (s : C ≃+* C) (a : C) :
    coeffAut s (RatFunc.C a) = RatFunc.C (s a) := by
  rw [← RatFunc.algebraMap_C,coeffAut_poly,map_C,RatFunc.algebraMap_C]
  rfl

theorem coeffAut_fixed (s : C ≃+* C) (a : RatFunc C) (ha : coeffAut s a = a) :
    a.num.map (s : C →+* C) = a.num ∧ a.denom.map (s : C →+* C) = a.denom := by
  have e := congrArg (coeffAut s) (RatFunc.num_div_denom a)
  rw [map_div₀,coeffAut_poly,coeffAut_poly,ha] at e
  have h := RatFunc.denom_div_dvd (a.num.map (s : C →+* C)) (a.denom.map (s : C →+* C))
  rw [e] at h
  have hd := eq_of_monic_of_dvd_of_natDegree_le (RatFunc.monic_denom a)
    ((RatFunc.monic_denom a).map (s : C →+* C)) h natDegree_map_le
  rw [hd] at e
  exact ⟨(mul_right_cancel₀ (RatFunc.denom_ne_zero a)
    ((RatFunc.num_mul_eq_mul_denom_iff (RatFunc.denom_ne_zero a)).mpr e.symm)).symm,hd⟩

variable [Algebra C L] {y : L}

def lineAut (s : C ≃+* C) (hy : Transcendental C y) : C⟮y⟯ ≃+* C⟮y⟯ :=
  let e := (RatFunc.algEquivOfTranscendental y hy).toRingEquiv
  (e.symm.trans (coeffAut s)).trans e

theorem lineAut_ap (s : C ≃+* C) (hy : Transcendental C y) (z : RatFunc C) :
    lineAut s hy (RatFunc.algEquivOfTranscendental y hy z) =
      RatFunc.algEquivOfTranscendental y hy (coeffAut s z) := by
  let e := RatFunc.algEquivOfTranscendental y hy
  change e (coeffAut s (e.symm (e z))) = e (coeffAut s z)
  rw [e.symm_apply_apply]

theorem lineAut_X (s : C ≃+* C) (hy : Transcendental C y) :
    lineAut s hy (AdjoinSimple.gen C y) = AdjoinSimple.gen C y := by
  have e : AdjoinSimple.gen C y = RatFunc.algEquivOfTranscendental y hy RatFunc.X :=
    Subtype.ext (RatFunc.algEquivOfTranscendental_X y hy).symm
  rw [e,lineAut_ap,coeffAut_X]

theorem lineAut_C (s : C ≃+* C) (hy : Transcendental C y) (a : C) :
    lineAut s hy (algebraMap C C⟮y⟯ a) = algebraMap C C⟮y⟯ (s a) := by
  have e (x : C) : algebraMap C C⟮y⟯ x =
      RatFunc.algEquivOfTranscendental y hy (RatFunc.C x) :=
    ((RatFunc.algEquivOfTranscendental y hy).commutes x).symm
  rw [e,lineAut_ap,coeffAut_C,← e]

theorem lineAut_invariant (s : C ≃+* C) (hy : Transcendental C y) (x : C⟮y⟯)
    (hx : lineAut s hy x = x) (g : L ≃+* L) (hgy : g y = y)
    (hgc : ∀ a : C, s a = a → g (algebraMap C L a) = algebraMap C L a) :
    g (x : L) = x := by
  obtain ⟨z,rfl⟩ := (RatFunc.algEquivOfTranscendental y hy).surjective x
  rw [lineAut_ap] at hx
  obtain ⟨hn,hd⟩ := coeffAut_fixed s z ((RatFunc.algEquivOfTranscendental y hy).injective hx)
  have eval_fix (P : Polynomial C) (hP : P.map (s : C →+* C) = P) :
      g (aeval y P) = aeval y P := by
    have he (i : ℕ) := congrArg (fun r : Polynomial C => r.coeff i) hP
    simp only [coeff_map,RingEquiv.coe_toRingHom] at he
    rw [Polynomial.as_sum_range P,map_sum,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← C_mul_X_pow_eq_monomial,map_mul,aeval_C,map_pow,aeval_X,map_mul,map_pow,hgy,hgc _ (he i)]
  rw [RatFunc.algEquivOfTranscendental_apply,map_div₀,eval_fix _ hn,eval_fix _ hd]

theorem lift_line [Module.IsTorsionFree C⟮y⟯ L] [IsAlgClosure C⟮y⟯ L] (s : C ≃+* C) (hy : Transcendental C y) :
    ∃ T : L ≃+* L, T y = y ∧ (∀ a : C, T (algebraMap C L a) = algebraMap C L (s a)) ∧
      (∀ x ∈ C⟮y⟯, T x = x → ∀ g : L ≃+* L, g y = y →
        (∀ a : C, s a = a → g (algebraMap C L a) = algebraMap C L a) → g x = x) := by
  let T := IsAlgClosure.equivOfEquiv L L (lineAut s hy)
  have h (x : C⟮y⟯) : T x = (lineAut s hy x : L) :=
    DFunLike.congr_fun (IsAlgClosure.equivOfEquiv_comp_algebraMap L L (lineAut s hy)) x
  refine ⟨T,?_,fun a => ?_,fun x hx htx g hgy hgc => ?_⟩
  · exact (h (AdjoinSimple.gen C y)).trans (congrArg Subtype.val (lineAut_X s hy))
  · exact (h (algebraMap C C⟮y⟯ a)).trans (congrArg Subtype.val (lineAut_C s hy a))
  · exact lineAut_invariant s hy ⟨x,hx⟩ (Subtype.ext ((h ⟨x,hx⟩).symm.trans htx)) g hgy hgc

end WL

end

end WLRatFrob

section WLFrobDense

noncomputable section
open scoped Classical
namespace WL

/-! The fixed-field criterion for density, with a separate orbit test
for arbitrarily large finite periods. -/

open IntermediateField

variable {F L : Type} [Field F] [Field L] [Algebra F L] [IsGalois F L]

theorem frob_dense (H : Subgroup Gal(L/F)) [H.Normal] (t : Gal(L/F))
    (hf : ∀ a : L, (∀ x ∈ H, x a = a) → t a = a → ∀ x : Gal(L/F), x a = a)
    (U : Subgroup Gal(L/F)) [U.Normal] (ho : IsOpen (U : Set Gal(L/F))) (x : Gal(L/F)) :
    ∃ (h : H) (m : ℕ), QuotientGroup.mk' U x =
      QuotientGroup.mk' U ((h : Gal(L/F)) * t ^ m) := by
  let S := H ⊔ Subgroup.zpowers t
  let P : ClosedSubgroup Gal(L/F) :=
    ⟨S ⊔ U,Subgroup.isClosed_of_isOpen _ (Subgroup.isOpen_mono le_sup_right ho)⟩
  have hall : fixedField P.toSubgroup = ⊥ := by
    apply bot_unique
    intro a ha
    have fix := (mem_fixedField_iff _ _).mp ha
    have hh : H ≤ P.toSubgroup :=
      (show H ≤ S from le_sup_left).trans le_sup_left
    have ht : t ∈ P.toSubgroup :=
      (show Subgroup.zpowers t ≤ S from le_sup_right).trans
        (show S ≤ P.toSubgroup from le_sup_left) (Subgroup.mem_zpowers _)
    rw [← InfiniteGalois.fixedField_bot]
    exact (mem_fixedField_iff _ _).mpr fun g _ => hf a (fun h hh' => fix h (hh hh')) (fix t ht) g
  have hx : x ∈ S ⊔ U := by
    change x ∈ P.toSubgroup
    rw [← InfiniteGalois.fixingSubgroup_fixedField P,hall,fixingSubgroup_bot]
    trivial
  obtain ⟨b,hb,u,hu,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  obtain ⟨h,hh,w,hw,rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hb
  obtain ⟨i,rfl⟩ := Subgroup.mem_zpowers_iff.mp hw
  have : Finite (Gal(L/F) ⧸ U) := U.quotient_finite_of_isOpen ho
  let π := QuotientGroup.mk' U
  have hπ : π u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
  have he : π (t ^ i) ∈ Submonoid.powers (π t) := by
    rw [map_zpow]
    exact (isOfFinOrder_of_finite (π t)).mem_powers_iff_mem_zpowers.mpr
      (Subgroup.mem_zpowers_iff.mpr ⟨i,rfl⟩)
  obtain ⟨m,hm⟩ := (Submonoid.mem_powers_iff _ _).mp he
  refine ⟨⟨h,hh⟩,m,?_⟩
  change π (h * t ^ i * u) = π (h * t ^ m)
  rw [map_mul,hπ,mul_one,map_mul,map_mul,map_pow,hm]

theorem frob_orbit (H : Subgroup Gal(L/F)) (t : Gal(L/F))
    (ht : ∀ n : ℕ, 0 < n → ∃ a : L,
      (∀ i j : ℕ, (t^i) a = (t^j) a → Nat.ModEq n i j) ∧
      ∀ h ∈ H, ∀ i : ℕ, h ((t^i) a) = (t^i) a)
    (n : ℕ) (hn : 0 < n) :
    ∃ V : Subgroup Gal(L/F), V.Normal ∧ IsOpen (V : Set Gal(L/F)) ∧
      ∀ (h k : H) (i j : ℕ), ((h : Gal(L/F)) * t ^ i)⁻¹ * ((k : Gal(L/F)) * t ^ j) ∈ V →
        Nat.ModEq n i j := by
  obtain ⟨a,ha,hfix⟩ := ht n hn
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (stabilizer_isOpen_of_isIntegral (K := F) a) (MulAction.stabilizer Gal(L/F) a).one_mem
  refine ⟨N.toSubgroup,N.isNormal',N.isOpen',fun h k i j he => ha i j ?_⟩
  have h0 : (((h : Gal(L/F)) * t ^ i)⁻¹ * ((k : Gal(L/F)) * t ^ j)) a = a :=
    MulAction.mem_stabilizer_iff.mp (hN he)
  have h1 := congrArg (fun z => ((h : Gal(L/F)) * t ^ i) z) h0
  rw [← AlgEquiv.mul_apply,mul_inv_cancel_left,AlgEquiv.mul_apply,AlgEquiv.mul_apply,
    hfix _ h.property,hfix _ k.property] at h1
  exact h1.symm

end WL

end

end WLFrobDense

section WLGeoBasics

noncomputable section
open scoped Classical
namespace WL

/-! Basic facts on the geometric field and its rational line. -/

open IntermediateField Polynomial

variable {C J L : Type} [Field C] [Field J] [Field L] [Algebra C L]

theorem rat_trdeg (C : Type) [Field C] : Algebra.trdeg C (RatFunc C) = 1 := by
  have := IsLocalization.isAlgebraic (RatFunc C) (nonZeroDivisors (Polynomial C))
  rw [← trdeg_add_eq C (Polynomial C),Polynomial.trdeg_of_isDomain,trdeg_eq_zero,add_zero]

theorem line_trdeg {y : L} (hy : Transcendental C y) : Algebra.trdeg C C⟮y⟯ = 1 := by
  rw [← (RatFunc.algEquivOfTranscendental y hy).trdeg_eq,rat_trdeg]

theorem line_free {y : L} (hy : Transcendental C y) (a : C) : y ≠ algebraMap C L a :=
  fun h => hy (h.symm ▸ isAlgebraic_algebraMap (A := L) a)

theorem const_of_alg [IsAlgClosed C] {a : L} (ha : IsAlgebraic C a) :
    ∃ z : C, algebraMap C L z = a := by
  have h : a ∈ algebraicClosure C L := mem_algebraicClosure_iff.mpr ha
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure C L)] at h
  exact mem_bot.mp h

theorem const_of_power [IsAlgClosed C] {n : ℕ} (hn : 0 < n) {a : L} (ha : a^n = 1) :
    ∃ z : C, algebraMap C L z = a :=
  const_of_alg (IsAlgebraic.of_pow hn (by rw [ha]; exact isAlgebraic_one))

theorem maps_constants [Algebra J C] [IsAlgClosed C] [Algebra.IsAlgebraic J C]
    (g : L ≃+* L) (hg : ∀ b : J, g (algebraMap C L (algebraMap J C b)) =
      algebraMap C L (algebraMap J C b)) (x : C) :
    ∃ z : C, algebraMap C L z = g (algebraMap C L x) := by
  let : Algebra J L := ((algebraMap C L).comp (algebraMap J C)).toAlgebra
  have : IsScalarTower J C L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let u : L →ₐ[J] L := { g.toRingHom with commutes' := hg }
  apply const_of_alg
  exact IsAlgebraic.extendScalars (algebraMap J C).injective
    (IsAlgebraic.algHom u (IsAlgebraic.algebraMap (Algebra.IsAlgebraic.isAlgebraic x)))

theorem line_ext (y : L) (u v : L →+* L) (hy : u y = v y)
    (hc : ∀ a, u (algebraMap C L a) = v (algebraMap C L a)) :
    ∀ x ∈ C⟮y⟯, u x = v x := by
  have e : u.comp (algebraMap C L) = v.comp (algebraMap C L) := RingHom.ext hc
  intro x hx
  obtain ⟨a,b,he⟩ := rational_simple y x hx
  rw [he,map_div₀,map_div₀,hom_eval₂,hom_eval₂,hom_eval₂,hom_eval₂,hy,e]

theorem line_maps (y : L) (u : L →+* L) (hy : u y ∈ C⟮y⟯)
    (hc : ∀ a, u (algebraMap C L a) ∈ C⟮y⟯) :
    ∀ x ∈ C⟮y⟯, u x ∈ C⟮y⟯ := by
  intro x hx
  obtain ⟨a,b,he⟩ := rational_simple y x hx
  have hm (P : Polynomial C) : u (P.eval₂ (algebraMap C L) y) ∈ C⟮y⟯ := by
    induction P using Polynomial.induction_on' with
    | add P Q hP hQ => rw [eval₂_add,map_add]; exact C⟮y⟯.add_mem hP hQ
    | monomial n a =>
      rw [eval₂_monomial,map_mul,map_pow]
      exact C⟮y⟯.mul_mem (hc a) (pow_mem hy n)
  rw [he,map_div₀]
  exact C⟮y⟯.div_mem (hm a) (hm b)

end WL

end

end WLGeoBasics

section WLGeoField

noncomputable section
open scoped Classical
namespace WL

/-! Change the ground field of the geometric line to an arithmetic
subfield without changing its underlying subfield of the closure. -/

open IntermediateField

variable {C F L : Type} [Field C] [Field F] [Field L] [Algebra C L] [Algebra F L]
    {y : L} {s : C ≃+* C}

structure ArithmeticLine (F : Type) [Field F] [Algebra F L] (y : L) (s : C ≃+* C) : Prop where
  transcend : Transcendental C y
  contains : ∀ a : F, algebraMap F L a ∈ C⟮y⟯
  stable : ∀ (g : Gal(L/F)) (a : C), ∃ b : C, algebraMap C L b = g (algebraMap C L a)
  fix_iff : ∀ g : L ≃+* L, (∀ a : F, g (algebraMap F L a) = algebraMap F L a) ↔
    g y = y ∧ ∀ a : C, s a = a → g (algebraMap C L a) = algebraMap C L a

namespace ArithmeticLine

def geo (A : ArithmeticLine F y s) : IntermediateField F L :=
  (C⟮y⟯).toSubfield.toIntermediateField A.contains

theorem gy (A : ArithmeticLine F y s) (g : Gal(L/F)) : g y = y :=
  ((A.fix_iff g.toRingEquiv).mp g.commutes).1

theorem gc (A : ArithmeticLine F y s) (g : Gal(L/F)) (a : C) (ha : s a = a) :
    g (algebraMap C L a) = algebraMap C L a :=
  ((A.fix_iff g.toRingEquiv).mp g.commutes).2 a ha

theorem mem_geo (A : ArithmeticLine F y s) (x : L) : x ∈ A.geo ↔ x ∈ C⟮y⟯ := Iff.rfl

theorem mem_kernel (A : ArithmeticLine F y s) (g : Gal(L/F)) :
    g ∈ A.geo.fixingSubgroup ↔ ∀ a : C, g (algebraMap C L a) = algebraMap C L a := by
  rw [IntermediateField.mem_fixingSubgroup_iff]
  exact ⟨fun h a => h _ (C⟮y⟯.algebraMap_mem a), fun h =>
    line_ext y g.toRingEquiv.toRingHom (RingHom.id _) (A.gy g) h⟩

theorem kernel_normal (A : ArithmeticLine F y s) : A.geo.fixingSubgroup.Normal := by
  refine ⟨fun g hg h => (A.mem_kernel _).mpr fun a => ?_⟩
  obtain ⟨b,hb⟩ := A.stable h⁻¹ a
  rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,← hb,(A.mem_kernel _).mp hg b,hb,
     ← AlgEquiv.mul_apply,mul_inv_cancel,AlgEquiv.one_apply]

theorem map_geo (A : ArithmeticLine F y s) (g : Gal(L/F)) :
    ∀ x ∈ A.geo, g x ∈ A.geo := by
  apply line_maps y g.toRingEquiv.toRingHom
  · change g y ∈ C⟮y⟯
    rw [A.gy g]
    exact mem_adjoin_simple_self C _
  · intro a
    obtain ⟨b,hb⟩ := A.stable g a
    change g (algebraMap C L a) ∈ C⟮y⟯
    rw [← hb]
    exact C⟮y⟯.algebraMap_mem _

variable [IsGalois F L]

theorem fixed (A : ArithmeticLine F y s) (x : L) :
    x ∈ (C⟮y⟯).toSubfield ↔ ∀ g : A.geo.fixingSubgroup, (g : Gal(L/F)) x = x := by
  change x ∈ A.geo ↔ _
  conv_lhs => rw [← InfiniteGalois.fixedField_fixingSubgroup A.geo,mem_fixedField_iff]
  exact ⟨fun h g => h g g.property,fun h g hg => h ⟨g,hg⟩⟩

theorem geometric [IsAlgClosed C] [IsAlgClosed L] [CharZero L]
    (A : ArithmeticLine F y s) (p : ℕ) [Fact p.Prime] :
    H2Pull p (MonoidHom.id A.geo.fixingSubgroup) := by
  apply h2_congr p (PL.fixing_equiv A.geo)
  let : Algebra C A.geo := inferInstanceAs (Algebra C C⟮y⟯)
  apply h2_geom p C A.geo L (line_trdeg A.transcend).le
  intro x hx
  obtain ⟨a,rfl⟩ := const_of_power (C := C) (Fact.out : p.Prime).pos hx
  exact ⟨⟨_,C⟮y⟯.algebraMap_mem a⟩,rfl⟩

end ArithmeticLine

end WL

end

end WLGeoField

section WLGeoFrob

noncomputable section
open scoped Classical
namespace WL

/-! Construct the arithmetic generator and the required procyclic
quotient from the automorphism of the constant field. -/

open IntermediateField

variable {C F J L : Type} [Field C] [Field F] [Field J] [Field L] [Algebra C L] [Algebra F L]
    [Algebra J C] {y : L} {σ : Gal(C/J)} {d : ℕ}

def FullCycles (σ : Gal(C/J)) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ a : C, ∀ i j : ℕ, (σ^i) a = (σ^j) a ↔ Nat.ModEq n i j

theorem FullCycles.power (hσ : FullCycles σ) (hd : 0 < d) : FullCycles (σ^d) := by
  intro n hn
  obtain ⟨a,ha⟩ := hσ (d*n) (Nat.mul_pos hd hn)
  refine ⟨a,fun i j => ?_⟩
  rw [← pow_mul,← pow_mul,ha]
  exact ⟨Nat.ModEq.mul_left_cancel' hd.ne',Nat.ModEq.mul_left' d⟩

namespace ArithmeticLine

variable [IsGalois F L] [IsAlgClosed L]

theorem generator (A : ArithmeticLine F y σ.toRingEquiv) (hσ : FullCycles σ) :
    ∃ t : Gal(L/F), FrobQuot A.geo.fixingSubgroup t ∧
      Line (algebraMap C L) (C⟮y⟯).toSubfield y t.toRingEquiv σ := by
  have : Algebra.IsAlgebraic C⟮y⟯ L := inferInstanceAs (Algebra.IsAlgebraic A.geo L)
  have : Module.IsTorsionFree C⟮y⟯ L := inferInstanceAs (Module.IsTorsionFree A.geo L)
  have : IsAlgClosure C⟮y⟯ L := (isAlgClosure_iff _ _).mpr ⟨inferInstance,inferInstance⟩
  obtain ⟨T,hTy,hTc,hTfix⟩ := lift_line σ.toRingEquiv A.transcend
  let t : Gal(L/F) :=
    { T with
      commutes' := (A.fix_iff T).mpr ⟨hTy,fun a ha =>
        (hTc a).trans (congrArg (algebraMap C L) ha)⟩ }
  have ht (i : ℕ) (a : C) : (t^i) (algebraMap C L a) = algebraMap C L ((σ^i) a) := by
    induction i with
    | zero => rw [pow_zero,pow_zero,AlgEquiv.one_apply,AlgEquiv.one_apply]
    | succ i ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,pow_succ',AlgEquiv.mul_apply]
      exact hTc _
  have hn := A.kernel_normal
  refine ⟨t,⟨hn,InfiniteGalois.fixingSubgroup_isClosed A.geo,frob_dense _ _ ?_,
    frob_orbit _ _ ?_⟩,C⟮y⟯.algebraMap_mem,mem_adjoin_simple_self C y,
    line_free A.transcend,hTy,hTc⟩
  · intro a ha hta g
    exact hTfix a ((A.fixed a).mpr (fun u => ha u u.property)) hta
      g.toRingEquiv (A.gy g) (A.gc g)
  · intro n hn'
    obtain ⟨a,ha⟩ := hσ n hn'
    refine ⟨algebraMap C L a,fun i j h => ?_,fun h hh i => ?_⟩
    · rw [ht,ht] at h
      exact (ha i j).mp ((algebraMap C L).injective h)
    · rw [ht]
      exact (A.mem_kernel _).mp hh _

end ArithmeticLine

end WL

end

end WLGeoFrob

section WLAllowed

noncomputable section
open scoped Classical
namespace WL

/-! A coordinate change on the arithmetic field preserves the constant
quotient of its Galois group, so it acts on the same scalar obstruction. -/

open IntermediateField

variable {C F J L : Type} [Field C] [Field F] [Field J] [Field L] [Algebra C L] [Algebra F L]
    [Algebra J C] {y : L} {σ : Gal(C/J)} {S : L ≃+* L}

structure Allowed (F C : Type) [Field F] [Field C] [Algebra F L] [Algebra C L]
    (allow : (L ≃+* L) → Prop) : Prop where
  refl : allow (RingEquiv.refl L)
  comp : ∀ {S T}, allow S → allow T → allow (S.trans T)
  scalar : ∀ {S}, allow S → ∀ a, S (algebraMap C L a) = algebraMap C L a
  base : ∀ {S}, allow S → ∀ a : F, S (algebraMap F L a) ∈ Set.range (algebraMap F L)

namespace ArithmeticLine

variable {allow : (L ≃+* L) → Prop} [IsGalois F L]

theorem changes (A : ArithmeticLine F y σ.toRingEquiv)
    (h : Allowed F C allow) (t : Gal(L/F))
    (ht : Line (algebraMap C L) (C⟮y⟯).toSubfield y t.toRingEquiv σ) :
    Changes (algebraMap C L) (C⟮y⟯).toSubfield t.toRingEquiv allow := by
  have hy : y ∈ (⊥ : IntermediateField F L) := by
    rw [← InfiniteGalois.fixedField_bot,mem_fixedField_iff]
    exact fun g _ => A.gy g
  obtain ⟨a,ha⟩ := mem_bot.mp hy
  have hSy {S} (hS : allow S) : ∃ b : F, algebraMap F L b = S y := by
    rw [← ha]
    exact h.base hS a
  refine ⟨h.refl,h.comp,h.scalar,fun {S} hS => ?_,fun {S} hS => ?_⟩
  · apply line_maps y S.toRingHom
    · obtain ⟨b,hb⟩ := hSy hS
      exact hb ▸ A.contains b
    · intro c
      exact (h.scalar hS c).symm ▸ C⟮y⟯.algebraMap_mem c
  · apply line_ext y (S.toRingHom.comp t.toRingEquiv.toRingHom)
      (t.toRingEquiv.toRingHom.comp S.toRingHom)
    · change S (t y) = t (S y)
      obtain ⟨b,hb⟩ := hSy hS
      rw [A.gy t,← hb,t.commutes]
    · intro c
      change S (t.toRingEquiv (algebraMap C L c)) = t.toRingEquiv (S (algebraMap C L c))
      rw [ht.scalar,h.scalar hS,h.scalar hS,ht.scalar]

omit [IsGalois F L] in
theorem on_constants (A : ArithmeticLine F y σ.toRingEquiv)
    (hs : ∀ a, S (algebraMap C L a) = algebraMap C L a)
    (f : Gal(L/F) →* Gal(L/F)) (hf : ∀ (g : Gal(L/F)) x, g (S x) = S (f g x))
    (g : Gal(L/F)) (a : C) :
    f g (algebraMap C L a) = g (algebraMap C L a) := by
  obtain ⟨b,hb⟩ := A.stable (f g) a
  have h := hf g (algebraMap C L a)
  rw [hs,← hb,hs] at h
  exact hb.symm.trans h.symm

omit [IsGalois F L] in
theorem compatible (A : ArithmeticLine F y σ.toRingEquiv)
    (hs : ∀ a, S (algebraMap C L a) = algebraMap C L a)
    (f : Gal(L/F) →* Gal(L/F)) (hf : ∀ (g : Gal(L/F)) x, g (S x) = S (f g x))
    (t : Gal(L/F)) :
    (∀ g ∈ A.geo.fixingSubgroup, f g ∈ A.geo.fixingSubgroup) ∧
      f t * t⁻¹ ∈ A.geo.fixingSubgroup := by
  refine ⟨fun g hg => (A.mem_kernel _).mpr fun a => (A.on_constants hs f hf g a).trans
    ((A.mem_kernel _).mp hg a),(A.mem_kernel _).mpr fun a => ?_⟩
  obtain ⟨b,hb⟩ := A.stable t⁻¹ a
  rw [AlgEquiv.mul_apply,← hb,A.on_constants hs f hf,hb,← AlgEquiv.mul_apply,
    mul_inv_cancel,AlgEquiv.one_apply]

end ArithmeticLine

end WL

end

end WLAllowed

section WLGeoSplit

noncomputable section
open scoped Classical
namespace WL

/-! A finite collection of arithmetic scalar lifting problems is solved
by a common change of variable. -/

open IntermediateField

variable {C F J L : Type} [Field C] [Field F] [Field J] [Field L] [Algebra C L] [Algebra F L]
    [Algebra J C] {y : L} {σ : Gal(C/J)} {d e q p : ℕ} [Fact p.Prime]

theorem prime_root_fixed (σ : Gal(C/J)) (hd : p - 1 ∣ d) {a : C} (ha : a^p = 1) :
    (σ^d) a = a := by
  by_cases h : a = 1
  · rw [h,map_one]
  have hp := (Fact.out : p.Prime)
  have : NeZero p := ⟨hp.ne_zero⟩
  have hr : IsPrimitiveRoot a p := by
    apply IsPrimitiveRoot.iff_orderOf.mpr
    exact ((hp.dvd_iff_eq (fun e => h (orderOf_eq_one_iff.mp e))).mp
      (orderOf_dvd_of_pow_eq_one ha)).symm
  obtain ⟨i,hi,hσ⟩ := hr.eq_pow_of_pow_eq_one (ξ := σ a) (by rw [← map_pow,ha,map_one])
  have hc : Nat.Coprime i p := by
    apply Nat.Coprime.symm
    apply hp.coprime_iff_not_dvd.mpr
    rintro ⟨k,rfl⟩
    rw [pow_mul,ha,one_pow] at hσ
    exact h (σ.injective (hσ.symm.trans (map_one _).symm))
  have he (n : ℕ) : (σ^n) a = a^(i^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ',AlgEquiv.mul_apply,ih,map_pow,← hσ,← pow_mul,pow_succ' i]
  have hm := Nat.ModEq.pow_totient hc
  rw [Nat.totient_prime hp] at hm
  obtain ⟨m,rfl⟩ := hd
  have heq := hm.pow m
  rw [← pow_mul,one_pow] at heq
  rw [he,pow_eq_pow_of_modEq heq ha,pow_one]

namespace ArithmeticLine

variable [IsAlgClosed C] [IsAlgClosed L] [CharZero L] [IsGalois F L]

omit [IsGalois F L] [IsAlgClosed L] [CharZero L] in
theorem fixes_mu (A : ArithmeticLine F y (σ^d).toRingEquiv) (hd : p - 1 ∣ d)
    (g : Gal(L/F)) (x : L) (hx : x^p = 1) : g x = x := by
  obtain ⟨a,rfl⟩ := const_of_power (C := C) (Fact.out : p.Prime).pos hx
  apply A.gc
  exact prime_root_fixed σ hd ((algebraMap C L).injective (by rw [map_pow,hx,map_one]))

theorem split_system [Algebra.IsAlgebraic J C] {Γ κ : Type}
    [LinearOrderedCommGroupWithZero Γ] [Field κ] [CharP κ p]
    {v : Valuation C Γ} {allow : (L ≃+* L) → Prop}
    (A : ArithmeticLine F y (σ^d).toRingEquiv) (hc : FullCycles σ)
    (h : Allowed F C allow) (D : Scale p q σ v κ)
    (hd : 0 < d) (hp : p - 1 ∣ d) (he : 0 < e)
    (shift : CanShift v σ q d e (algebraMap C L) y False allow)
    (rev : CanShift v σ q d e (algebraMap C L) y⁻¹ True allow)
    {I : Type} [Finite I] (c : I → Gal(L/F) → Gal(L/F) → ZMod p)
    (hz : ∀ i, Cocycle (c i)) :
    ∃ S : L ≃+* L, allow S ∧ ∀ f : Gal(L/F) →* Gal(L/F), Continuous f →
      (∀ (g : Gal(L/F)) x, g (S x) = S (f g x)) → ∀ i, Splits f (c i) := by
  obtain ⟨t,hq,ht⟩ := A.generator (hc.power hd)
  have ch := A.changes h t ht
  choose u hu hne hs using fun i =>
    scalar_obstruction hq (A.geometric p) (A.fixes_mu hp) A.fixed (A.map_geo t) (c i) (hz i)
  obtain ⟨S,hS,hD⟩ := ch.rational D hd he ht (rational_simple y) shift rev u hu hne
  refine ⟨S,hS,fun f hf hfg i => ?_⟩
  obtain ⟨h1,h2⟩ := A.compatible (h.scalar hS) f hfg t
  refine hs i S ?_ f h1 hf h2 hfg (hD i)
  intro x hx
  obtain ⟨a,rfl⟩ := const_of_power (C := C) (Fact.out : p.Prime).pos hx
  exact h.scalar hS a

end ArithmeticLine

end WL

end

end WLGeoSplit

section WLSystem

noncomputable section
open scoped Classical
namespace WL

/-! Pull the scalar solution back through the isomorphism from the
stabilizer to the Galois group with enlarged base field. -/

section Transfer

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
    {p : ℕ} {c : G → G → ZMod p}

theorem Cocycle.move (hc : Cocycle c) (e : G ≃ₜ* H) :
    Cocycle (fun x y => c (e.symm x) (e.symm y)) := by
  refine ⟨hc.1.comp_continuous ((e.symm.continuous.comp continuous_fst).prodMk
    (e.symm.continuous.comp continuous_snd)),fun x y z => ?_⟩
  dsimp only
  rw [map_mul,map_mul,hc.2]

theorem Splits.move (e : G ≃ₜ* H) (a : G →* G)
    (h : Splits (e.toMonoidHom.comp (a.comp e.symm.toMonoidHom))
      (fun x y => c (e.symm x) (e.symm y))) : Splits a c := by
  obtain ⟨b,hb,he⟩ := h
  refine ⟨b ∘ e,hb.comp_continuous e.continuous,fun x y => ?_⟩
  simp only [Function.comp_apply,map_mul,he]
  change b (e x) + b (e y) + c (e.symm (e (a (e.symm (e x)))))
    (e.symm (e (a (e.symm (e y))))) = _
  simp only [e.symm_apply_apply]

end Transfer

variable {C F J L : Type} [Field C] [Field F] [Field J] [Field L] [Algebra C L] [Algebra F L]
    [Algebra J C] {y : L} {σ : Gal(C/J)} {d e q p : ℕ} [Fact p.Prime]
    {K : IntermediateField F L} {allow : (L ≃+* L) → Prop}

theorem Allowed.restrict_subgroup (h : Allowed K C allow) {S} (hs : allow S)
    (a : Gal(L/F) →* Gal(L/F)) (ha : ∀ (g : Gal(L/F)) x, S (a g x) = g (S x)) :
    ∀ g ∈ K.fixingSubgroup, a g ∈ K.fixingSubgroup := by
  intro g hg
  rw [IntermediateField.mem_fixingSubgroup_iff] at hg ⊢
  intro x hx
  obtain ⟨u,hu⟩ := h.base hs ⟨x,hx⟩
  change (u : L) = S x at hu
  apply S.injective
  rw [ha,← hu,hg _ u.property]

theorem ArithmeticLine.solvable [IsAlgClosed C] [IsAlgClosed L] [CharZero L] [IsGalois F L]
    [Algebra.IsAlgebraic J C] {Γ κ Δ : Type}
    [LinearOrderedCommGroupWithZero Γ] [Field κ] [CharP κ p] [Group Δ] [TopologicalSpace Δ]
    {v : Valuation C Γ} {φ : Δ →* Gal(L/F)}
    {step : (Gal(L/F) →* Gal(L/F)) → (Δ →* Δ) → Prop}
    (A : ArithmeticLine K y (σ^d).toRingEquiv) (hc : FullCycles σ)
    (h : Allowed K C allow) (D : Scale p q σ v κ)
    (hd : 0 < d) (hp : p - 1 ∣ d) (he : 0 < e)
    (shift : CanShift v σ q d e (algebraMap C L) y False allow)
    (rev : CanShift v σ q d e (algebraMap C L) y⁻¹ True allow)
    (ht : Steps φ step) (h1 : H1Onto p (overSubgroup φ K.fixingSubgroup))
    (had : ∀ S, allow S → ∃ a b, step a b ∧ ∀ (g : Gal(L/F)) x, S (a g x) = g (S x)) :
    SolvableOn p φ step K.fixingSubgroup := by
  refine ⟨h1,?_⟩
  intro I _ c hz
  let E := PL.fixing_equiv K
  obtain ⟨S,hs,hS⟩ := A.split_system hc h D hd hp he shift rev
    (fun i x y => c i (E.symm x) (E.symm y)) (fun i => (hz i).move E)
  obtain ⟨a,b,hab,ha⟩ := had _ hs
  have hmem := h.restrict_subgroup hs a ha
  let f := onSubgroup a K.fixingSubgroup hmem
  have hf : Continuous f :=
    ((ht.continuous_left hab).comp continuous_subtype_val).subtype_mk fun g => hmem g g.property
  let B := E.toMonoidHom.comp (f.comp E.symm.toMonoidHom)
  have hB : Continuous B := E.continuous.comp (hf.comp E.symm.continuous)
  have hBS (g : Gal(L/K)) (x : L) : g (S x) = S (B g x) :=
    (ha (E.symm g) x).symm
  exact ⟨a,b,hmem,hab,fun i => Splits.move E f (hS B hB hBS i)⟩

end WL

end

end WLSystem
