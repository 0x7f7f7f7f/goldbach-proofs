import Mathlib
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Kummer
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.GaussAction
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ParameterChanges
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.ProfiniteGroups
import Conjectures.LanglandsBridges.CommonWildArithmeticLiftOverWitt.RationalApproximation

section WLDiscPrimitive

/-! A separable element with a prescribed open stabilizer.
PL.sep_equiv and PL.sep_equiv_apply from the verified
ProjectiveLiftsAndSelfTwists.Cyclic module identify the Galois groups
of the algebraic and separable closures. -/

namespace WL

open IntermediateField

private theorem primitive_stabilizer {K L : Type} [Field K] [Field L] [Algebra K L]
    [IsGalois K L] (U : Subgroup Gal(L/K)) (ho : IsOpen (U : Set Gal(L/K))) :
    ∃ x : L, ∀ g : Gal(L/K), g x = x ↔ g ∈ U := by
  let J := fixedField U
  have hJ : J.fixingSubgroup = U := fixing_fixed_open U ho
  have : FiniteDimensional K J := (InfiniteGalois.isOpen_iff_finite J).mp (by
    rw [hJ]
    exact ho)
  obtain ⟨u, hu⟩ := Field.exists_primitive_element K J
  have he : adjoin K ({(u : L)} : Set L) = J := by
    rw [← lift_adjoin_simple K J u, hu, lift_top]
  refine ⟨u, fun g => ?_⟩
  rw [← hJ, IntermediateField.mem_fixingSubgroup_iff]
  constructor
  · intro hg x hx
    have h : ∀ y ∈ adjoin K ({(u : L)} : Set L), g • y = y := by
      rw [forall_mem_adjoin_smul_eq_self_iff]
      exact fun y hy => (Set.mem_singleton_iff.mp hy).symm ▸ hg
    exact h x (he.ge hx)
  · exact fun h => h _ u.property

theorem separable_stabilizer {K H : Type} [Field K] [Group H]
    (f : AG K →* H) (hf : IsLocallyConstant f) :
    ∃ u : AlgebraicClosure K, IsSeparable K u ∧ ∀ g, g u = u ↔ f g = 1 := by
  let S := separableClosure K (AlgebraicClosure K)
  let e := PL.sep_equiv K (AlgebraicClosure K)
  let F := f.comp e.symm.toMonoidHom
  have hF : IsLocallyConstant F := hf.comp_continuous e.symm.continuous
  have ho : IsOpen (F.ker : Set Gal(S/K)) := hF {1}
  obtain ⟨u, hu⟩ := primitive_stabilizer F.ker ho
  refine ⟨u, u.property, fun g => ?_⟩
  have he : g (u : AlgebraicClosure K) = u ↔ e g u = u := by
    rw [← PL.sep_equiv_apply K (AlgebraicClosure K) g u]
    exact Subtype.val_injective.eq_iff
  rw [he, hu]
  change f (e.symm (e g)) = 1 ↔ _
  rw [e.symm_apply_apply]

end WL

end WLDiscPrimitive

section WLDiscRootLift

/-! Lift the minimal polynomial of a separable residue element. All roots
of a monic lift lie in the valuation ring and have distinct reductions. -/

namespace WL

open Polynomial

theorem GaussData.lift_residue {M k V Ω : Type} [NontriviallyNormedField M] [Field k]
    {r : M → k} [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω) (hr : ResidueLaws r)
    (z : RatFunc k) : ∃ x : V, ‖algebraMap V Ω x‖ ≤ 1 ∧ D.res (algebraMap V Ω x) = inc z := by
  have hz : z ∈ IntermediateField.adjoin k ({RatFunc.X} : Set (RatFunc k)) := by
    rw [RatFunc.adjoin_X]
    exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction k (motive := fun y _ =>
    ∃ x : V, ‖algebraMap V Ω x‖ ≤ 1 ∧ D.res (algebraMap V Ω x) = inc y)
    ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact ⟨_, by rw [D.ext, D.norm_X], D.var⟩
  · intro a
    obtain ⟨m, hm, rfl⟩ := hr.onto a
    exact ⟨D.b (RatFunc.C m), by rw [D.ext, D.norm_C]; exact hm, D.const _ hm⟩
  · rintro x y _ _ ⟨a, ha, he⟩ ⟨b, hb, hh⟩
    refine ⟨a + b, ?_⟩
    rw [map_add, map_add, (D.laws.operations _ _ ha hb).1, he, hh]
    exact ⟨D.laws.bounded_add ha hb, rfl⟩
  · rintro x _ ⟨a, ha, he⟩
    by_cases hx : x = 0
    · exact ⟨0, by simp, by rw [hx, inv_zero, map_zero, map_zero, D.laws.res_zero]⟩
    have hne : D.res (algebraMap V Ω a) ≠ 0 := fun e => hx (inc.injective (he.symm.trans (e.trans (map_zero inc).symm)))
    have h1 : ‖algebraMap V Ω a‖ = 1 :=
      ha.antisymm (not_lt.mp (fun h => hne ((D.laws.zero_iff _ ha).mpr h)))
    have hi : ‖(algebraMap V Ω a)⁻¹‖ ≤ 1 := by rw [norm_inv, h1, inv_one]
    refine ⟨a⁻¹, by rw [map_inv₀]; exact hi, ?_⟩
    rw [map_inv₀, map_inv₀, ← he, ← one_div (D.res (algebraMap V Ω a)), eq_div_iff hne,
      ← (D.laws.operations _ _ hi ha).2, inv_mul_cancel₀ (norm_ne_zero_iff.mp (by rw [h1]; simp)),
      D.laws.res_one]
  · rintro x y _ _ ⟨a, ha, he⟩ ⟨b, hb, hh⟩
    refine ⟨a * b, ?_⟩
    rw [map_mul, map_mul, (D.laws.operations _ _ ha hb).2, he, hh, norm_mul]
    exact ⟨(mul_le_of_le_one_left (norm_nonneg _) ha).trans hb, rfl⟩

theorem ResidueLaws.lift_separable {V Ω E R : Type} [NontriviallyNormedField V]
    [CompleteSpace V] [NontriviallyNormedField Ω] [Algebra V Ω] [IsAlgClosure V Ω]
    [Field E] [Field R] [Algebra E R] {res : Ω → R}
    (hs : ResidueLaws res) (hv : ∀ x : V, ‖algebraMap V Ω x‖ = ‖x‖)
    (hr : ∀ z : E, ∃ x : V, ‖algebraMap V Ω x‖ ≤ 1 ∧ res (algebraMap V Ω x) = algebraMap E R z)
    {u : R} (hu : IsSeparable E u) :
    ∃ z : Ω, ‖z‖ ≤ 1 ∧ res z = u ∧ ∀ g : Gal(Ω/V), res (g z) = u → g z = z := by
  let := IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm hs.ultrametric
  let A := (NormedField.valuation (K := Ω)).valuationSubring
  let j := algebraMap A Ω
  let B := (algebraMap V Ω).range.comap j
  let i := B.subtype
  let q : A →+* R := {
    toFun := fun y => res y
    map_zero' := hs.res_zero
    map_one' := hs.res_one
    map_add' := fun a b => (hs.operations _ _ a.property b.property).1
    map_mul' := fun a b => (hs.operations _ _ a.property b.property).2 }
  let P := (minpoly E u).map (algebraMap E R)
  have hm : P.Monic := (minpoly.monic hu.isIntegral).map _
  have hl : P ∈ lifts (q.comp i) := by
    rw [lifts_iff_coeff_lifts]
    intro n
    obtain ⟨x, hx, he⟩ := hr ((minpoly E u).coeff n)
    exact ⟨⟨⟨_, hx⟩, x, rfl⟩, he.trans (coeff_map _ _).symm⟩
  obtain ⟨T, hT, _, ht⟩ := lifts_and_degree_eq_and_monic hl hm
  let Q := T.map i
  have he : Q.map q = P := by rw [show Q = T.map i from rfl, Polynomial.map_map, hT]
  have hmQ : Q.Monic := ht.map i
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed V
  have hin : Function.Injective j := IsFractionRing.injective A Ω
  have hsplit : Q.Splits := by
    refine Splits.of_splits_map_of_injective hin (IsAlgClosed.splits _) ?_
    intro a ha
    have hi : IsIntegral A a := ⟨Q, hmQ, (mem_aroots'.mp ha).2⟩
    exact (isIntegrallyClosed_iff Ω).mp (inferInstance : IsIntegrallyClosed A) hi
  have hroots : P.roots = Q.roots.map q :=
    he ▸ hsplit.roots_map_of_ne_zero (he.symm ▸ hm.ne_zero)
  have hsep : P.Separable := Separable.map hu
  have hn := nodup_roots hsep
  have hu' : u ∈ P.roots := mem_aroots'.mpr ⟨hm.ne_zero, minpoly.aeval E u⟩
  rw [hroots] at hn hu'
  obtain ⟨z, hz, hzu⟩ := Multiset.mem_map.mp hu'
  refine ⟨j z, z.property, hzu, ?_⟩
  intro g hg
  let y : A := ⟨g (j z), (aut_norm hv _ _).le.trans z.property⟩
  have hgj : g.toRingEquiv.toRingHom.comp (j.comp i) = j.comp i := by
    apply RingHom.ext
    intro a
    obtain ⟨x, hx⟩ := a.property
    change g (j a.val) = j a.val
    rw [← hx, g.commutes]
  have hfix : (Q.map j).map g.toRingEquiv.toRingHom = Q.map j := by
    have heq : Q.map j = T.map (j.comp i) := Polynomial.map_map i j T
    rw [heq, Polynomial.map_map, hgj]
  have hy : y ∈ Q.roots := by
    apply (mem_roots hmQ.ne_zero).mpr
    apply hin
    change j (Q.eval y) = j 0
    rw [map_zero, ← eval_map_apply]
    change (Q.map j).eval (g.toRingEquiv.toRingHom (j z)) = 0
    rw [← hfix, eval_map_apply, eval_map_apply, (mem_roots hmQ.ne_zero).mp hz, map_zero, map_zero]
  exact congrArg j (Multiset.inj_on_of_nodup_map hn _ hy _ hz (hg.trans hzu.symm))

end WL

end WLDiscRootLift

section WLDiscGenerator

/-! An integral orbit whose reductions separate the finite quotient.
Approximation is made inside the fixed field of the global kernel. -/

namespace WL

theorem orbit_eq_of_kernel {K H : Type} [Field K] [Group H]
    {f : AG K →* H} {x : AlgebraicClosure K} (hx : ∀ g, f g = 1 → g x = x)
    {g t : AG K} (h : f g = f t) : g x = t x := by
  have hfix := hx (t⁻¹ * g) (by rw [map_mul, map_inv, h, inv_mul_cancel])
  exact t.symm.injective (hfix.trans (t.symm_apply_apply _).symm)

theorem orbit_eq_iff_kernel {K H : Type} [Field K] [Group H]
    {f : AG K →* H} {x : AlgebraicClosure K} (hx : ∀ g, g x = x ↔ f g = 1)
    (g t : AG K) : g x = t x ↔ f g = f t := by
  refine ⟨fun h => ?_, orbit_eq_of_kernel (fun g => (hx g).mpr)⟩
  have hh := (hx (t⁻¹ * g)).mp (by
    change t.symm (g x) = x
    rw [h, t.symm_apply_apply])
  rw [map_mul, map_inv, inv_mul_eq_one] at hh
  exact hh.symm

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
variable [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
variable [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)

theorem dense_j (x : V) : algebraMap V Ω x ∈
    closure (Set.range fun z : RatFunc M => D.j (inc z)) := by
  have hc : Continuous (algebraMap V Ω) :=
    (Isometry.of_dist_eq (f := algebraMap V Ω) fun a b => by
      rw [dist_eq_norm, ← map_sub, D.ext, dist_eq_norm]).continuous
  apply closure_mono _ (mem_closure_image hc.continuousAt (D.dense x))
  rintro _ ⟨_, ⟨z, rfl⟩, rfl⟩
  exact ⟨z, D.comm _⟩

theorem generator [CharZero M] (hr : ResidueLaws r)
    (φ : Gal(Ω/V) →* AG (RatFunc M)) (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (ν : Gal(Ω/V) →* AG (RatFunc k))
    (hν : ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x)) (hνs : Function.Surjective ν)
    {H : Type} [Group H] (h : AG (RatFunc M) →* H) (hl : IsLocallyConstant h)
    (f₀ : AG (RatFunc k) →* H) (hf : IsLocallyConstant f₀) (hfs : Function.Surjective f₀)
    (he : ∀ g, h (φ g) = f₀ (ν g)) :
    ∃ x : AlgebraicClosure (RatFunc M), (∀ g, h g = 1 → g x = x) ∧
      (∀ g : AG (RatFunc M), ‖D.j (g x)‖ ≤ 1) ∧
      ∀ g g' : AG (RatFunc M), D.res (D.j (g x)) = D.res (D.j (g' x)) ↔ h g = h g' := by
  have : CharZero V := charZero_of_injective_ringHom (D.b.comp RatFunc.C).injective
  obtain ⟨u, hu, hu'⟩ := separable_stabilizer f₀ hf
  obtain ⟨z, hz, hzu, hfix⟩ := D.laws.lift_separable D.ext (D.lift_residue hr) hu
  obtain ⟨S, K, hS, hK, hd⟩ := compositum_dense D.j φ
    (fun g x => (hφ g x).symm) D.dense_j h.ker (hl {1})
  have hmem : z ∈ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, hK, IntermediateField.mem_fixedField_iff]
    intro g hg
    apply hfix
    rw [hν g z hz, hzu, hu', ← he]
    exact hg
  obtain ⟨x, hx⟩ := hd ⟨z, hmem⟩ 1 zero_lt_one
  change ‖z - D.j x‖ < 1 at hx
  have hb : ‖D.j x‖ ≤ 1 := by
    have h' := D.laws.bounded_add hz (show ‖-(z - D.j x)‖ ≤ 1 by rw [norm_neg]; exact hx.le)
    rwa [neg_sub, add_sub_cancel] at h'
  have hrx : D.res (D.j x) = u := ((D.laws.equal_iff hz hb).mpr hx).symm.trans hzu
  have hxfix (g : AG (RatFunc M)) (hg : h g = 1) : g x = x :=
    (IntermediateField.mem_fixingSubgroup_iff S g).mp (hS.symm ▸ hg) _ x.property
  have horb (g : AG (RatFunc M)) : ∃ t : Gal(Ω/V), g x = φ t x ∧ h g = f₀ (ν t) := by
    obtain ⟨t, ht⟩ := hfs.comp hνs (h g)
    have ht' : h g = f₀ (ν t) := ht.symm
    exact ⟨t, orbit_eq_of_kernel hxfix (ht'.trans (he t).symm), ht'⟩
  refine ⟨x, hxfix, fun g => ?_, fun g g' => ?_⟩
  · obtain ⟨t, ht, _⟩ := horb g
    rw [ht, hφ, aut_norm D.ext]
    exact hb
  · obtain ⟨t, ht, ht'⟩ := horb g
    obtain ⟨s, hs, hs'⟩ := horb g'
    rw [ht, hs, ht', hs', hφ, hφ, hν _ _ hb, hν _ _ hb, hrx]
    exact orbit_eq_iff_kernel hu' _ _

end GaussData
end WL

end WLDiscGenerator

section WLMoves

noncomputable section
open scoped Classical
namespace WL

/-! The exponent used in the obstruction calculation can always
be chosen to respect the tame-coordinate rotations. -/

namespace Scale

variable {C J Γ κ : Type} [Field C] [Field J] [Algebra J C]
    [LinearOrderedCommGroupWithZero Γ] [Field κ] {p q m d e n : ℕ} [Fact p.Prime]
    {σ : Gal(C/J)} {v : Valuation C Γ}

theorem exponent_data (D : Scale p q σ v κ) (hm : 0 < m) (hd : 0 < d)
    (hpe : ¬p ∣ e) (hn : 0 < n) (hnd : e.totient ∣ n) :
    1 < q^(m*d*n) ∧ e ∣ q^(m*d*n) - 1 := by
  have h := one_lt_pow₀ D.qbig (Nat.mul_pos (Nat.mul_pos hm hd) hn).ne'
  refine ⟨h,(Nat.modEq_iff_dvd' h.le).mp ?_⟩
  obtain ⟨l,_,hl⟩ := D.exponent
  have hq : q.Coprime e := by
    rw [hl]
    exact ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpe).pow_left l
  obtain ⟨a,ha⟩ := dvd_mul_of_dvd_right hnd (m*d)
  rw [ha,pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow_totient hq).symm.pow a

end Scale

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
variable {C : Type} [Field C] [Algebra M C] [Algebra C (RL M)]
    [IsAlgClosed C] [Algebra.IsAlgebraic M C] {e : ℕ} {y z : RL M}
    {φ : Gal(Ω/V) →* AG (RatFunc M)} {ν : Gal(Ω/V) →* AG (RatFunc k)}
variable {J Γ κ : Type} [Field J] [Algebra J C] [Algebra.IsAlgebraic J C]
    [LinearOrderedCommGroupWithZero Γ] [Field κ] {p q m d : ℕ} [Fact p.Prime]
    {σ : Gal(C/J)} {v : Valuation C Γ}

omit [Algebra.IsAlgebraic J C] in
theorem shifts (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (hr : ResidueLaws r) (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a))
    (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (hν : ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x))
    (he : 0 < e) (hx : y^e = inc RatFunc.X)
    (hm : 0 < m) (hmq : q^m = Nat.card k) (sc : Scale p q σ v κ)
    (hrep : ∀ b : C, σ b = b → v b ≤ 1 → ∃ a : M, algebraMap M C a = b ∧
      ‖a‖ ≤ 1 ∧ (v b < 1 → ‖a‖ < 1)) (hd : 0 < d) (hpe : ¬p ∣ e) :
    CanShift v σ q (m*d) e.totient (algebraMap C (RL M)) y False (permits C E φ ν y) ∧
    CanShift v σ q (m*d) e.totient (algebraMap C (RL M)) y⁻¹ True (permits C E φ ν y) := by
  have hq (n : ℕ) : q^(m*d*n) = Nat.card k ^ (d*n) := by
    rw [Nat.mul_assoc,pow_mul,hmq]
  constructor
  · intro n hn hnd b hb hv _
    obtain ⟨hQ,l,hl⟩ := sc.exponent_data hm hd hpe hn hnd
    obtain ⟨c,rfl,hc',_⟩ := hrep b hb hv
    rw [hc]
    exact D.move_direct E hr hc hφ hν he hx hQ (hq n) hl c hc'
  · intro n hn hnd b hb hv hsmall
    obtain ⟨hQ,l,hl⟩ := sc.exponent_data hm hd hpe hn hnd
    obtain ⟨c,rfl,_,hc'⟩ := hrep b hb hv
    rw [hc]
    exact D.move_reverse E hr hc hφ hν he hx hQ (hq n) hl c (hc' (hsmall trivial))

end GaussData

end WL

end

end WLMoves

section WLDiscNear

/-! Approximation for a single power equation and separation of finite
multipliers at a nonzero vector. -/

namespace WL

open Polynomial

variable {L Ω : Type} [Field L] [NormedField Ω]

theorem near_power [IsAlgClosed L] {p : ℕ} (hp : 0 < p) (j : L →+* Ω)
    (β : Ω) (y : L) (ε : ℝ) (hε : 0 < ε) (h : ‖β ^ p - j y‖ < ε ^ p) :
    ∃ x : L, x ^ p = y ∧ ‖β - j x‖ < ε := by
  let P : L[X] := X ^ p - C y
  have hm : P.Monic := monic_X_pow_sub_C y hp.ne'
  have hs : P.Splits := IsAlgClosed.splits P
  have hd : P.roots.card = p := hs.natDegree_eq_card_roots.symm.trans (natDegree_X_pow_sub_C _)
  have he : β ^ p - j y = (P.roots.map fun x => β - j x).prod := by
    have hh := congrArg (eval₂RingHom j β) (hs.eq_prod_roots_of_monic hm)
    rw [← P.roots.prod_hom' (eval₂RingHom j β) (fun x => X - C x)] at hh
    simpa only [P, coe_eval₂RingHom, eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_C] using hh
  by_contra! hn
  have hl (x : L) (hx : x ∈ P.roots) : ε ≤ ‖β - j x‖ := by
    have hh := (mem_roots hm.ne_zero).mp hx
    exact hn x (by simpa [P, IsRoot, sub_eq_zero] using hh)
  have hle := Multiset.prod_map_le_prod_map₀ (fun _ : L => ε)
    (fun x => ‖β - j x‖) (fun _ _ => hε.le) hl
  rw [Multiset.map_const', Multiset.prod_replicate, hd] at hle
  apply h.not_ge
  rw [he]
  change ε ^ p ≤ NormedField.toMulRingNorm Ω (P.roots.map fun x => β - j x).prod
  rw [← P.roots.prod_hom' (NormedField.toMulRingNorm Ω) (fun x => β - j x)]
  exact hle

theorem separate_multipliers {I : Type} [Finite I] (k : I → Ω) (hk : Function.Injective k)
    {β : Ω} (hβ : β ≠ 0) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ ‖β‖ ∧
      ∀ (x : Ω) (a b : I), ‖β - x‖ < ε → ‖k b * β - k a * x‖ < ε → a = b := by
  let T := fun a b : I => {z : Ω × Ω | k b * β - k a * z.1 = z.2 → a = b}
  have ho (a b : I) : IsOpen (T a b) := by
    by_cases h : a = b
    · simp [T, h]
    · simp only [T, h, imp_false]
      exact isOpen_ne_fun (continuous_const.sub (continuous_const.mul continuous_fst))
        continuous_snd
  have hmem : (β, (0 : Ω)) ∈ ⋂ a, ⋂ b, T a b := by
    apply Set.mem_iInter₂.mpr
    intro a b he
    exact (hk (mul_right_cancel₀ hβ (sub_eq_zero.mp he))).symm
  have hopen := isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite (ho a)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hmem)
  refine ⟨min δ ‖β‖, lt_min hδ (norm_pos_iff.mpr hβ), min_le_right _ _, ?_⟩
  intro x a b hx hy
  have hm : (x, k b * β - k a * x) ∈ Metric.ball (β, 0) δ := by
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, dist_comm x, dist_eq_norm, dist_zero_right]
    exact ⟨lt_of_lt_of_le hx (min_le_left _ _), lt_of_lt_of_le hy (min_le_left _ _)⟩
  exact Set.mem_iInter₂.mp (hball hm) a b rfl

end WL

end WLDiscNear

section WLDiscKummer

/-! Kummer approximation. The verified ProjectiveLiftsAndSelfTwists.Kummer
module supplies PL.Kum.eigenchar for the local eigenvector and
PL.Kum.locally_const for point evaluation on the global subgroup. -/

namespace WL

variable {p : ℕ} [Fact p.Prime]
variable {F V L Ω : Type} [Field F] [Field V] [Field L] [NormedField Ω]
variable [Algebra F L] [Algebra V Ω]

private theorem root_ratio [Algebra.IsAlgebraic F L]
    (U : Subgroup Gal(L/F)) (hμ : ∀ g ∈ U, ∀ x : L, x ^ p = 1 → g x = x)
    (α : L) (hα : α ≠ 0) (hfix : ∀ g ∈ U, g (α ^ p) = α ^ p) :
    ∃ b : U →* rootsOfUnity p L, IsLocallyConstant b ∧
      ∀ g : U, (g : Gal(L/F)) α = (b g).val.val * α := by
  let b : U → rootsOfUnity p L := fun g =>
    rootsOfUnity.mkOfPowEq ((g : Gal(L/F)) α / α) (n := p) (by
      rw [div_pow, ← map_pow, hfix g g.property, div_self (pow_ne_zero _ hα)])
  have he (g : U) : (g : Gal(L/F)) α = (b g).val.val * α := (div_mul_cancel₀ _ hα).symm
  have hm (g h : U) : b (g * h) = b g * b h := by
    apply rootsOfUnity.coe_injective
    apply mul_right_cancel₀ hα
    change (b (g * h)).val.val * α = (b g).val.val * (b h).val.val * α
    rw [← he]
    change (g : Gal(L/F)) ((h : Gal(L/F)) α) = _
    have hf := hμ g g.property (b h).val.val ((mem_rootsOfUnity' p _).mp (b h).property)
    rw [he h, map_mul, hf, he g]
    ac_rfl
  refine ⟨MonoidHom.mk' b hm, ?_, he⟩
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  refine ((PL.Kum.locally_const U α).eventually_eq g).mono ?_
  intro h hh
  apply rootsOfUnity.coe_injective
  exact congrArg (fun y => y / α) hh

omit [Fact p.Prime] in
private theorem local_eigen (j : L →+* Ω) (φ : Gal(Ω/V) →* Gal(L/F))
    (hφ : ∀ g x, g (j x) = j (φ g x)) (U : Subgroup Gal(L/F))
    (hμ : ∀ g ∈ U, ∀ x : L, x ^ p = 1 → g x = x)
    (c : U.comap φ →* rootsOfUnity p L) (hc : IsLocallyConstant c) :
    ∃ β : Ω, β ≠ 0 ∧
      (∀ g : U.comap φ, (g : Gal(Ω/V)) β = j (c g).val.val * β) ∧
      ∀ g ∈ U.comap φ, g (β ^ p) = β ^ p := by
  let d : rootsOfUnity p L →* Ωˣ := (Units.map j.toMonoidHom).comp (rootsOfUnity p L).subtype
  have hd (g h : U.comap φ) :
      (g : Gal(Ω/V)) ((d.comp c h : Ωˣ) : Ω) = ((d.comp c h : Ωˣ) : Ω) := by
    change (g : Gal(Ω/V)) (j (c h).val.val) = j (c h).val.val
    rw [hφ, hμ _ g.property _ ((mem_rootsOfUnity' p _).mp (c h).property)]
  obtain ⟨β, hβ, he⟩ := PL.Kum.eigenchar (d.comp c) (hc.comp d) hd
  refine ⟨β, hβ, he, ?_⟩
  intro g hg
  have hh : g β = j (c ⟨g, hg⟩).val.val * β := he ⟨g, hg⟩
  rw [map_pow, hh, mul_pow, ← map_pow,
    (mem_rootsOfUnity' p _).mp (c ⟨g, hg⟩).property, map_one, one_mul]


theorem mixed_h1 [CharZero L] [Algebra.IsAlgebraic F L] [IsAlgClosed L] [IsGalois V Ω]
    (j : L →+* Ω) (φ : Gal(Ω/V) →* Gal(L/F))
    (hφ : ∀ g x, g (j x) = j (φ g x))
    (hd : ∀ a : V, algebraMap V Ω a ∈ closure (Set.range fun b : F => j (algebraMap F L b)))
    (hn : ∀ g : Gal(Ω/V), ∀ x, ‖g x‖ = ‖x‖)
    (U : Subgroup Gal(L/F)) (ho : IsOpen (U : Set Gal(L/F)))
    (hμ : ∀ g ∈ U, ∀ x : L, x ^ p = 1 → g x = x) : H1Onto p (overSubgroup φ U) := by
  obtain ⟨S, K, hS, hK, hdense⟩ := compositum_dense j φ hφ hd U ho
  have hz : Nat.card (Multiplicative (ZMod p)) = p := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  let e : Multiplicative (ZMod p) ≃* rootsOfUnity p L :=
    mulEquivOfPrimeCardEq hz (HasEnoughRootsOfUnity.natCard_rootsOfUnity L p)
  let k := fun a : rootsOfUnity p L => j a.val.val
  have hk : Function.Injective k := j.injective.comp rootsOfUnity.coe_injective
  intro χ hχ
  let c := e.toMonoidHom.comp χ
  obtain ⟨β, hβ, he, hpow⟩ := local_eigen j φ hφ U hμ c (hχ.comp e)
  have hmem : β ^ p ∈ K := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup K, hK, IntermediateField.mem_fixedField_iff]
    exact hpow
  obtain ⟨ε, hε, hεβ, hsep⟩ := separate_multipliers k hk hβ
  obtain ⟨y, hy⟩ := hdense ⟨β ^ p, hmem⟩ (ε ^ p) (pow_pos hε p)
  obtain ⟨α, hαy, hnear⟩ := near_power (NeZero.pos p) j β (y : L) ε hε hy
  have hα : α ≠ 0 := by
    intro heq
    rw [heq, map_zero, sub_zero] at hnear
    exact hnear.not_ge hεβ
  have hfix (g : Gal(L/F)) (hg : g ∈ U) : g (α ^ p) = α ^ p := by
    rw [hαy]
    exact (IntermediateField.mem_fixingSubgroup_iff S g).mp (hS.symm ▸ hg) _ y.property
  obtain ⟨b, hb, hact⟩ := root_ratio U hμ α hα hfix
  refine ⟨e.symm.toMonoidHom.comp b, hb.comp e.symm, ?_⟩
  intro g
  apply e.symm_apply_eq.mpr
  have hval : (g : Gal(Ω/V)) (j α) = k (b (overSubgroup φ U g)) * j α := by
    rw [hφ]
    change j (((overSubgroup φ U g : U) : Gal(L/F)) α) = _
    rw [hact, map_mul]
  apply hsep (j α) _ _ hnear
  change ‖j (c g).val.val * β - k (b (overSubgroup φ U g)) * j α‖ < ε
  rw [← he, ← hval, ← map_sub, hn]
  exact hnear

end WL

end WLDiscKummer

section WLSolver

noncomputable section
open scoped Classical
namespace WL

/-! Both local cohomological conditions for a tame stabilizer. -/

namespace GaussData

variable {M k V Ω : Type} [NontriviallyNormedField M] [Field k] {r : M → k}
    [NontriviallyNormedField V] [CompleteSpace V] [NontriviallyNormedField Ω]
    [Algebra V Ω] [IsAlgClosure V Ω] (D : GaussData r V Ω)
variable {C : Type} [Field C] [Algebra M C] [Algebra C (RL M)]
    [IsAlgClosed C] [Algebra.IsAlgebraic M C] {e : ℕ} {y z : RL M}
    {φ : Gal(Ω/V) →* AG (RatFunc M)} {ν : Gal(Ω/V) →* AG (RatFunc k)}
variable {J Γ κ : Type} [Field J] [Algebra J C] [Algebra.IsAlgebraic J C]
    [LinearOrderedCommGroupWithZero Γ] [Field κ] {p q m d : ℕ} [Fact p.Prime]
    {σ : Gal(C/J)} {v : Valuation C Γ}
variable [CharZero M] [Finite k] [CharP κ p]

theorem solver (E : Type) [Field E] [Algebra (PowerSeries k) E] [IsFractionRing (PowerSeries k) E]
    (hr : ResidueLaws r) (hc : ∀ a : M,
      algebraMap C (RL M) (algebraMap M C a) = inc (RatFunc.C a))
    (hφ : ∀ g x, D.j (φ g x) = g (D.j x))
    (hν : ∀ g x, ‖x‖ ≤ 1 → D.res (g x) = ν g (D.res x))
    (he : 0 < e) (hx : y^e = inc RatFunc.X)
    (hm : 0 < m) (hmq : q^m = Nat.card k) (sc : Scale p q σ v κ)
    (hrep : ∀ b : C, σ b = b → v b ≤ 1 → ∃ a : M, algebraMap M C a = b ∧
      ‖a‖ ≤ 1 ∧ (v b < 1 → ‖a‖ < 1)) (hd : 0 < d) (hpe : ¬p ∣ e) (hp : p-1 ∣ d)
    (cycles : FullCycles σ) {η : C}
    (hη : ∀ a : C, a ∈ IntermediateField.adjoin M {η} ↔ (σ^(m*d)) a = a)
    (ho : IsOpen ((lineField y η).fixingSubgroup : Set (AG (RatFunc M)))) :
    SolvableOn p φ (moved C E φ ν y) (lineField y η).fixingSubgroup := by
  have : CharZero V := charZero_of_injective_ringHom (D.b.comp RatFunc.C).injective
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed V
  have tow : RatTower y η (σ^(m*d)).toRingEquiv e := ⟨hc,hx,hη⟩
  have A := tow.arithmetic
  have hpd : p-1 ∣ m*d := dvd_mul_of_dvd_right hp _
  obtain ⟨s,t⟩ := D.shifts E hr hc hφ hν he hx hm hmq sc hrep hd hpe
  apply A.solvable cycles (Motion.allowed tow E φ ν) sc (Nat.mul_pos hm hd) hpd
    (Nat.totient_pos.mpr he) s t (Motion.steps C E φ ν y)
  · apply mixed_h1 D.j φ (fun g x => (hφ g x).symm) D.dense_j (aut_norm D.ext) _ ho
    intro g hg
    exact A.fixes_mu hpd (PL.fixing_equiv (lineField y η) ⟨g,hg⟩)
  · rintro S ⟨a,b,h⟩
    exact ⟨a,b,⟨S,h⟩,h.pull⟩

end GaussData

end WL

end

end WLSolver
