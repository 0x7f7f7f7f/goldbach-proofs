import Conjectures.Goldbach.MomoseSplitCartanIntegrality.IsogenyReduction
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.TateExpansion
import Mathlib.NumberTheory.Padics.Hensel

-- SPDX-License-Identifier: Apache-2.0

/-!
Stage 1 (`SplitCartanData`):
From the Split-Cartan Galois hypothesis on `E[p]` (`37 ≤ p`), extract:
1. Two complementary order-`p` torsion generators `P_U, P_V : Geom E` whose
   unordered pair of cyclic subgroups is `Gal(ℚ̄/ℚ)`-invariant.
2. Rational symmetric coefficients `s_rat, p_rat : ℚ` for the quotient
   `j`-invariants `j_U, j_V : L` (`j_U + j_V = s_rat`, `j_U * j_V = p_rat`).
3. At any odd prime `ℓ > 2` with `ℓ ∣ E.j.den`, the local Tate dichotomy:
   - Subcase A: `∃ s : ℚ_[ℓ], s ≠ 0 ∧ ‖s‖ < 1 ∧ TateUnit.j (s^p) = E.j` and
     the quadratic `Q(X) = X^2 - s_rat X + p_rat` vanishes at `j(s^(p^2))` and `j(s)`.
   - Subcase B: `ℓ ≠ p` and `∃ s₁ s₂ : ℂ_[ℓ]`, `s₁ ≠ 0`, `‖s₁‖ ≤ ℓ⁻¹`,
     `s₁^p = s₂^p`, `s₁ ≠ s₂`, `TateUnit.j (s₁^p) = E.j`, and `Q` vanishes at
     `j(s₁)` and `j(s₂)`.
-/

section SplitCartanAlgebra

open WeierstrassCurve WeierstrassCurve.Affine MazurLine MazurQuotient MazurTate TateCurvesTheta
open scoped Classical

noncomputable section

namespace SplitCartan

/-- Galois action on `p`-torsion matching the exact frozen theorem statement. -/
def torsionSubgroup (p : ℕ) (E : WeierstrassCurve ℚ) :
    AddSubgroup (E.toAffine.baseChange L).Point :=
  ((p : ℤ) • AddMonoidHom.id (E.toAffine.baseChange L).Point).ker

def torsionAct (p : ℕ) (E : WeierstrassCurve ℚ) (g : G)
    (P : torsionSubgroup p E) : torsionSubgroup p E :=
  let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
  ⟨h P.val, by
    change (p : ℤ) • h P.val = 0
    rw [← map_zsmul, show (p : ℤ) • P.val = 0 from P.property, map_zero]⟩

/-- Unordered pair of complementary order-`p` subgroups preserved by `Gal(ℚ̄/ℚ)`. -/
structure GeneratorPair (p : ℕ) (E : WeierstrassCurve ℚ) where
  P : Geom E
  Q : Geom E
  ordP : addOrderOf P = p
  ordQ : addOrderOf Q = p
  distinct : AddSubgroup.zmultiples P ≠ AddSubgroup.zmultiples Q
  galois : ∀ g : G,
    (act E g P ∈ AddSubgroup.zmultiples P ∧ act E g Q ∈ AddSubgroup.zmultiples Q) ∨
    (act E g P ∈ AddSubgroup.zmultiples Q ∧ act E g Q ∈ AddSubgroup.zmultiples P)

private theorem span_singleton_of_isCompl {p : ℕ} [Fact p.Prime]
    {U V : Submodule (ZMod p) (Fin 2 → ZMod p)}
    {u v : Fin 2 → ZMod p}
    (hUV : IsCompl U V) (hu : u ∈ U) (hu0 : u ≠ 0) (hv : v ∈ V) (hv0 : v ≠ 0) :
    U = Submodule.span (ZMod p) {u} ∧ V = Submodule.span (ZMod p) {v} := by
  have hsum : Module.finrank (ZMod p) U + Module.finrank (ZMod p) V = 2 := by
    rw [Submodule.finrank_add_eq_of_isCompl hUV]
    simp
  have hU : 1 ≤ Module.finrank (ZMod p) U := by
    rw [← finrank_span_singleton (K := ZMod p) hu0]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu))
  have hV : 1 ≤ Module.finrank (ZMod p) V := by
    rw [← finrank_span_singleton (K := ZMod p) hv0]
    exact Submodule.finrank_mono (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
  exact ⟨eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hu hu0,
    eq_span_singleton_of_mem_of_finrank_eq_one (by omega) hv hv0⟩

theorem generatorPair_of_splitCartan {p : ℕ} (hp : p.Prime) {E : WeierstrassCurve ℚ}
    (h : ∃ (e : torsionSubgroup p E ≃+ (Fin 2 → ZMod p))
      (U V : Submodule (ZMod p) (Fin 2 → ZMod p)),
      U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V ∧
      ∀ g : G,
        let sends (D R : Submodule (ZMod p) (Fin 2 → ZMod p)) :=
          ∀ v ∈ D, e (torsionAct p E g (e.symm v)) ∈ R
        (sends U U ∧ sends V V) ∨ (sends U V ∧ sends V U)) :
    Nonempty (GeneratorPair p E) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, U, V, hU, hV, hUV, hgal⟩ := h
  obtain ⟨u, huU, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  obtain ⟨hUspan, hVspan⟩ := span_singleton_of_isCompl hUV huU hu0 hvV hv0
  let P : Geom E := (e.symm u).val
  let Q : Geom E := (e.symm v).val
  have hord {x : Fin 2 → ZMod p} (hx0 : x ≠ 0) : addOrderOf (e.symm x).val = p := by
    have hkill : p • (e.symm x).val = 0 := by
      simpa only [natCast_zsmul] using (show (p : ℤ) • (e.symm x).val = 0 from (e.symm x).property)
    have hne : (e.symm x).val ≠ 0 := by
      intro hz
      have hz' : e.symm x = 0 := Subtype.ext hz
      exact hx0 (by simpa using congrArg e hz')
    have hdvd : addOrderOf (e.symm x).val ∣ p := addOrderOf_dvd_of_nsmul_eq_zero hkill
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · have h0 := addOrderOf_nsmul_eq_zero (x := (e.symm x).val)
      rw [h1, one_nsmul] at h0
      exact (hne h0).elim
    · exact hp'
  have hdist : AddSubgroup.zmultiples P ≠ AddSubgroup.zmultiples Q := by
    intro heq
    have hmem : P ∈ AddSubgroup.zmultiples Q := by
      rw [← heq]
      exact AddSubgroup.mem_zmultiples P
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hmem
    have hsub : k • e.symm v = e.symm u := Subtype.ext hk
    have hu' : u = (k : ZMod p) • v := by
      have h1 := congrArg e hsub
      rw [map_zsmul, e.apply_symm_apply, e.apply_symm_apply] at h1
      rw [← h1]
      funext i
      simp [zsmul_eq_mul]
    have hbot : u ∈ U ⊓ V := ⟨huU, hu' ▸ V.smul_mem (k : ZMod p) hvV⟩
    rw [hUV.disjoint.eq_bot] at hbot
    exact hu0 hbot
  have hmap_line {x y : Fin 2 → ZMod p} {D R : Submodule (ZMod p) (Fin 2 → ZMod p)}
      (hxD : x ∈ D) (hR : R = Submodule.span (ZMod p) {y}) (g : G)
      (hs : ∀ w ∈ D, e (torsionAct p E g (e.symm w)) ∈ R) :
      act E g (e.symm x).val ∈ AddSubgroup.zmultiples (e.symm y).val := by
    have hmem : e (torsionAct p E g (e.symm x)) ∈ Submodule.span (ZMod p) {y} :=
      hR ▸ hs x hxD
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hmem
    have hsmul : a • y = a.val • y := by
      funext i
      simp [nsmul_eq_mul]
    rw [hsmul] at ha
    have h1 := congrArg e.symm ha
    rw [map_nsmul, e.symm_apply_apply] at h1
    have h2 : act E g (e.symm x).val = (a.val : ℤ) • (e.symm y).val := by
      rw [natCast_zsmul]
      exact (congrArg Subtype.val h1).symm
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(a.val : ℤ), h2.symm⟩
  refine ⟨⟨P, Q, hord hu0, hord hv0, hdist, fun g => ?_⟩⟩
  rcases hgal g with ⟨hUU, hVV⟩ | ⟨hUV', hVU'⟩
  · exact Or.inl ⟨hmap_line huU hUspan g hUU, hmap_line hvV hVspan g hVV⟩
  · exact Or.inr ⟨hmap_line huU hVspan g hUV', hmap_line hvV hUspan g hVU'⟩

end SplitCartan

end

end SplitCartanAlgebra

section PadicQuadratic

open TateCurvesTheta Polynomial
open scoped Classical

noncomputable section

namespace SplitCartan

variable {ℓ : ℕ} [hℓp : Fact ℓ.Prime]

/-- In `ℚ_[ℓ]` (`2 < ℓ`), any `1 - c` with `‖c‖ < 1` is a square. -/
theorem exists_sq_eq_one_sub (hℓ : 2 < ℓ) {c : ℚ_[ℓ]} (hc : ‖c‖ < 1) :
    ∃ d : ℚ_[ℓ], d ^ 2 = 1 - c := by
  let c₀ : ℤ_[ℓ] := ⟨c, hc.le⟩
  let F : Polynomial ℤ_[ℓ] := X ^ 2 - C (1 - c₀)
  have hF1 : F.aeval (1 : ℤ_[ℓ]) = c₀ := by
    simp [F]
  have hderiv : F.derivative = C (2 : ℤ_[ℓ]) * X := by
    simp [F, map_ofNat]
    ring
  have hF'1 : F.derivative.aeval (1 : ℤ_[ℓ]) = (2 : ℤ_[ℓ]) := by
    simp [hderiv]
  have h2norm : ‖(2 : ℤ_[ℓ])‖ = 1 := by
    have hcop : Nat.Coprime 2 ℓ :=
      (Nat.coprime_primes Nat.prime_two hℓp.out).mpr (by omega)
    change ‖((2 : ℤ_[ℓ]) : ℚ_[ℓ])‖ = 1
    rw [show ((2 : ℤ_[ℓ]) : ℚ_[ℓ]) = ((2 : ℕ) : ℚ_[ℓ]) by norm_cast]
    exact (Padic.norm_natCast_eq_one_iff (p := ℓ)).mpr hcop.symm
  have hnorm : ‖F.aeval (1 : ℤ_[ℓ])‖ < ‖F.derivative.aeval (1 : ℤ_[ℓ])‖ ^ 2 := by
    rw [hF1, hF'1, h2norm, one_pow]
    exact hc
  obtain ⟨z, hz, -, -, -⟩ := hensels_lemma hnorm
  refine ⟨(z : ℚ_[ℓ]), ?_⟩
  have hz' : z ^ 2 - (1 - c₀) = 0 := by simpa [F] using hz
  have hmap := congrArg (algebraMap ℤ_[ℓ] ℚ_[ℓ]) hz'
  rw [map_sub, map_pow, map_sub, map_one, map_zero] at hmap
  exact sub_eq_zero.mp hmap

/-- If two roots `r₁, r₂ ∈ ℂ_[ℓ]` of a quadratic over `ℚ_[ℓ]` (`2 < ℓ`) have distinct norms,
then both roots lie in `ℚ_[ℓ]`. -/
theorem quad_roots_in_padic_of_ne_norm (hℓ : 2 < ℓ) {a b : ℚ_[ℓ]} {r₁ r₂ : ℂ_[ℓ]}
    (hsum : r₁ + r₂ = algebraMap ℚ_[ℓ] ℂ_[ℓ] a)
    (hprod : r₁ * r₂ = algebraMap ℚ_[ℓ] ℂ_[ℓ] b)
    (hne : ‖r₁‖ ≠ ‖r₂‖) :
    (∃ x : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ_[ℓ] x = r₁) ∧
    (∃ y : ℚ_[ℓ], algebraMap ℚ_[ℓ] ℂ_[ℓ] y = r₂) := by
  have ha_norm : ‖a‖ = max ‖r₁‖ ‖r₂‖ := by
    rw [← norm_algebraMap' ℂ_[ℓ] a, ← hsum, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne]
  have ha_pos : 0 < ‖a‖ := by
    rw [ha_norm]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact lt_of_le_of_lt (norm_nonneg r₁) (hlt.trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (norm_nonneg r₂) (hgt.trans_le (le_max_left _ _))
  have ha0 : a ≠ 0 := norm_pos_iff.mp ha_pos
  have hb_lt : ‖b‖ < ‖a‖ ^ 2 := by
    rw [← norm_algebraMap' ℂ_[ℓ] b, ← hprod, norm_mul, ha_norm]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [max_eq_right hlt.le, sq]
      exact mul_lt_mul_of_pos_right hlt (lt_of_le_of_lt (norm_nonneg r₁) hlt)
    · rw [max_eq_left hgt.le, sq]
      exact mul_lt_mul_of_pos_left hgt (lt_of_le_of_lt (norm_nonneg r₂) hgt)
  have h4norm : ‖(4 : ℚ_[ℓ])‖ = 1 := by
    have hcop : Nat.Coprime 4 ℓ := by
      rw [show (4 : ℕ) = 2 ^ 2 by norm_num]
      exact ((Nat.coprime_primes Nat.prime_two hℓp.out).mpr (by omega)).pow_left 2
    simpa only [Nat.cast_ofNat] using (Padic.norm_natCast_eq_one_iff (p := ℓ)).mpr hcop.symm
  let c : ℚ_[ℓ] := 4 * b / a ^ 2
  have hc : ‖c‖ < 1 := by
    simp only [c, norm_div, norm_mul, norm_pow, h4norm, one_mul]
    exact (div_lt_one (pow_pos ha_pos 2)).mpr hb_lt
  obtain ⟨d, hd⟩ := exists_sq_eq_one_sub hℓ hc
  let x₁ : ℚ_[ℓ] := a * (1 + d) / 2
  let x₂ : ℚ_[ℓ] := a * (1 - d) / 2
  have h2ne : (2 : ℚ_[ℓ]) ≠ 0 := by norm_num
  have hxsum : x₁ + x₂ = a := by
    dsimp only [x₁, x₂]
    field_simp [h2ne]
    ring
  have hxprod : x₁ * x₂ = b := by
    dsimp only [x₁, x₂]
    have h1 : (a * (1 + d) / 2) * (a * (1 - d) / 2) = a ^ 2 * (1 - d ^ 2) / 4 := by ring
    rw [h1, hd, sub_sub_cancel]
    dsimp only [c]
    field_simp [ha0]
  have hfac : (r₁ - algebraMap ℚ_[ℓ] ℂ_[ℓ] x₁) * (r₁ - algebraMap ℚ_[ℓ] ℂ_[ℓ] x₂) = 0 := by
    have hs1 : algebraMap ℚ_[ℓ] ℂ_[ℓ] x₁ + algebraMap ℚ_[ℓ] ℂ_[ℓ] x₂ = r₁ + r₂ := by
      rw [← map_add, hxsum, hsum]
    have hp1 : algebraMap ℚ_[ℓ] ℂ_[ℓ] x₁ * algebraMap ℚ_[ℓ] ℂ_[ℓ] x₂ = r₁ * r₂ := by
      rw [← map_mul, hxprod, hprod]
    linear_combination -r₁ * hs1 + hp1
  rcases mul_eq_zero.mp hfac with h1 | h1
  · have hr1 : algebraMap ℚ_[ℓ] ℂ_[ℓ] x₁ = r₁ := (sub_eq_zero.mp h1).symm
    have hr2 : algebraMap ℚ_[ℓ] ℂ_[ℓ] x₂ = r₂ := by
      have hs1 : algebraMap ℚ_[ℓ] ℂ_[ℓ] x₁ + algebraMap ℚ_[ℓ] ℂ_[ℓ] x₂ = r₁ + r₂ := by
        rw [← map_add, hxsum, hsum]
      rw [hr1] at hs1
      exact add_left_cancel hs1
    exact ⟨⟨x₁, hr1⟩, ⟨x₂, hr2⟩⟩
  · have hr1 : algebraMap ℚ_[ℓ] ℂ_[ℓ] x₂ = r₁ := (sub_eq_zero.mp h1).symm
    have hr2 : algebraMap ℚ_[ℓ] ℂ_[ℓ] x₁ = r₂ := by
      have hs1 : algebraMap ℚ_[ℓ] ℂ_[ℓ] x₁ + algebraMap ℚ_[ℓ] ℂ_[ℓ] x₂ = r₁ + r₂ := by
        rw [← map_add, hxsum, hsum]
      rw [hr1, add_comm] at hs1
      exact add_left_cancel hs1
    exact ⟨⟨x₂, hr1⟩, ⟨x₁, hr2⟩⟩

/-- Ultrametric quadratic value-group lemma: if `x ≠ 0` in `ℂ_[ℓ]` satisfies a monic
polynomial of degree `≤ 2` over `ℚ_[ℓ]`, then `‖x‖ ^ 2 = (ℓ : ℝ) ^ m` for some `m : ℤ`. -/
theorem norm_sq_eq_zpow_of_quadratic {x : ℂ_[ℓ]} (hx : x ≠ 0) {α β : ℚ_[ℓ]}
    (hquad : x ^ 2 + algebraMap ℚ_[ℓ] ℂ_[ℓ] α * x + algebraMap ℚ_[ℓ] ℂ_[ℓ] β = 0) :
    ∃ m : ℤ, ‖x‖ ^ 2 = (ℓ : ℝ) ^ m := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpow_padic (c : ℚ_[ℓ]) (hc : c ≠ 0) :
      ∃ k : ℤ, ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] c‖ = (ℓ : ℝ) ^ k :=
    ⟨-c.valuation, by rw [norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hc]⟩
  by_cases hα : α = 0
  · rw [hα, map_zero, zero_mul, add_zero] at hquad
    have hβ : β ≠ 0 := by
      intro h0
      rw [h0, map_zero, add_zero] at hquad
      exact pow_ne_zero 2 hx hquad
    obtain ⟨k, hk⟩ := hpow_padic β hβ
    refine ⟨k, ?_⟩
    have heq : x ^ 2 = -algebraMap ℚ_[ℓ] ℂ_[ℓ] β := eq_neg_of_add_eq_zero_left hquad
    rw [← norm_pow, heq, norm_neg, hk]
  · by_cases hβ : β = 0
    · rw [hβ, map_zero, add_zero] at hquad
      have hlin : x + algebraMap ℚ_[ℓ] ℂ_[ℓ] α = 0 := by
        apply mul_right_cancel₀ hx
        linear_combination hquad
      obtain ⟨k, hk⟩ := hpow_padic α hα
      refine ⟨2 * k, ?_⟩
      have heq : x = -algebraMap ℚ_[ℓ] ℂ_[ℓ] α := eq_neg_of_add_eq_zero_left hlin
      rw [heq, norm_neg, hk, ← zpow_natCast, ← zpow_mul, mul_comm]
      norm_cast
    · obtain ⟨kα, hkα⟩ := hpow_padic α hα
      obtain ⟨kβ, hkβ⟩ := hpow_padic β hβ
      -- In an ultrametric field, the three terms cannot have pairwise distinct norms.
      by_cases h1 : ‖x ^ 2‖ = ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] α * x‖
      · rw [norm_pow, norm_mul, hkα, sq] at h1
        have hnx : ‖x‖ = (ℓ : ℝ) ^ kα := mul_right_cancel₀ hxpos.ne' h1
        refine ⟨2 * kα, ?_⟩
        rw [hnx, ← zpow_natCast, ← zpow_mul, mul_comm]
        norm_cast
      · by_cases h2 : ‖x ^ 2‖ = ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] β‖
        · rw [norm_pow, hkβ] at h2
          exact ⟨kβ, h2⟩
        · by_cases h3 : ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] α * x‖ = ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] β‖
          · rw [norm_mul, hkα, hkβ] at h3
            have hℓpos : (0 : ℝ) < ℓ := by exact_mod_cast hℓp.out.pos
            have hnx : ‖x‖ = (ℓ : ℝ) ^ (kβ - kα) := by
              rw [zpow_sub₀ hℓpos.ne', eq_div_iff (zpow_ne_zero kα hℓpos.ne'), mul_comm]
              exact h3
            refine ⟨2 * (kβ - kα), ?_⟩
            rw [hnx, ← zpow_natCast, ← zpow_mul, mul_comm]
            norm_cast
          · exfalso
            have hsum12 : ‖x ^ 2 + algebraMap ℚ_[ℓ] ℂ_[ℓ] α * x‖ =
                max ‖x ^ 2‖ ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] α * x‖ :=
              IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
            have hne12_3 : ‖x ^ 2 + algebraMap ℚ_[ℓ] ℂ_[ℓ] α * x‖ ≠ ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] β‖ := by
              rw [hsum12]
              rcases le_total ‖x ^ 2‖ ‖algebraMap ℚ_[ℓ] ℂ_[ℓ] α * x‖ with hle | hle
              · rw [max_eq_right hle]; exact h3
              · rw [max_eq_left hle]; exact h2
            have hall := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne12_3
            rw [hquad, norm_zero, hsum12] at hall
            have hpos : 0 < ‖x ^ 2‖ := by rw [norm_pow]; exact pow_pos hxpos 2
            exact hpos.not_ge ((le_max_left _ _).trans ((le_max_left _ _).trans hall.symm.le))

/-- Explicit quadratic subfield `ℚ_[ℓ] + ℚ_[ℓ] · y ⊆ ℂ_[ℓ]` when `y² - a·y + b = 0`. -/
def quadSubfield {y : ℂ_[ℓ]} {a b : ℚ_[ℓ]}
    (hy : y ^ 2 - algebraMap ℚ_[ℓ] ℂ_[ℓ] a * y + algebraMap ℚ_[ℓ] ℂ_[ℓ] b = 0) :
    Subfield ℂ_[ℓ] :=
  { carrier := { z | ∃ c d : ℚ_[ℓ], z = algebraMap ℚ_[ℓ] ℂ_[ℓ] c + algebraMap ℚ_[ℓ] ℂ_[ℓ] d * y }
    zero_mem' := ⟨0, 0, by simp⟩
    one_mem' := ⟨1, 0, by simp⟩, add_mem' := by
      rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
      refine ⟨c₁ + c₂, d₁ + d₂, ?_⟩
      simp only [map_add]
      ring
    neg_mem' := by
      rintro _ ⟨c, d, rfl⟩
      refine ⟨-c, -d, ?_⟩
      simp only [map_neg]
      ring
    mul_mem' := by
      rintro _ _ ⟨c₁, d₁, rfl⟩ ⟨c₂, d₂, rfl⟩
      refine ⟨c₁ * c₂ - b * d₁ * d₂, c₁ * d₂ + d₁ * c₂ + a * d₁ * d₂, ?_⟩
      simp only [map_add, map_sub, map_mul]
      linear_combination algebraMap ℚ_[ℓ] ℂ_[ℓ] d₁ * algebraMap ℚ_[ℓ] ℂ_[ℓ] d₂ * hy
    inv_mem' := by
      rintro z ⟨c, d, rfl⟩
      by_cases hd : d = 0
      · refine ⟨c⁻¹, 0, ?_⟩
        simp [hd]
      · let N : ℚ_[ℓ] := c ^ 2 + a * c * d + b * d ^ 2
        have hprod : (algebraMap ℚ_[ℓ] ℂ_[ℓ] c + algebraMap ℚ_[ℓ] ℂ_[ℓ] d * y) *
            (algebraMap ℚ_[ℓ] ℂ_[ℓ] (c + a * d) + algebraMap ℚ_[ℓ] ℂ_[ℓ] (-d) * y) =
            algebraMap ℚ_[ℓ] ℂ_[ℓ] N := by
          simp only [N, map_add, map_mul, map_pow, map_neg]
          linear_combination -algebraMap ℚ_[ℓ] ℂ_[ℓ] d ^ 2 * hy
        by_cases hN : N = 0
        · rw [hN, map_zero] at hprod
          rcases mul_eq_zero.mp hprod with hz0 | hconj0
          · rw [hz0, inv_zero]
            exact ⟨0, 0, by simp⟩
          · have hd_ne : algebraMap ℚ_[ℓ] ℂ_[ℓ] d ≠ 0 := (map_ne_zero_iff (algebraMap ℚ_[ℓ] ℂ_[ℓ]) (algebraMap ℚ_[ℓ] ℂ_[ℓ]).injective).mpr hd
            have hy_eq : y = algebraMap ℚ_[ℓ] ℂ_[ℓ] ((c + a * d) / d) := by
              rw [map_div₀]
              apply mul_left_cancel₀ hd_ne
              rw [mul_div_cancel₀ _ hd_ne]
              rw [map_neg] at hconj0
              linear_combination -hconj0
            let zq : ℚ_[ℓ] := c + d * ((c + a * d) / d)
            refine ⟨zq⁻¹, 0, ?_⟩
            have hz_eq : algebraMap ℚ_[ℓ] ℂ_[ℓ] c + algebraMap ℚ_[ℓ] ℂ_[ℓ] d * y =
                algebraMap ℚ_[ℓ] ℂ_[ℓ] zq := by
              rw [hy_eq]
              simp only [zq, map_add, map_mul]
            rw [hz_eq, ← map_inv₀]
            simp
        · have hN_ne : algebraMap ℚ_[ℓ] ℂ_[ℓ] N ≠ 0 := (map_ne_zero_iff (algebraMap ℚ_[ℓ] ℂ_[ℓ]) (algebraMap ℚ_[ℓ] ℂ_[ℓ]).injective).mpr hN
          refine ⟨(c + a * d) / N, (-d) / N, ?_⟩
          have hmul : (algebraMap ℚ_[ℓ] ℂ_[ℓ] c + algebraMap ℚ_[ℓ] ℂ_[ℓ] d * y) *
              (algebraMap ℚ_[ℓ] ℂ_[ℓ] ((c + a * d) / N) + algebraMap ℚ_[ℓ] ℂ_[ℓ] ((-d) / N) * y) = 1 := by
            simp only [map_div₀]
            rw [show algebraMap ℚ_[ℓ] ℂ_[ℓ] (c + a * d) / algebraMap ℚ_[ℓ] ℂ_[ℓ] N +
                algebraMap ℚ_[ℓ] ℂ_[ℓ] (-d) / algebraMap ℚ_[ℓ] ℂ_[ℓ] N * y =
                (algebraMap ℚ_[ℓ] ℂ_[ℓ] (c + a * d) + algebraMap ℚ_[ℓ] ℂ_[ℓ] (-d) * y) /
                  algebraMap ℚ_[ℓ] ℂ_[ℓ] N by ring,
              ← mul_div_assoc, hprod, div_self hN_ne]
          exact inv_eq_of_mul_eq_one_right hmul }

/-- Every nonzero element of `quadSubfield hy` satisfies a quadratic over `ℚ_[ℓ]`, so its
norm squared is an integer power of `ℓ`. -/
theorem norm_sq_eq_zpow_of_mem_quad {y x : ℂ_[ℓ]} (hx : x ≠ 0)
    {a b : ℚ_[ℓ]} (hy : y ^ 2 - algebraMap ℚ_[ℓ] ℂ_[ℓ] a * y + algebraMap ℚ_[ℓ] ℂ_[ℓ] b = 0)
    (hxmem : x ∈ quadSubfield hy) :
    ∃ m : ℤ, ‖x‖ ^ 2 = (ℓ : ℝ) ^ m := by
  obtain ⟨c, d, rfl⟩ := hxmem
  by_cases hd : d = 0
  · rw [hd, map_zero, zero_mul, add_zero] at hx ⊢
    have hc : c ≠ 0 := fun h0 => hx (by rw [h0, map_zero])
    refine ⟨2 * -c.valuation, ?_⟩
    rw [norm_algebraMap', Padic.norm_eq_zpow_neg_valuation hc, ← zpow_natCast, ← zpow_mul,
      mul_comm]
    norm_cast
  · refine norm_sq_eq_zpow_of_quadratic hx
      (α := -(2 * c + a * d)) (β := c ^ 2 + a * c * d + b * d ^ 2) ?_
    simp only [map_neg, map_add, map_mul, map_pow, map_ofNat]
    linear_combination algebraMap ℚ_[ℓ] ℂ_[ℓ] d ^ 2 * hy

/-- Helper: in any finite extension `K` of `ℚ_[ℓ]` embedded in `ℂ_[ℓ]`, a Tate parameter whose
`j`-invariant lies in the image of `K` has its period in the image of `K`. -/
private theorem period_mem_of_finite_subextension {K : Type} [Field K]
    [Algebra ℚ_[ℓ] K] [Algebra K ℂ_[ℓ]] [IsScalarTower ℚ_[ℓ] K ℂ_[ℓ]]
    [FiniteDimensional ℚ_[ℓ] K] (s : TateParameter ℂ_[ℓ]) {jK : K}
    (hj : algebraMap K ℂ_[ℓ] jK = s.tateJ) :
    ∃ qK : K, algebraMap K ℂ_[ℓ] qK = (s.q : ℂ_[ℓ]) := by
  let : NormedField K :=
    NormedField.induced K ℂ_[ℓ] (algebraMap K ℂ_[ℓ]) (algebraMap K ℂ_[ℓ]).injective
  let : NormedSpace ℚ_[ℓ] K :=
    ⟨fun c z => by
      change ‖algebraMap K ℂ_[ℓ] (c • z)‖ ≤ ‖c‖ * ‖algebraMap K ℂ_[ℓ] z‖
      rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, norm_mul,
        norm_algebraMap']⟩
  have : CompleteSpace K := FiniteDimensional.completeSpace ℚ_[ℓ] K
  have : IsUltrametricDist K :=
    ⟨fun x y z =>
      IsUltrametricDist.dist_triangle_max (algebraMap K ℂ_[ℓ] x)
        (algebraMap K ℂ_[ℓ] y) (algebraMap K ℂ_[ℓ] z)⟩
  let : NormedAlgebra K ℂ_[ℓ] :=
    ⟨fun c z => by
      rw [Algebra.smul_def, norm_mul]
      rfl⟩
  have h12 : (12 : K) ≠ 0 := by
    intro h0
    have h1 := congrArg (algebraMap K ℂ_[ℓ]) h0
    rw [map_ofNat, map_zero] at h1
    exact (by norm_num : (12 : ℂ_[ℓ]) ≠ 0) h1
  have hnorm : 1 < ‖jK‖ := by
    change 1 < ‖algebraMap K ℂ_[ℓ] jK‖
    rw [hj]
    exact s.one_lt_norm_tateJ (by norm_num)
  obtain ⟨u, hu⟩ := TateParameter.exists_tateParameter_tateJ_eq h12 hnorm
  have hvs : u.baseChange ℂ_[ℓ] = s := by
    apply (u.baseChange ℂ_[ℓ]).tateJ_injective s (by norm_num)
    rw [← u.algebraMap_tateJ ℂ_[ℓ], hu, hj]
  refine ⟨(u.q : K), ?_⟩
  rw [← hvs, TateParameter.baseChange_q_coe]

/-- Any Tate parameter whose `j`-invariant lies in `quadSubfield hy` has its period in
`quadSubfield hy` as well. -/
theorem period_mem_quad {y : ℂ_[ℓ]} {a b : ℚ_[ℓ]}
    (hy : y ^ 2 - algebraMap ℚ_[ℓ] ℂ_[ℓ] a * y + algebraMap ℚ_[ℓ] ℂ_[ℓ] b = 0)
    (s : TateParameter ℂ_[ℓ]) (hs : s.tateJ ∈ quadSubfield hy) :
    (s.q : ℂ_[ℓ]) ∈ quadSubfield hy := by
  let K := quadSubfield hy
  let : Algebra ℚ_[ℓ] K :=
    RingHom.toAlgebra
      { toFun := fun c => ⟨algebraMap ℚ_[ℓ] ℂ_[ℓ] c, ⟨c, 0, by simp⟩⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ _ _)
        map_zero' := Subtype.ext (map_zero _)
        map_add' := fun x y => Subtype.ext (map_add _ _ _) }
  have : IsScalarTower ℚ_[ℓ] K ℂ_[ℓ] :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let φ : ℚ_[ℓ] × ℚ_[ℓ] →ₗ[ℚ_[ℓ]] K :=
    { toFun := fun p => ⟨algebraMap ℚ_[ℓ] ℂ_[ℓ] p.1 + algebraMap ℚ_[ℓ] ℂ_[ℓ] p.2 * y,
        ⟨p.1, p.2, rfl⟩⟩
      map_add' := fun p q => Subtype.ext (by
        change algebraMap ℚ_[ℓ] ℂ_[ℓ] (p.1 + q.1) + algebraMap ℚ_[ℓ] ℂ_[ℓ] (p.2 + q.2) * y =
          (algebraMap ℚ_[ℓ] ℂ_[ℓ] p.1 + algebraMap ℚ_[ℓ] ℂ_[ℓ] p.2 * y) +
          (algebraMap ℚ_[ℓ] ℂ_[ℓ] q.1 + algebraMap ℚ_[ℓ] ℂ_[ℓ] q.2 * y)
        simp only [map_add]
        ring)
      map_smul' := fun r p => Subtype.ext (by
        change algebraMap ℚ_[ℓ] ℂ_[ℓ] (r * p.1) + algebraMap ℚ_[ℓ] ℂ_[ℓ] (r * p.2) * y =
          algebraMap ℚ_[ℓ] ℂ_[ℓ] r * (algebraMap ℚ_[ℓ] ℂ_[ℓ] p.1 + algebraMap ℚ_[ℓ] ℂ_[ℓ] p.2 * y)
        simp only [map_mul]
        ring) }
  have hsurj : Function.Surjective φ := fun ⟨z, c, d, hz⟩ => ⟨(c, d), Subtype.ext hz.symm⟩
  have : FiniteDimensional ℚ_[ℓ] K := Module.Finite.of_surjective φ hsurj
  obtain ⟨qK, hqK⟩ := period_mem_of_finite_subextension s (jK := (⟨s.tateJ, hs⟩ : K)) rfl
  rw [← hqK]
  exact qK.property

/-- For a primitive `p`-th root of unity `ζ` in `ℂ_[p]`, `‖1 - ζ‖ ^ (p - 1) = p⁻¹`. -/
theorem norm_one_sub_root_pow {p : ℕ} [hp : Fact p.Prime] {ζ : ℂ_[p]}
    (hζp : ζ ^ p = 1) (hζ1 : ζ ≠ 1) :
    ‖1 - ζ‖ ^ (p - 1) = (p : ℝ)⁻¹ := by
  have hnormζ : ‖ζ‖ = 1 := by
    have h1 : ‖ζ‖ ^ p = 1 := by rw [← norm_pow, hζp, norm_one]
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (pow_lt_one₀ (norm_nonneg _) hlt hp.out.ne_zero).ne h1
    · exact (one_lt_pow₀ hgt hp.out.ne_zero).ne' h1
  have hnorm_same (k : ℕ) (hk1 : 1 ≤ k) (hkp : k < p) : ‖1 - ζ ^ k‖ = ‖1 - ζ‖ := by
    have hle1 : ‖1 - ζ ^ k‖ ≤ ‖1 - ζ‖ := by
      have hgeom : (∑ j ∈ Finset.range k, ζ ^ j) * (1 - ζ) = 1 - ζ ^ k := by
        simpa only [neg_mul, mul_neg] using geom_sum_mul_neg ζ k
      rw [← hgeom, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
      rw [norm_pow, hnormζ, one_pow]
    have hcop : Nat.Coprime k p :=
      (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkp)).symm
    obtain ⟨m, hm⟩ : ∃ m : ℕ, (k * m) % p = 1 := by
      refine ⟨((k : ZMod p)⁻¹).val, ?_⟩
      have hne0 : (k : ZMod p) ≠ 0 := by
        intro h0
        exact Nat.not_dvd_of_pos_of_lt (by omega) hkp ((ZMod.natCast_eq_zero_iff k p).mp h0)
      have hmul : ((k * ((k : ZMod p)⁻¹).val : ℕ) : ZMod p) = (1 : ZMod p) := by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hne0]
      rw [← Nat.cast_one, ZMod.natCast_eq_natCast_iff] at hmul
      change (k * ((k : ZMod p)⁻¹).val) % p = 1 % p at hmul
      rwa [Nat.mod_eq_of_lt hp.out.one_lt] at hmul
    have hζ_back : (ζ ^ k) ^ m = ζ := by
      rw [← pow_mul, ← Nat.div_add_mod (k * m) p, pow_add, pow_mul, hζp, one_pow, one_mul, hm, pow_one]
    have hle2 : ‖1 - ζ‖ ≤ ‖1 - ζ ^ k‖ := by
      have hgeom : (∑ j ∈ Finset.range m, (ζ ^ k) ^ j) * (1 - ζ ^ k) = 1 - (ζ ^ k) ^ m := by
        simpa only [neg_mul, mul_neg] using geom_sum_mul_neg (ζ ^ k) m
      rw [hζ_back] at hgeom
      rw [← hgeom, norm_mul]
      refine mul_le_of_le_one_left (norm_nonneg _) ?_
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => ?_
      rw [norm_pow, norm_pow, hnormζ, one_pow, one_pow]
    exact le_antisymm hle1 hle2
  have hprod : (∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k)) = (p : ℂ_[p]) := by
    let P : Polynomial ℂ_[p] := ∑ j ∈ Finset.range p, Polynomial.X ^ j
    have hP_eval1 : P.eval 1 = (p : ℂ_[p]) := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp
    have hP_mul : P * (Polynomial.X - 1) = Polynomial.X ^ p - 1 := by
      simpa only [P] using geom_sum_mul (Polynomial.X : Polynomial ℂ_[p]) p
    have hP_monic : P.Monic := by
      have h1 : (Polynomial.X ^ p - 1 : Polynomial ℂ_[p]).Monic := by
        simpa only [map_one] using Polynomial.monic_X_pow_sub_C (1 : ℂ_[p]) hp.out.ne_zero
      have h2 : (Polynomial.X - 1 : Polynomial ℂ_[p]).Monic := by
        simpa only [map_one] using Polynomial.monic_X_sub_C (1 : ℂ_[p])
      have hlc := congrArg Polynomial.leadingCoeff hP_mul
      rw [Polynomial.leadingCoeff_mul, h2.leadingCoeff, mul_one, h1.leadingCoeff] at hlc
      exact hlc
    have hP_deg : P.natDegree = p - 1 := by
      have h1 : (Polynomial.X ^ p - 1 : Polynomial ℂ_[p]).natDegree = p := by
        simpa only [map_one] using Polynomial.natDegree_X_pow_sub_C (n := p) (a := (1 : ℂ_[p]))
      have h2 : (Polynomial.X - 1 : Polynomial ℂ_[p]).natDegree = 1 := by
        simpa only [map_one] using Polynomial.natDegree_X_sub_C (1 : ℂ_[p])
      have hne1 : (Polynomial.X - 1 : Polynomial ℂ_[p]) ≠ 0 := by
        simpa only [map_one] using Polynomial.X_sub_C_ne_zero (1 : ℂ_[p])
      have hd := congrArg Polynomial.natDegree hP_mul
      rw [Polynomial.natDegree_mul hP_monic.ne_zero hne1, h2, h1] at hd
      omega
    have hζ_pow_ne1 : ∀ k, 1 ≤ k → k < p → ζ ^ k ≠ 1 := by
      intro k hk1 hkp heq
      have hcop : Nat.Coprime k p :=
        (hp.out.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hkp)).symm
      have hord : orderOf ζ ∣ k := orderOf_dvd_of_pow_eq_one heq
      have hordp : orderOf ζ ∣ p := orderOf_dvd_of_pow_eq_one hζp
      have hord1 : orderOf ζ = 1 := Nat.dvd_one.mp (hcop ▸ Nat.dvd_gcd hord hordp)
      exact hζ1 (orderOf_eq_one_iff.mp hord1)
    have hinj : Set.InjOn (fun k => ζ ^ k) (Finset.Ico 1 p : Set ℕ) := by
      intro i hi j hj hij
      have hi' := Finset.mem_Ico.mp hi
      have hj' := Finset.mem_Ico.mp hj
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hdiff : ζ ^ (j - i) = 1 := by
          apply mul_left_cancel₀ (pow_ne_zero i (show ζ ≠ 0 from fun h0 => by
            rw [h0, zero_pow hp.out.ne_zero] at hζp; exact zero_ne_one hζp))
          rw [← pow_add, Nat.add_sub_of_le hlt.le, mul_one]
          exact hij.symm
        exact hζ_pow_ne1 (j - i) (by omega) (by omega) hdiff
      · have hdiff : ζ ^ (i - j) = 1 := by
          apply mul_left_cancel₀ (pow_ne_zero j (show ζ ≠ 0 from fun h0 => by
            rw [h0, zero_pow hp.out.ne_zero] at hζp; exact zero_ne_one hζp))
          rw [← pow_add, Nat.add_sub_of_le hgt.le, mul_one]
          exact hij
        exact hζ_pow_ne1 (i - j) (by omega) (by omega) hdiff
    let S : Finset ℂ_[p] := (Finset.Ico 1 p).image (fun k => ζ ^ k)
    have hS_card : S.card = p - 1 := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ico]
    have hS_roots : ∀ r ∈ S, P.IsRoot r := by
      intro r hr
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hr
      have hk' := Finset.mem_Ico.mp hk
      have hev := congrArg (Polynomial.eval (ζ ^ k)) hP_mul
      simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one] at hev
      rw [← pow_mul, mul_comm k p, pow_mul, hζp, one_pow, sub_self] at hev
      exact (mul_eq_zero.mp hev).resolve_right (sub_ne_zero.mpr (hζ_pow_ne1 k hk'.1 hk'.2))
    have hroots : P.roots = S.val := by
      refine Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero (S := S) hS_roots ?_ hP_monic.ne_zero
      rw [hP_deg, hS_card]
    have hP_eq : P = ∏ r ∈ S, (Polynomial.X - Polynomial.C r) := by
      have h1 := (IsAlgClosed.splits P).eq_prod_roots_of_monic hP_monic
      rw [hroots] at h1
      exact h1
    have hev1 := congrArg (Polynomial.eval 1) hP_eq
    rw [hP_eval1, Polynomial.eval_prod] at hev1
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hev1
    rw [Finset.prod_image hinj] at hev1
    exact hev1.symm
  have hnorm_prod : ‖∏ k ∈ Finset.Ico 1 p, (1 - ζ ^ k)‖ = ‖1 - ζ‖ ^ (p - 1) := by
    rw [norm_prod]
    calc
      (∏ k ∈ Finset.Ico 1 p, ‖1 - ζ ^ k‖) = ∏ _k ∈ Finset.Ico 1 p, ‖1 - ζ‖ :=
        Finset.prod_congr rfl fun k hk => hnorm_same k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2
      _ = ‖1 - ζ‖ ^ (p - 1) := by rw [Finset.prod_const, Nat.card_Ico]
  rw [← hnorm_prod, hprod]
  have hp_norm : ‖(p : ℂ_[p])‖ = (p : ℝ)⁻¹ := by
    have h1 := norm_algebraMap' ℂ_[p] (p : ℚ_[p])
    rw [map_natCast] at h1
    rw [h1, Padic.norm_p]
  exact hp_norm

/-- Subcase B constraints: `ℓ ≠ p` and `‖(s₁.q : ℂ_[ℓ])‖ ≤ ℓ⁻¹`. -/
theorem subcaseB_constraints {p : ℕ} [hp : Fact p.Prime] (hp37 : 37 ≤ p)
    (u : TateParameter ℚ_[ℓ]) {s₁ s₂ : TateParameter ℂ_[ℓ]}
    (hs₁ : s₁.q ^ p = (u.baseChange ℂ_[ℓ]).q)
    (hs₂ : s₂.q ^ p = (u.baseChange ℂ_[ℓ]).q)
    (hne : s₁.q ≠ s₂.q)
    {a b : ℚ_[ℓ]}
    (hsum : s₁.tateJ + s₂.tateJ = algebraMap ℚ_[ℓ] ℂ_[ℓ] a)
    (hprod : s₁.tateJ * s₂.tateJ = algebraMap ℚ_[ℓ] ℂ_[ℓ] b) :
    ℓ ≠ p ∧ ‖(s₁.q : ℂ_[ℓ])‖ ≤ (ℓ : ℝ)⁻¹ := by
  have hy : s₁.tateJ ^ 2 - algebraMap ℚ_[ℓ] ℂ_[ℓ] a * s₁.tateJ +
      algebraMap ℚ_[ℓ] ℂ_[ℓ] b = 0 := by
    linear_combination s₁.tateJ * hsum - hprod
  let K := quadSubfield hy
  have hs₁_memJ : s₁.tateJ ∈ K := ⟨0, 1, by simp⟩
  have hs₂_memJ : s₂.tateJ ∈ K := ⟨a, -1, by
    simp only [map_neg, map_one, neg_mul, one_mul, ← sub_eq_add_neg]
    exact eq_sub_of_add_eq' hsum⟩
  have hq₁_mem : (s₁.q : ℂ_[ℓ]) ∈ K := period_mem_quad hy s₁ hs₁_memJ
  have hq₂_mem : (s₂.q : ℂ_[ℓ]) ∈ K := period_mem_quad hy s₂ hs₂_memJ
  constructor
  · rintro rfl
    let ζ : ℂ_[ℓ] := (s₂.q : ℂ_[ℓ]) / (s₁.q : ℂ_[ℓ])
    have hζp : ζ ^ ℓ = 1 := by
      simp only [ζ, div_pow, ← Units.val_pow_eq_pow_val, hs₁, hs₂, div_self (Units.ne_zero _)]
    have hζ1 : ζ ≠ 1 := by
      intro h1
      apply hne
      apply Units.ext
      exact ((div_eq_one_iff_eq s₁.q.ne_zero).mp h1).symm
    have h1ζ_ne : (1 - ζ : ℂ_[ℓ]) ≠ 0 := sub_ne_zero.mpr hζ1.symm
    have h1ζ_mem : (1 - ζ : ℂ_[ℓ]) ∈ K := K.sub_mem K.one_mem (K.div_mem hq₂_mem hq₁_mem)
    obtain ⟨m, hm⟩ := norm_sq_eq_zpow_of_mem_quad h1ζ_ne hy h1ζ_mem
    have hpow := norm_one_sub_root_pow hζp hζ1
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓp.out.one_lt
    have hcmp : ((ℓ : ℝ) ^ (m * ((ℓ - 1 : ℕ) : ℤ))) = (ℓ : ℝ) ^ (-2 : ℤ) := by
      calc
        (ℓ : ℝ) ^ (m * ((ℓ - 1 : ℕ) : ℤ)) = ((ℓ : ℝ) ^ m) ^ (ℓ - 1) := by
          rw [zpow_mul, zpow_natCast]
        _ = (‖1 - ζ‖ ^ 2) ^ (ℓ - 1) := by rw [hm]
        _ = (‖1 - ζ‖ ^ (ℓ - 1)) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((ℓ : ℝ)⁻¹) ^ 2 := by rw [hpow]
        _ = (ℓ : ℝ) ^ (-2 : ℤ) := by rw [zpow_neg, inv_pow, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    have heq_int : m * ((ℓ - 1 : ℕ) : ℤ) = -2 :=
      StrictMono.injective (zpow_right_strictMono₀ hℓ1) hcmp
    have hdvd : ((ℓ - 1 : ℕ) : ℤ) ∣ 2 := ⟨-m, by linarith⟩
    have hle : (ℓ - 1 : ℕ) ≤ 2 := by
      have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdvd
      omega
    omega
  · obtain ⟨m, hm⟩ := norm_sq_eq_zpow_of_mem_quad s₁.q.ne_zero hy hq₁_mem
    have hq_norm : ‖(s₁.q : ℂ_[ℓ])‖ ^ p = ‖(u.q : ℚ_[ℓ])‖ := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hs₁, TateParameter.baseChange_q_coe,
        norm_algebraMap']
    set k : ℤ := (u.q : ℚ_[ℓ]).valuation
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast hℓp.out.one_lt
    have hk_eq : ‖(u.q : ℚ_[ℓ])‖ = (ℓ : ℝ) ^ (-k) := Padic.norm_eq_zpow_neg_valuation u.q.ne_zero
    have hk_pos : 0 < k := by
      have hlt : (ℓ : ℝ) ^ (-k) < (ℓ : ℝ) ^ (0 : ℤ) := by
        rw [zpow_zero, ← hk_eq]
        exact u.norm_lt_one
      have hneg : -k < 0 := (zpow_lt_zpow_iff_right₀ hℓ1).mp hlt
      omega
    have hcmp : (ℓ : ℝ) ^ (m * (p : ℤ)) = (ℓ : ℝ) ^ (-2 * k) := by
      calc
        (ℓ : ℝ) ^ (m * (p : ℤ)) = ((ℓ : ℝ) ^ m) ^ p := by rw [zpow_mul, zpow_natCast]
        _ = (‖(s₁.q : ℂ_[ℓ])‖ ^ 2) ^ p := by rw [hm]
        _ = (‖(s₁.q : ℂ_[ℓ])‖ ^ p) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
        _ = ((ℓ : ℝ) ^ (-k)) ^ 2 := by rw [hq_norm, hk_eq]
        _ = (ℓ : ℝ) ^ (-2 * k) := by rw [← zpow_natCast, ← zpow_mul]; ring_nf
    have heq_int : m * (p : ℤ) = -2 * k :=
      StrictMono.injective (zpow_right_strictMono₀ hℓ1) hcmp
    have hp_dvd_2k : (p : ℤ) ∣ 2 * k := ⟨-m, by linarith⟩
    have hcop : IsCoprime (p : ℤ) 2 := by
      have hc : Nat.Coprime p 2 := (Nat.coprime_primes hp.out Nat.prime_two).mpr (by omega)
      exact_mod_cast hc.isCoprime
    have hp_dvd_k : (p : ℤ) ∣ k := hcop.dvd_of_dvd_mul_left hp_dvd_2k
    have hp_le_k : (p : ℤ) ≤ k := Int.le_of_dvd hk_pos hp_dvd_k
    have hpow_le : ‖(s₁.q : ℂ_[ℓ])‖ ^ p ≤ ((ℓ : ℝ)⁻¹) ^ p := by
      rw [hq_norm, hk_eq, ← zpow_neg_one, ← zpow_natCast, ← zpow_mul, neg_one_mul]
      exact (zpow_le_zpow_iff_right₀ hℓ1).mpr (by omega)
    by_contra! hgt
    exact not_lt_of_ge hpow_le (pow_lt_pow_left₀ hgt (inv_nonneg.mpr (by positivity)) hp.out.ne_zero)

end SplitCartan

end

end PadicQuadratic
