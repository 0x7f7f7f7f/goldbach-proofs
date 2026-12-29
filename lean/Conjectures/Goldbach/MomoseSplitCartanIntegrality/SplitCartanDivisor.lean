import Conjectures.Goldbach.MomoseSplitCartanIntegrality.SplitCartanData
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.RationalDisk
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.SplitCartanDetect

-- SPDX-License-Identifier: Apache-2.0

/-!
Stage 1b + Stage 2 (`SplitCartanDivisor`):
1. Connect a `GeneratorPair p E` to rational quadratic coefficients `s_rat, p_rat : ℚ`
   and the local Tate dichotomy at any odd prime `ℓ ∣ E.j.den`.
2. Construct the effective `ℚ`-rational divisors `W_div` (Subcase A, degree `p - 1`)
   and `X_div` (Subcase B, degree `2`) on `X_0(p)` via `Finsupp.filter` on
   `F_a = div(y - a) + p • o + o'`.
-/

section SplitCartanQuotients

open WeierstrassCurve WeierstrassCurve.Affine MazurLine MazurQuotient MazurTate TateCurvesTheta
open Polynomial
open scoped Classical

noncomputable section

namespace SplitCartan

/-- Local orientation and trace invariant for a single order-`p` point on `E` at a Tate curve `E_t`. -/
theorem local_tate_invariant {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime]
    (hℓ : 2 < ℓ) (hpodd : Odd p) {E : WeierstrassCurve ℚ} [E.IsElliptic]
    {t : TateParameter ℂ_[ℓ]} {ι : L →ₐ[ℚ] ℂ_[ℓ]} (a : Model E t.tateCurve ι)
    {P : Geom E} (ho : addOrderOf P = p) (ζ : ℂ_[ℓ]ˣ) (hζ : IsPrimitiveRoot (ζ : ℂ_[ℓ]) p) :
    (AddSubgroup.zmultiples (a.f P) =
        AddSubgroup.zmultiples (parametrization t (tame hℓ) (Additive.ofMul ζ)) ∧
      ∀ X Y Z : Geom E, Frame X Y Z →
        ι (triple (cycle p P (gx E) X) (cycle p P (gx E) Y) (cycle p P (gx E) Z)) =
          TateUnit.j ((t.q : ℂ_[ℓ]) ^ p)) ∨
    (∃ s : TateParameter ℂ_[ℓ], s.q ^ p = t.q ∧
      AddSubgroup.zmultiples (a.f P) =
        AddSubgroup.zmultiples (parametrization t (tame hℓ) (Additive.ofMul s.q)) ∧
      ∀ X Y Z : Geom E, Frame X Y Z →
        ι (triple (cycle p P (gx E) X) (cycle p P (gx E) Y) (cycle p P (gx E) Z)) =
          TateUnit.j (s.q : ℂ_[ℓ])) := by
  have hm := tame hℓ
  have := t.tateCurve_isElliptic hm.2
  have hop : addOrderOf (a.f P) = p := (addOrderOf_injective _ a.inj P).trans ho
  let v : Additive ℂ_[ℓ]ˣ := Additive.ofMul ζ
  have hv : p • v = 0 := by
    change ζ ^ p = 1
    exact Units.ext hζ.pow_eq_one
  have gen : ∀ w : Additive ℂ_[ℓ]ˣ, p • w = 0 → w ∈ AddSubgroup.zmultiples v := by
    intro w hw
    have hw' : (w.toMul : ℂ_[ℓ]) ^ p = 1 := congrArg Units.val (show w.toMul ^ p = 1 from hw)
    obtain ⟨k, _, hk⟩ := hζ.eq_pow_of_pow_eq_one hw'
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨(k : ℤ), by
      apply Additive.toMul.injective
      apply Units.ext
      simpa [v] using hk⟩
  rcases (cover t hm).orientation hp.out hop hv gen with he | ⟨u, ⟨hu, he⟩, _⟩
  · left
    refine ⟨he, ?_⟩
    let s : TateParameter ℂ_[ℓ] := ⟨t.q ^ p, by
      rw [Units.val_pow_eq_pow_val, norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) t.norm_lt_one hp.out.ne_zero⟩
    have := s.tateCurve_isElliptic hm.2
    obtain ⟨φ, ψ, e⟩ := quotient_pair (cover s hm) (cover t hm) (m := p) rfl
    have hk : ψ (parametrization t hm (Additive.ofMul ζ)) = 0 := by
      rw [e.up_param, show ζ ^ p = 1 from Units.ext hζ.pow_eq_one]
      exact map_zero _
    intro X Y Z hXYZ
    have heq := a.equation ho hp.out.pos hpodd ψ φ (e.down_up (cover t hm)) hk he
      (e.trace_up rfl ζ hζ) X Y Z hXYZ
    have hmap : ι (triple (cycle p P (gx E) X) (cycle p P (gx E) Y) (cycle p P (gx E) Z)) =
        triple (cycle p P (ι ∘ x) X) (cycle p P (ι ∘ x) Y) (cycle p P (ι ∘ x) Z) := by
      simp only [triple, cycle, gx, Function.comp_apply, map_sum, map_ofNat, map_div₀, map_add,
        map_mul, map_pow, map_sub]
      rfl
    rw [hmap, heq, ← s.tateJ_eq_j hm.2, ← specialize_j s]
    rfl
  · right
    have hu' : u.toMul ^ p = t.q := congrArg Additive.toMul hu
    have hn : ‖(u.toMul : ℂ_[ℓ])‖ ^ p < 1 := by
      rw [← norm_pow, ← Units.val_pow_eq_pow_val, hu']
      exact t.norm_lt_one
    let s : TateParameter ℂ_[ℓ] := ⟨u.toMul, lt_of_not_ge (fun hge => hn.not_ge (one_le_pow₀ hge))⟩
    have := s.tateCurve_isElliptic hm.2
    obtain ⟨φ, ψ, e⟩ := quotient_pair (cover t hm) (cover s hm) (m := p) hu'
    refine ⟨s, hu', he.symm, ?_⟩
    intro X Y Z hXYZ
    have heq := a.equation ho hp.out.pos hpodd φ ψ (e.up_down (cover t hm))
      ((e.down _).trans (cover s hm).at_period) he.symm (e.trace_down hu') X Y Z hXYZ
    have hmap : ι (triple (cycle p P (gx E) X) (cycle p P (gx E) Y) (cycle p P (gx E) Z)) =
        triple (cycle p P (ι ∘ x) X) (cycle p P (ι ∘ x) Y) (cycle p P (ι ∘ x) Z) := by
      simp only [triple, cycle, gx, Function.comp_apply, map_sum, map_ofNat, map_div₀, map_add,
        map_mul, map_pow, map_sub]
      rfl
    rw [hmap, heq, ← s.tateJ_eq_j hm.2, ← specialize_j s]

/-- Local Tate trichotomy for a `GeneratorPair` at an odd prime `ℓ ∣ E.j.den`. -/
theorem local_tate_dichotomy {p ℓ : ℕ} [hp : Fact p.Prime] [Fact ℓ.Prime]
    (hp37 : 37 ≤ p) (hℓ : 2 < ℓ) {E : WeierstrassCurve ℚ} [E.IsElliptic]
    (gp : GeneratorPair p E) (hd : ℓ ∣ E.j.den) :
    ∃ (s_rat p_rat : ℚ) (u : TateParameter ℚ_[ℓ]),
      u.tateJ = (E.j : ℚ_[ℓ]) ∧
      ((∃ s : ℚ_[ℓ], s ≠ 0 ∧ ‖s‖ < 1 ∧ s ^ p = (u.q : ℚ_[ℓ]) ∧
        let Q := (X ^ 2 - C s_rat * X + C p_rat : Polynomial ℚ).map (algebraMap ℚ ℂ_[ℓ])
        Q.eval (TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] (u.q : ℚ_[ℓ]) ^ p)) = 0 ∧
        Q.eval (TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] s)) = 0) ∨
       (ℓ ≠ p ∧ ∃ s₁ s₂ : TateParameter ℂ_[ℓ],
        s₁.q ^ p = (u.baseChange ℂ_[ℓ]).q ∧ s₂.q ^ p = (u.baseChange ℂ_[ℓ]).q ∧
        s₁.q ≠ s₂.q ∧ ‖(s₁.q : ℂ_[ℓ])‖ ≤ (ℓ : ℝ)⁻¹ ∧
        let Q := (X ^ 2 - C s_rat * X + C p_rat : Polynomial ℚ).map (algebraMap ℚ ℂ_[ℓ])
        Q.eval (TateUnit.j (s₁.q : ℂ_[ℓ])) = 0 ∧
        Q.eval (TateUnit.j (s₂.q : ℂ_[ℓ])) = 0)) := by
  have hpodd : Odd p := hp.out.odd_of_ne_two (by omega)
  have hm := tame hℓ
  obtain ⟨t, ht⟩ := period_exists (ℓ := ℓ) hd
  obtain ⟨u, hu_j, hut⟩ := period_lift t ht.symm
  have := t.tateCurve_isElliptic hm.2
  let ι : L →ₐ[ℚ] ℂ_[ℓ] := IsAlgClosed.lift
  obtain ⟨a⟩ := model_exists E t.tateCurve ι ((t.tateJ_eq_j hm.2).symm.trans ht)
  obtain ⟨F₁, F₂, F₃, hABC⟩ := frame_lift a.f a.inj (a.lift 2 (finite_torsion t hm (by decide)))
    (frame_on_cover (cover t hm))
  obtain ⟨z, hz⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot ℂ_[ℓ] p
  have hz_ne : z ≠ 0 := (hz.isUnit hp.out.ne_zero).ne_zero
  let ζ : ℂ_[ℓ]ˣ := Units.mk0 z hz_ne
  have hζ : IsPrimitiveRoot (ζ : ℂ_[ℓ]) p := hz
  have hP := local_tate_invariant hℓ hpodd a gp.ordP ζ hζ
  have hQ := local_tate_invariant hℓ hpodd a gp.ordQ ζ hζ
  let r (X₀ : Geom E) (X Y Z : Geom E) : L :=
    triple (cycle p X₀ (gx E) X) (cycle p X₀ (gx E) Y) (cycle p X₀ (gx E) Z)
  let jP : L := r gp.P F₁ F₂ F₃
  let jQ : L := r gp.Q F₁ F₂ F₃
  have hjP_indep : ∀ X Y Z : Geom E, Frame X Y Z → r gp.P X Y Z = jP := by
    intro X Y Z hXYZ
    apply ι.injective
    rcases hP with ⟨_, h1⟩ | ⟨s, _, _, h1⟩
    · exact (h1 X Y Z hXYZ).trans (h1 F₁ F₂ F₃ hABC).symm
    · exact (h1 X Y Z hXYZ).trans (h1 F₁ F₂ F₃ hABC).symm
  have hjQ_indep : ∀ X Y Z : Geom E, Frame X Y Z → r gp.Q X Y Z = jQ := by
    intro X Y Z hXYZ
    apply ι.injective
    rcases hQ with ⟨_, h1⟩ | ⟨s, _, _, h1⟩
    · exact (h1 X Y Z hXYZ).trans (h1 F₁ F₂ F₃ hABC).symm
    · exact (h1 X Y Z hXYZ).trans (h1 F₁ F₂ F₃ hABC).symm
  have hσ_act {X₀ Y₀ : Geom E} (hordX : addOrderOf X₀ = p) (hordY : addOrderOf Y₀ = p)
      (σ : G) (hmem : act E σ X₀ ∈ AddSubgroup.zmultiples Y₀) :
      σ (r X₀ F₁ F₂ F₃) = r Y₀ (act E σ F₁) (act E σ F₂) (act E σ F₃) := by
    have hq : addOrderOf (act E σ X₀) = p :=
      (addOrderOf_injective _ (act_injective E σ) X₀).trans hordX
    have hcyc (W : Geom E) : σ (cycle p X₀ (gx E) W) = cycle p Y₀ (gx E) (act E σ W) := by
      rw [← cycle_eq hordY hq hp.out.pos hmem (gx E) (act E σ W)]
      simp only [cycle, map_sum, gx_act, map_add, map_nsmul]
    simp only [r, triple, map_ofNat, map_div₀, map_add, map_mul, map_pow, map_sub, hcyc]
  have hfix_sum : ∀ σ : G, σ (jP + jQ) = jP + jQ := by
    intro σ
    rw [map_add]
    have hFσ := hABC.map (act E σ) (act_injective E σ)
    rcases gp.galois σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hσ_act gp.ordP gp.ordP σ h1, hσ_act gp.ordQ gp.ordQ σ h2,
        hjP_indep _ _ _ hFσ, hjQ_indep _ _ _ hFσ]
    · rw [hσ_act gp.ordP gp.ordQ σ h1, hσ_act gp.ordQ gp.ordP σ h2,
        hjQ_indep _ _ _ hFσ, hjP_indep _ _ _ hFσ, add_comm]
  have hfix_prod : ∀ σ : G, σ (jP * jQ) = jP * jQ := by
    intro σ
    rw [map_mul]
    have hFσ := hABC.map (act E σ) (act_injective E σ)
    rcases gp.galois σ with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [hσ_act gp.ordP gp.ordP σ h1, hσ_act gp.ordQ gp.ordQ σ h2,
        hjP_indep _ _ _ hFσ, hjQ_indep _ _ _ hFσ]
    · rw [hσ_act gp.ordP gp.ordQ σ h1, hσ_act gp.ordQ gp.ordP σ h2,
        hjQ_indep _ _ _ hFσ, hjP_indep _ _ _ hFσ, mul_comm]
  obtain ⟨s_rat, hs_rat⟩ := fixed_scalar hfix_sum
  obtain ⟨p_rat, hp_rat⟩ := fixed_scalar hfix_prod
  have hι_sum : ι jP + ι jQ = algebraMap ℚ_[ℓ] ℂ_[ℓ] (s_rat : ℚ_[ℓ]) := by
    rw [← map_add, ← hs_rat, ι.commutes, IsScalarTower.algebraMap_apply ℚ ℚ_[ℓ] ℂ_[ℓ]]
    rfl
  have hι_prod : ι jP * ι jQ = algebraMap ℚ_[ℓ] ℂ_[ℓ] (p_rat : ℚ_[ℓ]) := by
    rw [← map_mul, ← hp_rat, ι.commutes, IsScalarTower.algebraMap_apply ℚ ℚ_[ℓ] ℂ_[ℓ]]
    rfl
  have hQeval (z : ℂ_[ℓ]) (hz_or : z = ι jP ∨ z = ι jQ) :
      ((X ^ 2 - Polynomial.C s_rat * X + Polynomial.C p_rat : Polynomial ℚ).map
        (algebraMap ℚ ℂ_[ℓ])).eval z = 0 := by
    simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
    have hs1 : algebraMap ℚ ℂ_[ℓ] s_rat = ι jP + ι jQ := by
      rw [IsScalarTower.algebraMap_apply ℚ ℚ_[ℓ] ℂ_[ℓ]]
      exact hι_sum.symm
    have hp1 : algebraMap ℚ ℂ_[ℓ] p_rat = ι jP * ι jQ := by
      rw [IsScalarTower.algebraMap_apply ℚ ℚ_[ℓ] ℂ_[ℓ]]
      exact hι_prod.symm
    rw [hs1, hp1]
    rcases hz_or with rfl | rfl <;> ring
  refine ⟨s_rat, p_rat, u, hu_j, ?_⟩
  rcases hP with ⟨heP, hvalP⟩ | ⟨s₁, hs₁q, heP, hvalP⟩ <;>
  rcases hQ with ⟨heQ, hvalQ⟩ | ⟨s₂, hs₂q, heQ, hvalQ⟩
  · -- Both up is impossible because zmultiples P ≠ zmultiples Q
    exfalso
    apply gp.distinct
    have heq : AddSubgroup.zmultiples (a.f gp.P) = AddSubgroup.zmultiples (a.f gp.Q) :=
      heP.trans heQ.symm
    ext x
    constructor <;> intro hx
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      have hm1 : a.f x ∈ AddSubgroup.zmultiples (a.f gp.Q) := by
        rw [← heq, ← hk, map_zsmul]
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
      obtain ⟨m, hm1⟩ := AddSubgroup.mem_zmultiples_iff.mp hm1
      rw [← map_zsmul] at hm1
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, a.inj hm1⟩
    · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
      have hm1 : a.f x ∈ AddSubgroup.zmultiples (a.f gp.P) := by
        rw [heq, ← hk, map_zsmul]
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
      obtain ⟨m, hm1⟩ := AddSubgroup.mem_zmultiples_iff.mp hm1
      rw [← map_zsmul] at hm1
      exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, a.inj hm1⟩
  · -- Subcase A: P up, Q down
    left
    have hv1 : ι jP = TateUnit.j ((t.q : ℂ_[ℓ]) ^ p) := hvalP F₁ F₂ F₃ hABC
    have hv2 : ι jQ = TateUnit.j (s₂.q : ℂ_[ℓ]) := hvalQ F₁ F₂ F₃ hABC
    have hnorm_ne : ‖ι jP‖ ≠ ‖ι jQ‖ := by
      rw [hv1, hv2]
      have hbig := (PhiDisk.norm_large ℓ p t.q.ne_zero t.norm_lt_one).2
      have hsm := (PhiDisk.norm_small ℓ p t.q.ne_zero t.norm_lt_one
        ((Polynomial.mem_nthRoots hp.out.pos).mpr (by rw [← Units.val_pow_eq_pow_val, hs₂q]))).2.2
      exact (hsm.trans hbig).ne'
    obtain ⟨_, ⟨jQ_padic, hjQ_padic⟩⟩ := quad_roots_in_padic_of_ne_norm hℓ hι_sum hι_prod hnorm_ne
    have hs₂_eq : algebraMap ℚ_[ℓ] ℂ_[ℓ] jQ_padic = s₂.tateJ := by
      rw [hjQ_padic, hv2, specialize_j s₂]
    have hnorm_jQ : 1 < ‖jQ_padic‖ := by
      rw [← norm_algebraMap' ℂ_[ℓ] jQ_padic, hs₂_eq]
      exact s₂.one_lt_norm_tateJ (by norm_num)
    obtain ⟨v₂, hv₂_j⟩ := TateParameter.exists_tateParameter_tateJ_eq (by norm_num) hnorm_jQ
    have hv₂_eq : v₂.baseChange ℂ_[ℓ] = s₂ := by
      apply (v₂.baseChange ℂ_[ℓ]).tateJ_injective s₂ (by norm_num)
      rw [← v₂.algebraMap_tateJ ℂ_[ℓ], hv₂_j, hs₂_eq]
    have hv₂_pow : (v₂.q : ℚ_[ℓ]) ^ p = (u.q : ℚ_[ℓ]) := by
      apply (algebraMap ℚ_[ℓ] ℂ_[ℓ]).injective
      rw [map_pow, ← v₂.baseChange_q_coe ℂ_[ℓ], hv₂_eq,
        ← Units.val_pow_eq_pow_val, hs₂q, ← hut, u.baseChange_q_coe ℂ_[ℓ]]
    refine ⟨(v₂.q : ℚ_[ℓ]), v₂.q.ne_zero, v₂.norm_lt_one, hv₂_pow, ?_, ?_⟩
    · have hq_eq : algebraMap ℚ_[ℓ] ℂ_[ℓ] (u.q : ℚ_[ℓ]) ^ p = (t.q : ℂ_[ℓ]) ^ p := by
        rw [← hut, u.baseChange_q_coe ℂ_[ℓ]]
      rw [hq_eq, ← hv1]
      exact hQeval _ (Or.inl rfl)
    · have hs_eq : algebraMap ℚ_[ℓ] ℂ_[ℓ] (v₂.q : ℚ_[ℓ]) = (s₂.q : ℂ_[ℓ]) := by
        rw [← v₂.baseChange_q_coe ℂ_[ℓ], hv₂_eq]
      rw [hs_eq, ← hv2]
      exact hQeval _ (Or.inr rfl)
  · -- Subcase A: P down, Q up (symmetric)
    left
    have hv1 : ι jP = TateUnit.j (s₁.q : ℂ_[ℓ]) := hvalP F₁ F₂ F₃ hABC
    have hv2 : ι jQ = TateUnit.j ((t.q : ℂ_[ℓ]) ^ p) := hvalQ F₁ F₂ F₃ hABC
    have hnorm_ne : ‖ι jP‖ ≠ ‖ι jQ‖ := by
      rw [hv1, hv2]
      have hbig := (PhiDisk.norm_large ℓ p t.q.ne_zero t.norm_lt_one).2
      have hsm := (PhiDisk.norm_small ℓ p t.q.ne_zero t.norm_lt_one
        ((Polynomial.mem_nthRoots hp.out.pos).mpr (by rw [← Units.val_pow_eq_pow_val, hs₁q]))).2.2
      exact (hsm.trans hbig).ne
    obtain ⟨⟨jP_padic, hjP_padic⟩, _⟩ := quad_roots_in_padic_of_ne_norm hℓ hι_sum hι_prod hnorm_ne
    have hs₁_eq : algebraMap ℚ_[ℓ] ℂ_[ℓ] jP_padic = s₁.tateJ := by
      rw [hjP_padic, hv1, specialize_j s₁]
    have hnorm_jP : 1 < ‖jP_padic‖ := by
      rw [← norm_algebraMap' ℂ_[ℓ] jP_padic, hs₁_eq]
      exact s₁.one_lt_norm_tateJ (by norm_num)
    obtain ⟨v₁, hv₁_j⟩ := TateParameter.exists_tateParameter_tateJ_eq (by norm_num) hnorm_jP
    have hv₁_eq : v₁.baseChange ℂ_[ℓ] = s₁ := by
      apply (v₁.baseChange ℂ_[ℓ]).tateJ_injective s₁ (by norm_num)
      rw [← v₁.algebraMap_tateJ ℂ_[ℓ], hv₁_j, hs₁_eq]
    have hv₁_pow : (v₁.q : ℚ_[ℓ]) ^ p = (u.q : ℚ_[ℓ]) := by
      apply (algebraMap ℚ_[ℓ] ℂ_[ℓ]).injective
      rw [map_pow, ← v₁.baseChange_q_coe ℂ_[ℓ], hv₁_eq,
        ← Units.val_pow_eq_pow_val, hs₁q, ← hut, u.baseChange_q_coe ℂ_[ℓ]]
    refine ⟨(v₁.q : ℚ_[ℓ]), v₁.q.ne_zero, v₁.norm_lt_one, hv₁_pow, ?_, ?_⟩
    · have hq_eq : algebraMap ℚ_[ℓ] ℂ_[ℓ] (u.q : ℚ_[ℓ]) ^ p = (t.q : ℂ_[ℓ]) ^ p := by
        rw [← hut, u.baseChange_q_coe ℂ_[ℓ]]
      rw [hq_eq, ← hv2]
      exact hQeval _ (Or.inr rfl)
    · have hs_eq : algebraMap ℚ_[ℓ] ℂ_[ℓ] (v₁.q : ℚ_[ℓ]) = (s₁.q : ℂ_[ℓ]) := by
        rw [← v₁.baseChange_q_coe ℂ_[ℓ], hv₁_eq]
      rw [hs_eq, ← hv1]
      exact hQeval _ (Or.inl rfl)
  · -- Subcase B: Both down
    right
    have hv1 : ι jP = s₁.tateJ := (hvalP F₁ F₂ F₃ hABC).trans (specialize_j s₁)
    have hv2 : ι jQ = s₂.tateJ := (hvalQ F₁ F₂ F₃ hABC).trans (specialize_j s₂)
    have hq_ne : s₁.q ≠ s₂.q := by
      intro heq
      apply gp.distinct
      have heq' : AddSubgroup.zmultiples (a.f gp.P) = AddSubgroup.zmultiples (a.f gp.Q) := by
        rw [heP, heQ, heq]
      ext x
      constructor <;> intro hx
      · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        have hm1 : a.f x ∈ AddSubgroup.zmultiples (a.f gp.Q) := by
          rw [← heq', ← hk, map_zsmul]
          exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
        obtain ⟨m, hm1⟩ := AddSubgroup.mem_zmultiples_iff.mp hm1
        rw [← map_zsmul] at hm1
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, a.inj hm1⟩
      · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
        have hm1 : a.f x ∈ AddSubgroup.zmultiples (a.f gp.P) := by
          rw [heq', ← hk, map_zsmul]
          exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, rfl⟩
        obtain ⟨m, hm1⟩ := AddSubgroup.mem_zmultiples_iff.mp hm1
        rw [← map_zsmul] at hm1
        exact AddSubgroup.mem_zmultiples_iff.mpr ⟨m, a.inj hm1⟩
    have hs₁' : s₁.q ^ p = (u.baseChange ℂ_[ℓ]).q := hut ▸ hs₁q
    have hs₂' : s₂.q ^ p = (u.baseChange ℂ_[ℓ]).q := hut ▸ hs₂q
    rw [hv1, hv2] at hι_sum hι_prod
    obtain ⟨hℓp_ne, hnorm_s₁⟩ :=
      subcaseB_constraints hp37 u hs₁' hs₂' hq_ne hι_sum hι_prod
    refine ⟨hℓp_ne, s₁, s₂, hs₁', hs₂', hq_ne, hnorm_s₁, ?_, ?_⟩
    · rw [specialize_j s₁, ← hv1]
      exact hQeval _ (Or.inl rfl)
    · rw [specialize_j s₂, ← hv2]
      exact hQeval _ (Or.inr rfl)

end SplitCartan

end

end SplitCartanQuotients

section SplitCartanDivisors

open Curve CuspField CuspField.ClassicalJ DiskPoint CuspZeros ColemanLog Polynomial
open scoped Classical

noncomputable section

namespace SplitCartan

variable {p ℓ : ℕ} [hp : Fact p.Prime] [hℓp : Fact ℓ.Prime]

/-- The effective `ℚ`-rational fibre divisor `π_y^*(a) = div(y - a) + p • o + o'` of degree `p + 1`. -/
def yFibre (p : ℕ) [Fact p.Prime] (a : ℚ) : Curve.Divisor ℚ (K p) :=
  div ℚ ((model p).y - algebraMap ℚ (K p) a) +
    Finsupp.single (model p).o (p : ℤ) +
    Finsupp.single (model p).o' 1

theorem y_sub_ne_zero (a : ℚ) : (model p).y - algebraMap ℚ (K p) a ≠ 0 := by
  intro h
  have hy : (model p).y = algebraMap ℚ (K p) a := sub_eq_zero.mp h
  exact (model p).y_transcendental (hy ▸ isAlgebraic_algebraMap a)

theorem yFibre_ord_o (a : ℚ) : (model p).o.ord ((model p).y - algebraMap ℚ (K p) a) = -(p : ℤ) := by
  have hy : (model p).o.1 (model p).y = WithZero.exp (p : ℤ) := by
    rw [(model p).o.valuation_eq_exp_neg_ord (model p).y_transcendental.ne_zero, (model p).ord_y,
      neg_neg]
  have ha : (model p).o.1 (algebraMap ℚ (K p) a) ≤ 1 := by
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact zero_le
    · rw [(model p).o.2.2 a ha0]
  have hlt : (model p).o.1 (algebraMap ℚ (K p) a) < (model p).o.1 (model p).y := by
    rw [hy]
    refine ha.trans_lt ?_
    rw [WithZero.one_lt_exp_iff]
    exact_mod_cast hp.out.pos
  have hval : (model p).o.1 ((model p).y - algebraMap ℚ (K p) a) = WithZero.exp (p : ℤ) := by
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, hy]
  exact (model p).o.ord_eq_neg_of_valuation_eq_exp hval

theorem yFibre_ord_o' (a : ℚ) : (model p).o'.ord ((model p).y - algebraMap ℚ (K p) a) = -1 := by
  have hy : (model p).o'.1 (model p).y = WithZero.exp (1 : ℤ) := by
    rw [(model p).o'.valuation_eq_exp_neg_ord (model p).y_transcendental.ne_zero,
      (model p).ord_other_y, neg_neg]
  have ha : (model p).o'.1 (algebraMap ℚ (K p) a) ≤ 1 := by
    by_cases ha0 : a = 0
    · rw [ha0, map_zero, map_zero]; exact zero_le
    · rw [(model p).o'.2.2 a ha0]
  have hlt : (model p).o'.1 (algebraMap ℚ (K p) a) < (model p).o'.1 (model p).y := by
    rw [hy]
    refine ha.trans_lt ?_
    rw [WithZero.one_lt_exp_iff]
    decide
  have hval : (model p).o'.1 ((model p).y - algebraMap ℚ (K p) a) = WithZero.exp (1 : ℤ) := by
    rw [Valuation.map_sub_eq_of_lt_left _ hlt, hy]
  exact (model p).o'.ord_eq_neg_of_valuation_eq_exp hval

theorem yFibre_nonneg (a : ℚ) : 0 ≤ yFibre p a := by
  have := (model p).functionField (relation p)
  intro P
  change (0 : ℤ) ≤ yFibre p a P
  unfold yFibre
  rw [Finsupp.add_apply, Finsupp.add_apply, Curve.div_apply]
  by_cases ho : P = (model p).o
  · subst P
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (model p).distinct, add_zero,
      yFibre_ord_o, neg_add_cancel]
  · by_cases ho' : P = (model p).o'
    · subst P
      rw [Finsupp.single_eq_of_ne (model p).distinct.symm, add_zero, Finsupp.single_eq_same,
        yFibre_ord_o', neg_add_cancel]
    · rw [Finsupp.single_eq_of_ne ho, Finsupp.single_eq_of_ne ho', add_zero, add_zero]
      have hreg : P.1 (model p).x ≤ 1 := ((model p).x_regular_iff (relation p) P).mpr ⟨ho, ho'⟩
      have hy_le : P.1 (model p).y ≤ 1 :=
        P.integralOver_subset (R := ℚ) hreg ((model p).y_integral (relation p))
      have ha_le : P.1 (algebraMap ℚ (K p) a) ≤ 1 := by
        by_cases ha0 : a = 0
        · rw [ha0, map_zero, map_zero]; exact zero_le
        · rw [P.2.2 a ha0]
      exact P.valuation_le_one_iff.mp (P.1.map_sub_le hy_le ha_le)

theorem yFibre_at_o (a : ℚ) : yFibre p a (model p).o = 0 := by
  have := (model p).functionField (relation p)
  unfold yFibre
  rw [Finsupp.add_apply, Finsupp.add_apply, Curve.div_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (model p).distinct, add_zero, yFibre_ord_o, neg_add_cancel]

theorem yFibre_at_o' (a : ℚ) : yFibre p a (model p).o' = 0 := by
  have := (model p).functionField (relation p)
  unfold yFibre
  rw [Finsupp.add_apply, Finsupp.add_apply, Curve.div_apply,
    Finsupp.single_eq_of_ne (model p).distinct.symm, add_zero, Finsupp.single_eq_same,
    yFibre_ord_o', neg_add_cancel]

theorem yFibre_deg (a : ℚ) : (yFibre p a).deg = (p : ℤ) + 1 := by
  have := (model p).functionField (relation p)
  unfold yFibre
  rw [map_add, map_add, deg_div, Curve.Divisor.deg_single, Curve.Divisor.deg_single,
    (model p).deg_o, (model p).deg_other]
  simp

/-- Complete structure of `yFibre p a` over `ℂ_[ℓ]` when `a = TateUnit.j t` (`0 < ‖t‖ < 1`):
every place in `yFibre` has multiplicity 1; every place other than `P_∞` (which sits over
`(j(t^p), j(t))`) is full in `localFibres p ℓ`; and the union of all sites in `D_ℓ(o)`
of `yFibre` is precisely `{w ∈ nthRootsFinset p t}`. -/
theorem yFibre_structure {a : ℚ} {t : ℂ_[ℓ]} (ht₀ : t ≠ 0) (ht : ‖t‖ < 1)
    (ha : TateUnit.j t = algebraMap ℚ ℂ_[ℓ] a) :
    ∃ P_inf : Closed (model p),
      P_inf.pt ∈ (yFibre p a).support ∧
      (∃ ι_inf : P_inf.F →ₐ[ℚ] ℂ_[ℓ], ι_inf P_inf.first = TateUnit.j (t ^ p)) ∧
      (∀ P ∈ (yFibre p a).support, yFibre p a P = 1) ∧
      (∀ P ∈ (yFibre p a).support, P ≠ P_inf.pt →
        ((localFibres p ℓ).atPoint P).card = P.deg) ∧
      (∀ w ∈ Polynomial.nthRootsFinset p t,
        ∃ (hw : ‖w‖ < 1) (P : Place ℚ (K p)),
          P ∈ (yFibre p a).support ∧
          (⟨w, hw⟩ : Disk ℓ) ∈ (localFibres p ℓ).atPoint P) ∧
      (∀ P ∈ (yFibre p a).support, ∀ z ∈ (localFibres p ℓ).atPoint P,
        z.val ∈ Polynomial.nthRootsFinset p t) := by
  have := (model p).functionField (relation p)
  let D := model p
  let r := relation p
  let ySubR : D.R := yR D r - algebraMap ℚ D.R a
  have hySub_ne : ySubR ≠ 0 := fun h => y_sub_ne_zero a (congrArg Subtype.val h)
  -- Helper: any closed point whose `evalR` kills `ySubR` lies in `yFibre.support`.
  have hmem_supp (P : Closed D) (hkill : P.evalR ySubR = 0) : P.pt ∈ (yFibre p a).support := by
    have hlt : P.pt.1 ((model p).y - algebraMap ℚ (K p) a) < 1 := (P.evalR_zero_iff ySubR).mp hkill
    have hpos : 0 < P.pt.ord ((model p).y - algebraMap ℚ (K p) a) :=
      (P.pt.valuation_lt_one_iff (y_sub_ne_zero a)).mp hlt
    have ho : P.pt ≠ D.o := (P.off_cusps r).1
    have ho' : P.pt ≠ D.o' := (P.off_cusps r).2
    rw [Finsupp.mem_support_iff]
    unfold yFibre
    rw [Finsupp.add_apply, Finsupp.add_apply, Curve.div_apply,
      Finsupp.single_eq_of_ne ho, Finsupp.single_eq_of_ne ho', add_zero, add_zero]
    omega
  -- 1. Build `P_inf` from `evalOtherR` at `t`.
  let e_inf : D.R →ₐ[ℚ] ℂ_[ℓ] := D.evalOtherR r ht₀ ht
  have he_inf_x : e_inf (xR D) = TateUnit.j (t ^ p) := D.evalOtherR_x r ht₀ ht (expansion_x p)
  have he_inf_y : e_inf (yR D r) = algebraMap ℚ ℂ_[ℓ] a :=
    (D.evalOtherR_y r ht₀ ht (expansion_x p)).trans ha
  have he_inf_kill : e_inf ySubR = 0 := by
    simp only [ySubR, map_sub, AlgHom.commutes, he_inf_y, sub_self]
  have hker_inf : RingHom.ker e_inf.toRingHom ≠ ⊥ := by
    intro hk
    exact hySub_ne ((RingHom.ker_eq_bot_iff_eq_zero _).mp hk _ he_inf_kill)
  obtain ⟨P_inf, ι_inf, hι_inf⟩ := exists_closed D r e_inf hker_inf
  have hP_inf_supp : P_inf.pt ∈ (yFibre p a).support :=
    hmem_supp P_inf (ι_inf.injective ((hι_inf ySubR).trans (he_inf_kill.trans (map_zero ι_inf).symm)))
  have hι_inf_x : ι_inf P_inf.first = TateUnit.j (t ^ p) := (hι_inf (xR D)).trans he_inf_x
  -- Show `((localFibres p ℓ).atPoint P_inf.pt).card + 1 ≤ P_inf.pt.deg`.
  have hP_inf_gap : ((localFibres p ℓ).atPoint P_inf.pt).card + 1 ≤ P_inf.pt.deg := by
    let g_inf : P_inf.Geometric ℂ_[ℓ] := P_inf.geometric r ℂ_[ℓ] ι_inf
    have hnot_mem : ∀ z : {z : Disk ℓ // located D r P_inf.pt z},
        localGeometric D r P_inf ℓ z ≠ g_inf := by
      intro z heq
      have haff : ∀ f : D.o.affineRing,
          (localGeometric D r P_inf ℓ z).val f = ι_inf (P_inf.evalA r f) :=
        fun f => congrArg (fun u : P_inf.Geometric ℂ_[ℓ] => u.val f) heq
      have hz_loc := (located_closed D r P_inf).mp z.property
      have hlift := P_inf.lift_affine r (D.evalR r hz_loc.choose z.val.property) ι_inf haff
      have hx_eq : TateUnit.j z.val.val = TateUnit.j (t ^ p) := by
        rw [← D.evalR_x r hz_loc.choose z.val.property (expansion_x p), hlift (xR D), hι_inf_x]
      have hy_eq : TateUnit.j (z.val.val ^ p) = TateUnit.j t := by
        rw [← D.evalR_y r hz_loc.choose z.val.property (expansion_x p), hlift (yR D r),
          hι_inf (yR D r), D.evalOtherR_y r ht₀ ht (expansion_x p)]
      have h1 := (PhiDisk.norm_large ℓ p hz_loc.choose z.val.property).2
      have h2 := (PhiDisk.norm_large ℓ p ht₀ ht).2
      rw [hx_eq, hy_eq] at h1
      exact lt_asymm h1 h2
    have := geomFinite D r P_inf ℓ
    have : Finite {z : Disk ℓ // located D r P_inf.pt z} :=
      Finite.of_injective (localGeometric D r P_inf ℓ) (localGeometric_injective D r P_inf ℓ)
    let : Fintype (P_inf.Geometric ℂ_[ℓ]) := Fintype.ofFinite _
    let : Fintype {z : Disk ℓ // located D r P_inf.pt z} := Fintype.ofFinite _
    have hcard_lt : Fintype.card {z : Disk ℓ // located D r P_inf.pt z} <
        Fintype.card (P_inf.Geometric ℂ_[ℓ]) := by
      refine Fintype.card_lt_of_injective_of_notMem (b := g_inf) (localGeometric D r P_inf ℓ)
        (localGeometric_injective D r P_inf ℓ) ?_
      rintro ⟨z, hz⟩
      exact hnot_mem z hz
    have hcard_sites : ((localFibres p ℓ).atPoint P_inf.pt).card =
        Fintype.card {z : Disk ℓ // located D r P_inf.pt z} := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun z => mem_fibres D r)
    have hcard_geom : Fintype.card (P_inf.Geometric ℂ_[ℓ]) = P_inf.pt.deg := by
      rw [← Nat.card_eq_fintype_card, P_inf.card_geometric r ℂ_[ℓ]]
    omega
  -- 2. For every `w ∈ nthRootsFinset p t`, build a site in `yFibre`.
  have hroot_site : ∀ w ∈ Polynomial.nthRootsFinset p t,
      ∃ (hw : ‖w‖ < 1) (P : Place ℚ (K p)),
        P ∈ (yFibre p a).support ∧ (⟨w, hw⟩ : Disk ℓ) ∈ (localFibres p ℓ).atPoint P := by
    intro w hw_mem
    have hw_pow : w ^ p = t := (Polynomial.mem_nthRootsFinset hp.out.pos _).mp hw_mem
    have hw₀ : w ≠ 0 := Polynomial.ne_zero_of_mem_nthRootsFinset ht₀ hw_mem
    have hw_lt : ‖w‖ < 1 := YapNorm.root_lt_one ht hp.out.pos hw_mem
    let ew : D.R →ₐ[ℚ] ℂ_[ℓ] := D.evalR r hw₀ hw_lt
    have hew_y : ew (yR D r) = algebraMap ℚ ℂ_[ℓ] a := by
      rw [D.evalR_y r hw₀ hw_lt (expansion_x p), hw_pow, ha]
    have hew_kill : ew ySubR = 0 := by
      simp only [ySubR, map_sub, AlgHom.commutes, hew_y, sub_self]
    have hker_w : RingHom.ker ew.toRingHom ≠ ⊥ := by
      intro hk
      exact hySub_ne ((RingHom.ker_eq_bot_iff_eq_zero _).mp hk _ hew_kill)
    obtain ⟨Pw, ιw, hιw⟩ := exists_closed D r ew hker_w
    have hPw_supp : Pw.pt ∈ (yFibre p a).support :=
      hmem_supp Pw (ιw.injective ((hιw ySubR).trans (hew_kill.trans (map_zero ιw).symm)))
    have hloc : located D r Pw.pt ⟨w, hw_lt⟩ := by
      refine (located_closed D r Pw).mpr ⟨hw₀, fun f => ?_⟩
      change ew (affineMap D r f) = 0 ↔ Pw.pt.1 (f : K p) < 1
      rw [← hιw (affineMap D r f), map_eq_zero_iff ιw ιw.injective]
      exact Pw.evalA_zero_iff r f
    exact ⟨hw_lt, Pw.pt, hPw_supp, (mem_fibres D r).mpr hloc⟩
  -- 3. Every site of every place in `yFibre.support` lies in `nthRootsFinset p t`.
  have hsite_in_roots : ∀ P ∈ (yFibre p a).support, ∀ z ∈ (localFibres p ℓ).atPoint P,
      z.val ∈ Polynomial.nthRootsFinset p t := by
    intro P hP z hz
    have hPo : P ≠ D.o := by
      intro heq
      rw [heq, Finsupp.mem_support_iff, yFibre_at_o] at hP
      exact hP rfl
    have hPo' : P ≠ D.o' := by
      intro heq
      rw [heq, Finsupp.mem_support_iff, yFibre_at_o'] at hP
      exact hP rfl
    have hreg : P.1 D.x ≤ 1 := (D.x_regular_iff r P).mpr ⟨hPo, hPo'⟩
    let Pc : Closed D := ⟨P, hreg⟩
    have hord_pos : 0 < P.ord ((model p).y - algebraMap ℚ (K p) a) := by
      have hnn : (0 : ℤ) ≤ yFibre p a P := yFibre_nonneg (p := p) a P
      have hne := Finsupp.mem_support_iff.mp hP
      unfold yFibre at hnn hne
      rw [Finsupp.add_apply, Finsupp.add_apply, Curve.div_apply,
        Finsupp.single_eq_of_ne hPo, Finsupp.single_eq_of_ne hPo', add_zero, add_zero] at hnn hne
      omega
    have hkill : Pc.evalR ySubR = 0 :=
      (Pc.evalR_zero_iff ySubR).mpr (P.valuation_lt_one_of_ord_pos hord_pos)
    obtain ⟨hz₀, haff⟩ := (located_closed D r Pc).mp ((mem_fibres D r).mp hz)
    let ez : Pc.Geometric ℂ_[ℓ] := ⟨D.evalAffine r hz₀ z.property, haff⟩
    obtain ⟨ιz, hιz⟩ := (Pc.geometric_bijective r ℂ_[ℓ]).2 ez
    have haff_eq : ∀ f, D.evalAffine r hz₀ z.property f = ιz (Pc.evalA r f) :=
      fun f => congrArg (fun u : Pc.Geometric ℂ_[ℓ] => u.val f) hιz.symm
    have hlift := Pc.lift_affine r (D.evalR r hz₀ z.property) ιz haff_eq
    have hy_val : TateUnit.j (z.val ^ p) = TateUnit.j t := by
      have h0 : D.evalR r hz₀ z.property ySubR = 0 := by
        rw [hlift ySubR, hkill, map_zero]
      simp only [ySubR, map_sub, AlgHom.commutes, D.evalR_y r hz₀ z.property (expansion_x p)] at h0
      exact (sub_eq_zero.mp h0).trans ha.symm
    have hzp_lt : ‖z.val ^ p‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) z.property hp.out.ne_zero
    have h1lt : 1 < ‖TateUnit.j t‖ := by
      rw [TateUnit.norm_j (norm_pos_iff.mpr ht₀) ht]
      exact (one_lt_inv₀ (norm_pos_iff.mpr ht₀)).mpr ht
    have hzp_eq : z.val ^ p = t :=
      (MazurTate.disk_param h1lt).unique ⟨pow_ne_zero p hz₀, hzp_lt, hy_val⟩ ⟨ht₀, ht, rfl⟩
    exact (Polynomial.mem_nthRootsFinset hp.out.pos _).mpr hzp_eq
  -- 4. Sharp counting chain: `p + 1 ≤ 1 + ∑ card(atPoint P) ≤ ∑ P.deg ≤ ∑ yFibre(P) * P.deg = p + 1`.
  let allSites : Finset (Disk ℓ) := (yFibre p a).support.biUnion (localFibres p ℓ).atPoint
  have hall_sub : (Polynomial.nthRootsFinset p t).card ≤ allSites.card := by
    let emb : {w // w ∈ Polynomial.nthRootsFinset p t} → Disk ℓ := fun w =>
      ⟨w.val, (hroot_site w.val w.property).choose⟩
    have hinj : Function.Injective emb := fun u v h =>
      Subtype.ext (congrArg (fun d : Disk ℓ => d.val) h)
    have hmem_all : ∀ w, emb w ∈ allSites := by
      intro w
      obtain ⟨P, hP, hz⟩ := (hroot_site w.val w.property).choose_spec
      exact Finset.mem_biUnion.mpr ⟨P, hP, hz⟩
    calc
      (Polynomial.nthRootsFinset p t).card =
          Fintype.card {w // w ∈ Polynomial.nthRootsFinset p t} := (Fintype.card_coe _).symm
      _ = (Finset.univ.image emb).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ allSites.card := Finset.card_le_card fun z hz => by
          obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hz
          exact hmem_all w
  have hdisj : Set.PairwiseDisjoint ((yFibre p a).support : Set (Place ℚ (K p)))
      (localFibres p ℓ).atPoint := by
    intro P _ Q _ hPQ
    change Disjoint ((localFibres p ℓ).atPoint P) ((localFibres p ℓ).atPoint Q)
    rw [Finset.disjoint_left]
    intro z hzP hzQ
    exact hPQ ((localFibres p ℓ).unique hzP hzQ)
  have hall_card : allSites.card = ∑ P ∈ (yFibre p a).support, ((localFibres p ℓ).atPoint P).card :=
    Finset.card_biUnion hdisj
  have hroots_card : (Polynomial.nthRootsFinset p t).card = p := DiskHecke.roots_card hp.out.pos ht₀
  have hsum_le_deg : (∑ P ∈ (yFibre p a).support, ((localFibres p ℓ).atPoint P).card) + 1 ≤
      ∑ P ∈ (yFibre p a).support, P.deg := by
    have hsplit1 := Finset.add_sum_erase (yFibre p a).support
      (fun P => ((localFibres p ℓ).atPoint P).card) hP_inf_supp
    have hsplit2 := Finset.add_sum_erase (yFibre p a).support (fun P => P.deg) hP_inf_supp
    have hrest : ∑ P ∈ (yFibre p a).support.erase P_inf.pt, ((localFibres p ℓ).atPoint P).card ≤
        ∑ P ∈ (yFibre p a).support.erase P_inf.pt, P.deg :=
      Finset.sum_le_sum fun P _ => (localFibres p ℓ).size P
    omega
  have hdeg_le_tot : (∑ P ∈ (yFibre p a).support, (P.deg : ℤ)) ≤ (yFibre p a).deg := by
    rw [Curve.Divisor.deg_eq_sum]
    refine Finset.sum_le_sum fun P hP => ?_
    have h1 : 1 ≤ yFibre p a P := by
      have hnn : (0 : ℤ) ≤ yFibre p a P := yFibre_nonneg (p := p) a P
      have hne := Finsupp.mem_support_iff.mp hP
      omega
    exact le_mul_of_one_le_left (Int.natCast_nonneg _) h1
  have htot_eq : (yFibre p a).deg = (p : ℤ) + 1 := yFibre_deg a
  have hp_le_sum : p ≤ ∑ P ∈ (yFibre p a).support, ((localFibres p ℓ).atPoint P).card :=
    hroots_card.symm.le.trans (hall_sub.trans_eq hall_card)
  have hsum_eq_deg : (∑ P ∈ (yFibre p a).support, ((localFibres p ℓ).atPoint P).card) + 1 =
      ∑ P ∈ (yFibre p a).support, P.deg := by
    have h1 : (p : ℤ) + 1 ≤ ((∑ P ∈ (yFibre p a).support, ((localFibres p ℓ).atPoint P).card : ℕ) : ℤ) + 1 := by
      exact_mod_cast Nat.add_le_add_right hp_le_sum 1
    have h2 : ((∑ P ∈ (yFibre p a).support, P.deg : ℕ) : ℤ) ≤ (p : ℤ) + 1 := by
      rw [Nat.cast_sum]
      exact hdeg_le_tot.trans_eq htot_eq
    omega
  have hdeg_eq_tot : (∑ P ∈ (yFibre p a).support, (P.deg : ℤ)) = (yFibre p a).deg := by
    have h1 : (p : ℤ) + 1 ≤ ∑ P ∈ (yFibre p a).support, (P.deg : ℤ) := by
      rw [← Nat.cast_sum]
      exact_mod_cast (Nat.add_le_add_right hp_le_sum 1).trans hsum_le_deg
    omega
  refine ⟨P_inf, hP_inf_supp, ⟨ι_inf, hι_inf_x⟩, ?_, ?_, hroot_site, hsite_in_roots⟩
  · -- Every place has multiplicity 1
    intro P hP
    by_contra hne1
    have h2 : 2 ≤ yFibre p a P := by
      have hnn : (0 : ℤ) ≤ yFibre p a P := yFibre_nonneg (p := p) a P
      have hne := Finsupp.mem_support_iff.mp hP
      omega
    have hstrict : (∑ Q ∈ (yFibre p a).support, (Q.deg : ℤ)) < (yFibre p a).deg := by
      rw [Curve.Divisor.deg_eq_sum]
      refine Finset.sum_lt_sum (fun Q hQ => ?_) ⟨P, hP, ?_⟩
      · have h1 : 1 ≤ yFibre p a Q := by
          have hnn : (0 : ℤ) ≤ yFibre p a Q := yFibre_nonneg (p := p) a Q
          have hne := Finsupp.mem_support_iff.mp hQ
          omega
        exact le_mul_of_one_le_left (Int.natCast_nonneg _) h1
      · have hdp : (0 : ℤ) < P.deg := Int.natCast_pos.mpr P.deg_pos
        nlinarith
    exact hstrict.ne hdeg_eq_tot
  · -- Every place ≠ P_inf is full
    intro P hP hPne
    by_contra hnot
    have hlt : ((localFibres p ℓ).atPoint P).card < P.deg :=
      lt_of_le_of_ne ((localFibres p ℓ).size P) hnot
    have hsplit1 := Finset.add_sum_erase (yFibre p a).support
      (fun Q => ((localFibres p ℓ).atPoint Q).card) hP_inf_supp
    have hsplit2 := Finset.add_sum_erase (yFibre p a).support (fun Q => Q.deg) hP_inf_supp
    have hstrict : ∑ Q ∈ (yFibre p a).support.erase P_inf.pt, ((localFibres p ℓ).atPoint Q).card <
        ∑ Q ∈ (yFibre p a).support.erase P_inf.pt, Q.deg :=
      Finset.sum_lt_sum (fun Q _ => (localFibres p ℓ).size Q)
        ⟨P, Finset.mem_erase.mpr ⟨hPne, hP⟩, hlt⟩
    omega

private theorem eval_quad_algHom {R S : Type*} [CommRing R] [CommRing S]
    [Algebra ℚ R] [Algebra ℚ S] (φ : R →ₐ[ℚ] S) (x : R) (s_rat p_rat : ℚ) :
    φ (x ^ 2 - algebraMap ℚ R s_rat * x + algebraMap ℚ R p_rat) =
      ((X ^ 2 - C s_rat * X + C p_rat : Polynomial ℚ).map (algebraMap ℚ S)).eval (φ x) := by
  simp only [map_add, map_sub, map_mul, map_pow, AlgHom.commutes,
    Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, eval_add, eval_sub, eval_mul, eval_pow,
    eval_X, eval_C]

/-- Subcase A divisor construction: given `a = j(s^p)` with `s ∈ ℚ_[ℓ]`, `0 < ‖s‖ < 1`,
and `Q(X) = X^2 - s_rat X + p_rat` vanishing at `j(s^(p^2))` and `j(s)`,
there is an effective `ℚ`-rational divisor `W` on `X_0(p)` that is full in `localFibres p ℓ`,
off `o`, with centered localization equal to `subcaseADivisor p hs`. -/
theorem exists_divisor_subcaseA {a s_rat p_rat : ℚ} {s : ℚ_[ℓ]}
    (hs₀ : s ≠ 0) (hs : ‖s‖ < 1)
    (ha : TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] (s ^ p)) = algebraMap ℚ ℂ_[ℓ] a)
    (hQ_up : ((X ^ 2 - C s_rat * X + C p_rat : Polynomial ℚ).map (algebraMap ℚ ℂ_[ℓ])).eval
      (TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] (s ^ p) ^ p)) = 0)
    (hQ_dn : ((X ^ 2 - C s_rat * X + C p_rat : Polynomial ℚ).map (algebraMap ℚ ℂ_[ℓ])).eval
      (TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] s)) = 0) :
    ∃ W : Curve.Divisor ℚ (K p),
      0 ≤ W ∧ W (model p).o = 0 ∧ (localFibres p ℓ).Full W ∧
      (localFibres p ℓ).localize 1 (centered (model p).o W) = subcaseADivisor p hs ∧
      ∀ z ∈ ((localFibres p ℓ).localize 1 W).support,
        z.val ^ p = algebraMap ℚ_[ℓ] ℂ_[ℓ] (s ^ p) := by
  have := (model p).functionField (relation p)
  let D := model p
  let r := relation p
  let u : ℂ_[ℓ] := algebraMap ℚ_[ℓ] ℂ_[ℓ] s
  have hu₀ : u ≠ 0 := (map_ne_zero (algebraMap ℚ_[ℓ] ℂ_[ℓ])).mpr hs₀
  have hu : ‖u‖ < 1 := by rwa [norm_algebraMap']
  let t : ℂ_[ℓ] := u ^ p
  have ht₀ : t ≠ 0 := pow_ne_zero p hu₀
  have ht : ‖t‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hu hp.out.ne_zero
  have ha' : TateUnit.j t = algebraMap ℚ ℂ_[ℓ] a := by simpa only [t, u, map_pow] using ha
  obtain ⟨P_inf, hP_inf_supp, ⟨ι_inf, hι_inf_x⟩, hmult1, hfull_ne, hroot_site, hsite_in⟩ :=
    yFibre_structure (p := p) (ℓ := ℓ) ht₀ ht ha'
  let Q : Polynomial ℚ := X ^ 2 - C s_rat * X + C p_rat
  let qR : D.R := xR D ^ 2 - algebraMap ℚ D.R s_rat * xR D + algebraMap ℚ D.R p_rat
  let qElem : K p := qR.val
  let W : Curve.Divisor ℚ (K p) := (yFibre p a).filter (fun P => ¬ (P.1 qElem < 1))
  have hQ_iff (P : Closed D) (ι : P.F →ₐ[ℚ] ℂ_[ℓ]) :
      P.pt.1 qElem < 1 ↔ (Q.map (algebraMap ℚ ℂ_[ℓ])).eval (ι P.first) = 0 := by
    rw [← P.evalR_zero_iff qR, ← map_eq_zero_iff ι ι.injective]
    change (ι.comp P.evalR) qR = 0 ↔ _
    rw [eval_quad_algHom (ι.comp P.evalR) (xR D) s_rat p_rat]
    rfl
  have hP_inf_Q : P_inf.pt.1 qElem < 1 := by
    rw [hQ_iff P_inf ι_inf, hι_inf_x]
    simpa only [Q, t, u, map_pow] using hQ_up
  have hW_nn : 0 ≤ W := Fibres.filter_nonneg (yFibre_nonneg a) _
  have hW_o : W D.o = 0 := by
    dsimp only [W, D]
    rw [Finsupp.filter_apply, yFibre_at_o, ite_self]
  have hW_supp_sub : ∀ P ∈ W.support, P ∈ (yFibre p a).support ∧ ¬ (P.1 qElem < 1) := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hP
    split_ifs at hP with hq
    · exact (hP rfl).elim
    · exact ⟨Finsupp.mem_support_iff.mpr hP, hq⟩
  have hW_full : (localFibres p ℓ).Full W := by
    intro P hP
    obtain ⟨hPf, hPq⟩ := hW_supp_sub P hP
    refine hfull_ne P hPf ?_
    rintro rfl
    exact hPq hP_inf_Q
  -- Characterize the `j`-values where `Q` vanishes among `nthRootsFinset p t`: ONLY `u`!
  have hQ_root_iff (w : ℂ_[ℓ]) (hw : w ∈ Polynomial.nthRootsFinset p t) :
      (Q.map (algebraMap ℚ ℂ_[ℓ])).eval (TateUnit.j w) = 0 ↔ w = u := by
    have hQ_fac : Q.map (algebraMap ℚ ℂ_[ℓ]) =
        (X - C (TateUnit.j (t ^ p))) * (X - C (TateUnit.j u)) := by
      have hmQ : Q.Monic := by
        rw [Polynomial.Monic, Polynomial.leadingCoeff]
        have hd : Q.natDegree = 2 := by simp [Q]; compute_degree!
        rw [hd]; simp [Q, Polynomial.coeff_X_pow]
      have hmon : (Q.map (algebraMap ℚ ℂ_[ℓ])).Monic := hmQ.map _
      have hdeg : (Q.map (algebraMap ℚ ℂ_[ℓ])).natDegree = 2 := by
        rw [hmQ.natDegree_map]
        simp [Q]; compute_degree!
      have hr1 : (Q.map (algebraMap ℚ ℂ_[ℓ])).IsRoot (TateUnit.j (t ^ p)) := by
        simpa only [Polynomial.IsRoot, Q, t, u, map_pow] using hQ_up
      have hr2 : (Q.map (algebraMap ℚ ℂ_[ℓ])).IsRoot (TateUnit.j u) := by
        simpa only [Polynomial.IsRoot, Q, u] using hQ_dn
      have hne_j : TateUnit.j (t ^ p) ≠ TateUnit.j u := by
        have h1 := (PhiDisk.norm_large ℓ p ht₀ ht).2
        have h2 := (PhiDisk.norm_small ℓ p ht₀ ht
          ((Polynomial.mem_nthRoots hp.out.pos).mpr (show u ^ p = t from rfl))).2.2
        intro heq
        rw [heq] at h1
        exact (h2.trans h1).ne rfl
      obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr hr1
      have hR_root : R.IsRoot (TateUnit.j u) := by
        have h := hr2
        rw [Polynomial.IsRoot, hR, eval_mul, eval_sub, eval_X, eval_C] at h
        exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne_j.symm)
      obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hR_root
      have hQS : Q.map (algebraMap ℚ ℂ_[ℓ]) =
          (X - C (TateUnit.j (t ^ p))) * (X - C (TateUnit.j u)) * S := by
        rw [hR, hS, mul_assoc]
      have hS_mon : S.Monic := by
        have hprod_mon : ((X - C (TateUnit.j (t ^ p))) * (X - C (TateUnit.j u))).Monic :=
          (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
        have hlc := congrArg Polynomial.leadingCoeff hQS
        rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hS_deg : S.natDegree = 0 := by
        have hprod_ne : (X - C (TateUnit.j (t ^ p))) * (X - C (TateUnit.j u)) ≠ 0 :=
          ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).ne_zero
        have hd1 := congrArg Polynomial.natDegree hQS
        rw [hdeg, Polynomial.natDegree_mul hprod_ne hS_mon.ne_zero,
          Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
          Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hd1
        omega
      rw [hQS, Polynomial.eq_one_of_monic_natDegree_zero hS_mon hS_deg, mul_one]
    rw [hQ_fac, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
    constructor
    · rintro (heq | heq)
      · exfalso
        have h1 := (PhiDisk.norm_large ℓ p ht₀ ht).2
        have h2 := (PhiDisk.norm_small ℓ p ht₀ ht
          ((Polynomial.mem_nthRoots hp.out.pos).mpr
            ((Polynomial.mem_nthRootsFinset hp.out.pos _).mp hw))).2.2
        rw [heq] at h2
        exact (h1.trans h2).ne rfl
      · have hw₀ := Polynomial.ne_zero_of_mem_nthRootsFinset ht₀ hw
        have hw_lt := YapNorm.root_lt_one ht hp.out.pos hw
        have h1lt : 1 < ‖TateUnit.j u‖ := by
          rw [TateUnit.norm_j (norm_pos_iff.mpr hu₀) hu]
          exact (one_lt_inv₀ (norm_pos_iff.mpr hu₀)).mpr hu
        exact (MazurTate.disk_param h1lt).unique ⟨hw₀, hw_lt, heq⟩ ⟨hu₀, hu, rfl⟩
    · rintro rfl
      exact Or.inr rfl
  -- Identify `(localFibres p ℓ).localize 1 W` with the sum over `(nthRootsFinset p t).erase u`.
  have hloc_W : (localFibres p ℓ).localize 1 W =
      ∑ z ∈ ((Polynomial.nthRootsFinset p t).erase u).attach,
        unitPoint (rootDiskOf (p := p) hu z.val (Finset.mem_of_mem_erase z.property)) := by
    apply cycle_ext
    intro x
    rw [Finsupp.finsetSum_apply]
    have hRHS : (∑ z ∈ ((Polynomial.nthRootsFinset p t).erase u).attach,
        unitPoint (rootDiskOf (p := p) hu z.val (Finset.mem_of_mem_erase z.property)) x) =
        if x.val ∈ (Polynomial.nthRootsFinset p t).erase u then 1 else 0 := by
      by_cases hx : x.val ∈ (Polynomial.nthRootsFinset p t).erase u
      · rw [ite_eq_left hx, Finset.sum_eq_single ⟨x.val, hx⟩]
        · simp [unitPoint, rootDiskOf]
        · intro z _ hne
          rw [unitPoint, Finsupp.single_eq_of_ne]
          intro heq
          exact hne (Subtype.ext (congrArg (fun d : Disk ℓ => d.val) heq).symm)
        · intro hnot
          exact (hnot (Finset.mem_attach _ _)).elim
      · rw [ite_eq_right hx]
        refine Finset.sum_eq_zero fun z _ => ?_
        rw [unitPoint, Finsupp.single_eq_of_ne]
        intro heq
        exact hx (heq ▸ z.property)
    rw [hRHS]
    by_cases hx_mem : x.val ∈ (Polynomial.nthRootsFinset p t).erase u
    · rw [ite_eq_left hx_mem]
      obtain ⟨hw_lt, P, hPf, hxP⟩ := hroot_site x.val (Finset.mem_of_mem_erase hx_mem)
      have hxP' : x ∈ (localFibres p ℓ).atPoint P := by
        convert hxP using 1
      have hP_ne_o : P ≠ D.o := by
        intro heq
        rw [heq, Finsupp.mem_support_iff, yFibre_at_o] at hPf
        exact hPf rfl
      have hP_ne_o' : P ≠ D.o' := by
        intro heq
        rw [heq, Finsupp.mem_support_iff, yFibre_at_o'] at hPf
        exact hPf rfl
      let Pc : Closed D := ⟨P, (D.x_regular_iff r P).mpr ⟨hP_ne_o, hP_ne_o'⟩⟩
      obtain ⟨_, ιx, hιx⟩ := first_of_mem_fibres D r (expansion_x p) Pc hxP'
      have hnotQ : ¬ (P.1 qElem < 1) := by
        rw [hQ_iff Pc ιx, ← hιx, hQ_root_iff x.val (Finset.mem_of_mem_erase hx_mem)]
        exact (Finset.mem_erase.mp hx_mem).1
      rw [(localFibres p ℓ).localize_at W hxP']
      simp only [W, Finsupp.filter_apply, ite_eq_left hnotQ]
      exact hmult1 P hPf
    · rw [ite_eq_right hx_mem]
      by_contra hne0
      obtain ⟨P, hPW, hxP⟩ := (localFibres p ℓ).support_localize (Finsupp.mem_support_iff.mpr hne0)
      rw [(localFibres p ℓ).restrict_one] at hxP
      obtain ⟨hPf, hnotQ⟩ := hW_supp_sub P hPW
      have hx_root := hsite_in P hPf x hxP
      have hP_ne_o : P ≠ D.o := by
        intro heq
        rw [heq, Finsupp.mem_support_iff, yFibre_at_o] at hPf
        exact hPf rfl
      have hP_ne_o' : P ≠ D.o' := by
        intro heq
        rw [heq, Finsupp.mem_support_iff, yFibre_at_o'] at hPf
        exact hPf rfl
      let Pc : Closed D := ⟨P, (D.x_regular_iff r P).mpr ⟨hP_ne_o, hP_ne_o'⟩⟩
      obtain ⟨_, ιx, hιx⟩ := first_of_mem_fibres D r (expansion_x p) Pc hxP
      have hne_u : x.val ≠ u := by
        intro heq
        apply hnotQ
        rw [hQ_iff Pc ιx, ← hιx, hQ_root_iff x.val hx_root]
        exact heq
      exact hx_mem (Finset.mem_erase.mpr ⟨hne_u, hx_root⟩)
  refine ⟨W, hW_nn, hW_o, hW_full, ?_, ?_⟩
  · rw [full_center hW_full, offset, hloc_W]
    have hdeg_sum : (∑ z ∈ ((Polynomial.nthRootsFinset p t).erase u).attach,
        unitPoint (rootDiskOf (p := p) hu z.val (Finset.mem_of_mem_erase z.property))).degree =
        (((Polynomial.nthRootsFinset p t).erase u).attach.card : ℤ) := by
      rw [map_sum]
      simp [unitPoint]
    rw [hdeg_sum, subcaseADivisor]
    simp only [basePoint, Finset.sum_sub_distrib, Finset.sum_const]
    congr 1
    rw [unitPoint, Finsupp.smul_single, nsmul_eq_mul, mul_one]
  · intro z hz
    rw [hloc_W] at hz
    have hne0 := Finsupp.mem_support_iff.mp hz
    rw [Finsupp.finsetSum_apply] at hne0
    obtain ⟨w, _, hw_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne0
    have hzw : z = rootDiskOf (p := p) hu w.val (Finset.mem_of_mem_erase w.property) := by
      by_contra hne
      exact hw_ne (Finsupp.single_eq_of_ne hne)
    rw [hzw]
    change w.val ^ p = algebraMap ℚ_[ℓ] ℂ_[ℓ] (s ^ p)
    have hwp := (Polynomial.mem_nthRootsFinset hp.out.pos _).mp (Finset.mem_of_mem_erase w.property)
    simpa only [t, u, map_pow] using hwp

/-- Subcase B divisor construction: given `a = j(s₁^p)` with `s₁^p = s₂^p`, `s₁ ≠ s₂`,
and `Q(X) = X^2 - s_rat X + p_rat` vanishing at `j(s₁)` and `j(s₂)`,
there is an effective `ℚ`-rational divisor `X` on `X_0(p)` that is full in `localFibres p ℓ`,
off `o`, with centered localization equal to `basePoint z₁ + basePoint z₂`. -/
theorem exists_divisor_subcaseB {a s_rat p_rat : ℚ} {t : ℂ_[ℓ]}
    (ht₀ : t ≠ 0) (ht : ‖t‖ < 1)
    (ha : TateUnit.j t = algebraMap ℚ ℂ_[ℓ] a)
    {z₁ z₂ : Disk ℓ} (hz₁ : z₁.val ^ p = t) (hz₂ : z₂.val ^ p = t) (hne : z₁ ≠ z₂)
    (hQ₁ : ((X ^ 2 - C s_rat * X + C p_rat : Polynomial ℚ).map (algebraMap ℚ ℂ_[ℓ])).eval
      (TateUnit.j z₁.val) = 0)
    (hQ₂ : ((X ^ 2 - C s_rat * X + C p_rat : Polynomial ℚ).map (algebraMap ℚ ℂ_[ℓ])).eval
      (TateUnit.j z₂.val) = 0) :
    ∃ E : Curve.Divisor ℚ (K p),
      0 ≤ E ∧ E (model p).o = 0 ∧ (localFibres p ℓ).Full E ∧
      (localFibres p ℓ).localize 1 (centered (model p).o E) = basePoint z₁ + basePoint z₂ ∧
      ∀ z ∈ ((localFibres p ℓ).localize 1 E).support, z.val ^ p = t := by
  have := (model p).functionField (relation p)
  let D := model p
  let r := relation p
  obtain ⟨P_inf, hP_inf_supp, ⟨ι_inf, hι_inf_x⟩, hmult1, hfull_ne, hroot_site, hsite_in⟩ :=
    yFibre_structure (p := p) (ℓ := ℓ) ht₀ ht ha
  let Q : Polynomial ℚ := X ^ 2 - C s_rat * X + C p_rat
  let qR : D.R := xR D ^ 2 - algebraMap ℚ D.R s_rat * xR D + algebraMap ℚ D.R p_rat
  let qElem : K p := qR.val
  let E : Curve.Divisor ℚ (K p) := (yFibre p a).filter (fun P => P.1 qElem < 1)
  have hQ_iff (P : Closed D) (ι : P.F →ₐ[ℚ] ℂ_[ℓ]) :
      P.pt.1 qElem < 1 ↔ (Q.map (algebraMap ℚ ℂ_[ℓ])).eval (ι P.first) = 0 := by
    rw [← P.evalR_zero_iff qR, ← map_eq_zero_iff ι ι.injective]
    change (ι.comp P.evalR) qR = 0 ↔ _
    rw [eval_quad_algHom (ι.comp P.evalR) (xR D) s_rat p_rat]
    rfl
  have hz₁_mem : z₁.val ∈ Polynomial.nthRootsFinset p t :=
    (Polynomial.mem_nthRootsFinset hp.out.pos _).mpr hz₁
  have hz₂_mem : z₂.val ∈ Polynomial.nthRootsFinset p t :=
    (Polynomial.mem_nthRootsFinset hp.out.pos _).mpr hz₂
  have hz₁₀ : z₁.val ≠ 0 := Polynomial.ne_zero_of_mem_nthRootsFinset ht₀ hz₁_mem
  have hz₂₀ : z₂.val ≠ 0 := Polynomial.ne_zero_of_mem_nthRootsFinset ht₀ hz₂_mem
  have hne_j : TateUnit.j z₁.val ≠ TateUnit.j z₂.val := by
    intro heq
    have h1lt : 1 < ‖TateUnit.j z₁.val‖ := by
      rw [TateUnit.norm_j (norm_pos_iff.mpr hz₁₀) z₁.property]
      exact (one_lt_inv₀ (norm_pos_iff.mpr hz₁₀)).mpr z₁.property
    have hval := (MazurTate.disk_param h1lt).unique ⟨hz₁₀, z₁.property, rfl⟩ ⟨hz₂₀, z₂.property, heq.symm⟩
    exact hne (Subtype.ext hval)
  have hQ_fac : Q.map (algebraMap ℚ ℂ_[ℓ]) =
      (X - C (TateUnit.j z₁.val)) * (X - C (TateUnit.j z₂.val)) := by
    have hmQ : Q.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff]
      have hd : Q.natDegree = 2 := by simp [Q]; compute_degree!
      rw [hd]; simp [Q, Polynomial.coeff_X_pow]
    have hmon : (Q.map (algebraMap ℚ ℂ_[ℓ])).Monic := hmQ.map _
    have hdeg : (Q.map (algebraMap ℚ ℂ_[ℓ])).natDegree = 2 := by
      rw [hmQ.natDegree_map]
      simp [Q]; compute_degree!
    obtain ⟨R, hR⟩ := Polynomial.dvd_iff_isRoot.mpr (show (Q.map (algebraMap ℚ ℂ_[ℓ])).IsRoot _ from hQ₁)
    have hR_root : R.IsRoot (TateUnit.j z₂.val) := by
      have h := hQ₂
      rw [hR, eval_mul, eval_sub, eval_X, eval_C] at h
      exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne_j.symm)
    obtain ⟨S, hS⟩ := Polynomial.dvd_iff_isRoot.mpr hR_root
    have hQS : Q.map (algebraMap ℚ ℂ_[ℓ]) =
        (X - C (TateUnit.j z₁.val)) * (X - C (TateUnit.j z₂.val)) * S := by
      rw [hR, hS, mul_assoc]
    have hS_mon : S.Monic := by
      have hprod_mon : ((X - C (TateUnit.j z₁.val)) * (X - C (TateUnit.j z₂.val))).Monic :=
        (Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)
      have hlc := congrArg Polynomial.leadingCoeff hQS
      rw [hmon.leadingCoeff, Polynomial.leadingCoeff_mul, hprod_mon.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hS_deg : S.natDegree = 0 := by
      have hprod_ne : (X - C (TateUnit.j z₁.val)) * (X - C (TateUnit.j z₂.val)) ≠ 0 :=
        ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).ne_zero
      have hd1 := congrArg Polynomial.natDegree hQS
      rw [hdeg, Polynomial.natDegree_mul hprod_ne hS_mon.ne_zero,
        Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at hd1
      omega
    rw [hQS, Polynomial.eq_one_of_monic_natDegree_zero hS_mon hS_deg, mul_one]
  have hP_inf_notQ : ¬ (P_inf.pt.1 qElem < 1) := by
    rw [hQ_iff P_inf ι_inf, hι_inf_x, hQ_fac, eval_mul, eval_sub, eval_sub, eval_X, eval_C,
      eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    rintro (heq | heq)
    · have h1 := (PhiDisk.norm_large ℓ p ht₀ ht).2
      have h2 := (PhiDisk.norm_small ℓ p ht₀ ht ((Polynomial.mem_nthRoots hp.out.pos).mpr hz₁)).2.2
      rw [← heq] at h2
      exact (h1.trans h2).ne rfl
    · have h1 := (PhiDisk.norm_large ℓ p ht₀ ht).2
      have h2 := (PhiDisk.norm_small ℓ p ht₀ ht ((Polynomial.mem_nthRoots hp.out.pos).mpr hz₂)).2.2
      rw [← heq] at h2
      exact (h1.trans h2).ne rfl
  have hE_nn : 0 ≤ E := Fibres.filter_nonneg (yFibre_nonneg a) _
  have hE_o : E D.o = 0 := by
    dsimp only [E, D]
    rw [Finsupp.filter_apply, yFibre_at_o, ite_self]
  have hE_supp_sub : ∀ P ∈ E.support, P ∈ (yFibre p a).support ∧ P.1 qElem < 1 := by
    intro P hP
    rw [Finsupp.mem_support_iff, Finsupp.filter_apply] at hP
    split_ifs at hP with hq
    · exact ⟨Finsupp.mem_support_iff.mpr hP, hq⟩
    · exact (hP rfl).elim
  have hE_full : (localFibres p ℓ).Full E := by
    intro P hP
    obtain ⟨hPf, hPq⟩ := hE_supp_sub P hP
    refine hfull_ne P hPf ?_
    rintro rfl
    exact hP_inf_notQ hPq
  have hQ_root_iff (x : Disk ℓ) (hx : x.val ∈ Polynomial.nthRootsFinset p t) :
      (Q.map (algebraMap ℚ ℂ_[ℓ])).eval (TateUnit.j x.val) = 0 ↔ x = z₁ ∨ x = z₂ := by
    rw [hQ_fac, eval_mul, eval_sub, eval_sub, eval_X, eval_C, eval_C, mul_eq_zero,
      sub_eq_zero, sub_eq_zero]
    have hx₀ := Polynomial.ne_zero_of_mem_nthRootsFinset ht₀ hx
    constructor
    · rintro (heq | heq)
      · left
        have h1lt : 1 < ‖TateUnit.j z₁.val‖ := by
          rw [TateUnit.norm_j (norm_pos_iff.mpr hz₁₀) z₁.property]
          exact (one_lt_inv₀ (norm_pos_iff.mpr hz₁₀)).mpr z₁.property
        exact Subtype.ext ((MazurTate.disk_param h1lt).unique ⟨hx₀, x.property, heq⟩ ⟨hz₁₀, z₁.property, rfl⟩)
      · right
        have h1lt : 1 < ‖TateUnit.j z₂.val‖ := by
          rw [TateUnit.norm_j (norm_pos_iff.mpr hz₂₀) z₂.property]
          exact (one_lt_inv₀ (norm_pos_iff.mpr hz₂₀)).mpr z₂.property
        exact Subtype.ext ((MazurTate.disk_param h1lt).unique ⟨hx₀, x.property, heq⟩ ⟨hz₂₀, z₂.property, rfl⟩)
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hloc_E : (localFibres p ℓ).localize 1 E = unitPoint z₁ + unitPoint z₂ := by
    apply cycle_ext
    intro x
    rw [Finsupp.add_apply, unitPoint, unitPoint]
    by_cases hx : x = z₁ ∨ x = z₂
    · have hval_at : ∀ z : Disk ℓ, z.val ∈ Polynomial.nthRootsFinset p t →
          (Q.map (algebraMap ℚ ℂ_[ℓ])).eval (TateUnit.j z.val) = 0 →
          (localFibres p ℓ).localize 1 E z = 1 := by
        intro z hz_mem hz_Q
        obtain ⟨_, P, hPf, hzP⟩ := hroot_site z.val hz_mem
        have hzP' : z ∈ (localFibres p ℓ).atPoint P := by convert hzP using 1
        have hP_ne_o : P ≠ D.o := by
          intro heq
          rw [heq, Finsupp.mem_support_iff, yFibre_at_o] at hPf
          exact hPf rfl
        have hP_ne_o' : P ≠ D.o' := by
          intro heq
          rw [heq, Finsupp.mem_support_iff, yFibre_at_o'] at hPf
          exact hPf rfl
        let Pc : Closed D := ⟨P, (D.x_regular_iff r P).mpr ⟨hP_ne_o, hP_ne_o'⟩⟩
        obtain ⟨_, ιz, hιz⟩ := first_of_mem_fibres D r (expansion_x p) Pc hzP'
        have hPQ : P.1 qElem < 1 := by
          rw [hQ_iff Pc ιz, ← hιz]
          exact hz_Q
        rw [(localFibres p ℓ).localize_at E hzP']
        simp only [E, Finsupp.filter_apply, ite_eq_left hPQ]
        exact hmult1 P hPf
      rcases hx with rfl | rfl
      · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero]
        exact hval_at x hz₁_mem hQ₁
      · rw [Finsupp.single_eq_of_ne hne.symm, Finsupp.single_eq_same, zero_add]
        exact hval_at x hz₂_mem hQ₂
    · push Not at hx
      rw [Finsupp.single_eq_of_ne hx.1, Finsupp.single_eq_of_ne hx.2, add_zero]
      by_contra hne0
      obtain ⟨P, hPE, hxP⟩ := (localFibres p ℓ).support_localize (Finsupp.mem_support_iff.mpr hne0)
      rw [(localFibres p ℓ).restrict_one] at hxP
      obtain ⟨hPf, hPQ⟩ := hE_supp_sub P hPE
      have hx_root := hsite_in P hPf x hxP
      have hP_ne_o : P ≠ D.o := by
        intro heq
        rw [heq, Finsupp.mem_support_iff, yFibre_at_o] at hPf
        exact hPf rfl
      have hP_ne_o' : P ≠ D.o' := by
        intro heq
        rw [heq, Finsupp.mem_support_iff, yFibre_at_o'] at hPf
        exact hPf rfl
      let Pc : Closed D := ⟨P, (D.x_regular_iff r P).mpr ⟨hP_ne_o, hP_ne_o'⟩⟩
      obtain ⟨_, ιx, hιx⟩ := first_of_mem_fibres D r (expansion_x p) Pc hxP
      have hQ0 : (Q.map (algebraMap ℚ ℂ_[ℓ])).eval (TateUnit.j x.val) = 0 := by
        rw [hιx, ← hQ_iff Pc ιx]
        exact hPQ
      rcases (hQ_root_iff x hx_root).mp hQ0 with h1 | h2
      · exact hx.1 h1
      · exact hx.2 h2
  refine ⟨E, hE_nn, hE_o, hE_full, ?_, ?_⟩
  · rw [full_center hE_full, offset, hloc_E, map_add]
    simp only [unitPoint, basePoint, Finsupp.degree_single]
    rw [show (1 : ℤ) + 1 = 2 by rfl, show Finsupp.single (origin ℓ) (2 : ℤ) =
      Finsupp.single (origin ℓ) 1 + Finsupp.single (origin ℓ) 1 by
        rw [← Finsupp.single_add]; norm_num]
    abel
  · intro z hz
    rw [hloc_E] at hz
    have hne0 := Finsupp.mem_support_iff.mp hz
    rw [Finsupp.add_apply, unitPoint, unitPoint] at hne0
    by_cases h1 : z = z₁
    · rw [h1]; exact hz₁
    · by_cases h2 : z = z₂
      · rw [h2]; exact hz₂
      · rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, add_zero] at hne0
        exact (hne0 rfl).elim

end SplitCartan

end

end SplitCartanDivisors
