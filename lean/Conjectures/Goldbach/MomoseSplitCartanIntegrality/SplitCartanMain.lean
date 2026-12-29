import Conjectures.Goldbach.MomoseSplitCartanIntegrality.SplitCartanDivisor
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.GeneralTransfer
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.SplitCartanDetect
import Conjectures.Goldbach.MomoseSplitCartanIntegrality.ArtinAssembly

-- SPDX-License-Identifier: Apache-2.0

/-!
Stage 5 (`SplitCartanMain`):
Assemble the 4-stage pipeline into `momose_of_law`:
1. Obtain a nonzero integer Hecke killer `(s, b)` from `integer_operator` + `AbsoluteLaw p`.
2. Exclude `p ∣ E.j.den`: at `ℓ = p`, Subcase B is impossible (`p - 1 ≤ 2`) and Subcase A
   produces a full effective divisor `W` on `D_p(o)` killed directly by `(s, b)`, contradicting
   `detect_combo_subcaseA`.
3. Hence `‖(E.j : ℂ_[p])‖ ≤ 1`, making every `p`-th root of `u.q` safe (`Safe p`) via
   `safe_of_rat` and `safe_powerPoint_iff`.
4. For any odd prime `ℓ ∣ E.j.den`: transfer vanishing via `transfer_divisor` and conclude
   by `detect_combo_subcaseA` (Subcase A) or `detect_combo_subcaseB` (Subcase B).
-/

section SplitCartanMain

open CuspField.ClassicalJ CuspOperators CuspZeros MazurQuotient MazurTate TateCurvesTheta
open scoped Classical

noncomputable section

namespace SplitCartan

/-- Step 1: Exclude `ℓ = p` using `KillsFibres` directly on the `p`-adic disk. -/
theorem not_dvd_at_level {p : ℕ} [hp : Fact p.Prime] (hp37 : 37 ≤ p)
    {E : WeierstrassCurve ℚ} [E.IsElliptic] (gp : GeneratorPair p E)
    {s : Finset Word} {b : Word → ℤ}
    (hk : KillsFibres p s b)
    (hn : (∑ w ∈ s, b w • (CuspOperators.ClassicalJ.stable p).word ℚ w) ≠ 0) :
    ¬ p ∣ E.j.den := by
  intro hd
  have hp2 : 2 < p := by omega
  obtain ⟨s_rat, p_rat, u, hu_j, hsub⟩ := local_tate_dichotomy (ℓ := p) hp37 hp2 gp hd
  rcases hsub with ⟨t, ht₀, ht, htp, hQ_up, hQ_dn⟩ | ⟨hne, _⟩
  · have ha : TateUnit.j (algebraMap ℚ_[p] ℂ_[p] (t ^ p)) = algebraMap ℚ ℂ_[p] E.j := by
      rw [htp]
      have he := specialize_j (u.baseChange ℂ_[p])
      rw [TateParameter.baseChange_q_coe, ← u.algebraMap_tateJ ℂ_[p], hu_j] at he
      exact he.trans ((algebraMap ℚ_[p] ℂ_[p]).map_rat_algebraMap E.j)
    have hQ_up' : ((Polynomial.X ^ 2 - Polynomial.C s_rat * Polynomial.X + Polynomial.C p_rat :
        Polynomial ℚ).map (algebraMap ℚ ℂ_[p])).eval
        (TateUnit.j (algebraMap ℚ_[p] ℂ_[p] (t ^ p) ^ p)) = 0 := by
      simpa only [htp] using hQ_up
    obtain ⟨W, hW_nn, _, hW_full, hW_loc, _⟩ :=
      exists_divisor_subcaseA (p := p) (ℓ := p) ht₀ ht ha hQ_up' hQ_dn
    have hv := centered_vanish hk hW_nn hW_full
    rw [hW_loc] at hv
    exact hn (detect_combo_subcaseA (CuspOperators.ClassicalJ.stable p)
      ((model p).hasPoles (relation p)) hp2 ht₀ ht s b hv)
  · exact hne rfl

/-- Step 2: Exclude any odd prime `ℓ > 2` using `p`-adic integrality (`‖E.j‖_p ≤ 1`) + `transfer_divisor`. -/
theorem not_dvd_at_odd {p ℓ : ℕ} [hp : Fact p.Prime] [hℓp : Fact ℓ.Prime]
    (hp37 : 37 ≤ p) (hℓ : 2 < ℓ)
    {E : WeierstrassCurve ℚ} [E.IsElliptic] (gp : GeneratorPair p E)
    {s : Finset Word} {b : Word → ℤ}
    (hk : KillsFibres p s b)
    (hn : (∑ w ∈ s, b w • (CuspOperators.ClassicalJ.stable p).word ℚ w) ≠ 0) :
    ¬ ℓ ∣ E.j.den := by
  have hp_not_dvd : ¬ p ∣ E.j.den := not_dvd_at_level hp37 gp hk hn
  have hEj_p : ‖(E.j : ℂ_[p])‖ ≤ 1 := by
    have h1 : ‖(E.j : ℚ_[p])‖ ≤ 1 := by
      by_contra! hgt
      exact hp_not_dvd (pole_iff.mpr hgt)
    have h2 : (E.j : ℂ_[p]) = algebraMap ℚ_[p] ℂ_[p] (E.j : ℚ_[p]) :=
      ((algebraMap ℚ_[p] ℂ_[p]).map_rat_algebraMap E.j).symm
    rw [h2, norm_algebraMap']
    exact h1
  intro hd
  have hpodd : Odd p := hp.out.odd_of_ne_two (by omega)
  obtain ⟨s_rat, p_rat, u, hu_j, hsub⟩ := local_tate_dichotomy (ℓ := ℓ) hp37 hℓ gp hd
  have hu_tate : TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] (u.q : ℚ_[ℓ])) = algebraMap ℚ ℂ_[ℓ] E.j := by
    have he := specialize_j (u.baseChange ℂ_[ℓ])
    rw [TateParameter.baseChange_q_coe, ← u.algebraMap_tateJ ℂ_[ℓ], hu_j] at he
    exact he.trans ((algebraMap ℚ_[ℓ] ℂ_[ℓ]).map_rat_algebraMap E.j)
  have hsafe_of_pow : ∀ z : ColemanLog.Disk ℓ,
      z.val ^ p = algebraMap ℚ_[ℓ] ℂ_[ℓ] (u.q : ℚ_[ℓ]) → Safe p z := by
    intro z hzp
    apply (safe_powerPoint_iff p ⟨p, hp.out⟩ z).mp
    refine safe_of_rat p ?_ hEj_p
    change TateUnit.j (z.val ^ p) = algebraMap ℚ ℂ_[ℓ] E.j
    rw [hzp, hu_tate]
  rcases hsub with ⟨t, ht₀, ht, htp, hQ_up, hQ_dn⟩ |
      ⟨_, s₁, s₂, hs₁p, hs₂p, hne, hnorm₁, hQ₁, hQ₂⟩
  · have ha : TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] (t ^ p)) = algebraMap ℚ ℂ_[ℓ] E.j := by
      rw [htp]; exact hu_tate
    have hQ_up' : ((Polynomial.X ^ 2 - Polynomial.C s_rat * Polynomial.X + Polynomial.C p_rat :
        Polynomial ℚ).map (algebraMap ℚ ℂ_[ℓ])).eval
        (TateUnit.j (algebraMap ℚ_[ℓ] ℂ_[ℓ] (t ^ p) ^ p)) = 0 := by
      simpa only [htp] using hQ_up
    obtain ⟨W, hW_nn, hW_o, hW_full, hW_loc, hW_pow⟩ :=
      exists_divisor_subcaseA (p := p) (ℓ := ℓ) ht₀ ht ha hQ_up' hQ_dn
    have hsafe : SafeSupport p ((localFibres p ℓ).localize 1 W) := by
      intro z hz
      exact hsafe_of_pow z (htp ▸ hW_pow z hz)
    have hv := transfer_divisor hk hW_nn hW_full hW_o hsafe
    rw [hW_loc] at hv
    exact hn (detect_combo_subcaseA (CuspOperators.ClassicalJ.stable p)
      ((model p).hasPoles (relation p)) hℓ ht₀ ht s b hv)
  · let t : ℂ_[ℓ] := algebraMap ℚ_[ℓ] ℂ_[ℓ] (u.q : ℚ_[ℓ])
    have ht₀ : t ≠ 0 := (map_ne_zero (algebraMap ℚ_[ℓ] ℂ_[ℓ])).mpr u.q.ne_zero
    have ht : ‖t‖ < 1 := by simpa only [t, norm_algebraMap'] using u.norm_lt_one
    let z₁ : ColemanLog.Disk ℓ := ⟨(s₁.q : ℂ_[ℓ]), s₁.norm_lt_one⟩
    let z₂ : ColemanLog.Disk ℓ := ⟨(s₂.q : ℂ_[ℓ]), s₂.norm_lt_one⟩
    have hz₁p : z₁.val ^ p = t := by
      change (s₁.q : ℂ_[ℓ]) ^ p = _
      rw [← Units.val_pow_eq_pow_val, hs₁p, TateParameter.baseChange_q_coe]
    have hz₂p : z₂.val ^ p = t := by
      change (s₂.q : ℂ_[ℓ]) ^ p = _
      rw [← Units.val_pow_eq_pow_val, hs₂p, TateParameter.baseChange_q_coe]
    have hz_ne : z₁ ≠ z₂ := fun h => hne (Units.ext (congrArg Subtype.val h))
    obtain ⟨Xdiv, hX_nn, hX_o, hX_full, hX_loc, hX_pow⟩ :=
      exists_divisor_subcaseB (p := p) (ℓ := ℓ) ht₀ ht hu_tate hz₁p hz₂p hz_ne hQ₁ hQ₂
    have hsafe : SafeSupport p ((localFibres p ℓ).localize 1 Xdiv) := by
      intro z hz
      exact hsafe_of_pow z (hX_pow z hz)
    have hv := transfer_divisor hk hX_nn hX_full hX_o hsafe
    rw [hX_loc] at hv
    exact hn (detect_combo_subcaseB (CuspOperators.ClassicalJ.stable p)
      ((model p).hasPoles (relation p)) hℓ hpodd s₁.q.ne_zero hnorm₁ (hz₁p.trans hz₂p.symm) s b hv)

/-- Main theorem conditional on `AbsoluteLaw p` for `37 ≤ p`. -/
theorem momose_of_law (law : ∀ (p : ℕ) [Fact p.Prime], 37 ≤ p → AbsoluteLaw p) : (by
  classical
  exact
    ∀ p : ℕ, p.Prime → 37 ≤ p →
    let K := AlgebraicClosure ℚ
    let T (E : WeierstrassCurve ℚ) : AddSubgroup (E.toAffine.baseChange K).Point :=
      ((p:ℤ) • AddMonoidHom.id (E.toAffine.baseChange K).Point).ker
    let act (E : WeierstrassCurve ℚ) (g : K ≃ₐ[ℚ] K) (P : T E) : T E :=
      let h := WeierstrassCurve.Affine.Point.map (W' := E.toAffine) g.toAlgHom
      ⟨h P.val, by
        change (p:ℤ) • h P.val = 0
        rw [← map_zsmul,show (p:ℤ) • P.val = 0 from P.property,map_zero]⟩
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic],
      (∃ (e : T E ≃+ (Fin 2 → ZMod p)) (U V : Submodule (ZMod p) (Fin 2 → ZMod p)),
        U ≠ ⊥ ∧ V ≠ ⊥ ∧ IsCompl U V ∧
        ∀ g : K ≃ₐ[ℚ] K,
          let sends (D R : Submodule (ZMod p) (Fin 2 → ZMod p)) :=
            ∀ v ∈ D, e (act E g (e.symm v)) ∈ R
          (sends U U ∧ sends V V) ∨ (sends U V ∧ sends V U)) →
        ∀ q : ℕ, q.Prime → q ≠ 2 → ¬ q ∣ E.j.den) := by
  classical
  intro p hp hp37 K T act E hE hsplit q hq hq2
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hq_gt2 : 2 < q := by
    have := hq.two_le
    omega
  obtain ⟨gp⟩ := generatorPair_of_splitCartan hp hsplit
  obtain ⟨s, b, hn, hkill⟩ := integer_operator (model p) (relation p) (expansion_x p)
    (by omega : 23 ≤ p) (law p hp37) (CuspOperators.ClassicalJ.stable p)
  have hk : KillsFibres p s b := fun D hD hf => hkill D 1 hD ((Fibres.full_iff hD).mp hf)
  exact not_dvd_at_odd hp37 hq_gt2 gp hk hn

end SplitCartan

end

end SplitCartanMain
