import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.Hadamard
import Conjectures.Goldbach.LiLiuRampFloor.Spectrum.ExplicitFormula

section

-- SPDX-License-Identifier: Apache-2.0
/- Analytic part of Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Conductors
SHA256 f5fd20486fa2b8e97e9ff5f05cf9e587323acad62077ae5e875eec5fe9752424.
Finite certificate data and its imports have been omitted. -/

noncomputable section
namespace PrimePowerAP.FourPole

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux

-- Analytic estimates adapted from Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19.
/-! ### Part 3: Digamma shift bound and all-character averaging -/

lemma digamma_re_le_shift {x : ℝ} (hx : 0 < x) (N : ℕ) :
    (Complex.digamma (x : ℂ)).re ≤ Real.log (x + (N : ℝ)) - ∑ j ∈ Finset.range N, 1 / (x + (j : ℝ)) := by
  have hshift : ∀ n : ℕ, deriv (fun t => Real.log (Real.Gamma t)) (x + (n : ℝ)) =
      deriv (fun t => Real.log (Real.Gamma t)) x + ∑ j ∈ Finset.range n, 1 / (x + (j : ℝ)) := by
    intro n
    induction n with
    | zero => simp
    | succ m ih =>
      rw [Nat.cast_succ, ← add_assoc,
        Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.deriv_log_Gamma_add_one (by positivity),
        ih, Finset.sum_range_succ]
      ring
  have hle := (Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.deriv_log_Gamma_le_log_le
    (x := x + (N : ℝ)) (by positivity)).1
  have hdig := Conjectures.Goldbach.GmDirichletZeroCountAux.GammaSolution.digamma_ofReal hx
  have hre : (Complex.digamma (x : ℂ)).re = deriv (fun t => Real.log (Real.Gamma t)) x := by
    rw [hdig, Complex.ofReal_re]
  linarith [hshift N]

lemma card_even_odd_char {d : ℕ} [NeZero d] (hd : 3 ≤ d) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even)).card = d.totient / 2 ∧
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even)).card = d.totient / 2 ∧
    2 * (d.totient / 2) = d.totient := by
  classical
  have hex_odd : ∃ ψ : DirichletCharacter ℂ d, ψ (-1 : ZMod d) = -1 := by
    by_contra hall
    have hall1 : ∀ χ : DirichletCharacter ℂ d, χ (-1 : ZMod d) = 1 := by
      intro χ
      rcases χ.even_or_odd with he | ho
      · exact he
      · exact absurd ⟨χ, ho⟩ hall
    have hsum := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod d)) (-1 : ZMod d)
    have hne : (1 : ZMod d) ≠ (-1 : ZMod d) := by
      intro h
      have h2 : (2 : ZMod d) = 0 := by linear_combination h
      have hdvd : d ∣ 2 := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using h2)
      have hle : d ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
      omega
    rw [ite_eq_right hne] at hsum
    have hcard : (∑ χ : DirichletCharacter ℂ d, χ (1 : ZMod d)⁻¹ * χ (-1 : ZMod d)) = (d.totient : ℂ) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d, χ (1 : ZMod d)⁻¹ * χ (-1 : ZMod d) = 1 := by
        intro χ; simp [hall1 χ]
      simp_rw [h1, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity, nsmul_eq_mul, mul_one]
    rw [hcard] at hsum
    have hφ0 : (d.totient : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (by omega)).ne'
    exact hφ0 hsum
  obtain ⟨ψ, hψ⟩ := hex_odd
  let E := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even)
  let O := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even)
  have hbij : E.card = O.card := by
    refine Finset.card_bij (fun χ _ => ψ * χ) ?_ ?_ ?_
    · intro χ hχ
      have hE : χ (-1 : ZMod d) = 1 := (Finset.mem_filter.mp hχ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro hev
      have h1 : (ψ * χ) (-1 : ZMod d) = -1 := by simp [hψ, hE]
      have h2 : (ψ * χ) (-1 : ZMod d) = 1 := hev
      norm_num [h1] at h2
    · intro χ₁ _ χ₂ _ h; exact mul_left_cancel h
    · intro χ hχ
      refine ⟨ψ⁻¹ * χ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by group⟩
      have hO : ¬ χ.Even := (Finset.mem_filter.mp hχ).2
      have hχneg : χ (-1 : ZMod d) = -1 := (χ.even_or_odd).resolve_left hO
      have hψinv : ψ⁻¹ (-1 : ZMod d) = -1 := by
        have h1 : (ψ⁻¹ * ψ) (-1 : ZMod d) = 1 := by
          rw [inv_mul_cancel]; exact MulChar.one_apply isUnit_one.neg
        rw [MulChar.mul_apply, hψ, mul_neg, mul_one] at h1
        linear_combination -h1
      change (ψ⁻¹ * χ) (-1 : ZMod d) = 1
      simp [hψinv, hχneg]
  have htot : E.card + O.card = d.totient := by
    have h1 := Finset.card_filter_add_card_filter_not (fun χ : DirichletCharacter ℂ d => χ.Even) (s := Finset.univ)
    have h2 : (Finset.univ : Finset (DirichletCharacter ℂ d)).card = d.totient := by
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
    have hE : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.Even) = E := rfl
    have hO : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => ¬ χ.Even) = O := rfl
    rw [hE, hO, h2] at h1
    exact h1
  dsimp only [E, O] at hbij htot
  exact ⟨by omega, by omega, by omega⟩

private lemma card_conductor_dvd {d m : ℕ} [NeZero d] [NeZero m] (hm : m ∣ d) :
    (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m)).card = m.totient := by
  classical
  have hset : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m) =
      Finset.univ.image (DirichletCharacter.changeLevel hm) := by
    ext χ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hdvd
      have hmem := (DirichletCharacter.mem_conductorSet_iff_conductor_dvd χ hm).mpr hdvd
      obtain ⟨_, ψ, hψ⟩ := hmem
      exact ⟨ψ, hψ.symm⟩
    · rintro ⟨ψ, rfl⟩
      rw [ψ.conductor_changeLevel hm]
      exact DirichletCharacter.conductor_dvd_level ψ
  rw [hset, Finset.card_image_of_injective _ (DirichletCharacter.changeLevel_injective hm),
    Finset.card_univ, ← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]

def phiPrimInt (f : ℕ) : ℤ :=
  ∑ k ∈ f.divisors, (ArithmeticFunction.moebius (f / k) : ℤ) * (k.totient : ℤ)

lemma sum_log_conductor_eq {d : ℕ} [NeZero d] :
    (∑ χ : DirichletCharacter ℂ d, Real.log (χ.conductor : ℝ) =
      ∑ f ∈ d.divisors, (phiPrimInt f : ℝ) * Real.log (f : ℝ)) ∧
    (∑ f ∈ d.divisors, phiPrimInt f = (d.totient : ℤ)) := by
  classical
  let c (f : ℕ) : ℤ := ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f)).card : ℤ)
  have hsum_dvd : ∀ m ∈ d.divisors, ∑ f ∈ m.divisors, c f = (m.totient : ℤ) := by
    intro m hm
    have hm_dvd : m ∣ d := Nat.dvd_of_mem_divisors hm
    have hm_ne : m ≠ 0 := ne_of_gt (Nat.pos_of_mem_divisors hm)
    have : NeZero m := ⟨hm_ne⟩
    have hfib : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m)).card =
        ∑ f ∈ m.divisors, (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f)).card := by
      have h1 := Finset.card_eq_sum_card_fiberwise
        (s := Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m))
        (t := m.divisors) (f := fun χ : DirichletCharacter ℂ d => χ.conductor)
        (fun χ hχ => Nat.mem_divisors.mpr ⟨(Finset.mem_filter.mp hχ).2, hm_ne⟩)
      rw [h1]
      refine Finset.sum_congr rfl fun f hf => ?_
      congr 1; ext χ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ Nat.dvd_of_mem_divisors hf, h⟩⟩
    have htot := card_conductor_dvd hm_dvd
    rw [hfib] at htot
    dsimp [c]
    exact_mod_cast htot
  have hc_eq : ∀ f ∈ d.divisors, c f = phiPrimInt f := by
    intro f hf
    have hf_dvd : f ∣ d := Nat.dvd_of_mem_divisors hf
    have hf_pos : 0 < f := Nat.pos_of_mem_divisors hf
    -- Apply Möbius inversion directly on f.divisors
    have h1 : phiPrimInt f = ∑ k ∈ f.divisors, (ArithmeticFunction.moebius (f / k) : ℤ) * ∑ g ∈ k.divisors, c g := by
      dsimp [phiPrimInt]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ∈ d.divisors := Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hk).trans hf_dvd, NeZero.ne d⟩
      rw [hsum_dvd k hkd]
    rw [h1]
    have hswap : (∑ k ∈ f.divisors, (ArithmeticFunction.moebius (f / k) : ℤ) * ∑ g ∈ k.divisors, c g) =
        ∑ g ∈ f.divisors, c g * ∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => ⟨p.2, f / p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        rcases Finset.mem_sigma.mp hp with ⟨h1, h2⟩
        have h1d : p.1 ∣ f := Nat.dvd_of_mem_divisors h1
        have h2d : p.2 ∣ p.1 := Nat.dvd_of_mem_divisors h2
        have hfg_ne : f / p.2 ≠ 0 := by
          have := Nat.le_of_dvd hf_pos (h2d.trans h1d)
          exact Nat.ne_of_gt (Nat.div_pos this (Nat.pos_of_mem_divisors h2))
        refine Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨h2d.trans h1d, hf_pos.ne'⟩,
          Nat.mem_divisors.mpr ⟨?_, hfg_ne⟩⟩
        obtain ⟨a, ha⟩ := h1d
        obtain ⟨b, hb⟩ := h2d
        have hp10 : p.1 ≠ 0 := (Nat.pos_of_mem_divisors h1).ne'
        have hp20 : p.2 ≠ 0 := (Nat.pos_of_mem_divisors h2).ne'
        refine ⟨b, ?_⟩
        dsimp only
        have hdiv1 : p.2 * b * a / p.2 = b * a := by
          rw [mul_assoc, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hp20)]
        have hdiv2 : p.2 * b * a / (p.2 * b) = a :=
          Nat.mul_div_cancel_left _ (by rw [← hb]; exact Nat.pos_of_ne_zero hp10)
        rw [ha, hb, hdiv1, hdiv2, mul_comm]
      · intro p₁ hp₁ p₂ hp₂ heq
        have h2 : p₁.2 = p₂.2 := congrArg Sigma.fst heq
        have hdiv : f / p₁.1 = f / p₂.1 := by simpa [h2] using congrArg Sigma.snd heq
        have hd1 : p₁.1 ∣ f := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₁).1
        have hd2 : p₂.1 ∣ f := Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp hp₂).1
        have h1 : p₁.1 = p₂.1 := by
          have he1 := Nat.mul_div_cancel' hd1
          have he2 := Nat.mul_div_cancel' hd2
          rw [hdiv] at he1
          have hq0 : f / p₂.1 ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hf_pos hd2)
            (Nat.pos_of_mem_divisors (Finset.mem_sigma.mp hp₂).1))
          exact mul_right_cancel₀ hq0 (he1.trans he2.symm)
        cases p₁; cases p₂; simp at h1 h2; subst h1; subst h2; rfl
      · intro q hq
        rcases Finset.mem_sigma.mp hq with ⟨hq1, hq2⟩
        have hgd : q.1 ∣ f := Nat.dvd_of_mem_divisors hq1
        have hjd : q.2 ∣ f / q.1 := Nat.dvd_of_mem_divisors hq2
        have hq1_pos : 0 < q.1 := Nat.pos_of_mem_divisors hq1
        have hq2_pos : 0 < q.2 := Nat.pos_of_mem_divisors hq2
        obtain ⟨a, ha⟩ := hjd
        have hf_eq : f = q.1 * q.2 * a := by
          calc f = q.1 * (f / q.1) := (Nat.mul_div_cancel' hgd).symm
            _ = q.1 * (q.2 * a) := by rw [ha]
            _ = q.1 * q.2 * a := by ring
        have ha_pos : 0 < a := by
          by_contra h; have ha0 : a = 0 := by omega
          rw [ha0, mul_zero] at hf_eq; omega
        refine ⟨⟨q.1 * a, q.1⟩, Finset.mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨⟨q.2, by linarith⟩, hf_pos.ne'⟩,
          Nat.mem_divisors.mpr ⟨⟨a, rfl⟩, (mul_pos hq1_pos ha_pos).ne'⟩⟩, ?_⟩
        refine Sigma.ext rfl (heq_of_eq ?_)
        show f / (q.1 * a) = q.2
        rw [show f = (q.1 * a) * q.2 by linarith, Nat.mul_div_cancel_left _ (mul_pos hq1_pos ha_pos)]
      · intro p _; ring
    rw [hswap]
    have hmoeb : ∀ g ∈ f.divisors, (∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ)) =
        if g = f then 1 else 0 := by
      intro g hg
      have hgd : g ∣ f := Nat.dvd_of_mem_divisors hg
      have hg_pos : 0 < g := Nat.pos_of_mem_divisors hg
      have hfg_pos : 0 < f / g := Nat.div_pos (Nat.le_of_dvd hf_pos hgd) hg_pos
      have hsum_m' : (∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ)) =
          if f / g = 1 then 1 else 0 := by
        have h0 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) (f / g) =
            (1 : ArithmeticFunction ℤ) (f / g) := by
          rw [ArithmeticFunction.moebius_mul_coe_zeta]
        simp only [ArithmeticFunction.mul_apply, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply, ArithmeticFunction.one_apply] at h0
        have heq_s : ∑ x ∈ Nat.divisorsAntidiagonal (f / g),
            (ArithmeticFunction.moebius x.1 : ℤ) * ((if x.2 = 0 then (0 : ℕ) else 1 : ℕ) : ℤ) =
            ∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ) := by
          rw [Nat.sum_divisorsAntidiagonal (f := fun x y => (ArithmeticFunction.moebius x : ℤ) * ((if y = 0 then (0 : ℕ) else 1 : ℕ) : ℤ))]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjd : j ∣ f / g := Nat.dvd_of_mem_divisors hj
          have hne : (f / g) / j ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hfg_pos hjd) (Nat.pos_of_mem_divisors hj))
          rw [ite_eq_right hne]
          simp
        rw [heq_s] at h0
        exact h0
      rw [hsum_m']
      have hiff : f / g = 1 ↔ g = f := by
        constructor
        · intro h; have := Nat.mul_div_cancel' hgd; rw [h, mul_one] at this; exact this
        · intro h; subst h; exact Nat.div_self hf_pos
      by_cases hgf : g = f
      · rw [ite_eq_left hgf, ite_eq_left (hiff.mpr hgf)]
      · rw [ite_eq_right hgf, ite_eq_right (fun h => hgf (hiff.mp h))]
    have hff : f ∈ f.divisors := Nat.mem_divisors.mpr ⟨dvd_refl f, hf_pos.ne'⟩
    calc c f = ∑ g ∈ f.divisors, c g * (if g = f then 1 else 0) := by
            simp [Finset.sum_ite_eq', hff]
      _ = ∑ g ∈ f.divisors, c g * ∑ j ∈ (f / g).divisors, (ArithmeticFunction.moebius j : ℤ) :=
            Finset.sum_congr rfl fun g hg => by rw [hmoeb g hg]
  have hsum_phi : ∑ f ∈ d.divisors, phiPrimInt f = (d.totient : ℤ) := by
    rw [← hsum_dvd d (Nat.mem_divisors.mpr ⟨dvd_rfl, NeZero.ne d⟩)]
    exact Finset.sum_congr rfl fun f hf => (hc_eq f hf).symm
  refine ⟨?_, hsum_phi⟩
  have hfib_sum := Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (DirichletCharacter ℂ d)))
    (t := d.divisors) (g := fun χ : DirichletCharacter ℂ d => χ.conductor)
    (fun χ _ => Nat.mem_divisors.mpr ⟨DirichletCharacter.conductor_dvd_level χ, NeZero.ne d⟩)
    (f := fun χ : DirichletCharacter ℂ d => Real.log (χ.conductor : ℝ))
  rw [← hfib_sum]
  refine Finset.sum_congr rfl fun f hf => ?_
  have hconst : ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f),
      Real.log (χ.conductor : ℝ) =
      ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f)).card : ℝ) * Real.log (f : ℝ) := by
    calc ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f),
            Real.log (χ.conductor : ℝ)
        = ∑ _χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f), Real.log (f : ℝ) :=
            Finset.sum_congr rfl fun χ hχ => by rw [(Finset.mem_filter.mp hχ).2]
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [hconst]
  have hcast : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor = f)).card : ℝ) =
      (phiPrimInt f : ℝ) := by
    have h := hc_eq f hf
    dsimp [c] at h
    exact_mod_cast h
  rw [hcast]

lemma sum_logDeriv_prim_le {d : ℕ} [NeZero d] {σ : ℝ} (hσ : 1 < σ) :
    ∑ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (logDeriv χ.primitiveCharacter.LFunction (σ : ℂ)).re) ≤
      ∑ p ∈ d.primeFactors,
        (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
  classical
  have hσc : 1 < ((σ : ℂ)).re := by simpa using hσ
  -- Step 1: sum over all χ of (logDeriv χ.LFunction σ).re ≤ 0
  have hneg_eq : ∀ {q : ℕ} [NeZero q] (ψ : DirichletCharacter ℂ q),
      logDeriv ψ.LFunction (σ : ℂ) =
        -LSeries (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * ψ (n : ZMod q)) (σ : ℂ) := by
    intro q _ ψ
    have h1 := ψ.LSeries_twist_vonMangoldt_eq hσc
    have h2 : logDeriv ψ.LFunction (σ : ℂ) = deriv ψ.LFunction (σ : ℂ) / ψ.LFunction (σ : ℂ) :=
      logDeriv_apply _ _
    rw [h2, ψ.deriv_LFunction_eq_deriv_LSeries hσc, ψ.LFunction_eq_LSeries hσc]
    have h3 : -LSeries (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) =
        deriv (LSeries (fun n => ψ n)) (σ : ℂ) / LSeries (fun n => ψ n) (σ : ℂ) := by
      change LSeries (fun n => ψ n * (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) =
          -deriv (LSeries (fun n => ψ n)) (σ : ℂ) / LSeries (fun n => ψ n) (σ : ℂ) at h1
      rw [h1, neg_div, neg_neg]
    rw [← h3]
    congr 1
    exact LSeries_congr (fun {n} _ => by ring) (σ : ℂ)
  have hsum_nonpos : ∑ χ : DirichletCharacter ℂ d, (logDeriv χ.LFunction (σ : ℂ)).re ≤ 0 := by
    have hterm_sum : ∀ χ : DirichletCharacter ℂ d,
        Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d)) (σ : ℂ)) := by
      intro χ
      have hs := χ.LSeriesSummable_twist_vonMangoldt hσc
      refine hs.congr fun n => ?_
      simp [LSeries.term]; split_ifs <;> ring
    have heq : ∑ χ : DirichletCharacter ℂ d, (logDeriv χ.LFunction (σ : ℂ)).re =
        -(∑' n : ℕ, ∑ χ : DirichletCharacter ℂ d,
          (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) := by
      have h1 : ∀ χ : DirichletCharacter ℂ d,
          (logDeriv χ.LFunction (σ : ℂ)).re =
          -(∑' n : ℕ, (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) := by
        intro χ
        rw [hneg_eq χ, Complex.neg_re]
        congr 1
        unfold LSeries
        exact Complex.re_tsum (hterm_sum χ)
      have hre_sum : ∀ χ : DirichletCharacter ℂ d,
          Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) :=
        fun χ => (hterm_sum χ).map Complex.reCLM Complex.reCLM.continuous
      simp_rw [h1, Finset.sum_neg_distrib]
      congr 1
      exact (Summable.tsum_finsetSum (fun χ _ => hre_sum χ)).symm
    rw [heq]
    refine neg_nonpos.mpr (tsum_nonneg fun n => ?_)
    by_cases hn : n = 0
    · subst hn; simp [LSeries.term]
    · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
      have horth := DirichletCharacter.sum_char_inv_mul_char_eq ℂ (isUnit_one : IsUnit (1 : ZMod d)) (n : ZMod d)
      have hchar_sum : (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)) =
          if (1 : ZMod d) = (n : ZMod d) then (d.totient : ℂ) else 0 := by
        simpa [inv_one, map_one] using horth
      have hfactor : (∑ χ : DirichletCharacter ℂ d,
          (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) =
          (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
            (∑ χ : DirichletCharacter ℂ d, χ (n : ZMod d)).re := by
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp only [LSeries.term, ite_eq_right hn]
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
          show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
            (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * χ (n : ZMod d) by
              push_cast; ring]
        simp [Complex.mul_re]
      rw [hfactor, hchar_sum]
      refine mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_pos_of_pos hn0 σ).le) ?_
      split_ifs <;> simp
  -- Step 2: bound (logDeriv χ*.LFunction σ - logDeriv χ.LFunction σ).re per character χ
  have hgeom : ∀ p : ℕ, p.Prime →
      ∑' k : ℕ, (Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) = Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1) := by
    intro p hp
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hr_gt1 : 1 < (p : ℝ) ^ σ := Real.one_lt_rpow hp1 (by linarith)
    have hr_pos : 0 < (p : ℝ) ^ σ := by linarith
    let r : ℝ := ((p : ℝ) ^ σ)⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr hr_pos.le
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hr_gt1
    have hts : (∑' k : ℕ, (Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1))) =
        (Real.log (p : ℝ) * r) * ∑' k : ℕ, r ^ k := by
      rw [← tsum_mul_left]
      congr 1; ext k
      dsimp [r]; rw [pow_succ, inv_pow]; ring
    rw [hts, tsum_geometric_of_lt_one hr0 hr1]
    dsimp [r]
    field_simp [hr_pos.ne', (show (p : ℝ) ^ σ - 1 ≠ 0 by linarith)]
  have hdiff_char : ∀ χ : DirichletCharacter ℂ d,
      (letI : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
       (logDeriv χ.primitiveCharacter.LFunction (σ : ℂ)).re) - (logDeriv χ.LFunction (σ : ℂ)).re ≤
        ∑ p ∈ d.primeFactors,
          (if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
           else if p ∣ χ.conductor then 0
           else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
    intro χ
    set q := χ.conductor
    have : NeZero q := ⟨χ.conductor_ne_zero⟩
    let χq := χ.primitiveCharacter
    have hs1 : Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χq (n : ZMod q)) (σ : ℂ)) :=
      (χq.LSeriesSummable_twist_vonMangoldt hσc).congr fun n => by simp [LSeries.term]; split_ifs <;> ring
    have hs2 : Summable (LSeries.term (fun n => ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * χ (n : ZMod d)) (σ : ℂ)) :=
      (χ.LSeriesSummable_twist_vonMangoldt hσc).congr fun n => by simp [LSeries.term]; split_ifs <;> ring
    have hs1r : Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χq (k : ZMod q)) (σ : ℂ) n).re) :=
      hs1.map Complex.reCLM Complex.reCLM.continuous
    have hs2r : Summable (fun n : ℕ => (LSeries.term (fun k => ((ArithmeticFunction.vonMangoldt k : ℝ) : ℂ) * χ (k : ZMod d)) (σ : ℂ) n).re) :=
      hs2.map Complex.reCLM Complex.reCLM.continuous
    have hdiff_eq : (logDeriv χq.LFunction (σ : ℂ)).re - (logDeriv χ.LFunction (σ : ℂ)).re =
        ∑' n : ℕ, (-(ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) *
          (χq (n : ZMod q) - χ (n : ZMod d)).re) := by
      rw [hneg_eq χq, hneg_eq χ, Complex.neg_re, Complex.neg_re]
      unfold LSeries
      rw [Complex.re_tsum hs1, Complex.re_tsum hs2, neg_sub_neg, ← Summable.tsum_sub hs2r hs1r]
      congr 1; ext n
      by_cases hn : n = 0
      · subst hn; simp [LSeries.term]
      · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        simp only [LSeries.term, ite_eq_right hn]
        have hre_f : ∀ z : ℂ, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (n : ℂ) ^ (σ : ℂ)).re =
            (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * z.re := by
          intro z
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
            show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (((n : ℝ) ^ σ : ℝ) : ℂ) =
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * z by push_cast; ring]
          simp [Complex.mul_re]
        rw [hre_f, hre_f, Complex.sub_re]
        ring
    let F (n : ℕ) : ℝ := -(ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * (χq (n : ZMod q) - χ (n : ZMod d)).re
    have hFsum : Summable F := by
      have := hs2r.sub hs1r
      refine this.congr fun n => ?_
      by_cases hn : n = 0
      · subst hn; simp [F, LSeries.term]
      · have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
        dsimp only [F]
        simp only [LSeries.term, ite_eq_right hn]
        have hre_f : ∀ z : ℂ, (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (n : ℂ) ^ (σ : ℂ)).re =
            (ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) * z.re := by
          intro z
          rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn0.le,
            show ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) * z / (((n : ℝ) ^ σ : ℝ) : ℂ) =
              (((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ)) * z by push_cast; ring]
          simp [Complex.mul_re]
        rw [hre_f, hre_f, Complex.sub_re]; ring
    -- Split F into disjoint prime-power families for p ∈ d.primeFactors!
    let G (p : ℕ) (n : ℕ) : ℝ := if ∃ k : ℕ, n = p ^ (k + 1) then F n else 0
    have hF_eq : ∀ n : ℕ, F n = ∑ p ∈ d.primeFactors, G p n := by
      intro n
      by_cases hΛ : ArithmeticFunction.vonMangoldt n = 0
      · have hFn0 : F n = 0 := by simp [F, hΛ]
        rw [hFn0]
        symm
        refine Finset.sum_eq_zero fun p _ => ?_
        dsimp [G]; split_ifs
        · exact hFn0
        · rfl
      · have hpp : IsPrimePow n := by
          by_contra h; exact hΛ (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
        obtain ⟨p, k, hp, hk, rfl⟩ := hpp
        have hp' : p.Prime := hp.nat_prime
        by_cases hpd : p ∣ d
        · have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp', hpd, NeZero.ne d⟩
          rw [Finset.sum_eq_single p]
          · dsimp [G]
            have hex : ∃ m : ℕ, p ^ k = p ^ (m + 1) := ⟨k - 1, by congr 1; omega⟩
            rw [ite_eq_left hex]
          · intro r hr hne
            dsimp [G]
            rw [ite_eq_right]
            rintro ⟨m, hm⟩
            have hrp : r.Prime := (Nat.mem_primeFactors.mp hr).1
            have hdvd : r ∣ p ^ k := hm ▸ dvd_pow_self r (Nat.succ_ne_zero m)
            have hreq : r = p := (Nat.prime_dvd_prime_iff_eq hrp hp').mp (hrp.dvd_of_dvd_pow hdvd)
            exact hne hreq
          · intro hnot; exact absurd hp_mem hnot
        · have hcop : Nat.Coprime (p ^ k) d := (hp'.coprime_iff_not_dvd.mpr hpd).pow_left k
          have hagree : χq ((p ^ k : ℕ) : ZMod q) = χ ((p ^ k : ℕ) : ZMod d) := by
            simpa [χq, q] using χ.primitiveCharacter_apply_of_isCoprime hcop.isCoprime
          have hFn0 : F (p ^ k) = 0 := by dsimp [F]; rw [hagree, sub_self]; simp
          rw [hFn0]
          symm
          refine Finset.sum_eq_zero fun r _ => ?_
          dsimp [G]; split_ifs
          · exact hFn0
          · rfl
    have hGsum : ∀ p ∈ d.primeFactors, Summable (G p) := by
      intro p _
      have hFn : Summable (fun n => ‖F n‖) := hFsum.norm
      exact Summable.of_norm_bounded hFn fun n => by
        dsimp [G]; split_ifs
        · exact le_rfl
        · simp
    rw [hdiff_eq, show (∑' n, F n) = ∑' n, ∑ p ∈ d.primeFactors, G p n from tsum_congr hF_eq,
      Summable.tsum_finsetSum hGsum]
    refine Finset.sum_le_sum fun p hp => ?_
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    have hp_inj : Function.Injective (fun k : ℕ => p ^ (k + 1)) := fun k₁ k₂ h => by
      have := Nat.pow_right_injective hp_prime.two_le h; omega
    have hGp_eq : ∑' n : ℕ, G p n = ∑' k : ℕ, F (p ^ (k + 1)) := by
      have hsupp : Function.support (G p) ⊆ Set.range (fun k : ℕ => p ^ (k + 1)) := by
        intro n hn
        by_contra hnot
        have hnex : ¬ ∃ k : ℕ, n = p ^ (k + 1) := fun ⟨k, hk⟩ => hnot ⟨k, hk.symm⟩
        have hzero : G p n = 0 := by dsimp [G]; rw [ite_eq_right hnex]
        exact hn hzero
      rw [← tsum_subtype_eq_of_support_subset hsupp]
      let e : ℕ ≃ Set.range (fun k : ℕ => p ^ (k + 1)) := Equiv.ofInjective _ hp_inj
      rw [← e.tsum_eq]
      congr 1; ext k
      simp only [e, G, Equiv.ofInjective_apply]
      exact ite_eq_left (show ∃ k_1 : ℕ, p ^ (k + 1) = p ^ (k_1 + 1) from ⟨k, rfl⟩)
    rw [hGp_eq]
    have hFk_simp : ∀ k : ℕ, F (p ^ (k + 1)) =
        -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) * (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re := by
      intro k
      have hχ0 : χ ((p ^ (k + 1) : ℕ) : ZMod d) = 0 := by
        have hcast : ((p ^ (k + 1) : ℕ) : ZMod d) = (((p ^ (k + 1) : ℕ) : ℤ) : ZMod d) := by push_cast; rfl
        rw [hcast, DirichletCharacter.apply_eq_zero_iff]
        intro hcop
        have hdvd1 : p ∣ p ^ (k + 1) := dvd_pow_self p (Nat.succ_ne_zero k)
        have h1 : p ∣ Nat.gcd (p ^ (k + 1)) d := Nat.dvd_gcd hdvd1 hp_dvd
        have hcopN : Nat.Coprime (p ^ (k + 1)) d := by
          have h1' : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (d : ℤ) := by simpa using hcop
          exact Nat.isCoprime_iff_coprime.mp h1'
        rw [hcopN.gcd_eq_one] at h1
        exact hp_prime.not_dvd_one h1
      have hΛ : ArithmeticFunction.vonMangoldt (p ^ (k + 1)) = Real.log (p : ℝ) := by
        rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
          ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      have hpow : ((p ^ (k + 1) : ℕ) : ℝ) ^ σ = ((p : ℝ) ^ σ) ^ (k + 1) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_natCast ((p : ℝ) ^ σ),
          ← Real.rpow_mul (Nat.cast_nonneg p), ← Real.rpow_mul (Nat.cast_nonneg p), mul_comm]
      dsimp [F]
      rw [hχ0, Complex.zero_re, sub_zero, hΛ, hpow]
    simp_rw [hFk_simp]
    have hterm_summ : Summable (fun k : ℕ => Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) := by
      have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp_prime.one_lt
      have hr1 : ((p : ℝ) ^ σ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 (by linarith))
      have hr0 : 0 ≤ ((p : ℝ) ^ σ)⁻¹ := by positivity
      have h := (summable_geometric_of_lt_one hr0 hr1).mul_left (Real.log (p : ℝ) * ((p : ℝ) ^ σ)⁻¹)
      refine h.congr fun k => ?_; rw [pow_succ, inv_pow]; ring
    by_cases hχ1 : χ = 1
    · rw [ite_eq_left hχ1]
      have hq1 : q = 1 := by simp [q, hχ1, DirichletCharacter.conductor_one]
      have hχq1 : ∀ k : ℕ, χq ((p ^ (k + 1) : ℕ) : ZMod q) = 1 := by
        intro k
        have heq1 : ((p ^ (k + 1) : ℕ) : ZMod q) = (1 : ZMod q) := by
          apply ZMod.val_injective
          have hlt1 := ZMod.val_lt ((p ^ (k + 1) : ℕ) : ZMod q)
          have hlt2 := ZMod.val_lt (1 : ZMod q)
          omega
        rw [heq1, map_one]
      simp_rw [hχq1, Complex.one_re, mul_one, tsum_neg, hgeom p hp_prime]
      exact le_rfl
    · rw [ite_eq_right hχ1]
      by_cases hpq : p ∣ q
      · rw [ite_eq_left hpq]
        have hχq0 : ∀ k : ℕ, χq ((p ^ (k + 1) : ℕ) : ZMod q) = 0 := by
          intro k
          have hcast : ((p ^ (k + 1) : ℕ) : ZMod q) = (((p ^ (k + 1) : ℕ) : ℤ) : ZMod q) := by push_cast; rfl
          rw [hcast, DirichletCharacter.apply_eq_zero_iff]
          intro hcop
          have h1 : p ∣ Nat.gcd (p ^ (k + 1)) q := Nat.dvd_gcd (dvd_pow_self p (Nat.succ_ne_zero k)) hpq
          have hcopN : Nat.Coprime (p ^ (k + 1)) q := by
            have h1' : IsCoprime ((p ^ (k + 1) : ℕ) : ℤ) (q : ℤ) := by simpa using hcop
            exact Nat.isCoprime_iff_coprime.mp h1'
          rw [hcopN.gcd_eq_one] at h1
          exact hp_prime.not_dvd_one h1
        have hzero_term : ∀ k : ℕ, -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) * (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re = 0 := by
          intro k; rw [hχq0 k, Complex.zero_re, mul_zero]
        simp_rw [hzero_term, tsum_zero]
        exact le_rfl
      · rw [ite_eq_right hpq, ← hgeom p hp_prime]
        have hs_lhs : Summable (fun k : ℕ => -(Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1)) *
            (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re) := by
          refine Summable.of_norm_bounded hterm_summ fun k => ?_
          rw [norm_mul, norm_neg, Real.norm_of_nonneg (div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity))]
          have hre1 : |(χq ((p ^ (k + 1) : ℕ) : ZMod q)).re| ≤ 1 :=
            (Complex.abs_re_le_norm _).trans (χq.norm_le_one _)
          exact mul_le_of_le_one_right (div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)) hre1
        refine Summable.tsum_le_tsum (fun k => ?_) hs_lhs hterm_summ
        have hre_ge : -1 ≤ (χq ((p ^ (k + 1) : ℕ) : ZMod q)).re :=
          (abs_le.mp ((Complex.abs_re_le_norm _).trans (χq.norm_le_one _))).1
        have hnn : 0 ≤ Real.log (p : ℝ) / ((p : ℝ) ^ σ) ^ (k + 1) :=
          div_nonneg (Real.log_nonneg (by exact_mod_cast hp_prime.one_le)) (by positivity)
        nlinarith only [hre_ge, hnn]
  -- Step 3: sum hdiff_char over all χ and combine with hsum_nonpos!
  have hsum_diff := Finset.sum_le_sum (s := (Finset.univ : Finset (DirichletCharacter ℂ d)))
    (fun χ _ => hdiff_char χ)
  rw [Finset.sum_sub_distrib, Finset.sum_comm] at hsum_diff
  have hinner_eq : ∀ p ∈ d.primeFactors,
      (∑ χ : DirichletCharacter ℂ d,
        if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
        else if p ∣ χ.conductor then 0
        else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) =
      (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primeFactors.mp hp).1
    have hp_dvd : p ∣ d := (Nat.mem_primeFactors.mp hp).2.1
    set m := d / p ^ d.factorization p
    have hpow_dvd : p ^ d.factorization p ∣ d := Nat.ordProj_dvd d p
    have hm_dvd : m ∣ d := Nat.div_dvd_of_dvd hpow_dvd
    have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd (NeZero.pos d) hpow_dvd)
      (pow_pos hp_prime.pos _)
    have : NeZero m := ⟨hm_pos.ne'⟩
    have hm_cop : Nat.Coprime p m :=
      hp_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hp_prime (NeZero.ne d))
    have hiff_dvd : ∀ χ : DirichletCharacter ℂ d, ¬ (p ∣ χ.conductor) ↔ χ.conductor ∣ m := by
      intro χ
      constructor
      · intro hnd
        have hcop_pow : Nat.Coprime χ.conductor (p ^ d.factorization p) :=
          ((hp_prime.coprime_iff_not_dvd.mpr hnd).symm).pow_right _
        have hmul : d = p ^ d.factorization p * m := (Nat.mul_div_cancel' hpow_dvd).symm
        have hdvd_mul : χ.conductor ∣ p ^ d.factorization p * m := hmul ▸ DirichletCharacter.conductor_dvd_level χ
        exact hcop_pow.dvd_of_dvd_mul_left hdvd_mul
      · intro hdm hpd
        exact (Nat.not_dvd_ordCompl hp_prime (NeZero.ne d)) (hpd.trans hdm)
    have h1_mem : (1 : DirichletCharacter ℂ d) ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m) := by
      simp [DirichletCharacter.conductor_one]
    have hcard_ne1 : (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card + 1 = m.totient := by
      have hfilt : Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor) =
          (Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ.conductor ∣ m)).erase 1 := by
        ext χ
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, hiff_dvd]
      rw [hfilt, Finset.card_erase_add_one h1_mem, card_conductor_dvd hm_dvd]
    set val : ℝ := Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (DirichletCharacter ℂ d))
      (fun χ => if χ = 1 then -val else if p ∣ χ.conductor then 0 else val) (Finset.mem_univ 1)
    rw [← hsplit, ite_eq_left rfl]
    have hrest : (∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
        if χ = 1 then -val else if p ∣ χ.conductor then 0 else val) =
        ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) * val := by
      calc ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
              (if χ = 1 then -val else if p ∣ χ.conductor then 0 else val)
          = ∑ χ ∈ Finset.univ.erase (1 : DirichletCharacter ℂ d),
              (if ¬ p ∣ χ.conductor then val else 0) := by
            refine Finset.sum_congr rfl fun χ hχ => ?_
            have hne : χ ≠ 1 := (Finset.mem_erase.mp hχ).1
            rw [ite_eq_right hne]
            by_cases h : p ∣ χ.conductor <;> simp [h]
        _ = ∑ _χ ∈ (Finset.univ.erase (1 : DirichletCharacter ℂ d)).filter (fun χ => ¬ p ∣ χ.conductor), val := by
            rw [Finset.sum_filter]
        _ = (((Finset.univ.erase (1 : DirichletCharacter ℂ d)).filter (fun χ => ¬ p ∣ χ.conductor)).card : ℝ) * val := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) * val := by
            congr 1; congr 1; congr 1; ext χ; simp [and_comm]
    rw [hrest]
    have hcardR : ((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card : ℝ) =
        (m.totient : ℝ) - 1 := by
      have h : (((Finset.univ.filter (fun χ : DirichletCharacter ℂ d => χ ≠ 1 ∧ ¬ p ∣ χ.conductor)).card + 1 : ℕ) : ℝ) =
          (m.totient : ℝ) := by exact_mod_cast hcard_ne1
      push_cast at h; linarith
    rw [hcardR]; ring
  have hrhs_eq : (∑ p ∈ d.primeFactors, ∑ χ : DirichletCharacter ℂ d,
      if χ = 1 then -(Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1))
      else if p ∣ χ.conductor then 0
      else Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) =
      ∑ p ∈ d.primeFactors, (((d / p ^ d.factorization p).totient : ℝ) - 2) * (Real.log (p : ℝ) / ((p : ℝ) ^ σ - 1)) :=
    Finset.sum_congr rfl hinner_eq
  linarith only [hsum_nonpos, hsum_diff, hrhs_eq]

end PrimePowerAP.FourPole
end

end

section

/-! Positive real Hadamard poles. Only the frozen nonvanishing theorem is
    used for GRH. The character of conductor one is covered as well. -/

noncomputable section
namespace CentralRamp.RealPoles

open GoldbachR581 PrimePowerAP.FourPole
open Conjectures.Goldbach.GmUnsmoothPsiApAux (GRHHyp)
open scoped BigOperators Classical

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def pole (a t : ℝ) : ℝ := a / (a ^ 2 + t ^ 2)

def FiniteBound (χ : DirichletCharacter ℂ q) (shape : ℝ → ℝ) (C : ℝ) : Prop :=
  ∀ Z : Finset ℂ, (∀ z ∈ Z, 0 < z.re ∧ z.re < 1 ∧ χ.LFunction z = 0) →
    (∑ z ∈ Z, (analyticOrderNatAt χ.LFunction z : ℝ) * shape |z.im|) ≤ C

variable {f g : ℝ → ℝ} {C D : ℝ}

lemma FiniteBound.add (hf : FiniteBound χ f C) (hg : FiniteBound χ g D) :
    FiniteBound χ (fun t => f t + g t) (C + D) := by
  intro Z hZ
  simp only [mul_add, Finset.sum_add_distrib]
  exact add_le_add (hf Z hZ) (hg Z hZ)

lemma FiniteBound.scale (hf : FiniteBound χ f C) {c : ℝ} (hc : 0 ≤ c) :
    FiniteBound χ (fun t => c * f t) (c * C) := by
  intro Z hZ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf Z hZ) hc)
  rw [Finset.mul_sum]
  apply le_of_eq
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma FiniteBound.mono (hf : FiniteBound χ f C)
    (hgf : ∀ t : ℝ, 0 ≤ t → g t ≤ f t) (hCD : C ≤ D) : FiniteBound χ g D := by
  intro Z hZ
  refine le_trans ?_ ((hf Z hZ).trans hCD)
  exact Finset.sum_le_sum fun z _ =>
    mul_le_mul_of_nonneg_left (hgf |z.im| (abs_nonneg _)) (Nat.cast_nonneg _)

lemma FiniteBound.sum {ι : Type*} (s : Finset ι) {w B : ι → ℝ} {F : ι → ℝ → ℝ}
    (hw : ∀ i ∈ s, 0 ≤ w i) (hb : ∀ i ∈ s, FiniteBound χ (F i) (B i)) :
    FiniteBound χ (fun t => ∑ i ∈ s, w i * F i t) (∑ i ∈ s, w i * B i) := by
  intro Z hZ
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun i hi => ((hb i hi).scale (hw i hi)) Z hZ

lemma FiniteBound.norm_le (hf : FiniteBound χ f C) (hχ : χ.IsPrimitive)
    {W : ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1 / 2 → ‖W z‖ ≤ A * f |z.im|) :
    ‖∑' z : ℂ, dirichletCriticalZeroTerm χ W z‖ ≤ A * C :=
  ZeroBridge.norm_tsum_le_of_shape (W := W) (shape := f) hχ hA hW hf

/-- Raw cost with the signed real logarithmic derivative still present. -/
theorem hadamard (hχ : χ.IsPrimitive) {a : ℝ} (ha : 1/2 < a) :
    FiniteBound χ (pole a)
      (Real.log (q : ℝ) / 2 + Real.log ((a + 3/2) / (2 * Real.pi)) / 2 +
        (logDeriv χ.LFunction ((1/2 + a : ℝ) : ℂ)).re +
        (if q = 1 then 1/(a-1/2) + 1/(a+1/2) else 0)) := by
  have grh : GRHHyp := LFunction_ne_zero_of_half_lt_re
  have hpi : 0 < Real.pi := Real.pi_pos
  have ha' : 0 < a + 3/2 := by linarith
  have hlog : Real.log ((a + 3/2) / (2 * Real.pi)) =
      Real.log ((a + 3/2)/2) - Real.log Real.pi := by
    rw [show (a + 3/2) / (2 * Real.pi) = (a+3/2)/2 / Real.pi by ring,
      Real.log_div (by positivity) hpi.ne']
  have hgamma (x : ℝ) (hx : 0 < x) (hx' : x ≤ (a + 3/2)/2) :
      (Complex.digamma (x : ℂ)).re ≤ Real.log ((a + 3/2)/2) := by
    have h := digamma_re_le_shift hx 0
    simp only [Nat.cast_zero, add_zero, Finset.range_zero, Finset.sum_empty, sub_zero] at h
    exact h.trans (Real.log_le_log hx hx')
  intro Z hZ
  simp only [pole, sq_abs, hlog]
  by_cases hq : q = 1
  · subst q
    have hc : χ = 1 := by
      ext x
      rw [Subsingleton.elim x 1]
      simp
    subst χ
    rw [DirichletCharacter.LFunction_modOne_eq] at hZ ⊢
    simp only [if_true, Nat.cast_one, Real.log_one]
    have hg := hgamma ((1/2+a)/2) (by linarith) (by linarith)
    linarith only [hadamard_riemannZeta grh ha Z hZ, hg]
  · have hqp : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hqR : 0 < (q : ℝ) := by exact_mod_cast hqp
    have hb := hadamard_primitive_dirichlet grh (by omega : 2 ≤ q) χ hχ ha Z hZ
    rw [Real.log_div hqR.ne' hpi.ne'] at hb
    rw [if_neg hq]
    have hg := hgamma ((1/2 + a + if χ.Even then (0 : ℝ) else 1)/2)
      (by split <;> linarith) (by split <;> linarith)
    linarith only [hb, hg]

/-- For σ ≥ 6+k, compare the n-th term, n ≥ 2, with the telescoping
    difference (1/(n-1) - 1/n) / (32 * 2^k). -/
private lemma term_price (χ : DirichletCharacter ℂ q) {σ : ℝ} {k : ℕ}
    (hσ : 6 + (k : ℝ) ≤ σ) {n : ℕ} (hn : 2 ≤ n) :
    ‖LSeries.term (fun j : ℕ => χ (j : ZMod q) * (ArithmeticFunction.vonMangoldt j : ℂ))
      (σ : ℂ) n‖ ≤ (1 / ((n : ℝ)-1) - 1 / (n : ℝ)) / (32 * 2^k) := by
  have hnr : 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hn1 : 0 < (n : ℝ)-1 := by linarith
  have hlog : ArithmeticFunction.vonMangoldt n ≤ (n : ℝ)/2 := by
    have hl := Real.log_le_sub_one_of_pos (show 0 < (n : ℝ)/2 by positivity)
    rw [Real.log_div hn0.ne' (by norm_num)] at hl
    exact ArithmeticFunction.vonMangoldt_le_log.trans (by linarith [Real.log_two_lt_d9])
  have hnum : ‖χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ (n : ℝ)/2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    exact (mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
      (χ.norm_le_one (n : ZMod q))).trans hlog
  have hden : (n : ℝ)^6 * 2^k ≤ (n : ℝ)^σ := by
    calc
      _ ≤ (n : ℝ)^6 * (n : ℝ)^k :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hnr k) (by positivity)
      _ = (n : ℝ)^(6 + (k : ℝ)) := by
        rw [Real.rpow_add hn0, Real.rpow_natCast, Real.rpow_ofNat]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) hσ
  rw [LSeries.norm_term_eq, if_neg (by omega : n ≠ 0), Complex.ofReal_re]
  refine le_trans (div_le_div₀ (by positivity) hnum (by positivity) hden) ?_
  have h4 : 16 * ((n : ℝ)-1) ≤ (n : ℝ)^4 := by
    have hh : 4 * ((n : ℝ)-1) ≤ (n : ℝ)^2 := by nlinarith [sq_nonneg ((n : ℝ)-2)]
    have hh' : 4 ≤ (n : ℝ)^2 := by nlinarith
    nlinarith only [hh, mul_le_mul_of_nonneg_right hh' (sq_nonneg (n : ℝ))]
  rw [show (1 / ((n : ℝ)-1) - 1 / (n : ℝ)) = 1 / (((n : ℝ)-1) * n) by
    field_simp <;> ring]
  field_simp <;> nlinarith only [h4]

/-- Explicit uniform real-part bound independent of the modulus. -/
theorem logDeriv_le (χ : DirichletCharacter ℂ q) {σ : ℝ} {k : ℕ}
    (hσ : 6 + (k : ℝ) ≤ σ) :
    (logDeriv χ.LFunction (σ : ℂ)).re ≤ 1 / (32 * 2^k) := by
  let f := fun j : ℕ => χ (j : ZMod q) * (ArithmeticFunction.vonMangoldt j : ℂ)
  have hσc : 1 < (σ : ℂ).re := by
    rw [Complex.ofReal_re]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have he : LSeries f (σ : ℂ) = -logDeriv χ.LFunction (σ : ℂ) := by
    rw [logDeriv_apply, χ.deriv_LFunction_eq_deriv_LSeries hσc,
      χ.LFunction_eq_LSeries hσc, ← neg_div]
    exact χ.LSeries_twist_vonMangoldt_eq hσc
  let g := fun n => ‖LSeries.term f (σ : ℂ) n‖
  let c := 1 / (32 * (2 : ℝ)^k)
  have hc : 0 < c := by dsimp [c]; positivity
  have h0 : ∀ n, 0 ≤ g n := fun _ => norm_nonneg _
  have hr (N : ℕ) : ∑ n ∈ Finset.range (N+2), g n ≤ c - c / ((N : ℝ)+1) := by
    induction N with
    | zero =>
      norm_num [Finset.sum_range_succ, g, f, LSeries.term,
        ArithmeticFunction.vonMangoldt_apply_one]
    | succ N ih =>
      have ht : g (N+2) ≤ c / ((N : ℝ)+1) - c / ((N : ℝ)+2) := by
        refine (term_price χ hσ (by omega : 2 ≤ N+2)).trans ?_
        push_cast
        rw [show (N : ℝ)+2-1 = (N : ℝ)+1 by ring]
        dsimp [c]
        apply le_of_eq
        ring
      rw [Nat.succ_add, Finset.sum_range_succ, Nat.cast_succ,
        show (N : ℝ)+1+1 = (N : ℝ)+2 by ring]
      linarith only [ih, ht]
  have hall (s : Finset ℕ) : (∑ n ∈ s, g n) ≤ c := by
    let N := s.sup id
    have hsub : s ⊆ Finset.range (N+2) := by
      intro n hn
      have hn' : n ≤ N := Finset.le_sup (f := id) hn
      exact Finset.mem_range.mpr (by omega)
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => h0 n)).trans
      ((hr N).trans (sub_le_self _ (by positivity)))
  refine (Complex.re_le_norm _).trans ?_
  rw [← norm_neg, ← he]
  have hs : Summable (fun n : ℕ => ‖LSeries.term f (σ : ℂ) n‖) :=
    summable_of_sum_le h0 hall
  exact (norm_tsum_le_tsum_norm hs).trans (Real.tsum_le_of_sum_le h0 hall)

theorem pole_bound (hχ : χ.IsPrimitive) {a : ℝ} {k : ℕ}
    (ha : 6 + (k : ℝ) ≤ 1/2+a) :
    FiniteBound χ (pole a)
      (Real.log (q : ℝ) / 2 + Real.log ((a + 3/2) / (2 * Real.pi)) / 2 +
        1 / (32 * 2^k) + (if q = 1 then 1/(a-1/2) + 1/(a+1/2) else 0)) := by
  have ha' : 1/2 < a := by linarith [Nat.cast_nonneg (α := ℝ) k]
  exact (hadamard hχ ha').mono (fun _ _ => le_rfl)
    (add_le_add (add_le_add le_rfl (logDeriv_le χ ha)) le_rfl)

end CentralRamp.RealPoles
end

end

section

/-! An explicit three-pole price for the middle-third window. -/
noncomputable section
namespace CentralRamp.RealPoles

open GoldbachR581

def three (t : ℝ) : ℝ :=
  2.530 * pole (11/2) t + 1.423 * pole (75/2) t + 2.003 * pole (425/2) t

private lemma log_ratio {x u b : ℝ} (hx : 0 < x) (hu : 0 < u)
    (hb : Real.log u ≤ b) :
    Real.log (x/(2*Real.pi)) ≤ b + x / (6.283*u) - 1 := by
  have hpi : 6.283 ≤ 2 * Real.pi := by linarith [Real.pi_gt_d4]
  have hp : 0 < Real.pi := Real.pi_pos
  have h := Real.log_le_sub_one_of_pos (show 0 < x / (2*Real.pi) / u by positivity)
  rw [Real.log_div (by positivity) hu.ne', div_div] at h
  have hle := div_le_div_of_nonneg_left hx.le (show 0 < 6.283*u by positivity)
    (mul_le_mul_of_nonneg_right hpi hu.le)
  linarith

private lemma log_prices :
    Real.log (((11 : ℝ)/2 + 3/2)/(2*Real.pi)) ≤ 0.115 ∧
    Real.log (((75 : ℝ)/2 + 3/2)/(2*Real.pi)) ≤ 1.827 ∧
    Real.log (((425 : ℝ)/2 + 3/2)/(2*Real.pi)) ≤ 3.531 := by
  have h6 : Real.log 6 ≤ 1.792 := by
    rw [show (6 : ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have h32 : Real.log 32 ≤ 3.466 := by
    rw [show (32 : ℝ) = 2^5 by norm_num, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  exact ⟨(log_ratio (x := 11/2+3/2) (by norm_num) (by norm_num)
    (le_of_eq Real.log_one)).trans (by norm_num),
    (log_ratio (x := 75/2+3/2) (by norm_num) (by norm_num) h6).trans (by norm_num),
    (log_ratio (x := 425/2+3/2) (by norm_num) (by norm_num) h32).trans (by norm_num)⟩

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def threePrice (q : ℕ) : ℝ :=
  2.978 * Real.log (q : ℝ) + 5.063 + (if q = 1 then 1.023 else 0)

theorem three_bound (hχ : χ.IsPrimitive) : FiniteBound χ three (threePrice q) := by
  have h₁ := (pole_bound hχ (a := 11/2) (k := 0) (by norm_num)).scale
    (show (0 : ℝ) ≤ 2.530 by norm_num)
  have h₂ := (pole_bound hχ (a := 75/2) (k := 6) (by norm_num)).scale
    (show (0 : ℝ) ≤ 1.423 by norm_num)
  have h₃ := (pole_bound hχ (a := 425/2) (k := 6) (by norm_num)).scale
    (show (0 : ℝ) ≤ 2.003 by norm_num)
  obtain ⟨l₁, l₂, l₃⟩ := log_prices
  refine ((h₁.add h₂).add h₃).mono (fun _ _ => le_rfl) ?_
  unfold threePrice
  split_ifs <;> norm_num at l₁ l₂ l₃ ⊢ <;> linarith only [l₁, l₂, l₃]

theorem norm_zeros_three (hχ : χ.IsPrimitive)
    {W : ℂ → ℂ} {A : ℝ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1/2 → ‖W z‖ ≤ A * three |z.im|) :
    ‖∑' z : ℂ, dirichletCriticalZeroTerm χ W z‖ ≤ A * threePrice q :=
  (three_bound hχ).norm_le hχ hA hW

theorem mangoldt_three (hχ : χ.IsPrimitive)
    {h : ℝ → ℝ} {a b : ℝ} (hh : Continuous h) (hab : tsupport h ⊆ Set.Icc a b)
    (hab₀ : a ≤ b) (hdecay : HasLaplaceCubicDecay h a b) (ha : 0 < a)
    {A T : ℝ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1/2 → ‖laplaceTransform h z‖ ≤ A * three |z.im|)
    (hT : ‖∑' n, laplaceTransform h (dirichletTrivialZero χ n)‖ ≤ T) :
    ‖mangoldtSum χ h - (if q = 1 then laplaceTransform h 1 else 0)‖ ≤
      A * threePrice q + T :=
  ZeroBridge.mangoldt_sub_main_le (shape := three) hχ hh hab hab₀ hdecay ha hA hW
    (three_bound hχ) hT

end CentralRamp.RealPoles
end

end

section

/-! The signed templates of smoothing/COMPACT.md, §2, in the original height
    coordinate t. The argument of the endpoint cosine is log(2) * t. -/
noncomputable section
namespace CentralRamp.CompactMoment
open CentralRamp.RealPoles

def moment (y s t : ℝ) : ℝ := Real.cos (y*t) * Real.sinc (s*t)^3

def diffShape (d t : ℝ) : ℝ :=
  0.5985 * pole (1.25/d) t -
    d * (0.0861 * moment (0.97*d) (0.25*d) t +
      0.1233 * moment (1.44*d) (0.36*d) t +
      0.022 * moment (2.2*d) (0.48*d) t +
      0.13688 * moment (Real.log 2) (0.42*d) t)

def lastShape (t : ℝ) : ℝ :=
  1.7995 * pole 3.5 t + 1.3935 * pole 18.125 t -
    (0.003881 * moment 0.036 0.0088 t +
     0.004141 * moment 0.056 0.0128 t +
     0.006315 * moment 0.088 0.0224 t +
     0.004654 * moment (Real.log 2) 0.0136 t +
     0.020331 * moment (Real.log 2) 0.0304 t +
     0.055603 * moment (Real.log 2) 0.105 t +
     0.001330 * moment (2*Real.log 2) 0.0192 t +
     0.007517 * moment (2*Real.log 2) 0.070 t)

end CentralRamp.CompactMoment
end

end

section

/-! Absolute convergence and quantitative bounds for a finite family of positive
    real poles. No lower bound on the height of a zero is needed. -/

noncomputable section
namespace CentralRamp.RealPoles

open GoldbachR581 GoldbachR581.Triangular CentralRamp.ZeroBridge Set MeasureTheory

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

def polePrice (q : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  Real.log (q : ℝ) / 2 + Real.log ((a + 3/2) / (2 * Real.pi)) / 2 +
    1 / (32 * 2^k) + (if q = 1 then 1/(a-1/2) + 1/(a+1/2) else 0)

/-- The shape only has to be dominated at nonnegative heights. -/
theorem of_pole_family (hχ : χ.IsPrimitive) {ι : Type*} (s : Finset ι)
    (w a : ι → ℝ) (k : ι → ℕ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 6 + (k i : ℝ) ≤ 1/2 + a i)
    {f : ℝ → ℝ} (hf : ∀ t : ℝ, 0 ≤ t → f t ≤ ∑ i ∈ s, w i * pole (a i) t) :
    FiniteBound χ f (∑ i ∈ s, w i * polePrice q (a i) (k i)) := by
  have hp (i : ι) (hi : i ∈ s) : FiniteBound χ (pole (a i)) (polePrice q (a i) (k i)) :=
    pole_bound hχ (ha i hi)
  exact (FiniteBound.sum s (F := fun i => pole (a i))
    (B := fun i => polePrice q (a i) (k i)) hw hp).mono hf le_rfl

variable {f : ℝ → ℝ} {A C : ℝ}

/-- The absolute-value version of FiniteBound.norm_le. -/
theorem FiniteBound.abs_le (hf : FiniteBound χ f C) (hχ : χ.IsPrimitive)
    {W : ℂ → ℂ} (hA : 0 ≤ A)
    (hW : ∀ z : ℂ, z.re = 1/2 → ‖W z‖ ≤ A * f |z.im|) :
    Summable (fun z : ℂ => ‖dirichletCriticalZeroTerm χ W z‖) ∧
    (∑' z : ℂ, ‖dirichletCriticalZeroTerm χ W z‖) ≤ A * C := by
  apply summable_norm_and_le
  intro Z hZ
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hf Z hZ) hA)
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  rw [mul_left_comm A]
  exact mul_le_mul_of_nonneg_left (hW z (on_line hχ (hZ z hz))) (Nat.cast_nonneg _)

/-- A single input sufficient for an absolute bound, a bound on the two
    complex sums and a bound on the remainder in the explicit formula. -/
structure ZeroBudget (χ : DirichletCharacter ℂ q) (h : ℝ → ℝ) (B T : ℝ) : Prop where
  critical : Summable (fun z : ℂ => ‖dirichletCriticalZeroTerm χ (laplaceTransform h) z‖)
  trivial : Summable (fun n : ℕ => ‖laplaceTransform h (dirichletTrivialZero χ n)‖)
  critical_le : (∑' z, ‖dirichletCriticalZeroTerm χ (laplaceTransform h) z‖) ≤ B
  trivial_le : (∑' n, ‖laplaceTransform h (dirichletTrivialZero χ n)‖) ≤ T

variable {h : ℝ → ℝ} {B T : ℝ}

theorem ZeroBudget.abs_sum (hb : ZeroBudget χ h B T) :
    (∑' z, ‖dirichletCriticalZeroTerm χ (laplaceTransform h) z‖) +
    (∑' n, ‖laplaceTransform h (dirichletTrivialZero χ n)‖) ≤ B + T := add_le_add hb.critical_le hb.trivial_le

theorem ZeroBudget.norm_sum (hb : ZeroBudget χ h B T) :
    ‖∑' z, dirichletCriticalZeroTerm χ (laplaceTransform h) z‖ +
    ‖∑' n, laplaceTransform h (dirichletTrivialZero χ n)‖ ≤ B + T :=
  (add_le_add (norm_tsum_le_tsum_norm hb.critical)
    (norm_tsum_le_tsum_norm hb.trivial)).trans hb.abs_sum

theorem ZeroBudget.mangoldt (hb : ZeroBudget χ h B T) (hχ : χ.IsPrimitive)
    {a b : ℝ} (hh : Continuous h) (hs : tsupport h ⊆ Icc a b)
    (hab : a ≤ b) (hd : HasLaplaceCubicDecay h a b) (ha : 0 < a) :
    ‖mangoldtSum χ h - (if q = 1 then laplaceTransform h 1 else 0)‖ ≤ B + T := by
  rw [mangoldtSum_eq_full_zero_sums_of_cubic hχ hh hs hab hd ha]
  rw [show ∀ x y z : ℂ, x - y - z - x = -(z + y) from fun x y z => by ring, norm_neg]
  exact (norm_add_le _ _).trans hb.norm_sum

theorem FiniteBound.zero_budget (hf : FiniteBound χ f C) (hχ : χ.IsPrimitive)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hh : Continuous h) (hs : tsupport h ⊆ Icc a b) (hu : ∀ t, ‖h t‖ ≤ 1)
    (hA : 0 ≤ A) (hW : ∀ z : ℂ, z.re = 1/2 → ‖laplaceTransform h z‖ ≤ A * f |z.im|)
    (hT : (b-a) * (1-Real.exp (-2*a))⁻¹ ≤ T) :
    ZeroBudget χ h (A*C) T := by
  obtain ⟨hc, hcle⟩ := hf.abs_le hχ (W := laplaceTransform h) hA hW
  have hi : Integrable h := hh.integrable_of_hasCompactSupport
    (isCompact_Icc.of_isClosed_subset isClosed_closure hs : HasCompactSupport h)
  have ht := summable_norm_laplace_dirichletTrivialZero χ hi
    (subset_closure.trans (hs.trans Icc_subset_Ici_self)) ha
  exact ⟨hc, ht, hcle, (trivial_abs_le χ ha hab hh hs hu).trans hT⟩

end CentralRamp.RealPoles
end

end
