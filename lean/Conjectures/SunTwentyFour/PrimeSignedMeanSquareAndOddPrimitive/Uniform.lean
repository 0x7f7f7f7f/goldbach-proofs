import Conjectures.SunTwentyFour.PrimeSignedMeanSquareAndOddPrimitive.Core

/- Adapted from allezgavin’s S24 Completion.minor_bound and Counting.variance_of_minor.
   Choose all three constants before fixing the progression modulus. -/
open Finset S24
open scoped Classical
namespace OP

open S24Cone in
private theorem uniformMinor {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → 6*577 ∣ L → VInput ε C L := by
  let δ := ε/6
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨C,hC,hker⟩ := xvMinor_divisor hδ
  obtain ⟨K,hK,hpair⟩ := xvPairL1_bound hδ
  obtain ⟨D,hD,hdiv⟩ := bxDivisorBound hδ
  refine ⟨C*K^2*D,by positivity,fun L hL hLd q P a b u v hq hc hP hu hv => ?_⟩
  let : NeZero q := ⟨by omega⟩
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have hr0 : 0 < (xvRad q:ℝ) := by exact_mod_cast xvRad_pos q
  have hc' := hc.of_dvd_right hLd
  have hdiv' : ((xvRad q).divisors.card:ℝ) ≤ D*(q:ℝ)^δ := by
    refine (Nat.cast_le.mpr (card_le_card (Nat.divisors_subset_of_dvd (NeZero.ne q) (xvRad_dvd q)))).trans (hdiv q (NeZero.ne q))
  let B := seg L a u
  let E := seg L b v
  have hsum : ∑ d ∈ (xvRad q).divisors, (d:ℝ)*(xvPairL1 q d B E)^2 ≤
      D*(q:ℝ)^δ * (K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2) := by
    calc
      _ ≤ ∑ d ∈ (xvRad q).divisors, K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2 := by
        apply sum_le_sum
        intro d hd
        have hdpos : 0 < d := Nat.pos_of_mem_divisors hd
        have hdreal : 0 < (d:ℝ) := by exact_mod_cast hdpos
        have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hdpos
        have hdq := (Nat.dvd_of_mem_divisors hd).trans (xvRad_dvd q)
        have hp := hpair q L a b u v P d hL hc hP hu hv hdpos hdq
        change xvPairL1 q d B E ≤ _ at hp
        calc
          _ ≤ (d:ℝ)*(K*(q:ℝ)^(2*δ)*((P:ℝ)+q)/((q:ℝ)*d))^2 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xvPairL1_nonneg _ _ _ _) hp 2) (by positivity)
          _ = (K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2)/(d:ℝ) := by field_simp
          _ ≤ _ := div_le_self (by positivity) hd1
      _ = ((xvRad q).divisors.card:ℝ)*(K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2) := by
        rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right hdiv' (by positivity)
  change ∑ n ∈ range q, ‖V q (B ×ˢ E) (fun _ => 1) n‖^2 ≤
    C*K^2*D*(q:ℝ)^(1+ε)*((P:ℝ)+q)^2/(xvRad q:ℝ)
  calc
    _ ≤ C*(q:ℝ)^(3+δ)*(xvRad q:ℝ)⁻¹ * ∑ d ∈ (xvRad q).divisors, (d:ℝ)*(xvPairL1 q d B E)^2 :=
      hker q hc' B E
    _ ≤ C*(q:ℝ)^(3+δ)*(xvRad q:ℝ)⁻¹ * (D*(q:ℝ)^δ * (K^2*((q:ℝ)^(2*δ))^2*((P:ℝ)+q)^2/(q:ℝ)^2)) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by
      rw [← Real.rpow_mul_natCast hq0.le]
      norm_num only [Nat.cast_ofNat]
      rw [show 2*δ*(2:ℝ)=4*δ by ring]
      have hpow : (q:ℝ)^(3+δ)*(q:ℝ)^δ*(q:ℝ)^(4*δ) =
          (q:ℝ)^(1+ε)*(q:ℝ)^2 := by
        rw [← Real.rpow_add hq0,← Real.rpow_add hq0,← Real.rpow_natCast,← Real.rpow_add hq0]
        congr 1
        dsimp [δ]
        ring
      calc
        _ = C*K^2*D*((P:ℝ)+q)^2/((xvRad q:ℝ)*(q:ℝ)^2)*
            ((q:ℝ)^(3+δ)*(q:ℝ)^δ*(q:ℝ)^(4*δ)) := by field_simp
        _ = _ := by rw [hpow]; field_simp

theorem uniform (δ : ℝ) (hδ : 0 < δ) :
    ∃ V₀ : ℝ, 0 < V₀ ∧ ∀ M : ℕ, 1 ≤ M → 6*577 ∣ M →
    ∀ P x y : ℕ, 1 ≤ P → RectBound P M x y (V₀ * (P:ℝ)^powErr δ) := by
  let η := δ/4
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C₁,h₁,hE⟩ := energy_bound hη
  obtain ⟨C₂,h₂,hm⟩ := uniformMinor hη
  obtain ⟨R,hR,hS⟩ :=
    Conjectures.Oeis.Sun24TargetFourierDropAndRadical.2.2 η hη
  let A := 1060000*C₁ + 4*C₂
  have ha : 0 < A := by unfold A; positivity
  refine ⟨A * R * ((1024:ℝ)^η)^2, by positivity, ?_⟩
  intro L hL hl P a b hP u v hu hv
  have hQ : 1 ≤ Qmax P := Nat.mul_pos (by decide) (pow_pos hP _)
  have hx : VInput η C₂ L := hm L hL hl
  have hy : EnergyInput η C₁ := hE
  have hs := hS (Qmax P) hQ
  change ∑ q ∈ Icc 1 (Qmax P), 1 / (rad q:ℝ) ≤ _ at hs
  have hen := env_pos hP
  have he : 4*η = δ := by unfold η; ring
  change ∑ q ∈ Icc 1 (Qmax P), (if q.Coprime L then powerB q (rect L a b u v) else 0) ≤ _
  refine (sum_le_sum (per_q hl hη h₁ h₂ hy hx hP hu hv a b)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (sum_pack hP he)
end OP
