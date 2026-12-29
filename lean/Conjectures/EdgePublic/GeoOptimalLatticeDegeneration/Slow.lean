import Conjectures.EdgePublic.GeoOptimalLatticeDegeneration.Defs

namespace Long173.Slow
open Real Filter Topology
noncomputable section

theorem decay (C δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p : ℝ in atTop, C*p^(-δ) * Real.sqrt (Real.log p) ≤ 1/2 := by
  have h := (isLittleO_log_rpow_rpow_atTop (1/2) hδ).tendsto_div_nhds_zero.const_mul C
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    eventually_gt_atTop (0:ℝ)] with p hlim hp
  rw [Real.sqrt_eq_rpow, Real.rpow_neg hp.le]
  refine le_trans (le_of_eq ?_) hlim.le
  ring

theorem short (C δ p : ℝ) (hC : 0 < C) (hp : 1 ≤ p) :
    C*p^(-(1:ℝ)/2-δ) * unit p ≤ C*p^(-δ) * Real.sqrt (Real.log p) := by
  have hp0 := zero_lt_one.trans_le hp
  have hlog := Real.log_nonneg hp
  have hunit : unit p ≤ Real.sqrt p * Real.sqrt (Real.log p) := by
    rw [unit, ← Real.sqrt_mul hp0.le]
    exact Real.sqrt_le_sqrt (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
  refine (mul_le_mul_of_nonneg_left hunit (by positivity :
    0 ≤ C * p^(-(1:ℝ)/2-δ))).trans_eq ?_
  rw [show -(1:ℝ)/2-δ = -(1/2)+(-δ) by ring, Real.rpow_add hp0, Real.sqrt_eq_rpow p,
    Real.rpow_neg hp0.le]
  field_simp

theorem scale (a p : ℝ) (ha : 1 ≤ a) (hp : 1 ≤ p) :
    Real.sqrt (2/(p*a)) * unit p = Real.sqrt (Real.log p / (2*Real.pi*a)) := by
  have ha0 := zero_lt_one.trans_le ha
  have hp0 := zero_lt_one.trans_le hp
  rw [unit, ← Real.sqrt_mul (by positivity : 0 ≤ 2/(p*a))]
  congr 1
  field_simp
  ring

theorem massMin (a σ p b : ℝ) (ha : 1 ≤ a) (hp : 1 ≤ p) (hb : 1 < b)
    (hlog : b * (2*Real.pi*a) < Real.log p) :
    p^(1-1/b) ≤ p * mass a σ := by
  have hp0 := zero_lt_one.trans_le hp
  have hb0 := zero_lt_one.trans hb
  have hq : 0 < q a := Real.exp_pos _
  have hlow : q a ^ 2 ≤ mass a σ := by
    unfold mass
    exact (le_mul_of_one_le_left (sq_nonneg _) ha).trans
      (le_add_of_nonneg_left (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hp0.le)
  rw [Real.rpow_def_of_pos hp0, q, sq, ← Real.exp_add]
  calc
    _ ≤ Real.exp (Real.log p + (-Real.pi*a + -Real.pi*a)) := by
      apply Real.exp_le_exp.mpr
      have hle : 2*Real.pi*a ≤ Real.log p / b := (le_div_iff₀' hb0).mpr hlog.le
      rw [mul_sub, mul_one, ← mul_div_assoc, mul_one]
      linarith
    _ = _ := by rw [Real.exp_add, Real.exp_log hp0]

theorem lowArea (M R C δ b : ℝ) (hM : 1 ≤ M) (hR : 1 ≤ R)
    (hC : 0 < C) (hδ : 0 < δ) (hb : 1 < b)
    (hg : ∀ a σ p : ℝ, M ≤ a → R ≤ p →
      G a σ p ≤ Real.sqrt b * Real.sqrt (2/(p*a)) ∧
      (R ≤ p*mass a σ → G a σ p ≤ Real.sqrt b * Real.sqrt (2/(p*a)) *
        (C*(p*mass a σ)^(-δ)))) :
    ∀ᶠ p : ℝ in atTop, ∀ a σ : ℝ, M ≤ a → G a σ p * unit p ≤ b := by
  let t := 1 - 1/b
  have hb0 := zero_lt_one.trans hb
  have ht : 0 < t := sub_pos.mpr ((div_lt_one hb0).mpr hb)
  filter_upwards [eventually_ge_atTop R, (tendsto_rpow_atTop ht).eventually
    (eventually_ge_atTop R), decay (Real.sqrt b * C) (t*δ) (mul_pos ht hδ)] with p hp hpow hdec
  intro a σ ha
  have ha1 := hM.trans ha
  have hp1 := hR.trans hp
  have ha0 := zero_lt_one.trans_le ha1
  have hp0 := zero_lt_one.trans_le hp1
  have hu : 0 ≤ unit p := Real.sqrt_nonneg _
  rcases le_or_gt (Real.log p) (b * (2*Real.pi*a)) with hfast|hslow
  · have hle := (div_le_iff₀ (by positivity : 0 < 2*Real.pi*a)).mpr hfast
    refine (mul_le_mul_of_nonneg_right (hg a σ p ha hp).1 hu).trans ?_
    rw [mul_assoc, scale a p ha1 hp1]
    exact (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hle) (Real.sqrt_nonneg _)).trans_eq
      (Real.mul_self_sqrt hb0.le)
  · have hm : p^t ≤ p * mass a σ := massMin a σ p b ha1 hp1 hb hslow
    have hd : (p*mass a σ)^(-δ) ≤ p^(-(t*δ)) := by
      rw [← mul_neg, Real.rpow_mul hp0.le]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hm (by linarith)
    have hcoef : 0 ≤ Real.sqrt b * C := by positivity
    have hbase : 0 ≤ (p*mass a σ)^(-δ) := Real.rpow_nonneg ((by positivity : 0 ≤ p^t).trans hm) _
    have hlog : Real.sqrt (Real.log p / (2*Real.pi*a)) ≤ Real.sqrt (Real.log p) := by
      apply Real.sqrt_le_sqrt
      apply div_le_self (Real.log_nonneg hp1)
      exact (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three]).trans
        (le_mul_of_one_le_right (by positivity) ha1)
    have hsmall := (hg a σ p ha hp).2 (hpow.trans hm)
    calc
      _ ≤ Real.sqrt b * Real.sqrt (2/(p*a)) * (C*(p*mass a σ)^(-δ)) * unit p :=
        mul_le_mul_of_nonneg_right hsmall hu
      _ = (Real.sqrt b * C) * (p*mass a σ)^(-δ) * Real.sqrt (Real.log p / (2*Real.pi*a)) := by
        rw [← scale a p ha1 hp1]
        ring
      _ ≤ (Real.sqrt b * C) * p^(-(t*δ)) * Real.sqrt (Real.log p) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hd hcoef) hlog (Real.sqrt_nonneg _) (by positivity)
      _ ≤ 1/2 := hdec
      _ ≤ b := by linarith

theorem finalBound
    (hl : ∀ b : ℝ, 1 < b → ∃ M R C δ : ℝ, 1 ≤ M ∧ 1 ≤ R ∧ 0 < C ∧ 0 < δ ∧
      ∀ a σ p : ℝ, M ≤ a → R ≤ p → G a σ p ≤ b*Real.sqrt (2/(p*a)) ∧
      (R ≤ p*mass a σ → G a σ p ≤ b*Real.sqrt (2/(p*a))*(C*(p*mass a σ)^(-δ))))
    (hk : ∀ M : ℝ, 1 ≤ M → ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ a σ p : ℝ,
      (0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2) → a ≤ M → 2 ≤ p →
      G a σ p ≤ C*p^(-(1:ℝ)/2-δ)) :
    (∀ b : ℝ, 1 < b → ∀ᶠ p : ℝ in atTop, ∀ a σ : ℝ,
      (0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2) → G a σ p * unit p ≤ b) ∧
    (∀ M : ℝ, 1 ≤ M → ∀ᶠ p : ℝ in atTop, ∀ a σ : ℝ,
      (0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2) → a ≤ M → G a σ p * unit p ≤ 1/2) := by
  have hshort (M : ℝ) (hM : 1 ≤ M) : ∀ᶠ p : ℝ in atTop, ∀ a σ : ℝ,
      (0 < a ∧ |σ| ≤ 1/2 ∧ 1 ≤ σ^2+a^2) → a ≤ M → G a σ p * unit p ≤ 1/2 := by
    obtain ⟨C, δ, hC, hδ, hg⟩ := hk M hM
    filter_upwards [decay C δ hδ, eventually_ge_atTop (2:ℝ)] with p hd hp
    intro a σ hred ha
    have hu : 0 ≤ unit p := Real.sqrt_nonneg _
    exact (mul_le_mul_of_nonneg_right (hg a σ p hred ha hp) hu).trans
      ((short C δ p hC (by linarith)).trans hd)
  refine ⟨?_, hshort⟩
  intro b hb
  have hgt : 1 < Real.sqrt b := by
    simpa only [Real.sqrt_one] using Real.sqrt_lt_sqrt zero_le_one hb
  obtain ⟨M, R, C, δ, hM, hR, hC, hδ, hg⟩ := hl (Real.sqrt b) hgt
  filter_upwards [hshort M hM, lowArea M R C δ b hM hR hC hδ hb hg] with p hs hlp
  intro a σ hred
  rcases le_total a M with ha | ha
  · exact (hs a σ hred ha).trans (by linarith)
  · exact hlp a σ ha

end
end Long173.Slow
