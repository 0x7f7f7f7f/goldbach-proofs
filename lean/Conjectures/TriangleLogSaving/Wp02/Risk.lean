import Conjectures.TriangleLogSaving.Wp02.Step

/- The zero counts, bin estimates, crossing sum and endpoint comparison
   below are adapted from TriangleLogSaving.Pc01 by saundersashley201.
   Positivity and integration use the public D02aV2 identities. -/
noncomputable section
namespace WLo
namespace RiskStep
open MeasureTheory Set Finset Complex Real

private lemma pair_pos {x : ℝ} (hx : 0 < x) (S : Finset ℝ) :
    0 ≤ ∑ y ∈ S, ∑ z ∈ S, ZUpper.weight x y z := by
  have he : (∫ u in Icc (0:ℝ) x, ‖ZUpper.psiSum x 1 S u‖^2) +
      (∫ u in Icc (0:ℝ) x, ‖ZUpper.psiSum x (-1) S u‖^2) =
      x^2 * ∑ y ∈ S, ∑ z ∈ S, ZUpper.weight x y z := by
    rw [← ofReal_re (_+_),ofReal_add,ZUpper.int_sq hx 1 S,ZUpper.int_sq hx (-1) S,
      ← Finset.sum_add_distrib,re_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← Finset.sum_add_distrib,re_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun z _ => ZUpper.kernels x y z)
  apply nonneg_of_mul_nonneg_right _ (show 0 < x^2 by positivity)
  rw [← he]
  exact add_nonneg (integral_nonneg fun _ => sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)

private def rho (y : ℝ) : ℂ := (1 / 2 : ℂ) + (y : ℂ) * Complex.I

private def mult (y : ℝ) : ℕ := analyticOrderNatAt riemannZeta (rho y)

private def full (I : Set ℝ) (Γ : Finset ℝ) : Prop :=
  ∀ y : ℝ, y ∈ Γ ↔ y ∈ I ∧ 0 < mult y

private lemma rho_re (y : ℝ) : (rho y).re = 1 / 2 := by simp [rho]
private lemma rho_im (y : ℝ) : (rho y).im = y := by simp [rho]

private lemma zeta_analytic_rho (y : ℝ) : AnalyticAt ℂ riemannZeta (rho y) := by
  apply analyticOn_riemannZeta
  intro he
  have h := congrArg Complex.re he
  rw [rho_re, Complex.one_re] at h
  norm_num at h

private lemma zeta_eq_zero_of_mult_pos {y : ℝ} (h : 0 < mult y) : riemannZeta (rho y) = 0 := by
  by_contra hne
  have h0 : analyticOrderAt riemannZeta (rho y) = 0 :=
    (zeta_analytic_rho y).analyticOrderAt_eq_zero.mpr hne
  have hm : mult y = 0 := by simp [mult, analyticOrderNatAt, h0]
  omega

private lemma full_and_count_of_RH (hRH : RiemannHypothesis) {T : ℝ} (hT : 3 ≤ T) :
    ∃ Γ : Finset ℝ, full (Set.Ioc 0 T) Γ ∧
      |((∑ y ∈ Γ, mult y : ℕ) : ℝ) -
        ((T / (2 * Real.pi)) * Real.log (T / (2 * Real.pi * Real.exp 1)) + 7 / 8)| ≤
        0.2 * Real.log T + 5 := by
  obtain ⟨Z, hZmem, hZcnt⟩ := Conjectures.Goldbach.ZetaZeroCountExplicit T hT
  have hre_half : ∀ s ∈ Z, s.re = 1 / 2 := by
    intro s hs
    have ⟨hre0, hre1, _, _, hzeta⟩ := (hZmem s).mp hs
    apply hRH s hzeta
    · rintro ⟨n, rfl⟩
      have : ((-2 : ℂ) * ((n : ℂ) + 1)).re = -2 * ((n : ℝ) + 1) := by simp
      linarith
    · intro h1
      rw [h1, Complex.one_re] at hre1
      linarith
  let Zpos := Z.filter (fun s => 0 < analyticOrderNatAt riemannZeta s)
  let Γ := Zpos.image Complex.im
  have hfull : full (Set.Ioc 0 T) Γ := by
    intro y
    constructor
    · intro hy
      rcases Finset.mem_image.mp hy with ⟨s, hs, rfl⟩
      have ⟨hsZ, hspos⟩ := Finset.mem_filter.mp hs
      have ⟨_, _, him0, himT, _⟩ := (hZmem s).mp hsZ
      have hseq : rho s.im = s := by
        apply Complex.ext
        · rw [rho_re, hre_half s hsZ]
        · rw [rho_im]
      refine ⟨⟨him0, himT⟩, ?_⟩
      simpa [mult, hseq] using hspos
    · rintro ⟨⟨hy0, hyT⟩, hpos⟩
      have hz0 : riemannZeta (rho y) = 0 := zeta_eq_zero_of_mult_pos hpos
      have hmemZ : rho y ∈ Z := (hZmem (rho y)).mpr ⟨by rw [rho_re]; norm_num,
        by rw [rho_re]; norm_num, by rw [rho_im]; exact hy0, by rw [rho_im]; exact hyT, hz0⟩
      have hmemZpos : rho y ∈ Zpos := Finset.mem_filter.mpr ⟨hmemZ, hpos⟩
      exact Finset.mem_image.mpr ⟨rho y, hmemZpos, rho_im y⟩
  have hsum_eq : ∑ y ∈ Γ, mult y = ∑ s ∈ Z, analyticOrderNatAt riemannZeta s := by
    have hinj : Set.InjOn Complex.im (Zpos : Set ℂ) := by
      intro s1 hs1 s2 hs2 him
      have h1 := hre_half s1 (Finset.mem_filter.mp hs1).1
      have h2 := hre_half s2 (Finset.mem_filter.mp hs2).1
      exact Complex.ext (h1.trans h2.symm) him
    rw [Finset.sum_image hinj]
    have hcongr : ∑ s ∈ Zpos, mult s.im = ∑ s ∈ Zpos, analyticOrderNatAt riemannZeta s := by
      refine Finset.sum_congr rfl fun s hs => ?_
      have hseq : rho s.im = s := Complex.ext (by rw [rho_re]; exact (hre_half s (Finset.mem_filter.mp hs).1).symm) (rho_im s.im)
      simp [mult, hseq]
    rw [hcongr]
    exact Finset.sum_filter_of_ne (fun s _ hne => Nat.pos_of_ne_zero hne)
  refine ⟨Γ, hfull, ?_⟩
  rw [hsum_eq]
  exact hZcnt

private lemma log_ge_one_of_ge_three {u : ℝ} (hu : 3 ≤ u) : 1 ≤ Real.log u := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  linarith [Real.exp_one_lt_d9]

private lemma bin_mult_bound (hRH : RiemannHypothesis) {U : ℝ} (hU : 3 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ) (k : ℕ) (hk : (k : ℝ) ≤ U) :
    ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤ 24 * Real.log (U + 4) := by
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  by_cases hk4 : k ≤ 3
  · obtain ⟨Γ4, hΓ4, hcnt4⟩ := full_and_count_of_RH hRH (T := 4) (by norm_num)
    have hsub : Γ.filter (fun y => ⌊y⌋₊ = k) ⊆ Γ4 := by
      intro y hy
      have ⟨hyΓ, hfl⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmpos⟩ := (hΓ y).mp hyΓ
      have hlt : y < (k : ℝ) + 1 := by
        rw [← hfl]
        exact Nat.lt_floor_add_one y
      have hle4 : y ≤ 4 := by
        have hk3 : (k : ℝ) ≤ 3 := by exact_mod_cast hk4
        linarith
      exact (hΓ4 y).mpr ⟨⟨hy0, hle4⟩, hmpos⟩
    have hle_sum : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) := by
      exact_mod_cast Finset.sum_le_sum_of_subset hsub
    have h4upper : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤ 24 := by
      have h1 : ((∑ y ∈ Γ4, mult y : ℕ) : ℝ) ≤
          (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) + 7 / 8 +
          (0.2 * Real.log 4 + 5) := by linarith [(abs_le.mp hcnt4).2]
      have hneg : Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 := by
        apply Real.log_nonpos (by positivity)
        rw [div_le_one (by positivity)]
        have hpi := Real.pi_gt_three
        have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
        nlinarith
      have hlog4 : Real.log 4 ≤ 4 := by
        linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 by norm_num)]
      have hterm0 : (4 / (2 * Real.pi)) * Real.log (4 / (2 * Real.pi * Real.exp 1)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
      linarith
    nlinarith
  · have hk4' : 4 ≤ k := by omega
    have ha3 : (3 : ℝ) ≤ (k : ℝ) - 1 := by
      have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk4'
      linarith
    have hb3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by linarith
    obtain ⟨Γa, hΓa, hcnta⟩ := full_and_count_of_RH hRH ha3
    obtain ⟨Γb, hΓb, hcntb⟩ := full_and_count_of_RH hRH hb3
    have hsub_ab : Γa ⊆ Γb := by
      intro y hy
      have ⟨⟨hy0, hya⟩, hmp⟩ := (hΓa y).mp hy
      exact (hΓb y).mpr ⟨⟨hy0, by linarith⟩, hmp⟩
    have hsub_sdiff : Γ.filter (fun y => ⌊y⌋₊ = k) ⊆ Γb \ Γa := by
      intro y hy
      have ⟨hyΓ, hfl⟩ := Finset.mem_filter.mp hy
      have ⟨⟨hy0, _⟩, hmp⟩ := (hΓ y).mp hyΓ
      have hge : (k : ℝ) ≤ y := by
        rw [← hfl]
        exact Nat.floor_le hy0.le
      have hlt : y < (k : ℝ) + 1 := by
        rw [← hfl]
        exact Nat.lt_floor_add_one y
      refine Finset.mem_sdiff.mpr ⟨(hΓb y).mpr ⟨⟨hy0, hlt.le⟩, hmp⟩, ?_⟩
      intro hmem
      have hya := ((hΓa y).mp hmem).1.2
      linarith
    have hsum_sdiff : (∑ y ∈ Γb \ Γa, mult y) + (∑ y ∈ Γa, mult y) = ∑ y ∈ Γb, mult y :=
      Finset.sum_sdiff hsub_ab
    have hle_diff : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
        ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) := by
      have hle1 : ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y ≤ ∑ y ∈ Γb \ Γa, mult y :=
        Finset.sum_le_sum_of_subset hsub_sdiff
      have h1r : ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = k), mult y : ℕ) : ℝ) ≤
          ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) := by exact_mod_cast hle1
      have h2r : ((∑ y ∈ Γb \ Γa, mult y : ℕ) : ℝ) + ((∑ y ∈ Γa, mult y : ℕ) : ℝ) =
          ((∑ y ∈ Γb, mult y : ℕ) : ℝ) := by exact_mod_cast hsum_sdiff
      linarith
    let a : ℝ := (k : ℝ) - 1
    let b : ℝ := (k : ℝ) + 1
    have ha_pos : 0 < a := by dsimp only [a]; linarith
    have hb_eq : b = a + 2 := by dsimp only [a, b]; ring
    have hcntb_u := (abs_le.mp hcntb).2
    have hcnta_l := (abs_le.mp hcnta).1
    have hmain_diff :
        (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
        (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) ≤
        Real.log b + 1 := by
      have hratio : Real.log (b / (2 * Real.pi * Real.exp 1)) -
          Real.log (a / (2 * Real.pi * Real.exp 1)) = Real.log (b / a) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        congr 1
        have hden : 2 * Real.pi * Real.exp 1 ≠ 0 := by positivity
        field_simp [hden]
      have hlog_ba : Real.log (b / a) ≤ 2 / a := by
        have hle := Real.log_le_sub_one_of_pos (show 0 < b / a by positivity)
        have hsub : b / a - 1 = 2 / a := by rw [hb_eq]; field_simp; ring
        linarith
      have hlog_b_le : Real.log (b / (2 * Real.pi * Real.exp 1)) ≤ Real.log b := by
        apply Real.log_le_log (by positivity)
        have h2pie : (1 : ℝ) ≤ 2 * Real.pi * Real.exp 1 := by
          have hpi := Real.pi_gt_three
          have he := Real.one_le_exp (show (0 : ℝ) ≤ 1 by norm_num)
          nlinarith
        calc
          b / (2 * Real.pi * Real.exp 1) ≤ b / 1 :=
            div_le_div_of_nonneg_left (by positivity) zero_lt_one h2pie
          _ = b := div_one b
      have hrew :
          (b / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) -
          (a / (2 * Real.pi)) * Real.log (a / (2 * Real.pi * Real.exp 1)) =
          (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) +
          (a / (2 * Real.pi)) *
            (Real.log (b / (2 * Real.pi * Real.exp 1)) -
             Real.log (a / (2 * Real.pi * Real.exp 1))) := by
        rw [hb_eq]; ring
      rw [hrew, hratio]
      have hpi3 := Real.pi_gt_three
      have hterm1 : (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1)) ≤
          Real.log b := by
        have hlb_pos : 0 ≤ Real.log b := Real.log_nonneg (by dsimp only [b]; linarith)
        have hc : 2 / (2 * Real.pi) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
        calc
          (2 / (2 * Real.pi)) * Real.log (b / (2 * Real.pi * Real.exp 1))
            ≤ (2 / (2 * Real.pi)) * Real.log b :=
              mul_le_mul_of_nonneg_left hlog_b_le (by positivity)
          _ ≤ 1 * Real.log b := mul_le_mul_of_nonneg_right hc hlb_pos
          _ = Real.log b := one_mul _
      have hterm2 : (a / (2 * Real.pi)) * Real.log (b / a) ≤ 1 := by
        calc
          (a / (2 * Real.pi)) * Real.log (b / a)
            ≤ (a / (2 * Real.pi)) * (2 / a) :=
              mul_le_mul_of_nonneg_left hlog_ba (by positivity)
          _ = 1 / Real.pi := by field_simp [ha_pos.ne']
          _ ≤ 1 := by rw [div_le_one Real.pi_pos]; linarith
      linarith
    have hlog_ab : Real.log a ≤ Real.log b := Real.log_le_log ha_pos (by dsimp only [a, b]; linarith)
    have hlog_bU : Real.log b ≤ Real.log (U + 4) :=
      Real.log_le_log (by dsimp only [b]; linarith) (by dsimp only [b]; linarith)
    have hlog_aU : Real.log a ≤ Real.log (U + 4) := hlog_ab.trans hlog_bU
    have hdiff_final : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
        24 * Real.log (U + 4) := by
      have hraw : ((∑ y ∈ Γb, mult y : ℕ) : ℝ) - ((∑ y ∈ Γa, mult y : ℕ) : ℝ) ≤
          (Real.log b + 1) + 0.2 * Real.log b + 0.2 * Real.log a + 10 := by
        dsimp only [a, b] at hmain_diff ⊢
        linarith
      nlinarith
    exact hle_diff.trans hdiff_final

-- Elementary kernel and harmonic bounds
private lemma kernel_bin_le {y z : ℝ} {m : ℕ} (hdist : (m : ℝ) - 1 ≤ |y - z|) :
    4 / (4 + (y - z) ^ 2) ≤ 16 / (1 + (m : ℝ) ^ 2) := by
  have hden1 : (0 : ℝ) < 4 + (y - z) ^ 2 := by positivity
  have hden2 : (0 : ℝ) < 1 + (m : ℝ) ^ 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  by_cases hm : m ≤ 1
  · have hm1 : (m : ℝ) ≤ 1 := by exact_mod_cast hm
    have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
    nlinarith [sq_nonneg (y - z)]
  · have hm2 : 2 ≤ m := by omega
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    have hsq : ((m : ℝ) - 1) ^ 2 ≤ (y - z) ^ 2 := by
      rw [← sq_abs (y - z)]
      exact pow_le_pow_left₀ hm1 hdist 2
    nlinarith [sq_nonneg ((m : ℝ) - 4 / 3)]

private lemma harmonic_le_log (n : ℕ) (hn : 1 ≤ n) :
    (∑ m ∈ Finset.Icc 1 n, (1 : ℝ) / (m : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (show 0 < (k : ℝ) / ((k + 1 : ℕ) : ℝ) by positivity)
      rw [Real.log_div hk_pos.ne' (by positivity)] at h1
      have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -(1 / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      linarith
    linarith

-- Cross-term and endpoint comparison
private lemma cross_sum_bound (hRH : RiemannHypothesis) {U t1 : ℝ}
    (hU : 3 ≤ U) (_ht1_pos : 0 < t1) (ht1_le : t1 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ)
    {S1 S2 : Finset ℝ}
    (hS1 : ∀ y ∈ S1, y ∈ Γ ∧ y ≤ t1) (hS2 : ∀ z ∈ S2, z ∈ Γ ∧ t1 < z) :
    (∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      65000 * (Real.log (U + 4)) ^ 3 := by
  let K : ℕ := ⌊U⌋₊ + 1
  let b0 : ℕ := ⌊t1⌋₊
  have hb0_lt : b0 < K := Nat.lt_succ_of_le (Nat.floor_mono ht1_le)
  let W : ℕ → ℝ := fun b => ((∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b), mult y : ℕ) : ℝ)
  have hW_bound : ∀ b < K, W b ≤ 24 * Real.log (U + 4) := by
    intro b hb
    have hble : b ≤ ⌊U⌋₊ := Nat.lt_succ_iff.mp hb
    have hbr : (b : ℝ) ≤ U := (Nat.cast_le.mpr hble).trans (Nat.floor_le (by linarith))
    exact bin_mult_bound hRH hU hΓ b hbr
  have hS1_sub : S1 ⊆ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro y hy
    have ⟨hyΓ, hyle⟩ := hS1 y hy
    refine Finset.mem_biUnion.mpr ⟨⌊y⌋₊, Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono hyle)),
      Finset.mem_filter.mpr ⟨hyΓ, rfl⟩⟩
  have hS2_sub : S2 ⊆ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)) := by
    intro z hz
    have ⟨hzΓ, hzgt⟩ := hS2 z hz
    have hzle : z ≤ U := ((hΓ z).mp hzΓ).1.2
    refine Finset.mem_biUnion.mpr ⟨⌊z⌋₊,
      Finset.mem_Ico.mpr ⟨Nat.floor_mono hzgt.le, Nat.lt_succ_of_le (Nat.floor_mono hzle)⟩,
      Finset.mem_filter.mpr ⟨hzΓ, rfl⟩⟩
  have hdisj : ∀ (A : Finset ℕ),
      (A : Set ℕ).PairwiseDisjoint (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)) := by
    intro A b1 _ b2 _ hne
    refine Finset.disjoint_left.mpr fun y hy1 hy2 => hne ?_
    exact (Finset.mem_filter.mp hy1).2.symm.trans (Finset.mem_filter.mp hy2).2
  have hstep1 :
      (∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))) ≤
      ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
        W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
    calc
      ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
        ≤ ∑ y ∈ (Finset.range (b0 + 1)).biUnion (fun b => Γ.filter (fun y => ⌊y⌋₊ = b)),
            ∑ z ∈ (Finset.Ico b0 K).biUnion (fun b => Γ.filter (fun z => ⌊z⌋₊ = b)),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine (Finset.sum_le_sum_of_subset_of_nonneg hS1_sub (fun _ _ _ =>
            Finset.sum_nonneg fun _ _ => by positivity)).trans ?_
          refine Finset.sum_le_sum fun y _ =>
            Finset.sum_le_sum_of_subset_of_nonneg hS2_sub (fun _ _ _ => by positivity)
      _ = ∑ b1 ∈ Finset.range (b0 + 1), ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
            ∑ b2 ∈ Finset.Ico b0 K, ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          rw [Finset.sum_biUnion (hdisj _)]
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_biUnion (hdisj _)]
      _ = ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
              ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_congr rfl fun b1 _ => Finset.sum_comm
      _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 => ?_
          have hb1_le : b1 ≤ b0 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)
          have hb2_ge : b0 ≤ b2 := (Finset.mem_Ico.mp hb2).1
          have hpair_le : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
              ∀ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) ≤
                ((mult y * mult z : ℕ) : ℝ) *
                  (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
            intro y hy z hz
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply kernel_bin_le
            have hy_lt : y < (b1 : ℝ) + 1 := by
              rw [← (Finset.mem_filter.mp hy).2]; exact Nat.lt_floor_add_one y
            have hz_pos : 0 < z := ((hΓ z).mp (Finset.mem_filter.mp hz).1).1.1
            have hz_ge : (b2 : ℝ) ≤ z := by
              rw [← (Finset.mem_filter.mp hz).2]; exact Nat.floor_le hz_pos.le
            have hdiff_nat : (b0 - b1) + (b2 - b0) = b2 - b1 := by omega
            have hdiff_cast : (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) = (b2 : ℝ) - (b1 : ℝ) := by
              rw [hdiff_nat, Nat.cast_sub (hb1_le.trans hb2_ge)]
            rw [hdiff_cast, abs_sub_comm]
            have h1 : (b2 : ℝ) - (b1 : ℝ) - 1 ≤ z - y := by linarith
            exact h1.trans (le_abs_self _)
          calc
            ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
              ≤ ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                  ((mult y * mult z : ℕ) : ℝ) *
                    (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) :=
                Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun z hz => hpair_le y hy z hz
            _ = W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
                let c : ℝ := 16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
                change ∑ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1), ∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2),
                    ((mult y * mult z : ℕ) : ℝ) * c = W b1 * W b2 * c
                have h1 : ∀ y ∈ Γ.filter (fun y => ⌊y⌋₊ = b1),
                    (∑ z ∈ Γ.filter (fun z => ⌊z⌋₊ = b2), ((mult y * mult z : ℕ) : ℝ) * c) =
                    (mult y : ℝ) * W b2 * c := by
                  intro y _
                  dsimp only [W]
                  push_cast
                  rw [Finset.mul_sum, Finset.sum_mul]
                rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ← Finset.sum_mul]
                dsimp only [W]
                push_cast
                rfl
  have hlogU_ge1 : 1 ≤ Real.log (U + 4) := log_ge_one_of_ge_three (by linarith)
  have hW2 : ∀ b1 ∈ Finset.range (b0 + 1), ∀ b2 ∈ Finset.Ico b0 K,
      W b1 * W b2 ≤ (24 * Real.log (U + 4)) ^ 2 := by
    intro b1 hb1 b2 hb2
    have h1 := hW_bound b1 ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hb1)).trans_lt hb0_lt)
    have h2 := hW_bound b2 (Finset.mem_Ico.mp hb2).2
    have hW1_nn : 0 ≤ W b1 := by dsimp only [W]; positivity
    have hW2_nn : 0 ≤ W b2 := by dsimp only [W]; positivity
    rw [sq]
    exact mul_le_mul h1 h2 hW2_nn (by positivity)
  have hgrid :
      (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
        (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
      112 * Real.log (U + 4) := by
    have hsub_pq :
        (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
        ∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
          (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2) := by
      have h1 : ∀ b1 ∈ Finset.range (b0 + 1),
          (∑ b2 ∈ Finset.Ico b0 K,
            (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) ≤
          ∑ q ∈ Finset.range K, (16 : ℝ) / (1 + (((b0 - b1) + q : ℕ) : ℝ) ^ 2) := by
        intro b1 _
        let f : ℕ → ℝ := fun q => (16 : ℝ) / (1 + (((b0 - b1) + q : ℕ) : ℝ) ^ 2)
        have hbij : ∑ b2 ∈ Finset.Ico b0 K, f (b2 - b0) = ∑ q ∈ Finset.range (K - b0), f q := by
          refine Finset.sum_nbij (fun b2 => b2 - b0) ?_ ?_ ?_ ?_
          · intro b2 hb2
            have ⟨h1, h2⟩ := Finset.mem_Ico.mp hb2
            exact Finset.mem_range.mpr (by omega)
          · intro x hx y hy hxy
            dsimp only at hxy
            have hx1 := (Finset.mem_Ico.mp hx).1
            have hy1 := (Finset.mem_Ico.mp hy).1
            omega
          · intro q hq
            refine ⟨b0 + q, Finset.mem_Ico.mpr ⟨by omega, by
              have := Finset.mem_range.mp hq; omega⟩, by dsimp only; omega⟩
          · intro _ _; rfl
        change ∑ b2 ∈ Finset.Ico b0 K, f (b2 - b0) ≤ ∑ q ∈ Finset.range K, f q
        rw [hbij]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (Nat.sub_le K b0)) (fun _ _ _ => by dsimp only [f]; positivity)
      refine (Finset.sum_le_sum h1).trans ?_
      let g : ℕ → ℝ := fun p => ∑ q ∈ Finset.range K, (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)
      have hbij2 : ∑ b1 ∈ Finset.range (b0 + 1), g (b0 - b1) =
          ∑ p ∈ Finset.range (b0 + 1), g p := by
        refine Finset.sum_nbij (fun b1 => b0 - b1) ?_ ?_ ?_ ?_
        · intro b1 hb1; exact Finset.mem_range.mpr (by have := Finset.mem_range.mp hb1; omega)
        · intro x hx y hy hxy
          dsimp only at hxy
          have hx1 := Finset.mem_range.mp hx
          have hy1 := Finset.mem_range.mp hy
          omega
        · intro p hp
          refine ⟨b0 - p, Finset.mem_range.mpr (by have := Finset.mem_range.mp hp; omega),
            by dsimp only; have := Finset.mem_range.mp hp; omega⟩
        · intro _ _; rfl
      change ∑ b1 ∈ Finset.range (b0 + 1), g (b0 - b1) ≤ ∑ p ∈ Finset.range K, g p
      rw [hbij2]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hb0_lt) (fun _ _ _ => Finset.sum_nonneg fun _ _ => by positivity)
    have hdiag : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
        (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)) ≤
        ∑ m ∈ Finset.range (2 * K), ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2)) := by
      have hfib : (∑ p ∈ Finset.range K, ∑ q ∈ Finset.range K,
          (16 : ℝ) / (1 + ((p + q : ℕ) : ℝ) ^ 2)) =
          ∑ m ∈ Finset.range (2 * K),
            ∑ pq ∈ (Finset.range K ×ˢ Finset.range K).filter (fun pq => pq.1 + pq.2 = m),
              (16 : ℝ) / (1 + (m : ℝ) ^ 2) := by
        rw [← Finset.sum_product']
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun pq : ℕ × ℕ => pq.1 + pq.2)
          (t := Finset.range (2 * K))]
        · refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun pq hpq => ?_
          rw [(Finset.mem_filter.mp hpq).2]
        · intro pq hpq
          have ⟨h1, h2⟩ := Finset.mem_product.mp hpq
          exact Finset.mem_range.mpr (by
            have := Finset.mem_range.mp h1
            have := Finset.mem_range.mp h2
            omega)
      rw [hfib]
      refine Finset.sum_le_sum fun m _ => ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hcard : ((Finset.range K ×ˢ Finset.range K).filter
          (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card ≤ m + 1 := by
        have hinj : Set.InjOn Prod.fst
            (((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)) : Set (ℕ × ℕ)) := by
          intro a ha b hb hfst
          have ha' := (Finset.mem_filter.mp ha).2
          have hb' := (Finset.mem_filter.mp hb).2
          exact Prod.ext hfst (by omega)
        have hsub : ((Finset.range K ×ˢ Finset.range K).filter
            (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst ⊆ Finset.range (m + 1) := by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
          have heq := (Finset.mem_filter.mp hpq).2
          exact Finset.mem_range.mpr (by omega)
        calc
          ((Finset.range K ×ˢ Finset.range K).filter (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).card
            = (((Finset.range K ×ˢ Finset.range K).filter
                (fun pq : ℕ × ℕ => pq.1 + pq.2 = m)).image Prod.fst).card :=
              (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.range (m + 1)).card := Finset.card_le_card hsub
          _ = m + 1 := Finset.card_range (m + 1)
      exact_mod_cast hcard
    have h2K_pos : 1 ≤ 2 * K := by dsimp only [K]; omega
    have hsplit : (∑ m ∈ Finset.range (2 * K),
        ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2))) ≤
        16 + 32 * ∑ m ∈ Finset.Icc 1 (2 * K), (1 : ℝ) / (m : ℝ) := by
      have hrange : Finset.range (2 * K) = insert 0 (Finset.Ico 1 (2 * K)) := by
        ext m; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hrange, Finset.sum_insert (by simp)]
      have h0 : ((0 + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + ((0 : ℕ) : ℝ) ^ 2)) = 16 := by norm_num
      rw [h0]
      have hrest : (∑ m ∈ Finset.Ico 1 (2 * K),
          ((m + 1 : ℕ) : ℝ) * ((16 : ℝ) / (1 + (m : ℝ) ^ 2))) ≤
          32 * ∑ m ∈ Finset.Icc 1 (2 * K), (1 : ℝ) / (m : ℝ) := by
        rw [Finset.mul_sum]
        have hsubI : Finset.Ico 1 (2 * K) ⊆ Finset.Icc 1 (2 * K) := by
          intro m hm; simp only [Finset.mem_Ico, Finset.mem_Icc] at hm ⊢; omega
        refine (Finset.sum_le_sum fun m hm => ?_).trans
          (Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ => by positivity)
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        rw [← mul_div_assoc, mul_one_div, div_le_div_iff₀ (by positivity) hm_pos]
        push_cast
        nlinarith
      linarith
    have hlog2K : Real.log ((2 * K : ℕ) : ℝ) ≤ 2 * Real.log (U + 4) := by
      have hle : ((2 * K : ℕ) : ℝ) ≤ (U + 4) ^ 2 := by
        have hfl : (⌊U⌋₊ : ℝ) ≤ U := Nat.floor_le (by linarith)
        dsimp only [K]
        push_cast
        nlinarith
      calc
        Real.log ((2 * K : ℕ) : ℝ) ≤ Real.log ((U + 4) ^ 2) :=
          Real.log_le_log (by exact_mod_cast h2K_pos) hle
        _ = 2 * Real.log (U + 4) := by rw [Real.log_pow]; norm_num
    have hharm := harmonic_le_log (2 * K) h2K_pos
    calc
      ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)
        ≤ 16 + 32 * (1 + Real.log ((2 * K : ℕ) : ℝ)) := by linarith [hsub_pq, hdiag, hsplit, hharm]
      _ ≤ 112 * Real.log (U + 4) := by linarith
  calc
    ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2))
      ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          W b1 * W b2 * (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := hstep1
    _ ≤ ∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
          (24 * Real.log (U + 4)) ^ 2 *
            (16 / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) :=
        Finset.sum_le_sum fun b1 hb1 => Finset.sum_le_sum fun b2 hb2 =>
          mul_le_mul_of_nonneg_right (hW2 b1 hb1 b2 hb2) (by positivity)
    _ = (24 * Real.log (U + 4)) ^ 2 *
          (∑ b1 ∈ Finset.range (b0 + 1), ∑ b2 ∈ Finset.Ico b0 K,
            (16 : ℝ) / (1 + (((b0 - b1) + (b2 - b0) : ℕ) : ℝ) ^ 2)) := by
        simp_rw [← Finset.mul_sum]
    _ ≤ (24 * Real.log (U + 4)) ^ 2 * (112 * Real.log (U + 4)) :=
        mul_le_mul_of_nonneg_left hgrid (by positivity)
    _ ≤ 65000 * (Real.log (U + 4)) ^ 3 := by nlinarith

private lemma F_step_bound (hRH : RiemannHypothesis) {x U t1 t2 : ℝ} (hx : 0 < x)
    (hU : 3 ≤ U) (ht1_pos : 0 < t1) (ht12 : t1 ≤ t2) (ht2_le : t2 ≤ U)
    {Γ : Finset ℝ} (hΓ : full (Set.Ioc 0 U) Γ) :
    let F : ℝ → ℝ := fun t =>
      let S := Γ.filter (fun y => y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
    F t1 ≤ F t2 + 130000 * (Real.log (U + 4)) ^ 3 := by
  intro F
  let S1 := Γ.filter (fun y => y ≤ t1)
  let S2 := Γ.filter (fun y => t1 < y ∧ y ≤ t2)
  let St := Γ.filter (fun y => y ≤ t2)
  have hdisj : Disjoint S1 S2 := by
    refine Finset.disjoint_left.mpr fun y h1 h2 => ?_
    have a1 := (Finset.mem_filter.mp h1).2
    have a2 := (Finset.mem_filter.mp h2).2.1
    linarith
  have hunion : St = S1 ∪ S2 := by
    ext y
    simp only [St, S1, S2, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ⟨hy, hle⟩
      by_cases h1 : y ≤ t1
      · exact Or.inl ⟨hy, h1⟩
      · exact Or.inr ⟨hy, lt_of_not_ge h1, hle⟩
    · rintro (⟨hy, h1⟩ | ⟨hy, _, h2⟩)
      · exact ⟨hy, h1.trans ht12⟩
      · exact ⟨hy, h2⟩
  let K : ℝ → ℝ → ℝ := fun y z =>
    ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x)
  have hK_symm : ∀ y z, K z y = K y z := by
    intro y z
    dsimp only [K]
    have h1 : (z - y) ^ 2 = (y - z) ^ 2 := by ring
    have h2 : Real.cos ((z - y) * Real.log x) = Real.cos ((y - z) * Real.log x) := by
      rw [show (z - y) * Real.log x = -((y - z) * Real.log x) by ring, Real.cos_neg]
    rw [h1, h2]
    push_cast
    ring
  have hdecomp : F t2 = F t1 + (∑ y ∈ S2, ∑ z ∈ S2, K y z) +
      2 * (∑ y ∈ S1, ∑ z ∈ S2, K y z) := by
    change ∑ y ∈ St, ∑ z ∈ St, K y z =
      (∑ y ∈ S1, ∑ z ∈ S1, K y z) + (∑ y ∈ S2, ∑ z ∈ S2, K y z) +
      2 * (∑ y ∈ S1, ∑ z ∈ S2, K y z)
    rw [hunion, Finset.sum_union hdisj]
    simp_rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
    have hcross_eq : (∑ y ∈ S2, ∑ z ∈ S1, K y z) = ∑ y ∈ S1, ∑ z ∈ S2, K y z := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => hK_symm y z
    rw [hcross_eq]
    ring
  have hS2_nn : 0 ≤ ∑ y ∈ S2, ∑ z ∈ S2, K y z := by
    have h := pair_pos hx S2
    convert h using 1
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
    simp only [K, ZUpper.weight, mul_div_assoc]; rfl
  have hcross_abs : |∑ y ∈ S1, ∑ z ∈ S2, K y z| ≤ 65000 * (Real.log (U + 4)) ^ 3 := by
    calc
      |∑ y ∈ S1, ∑ z ∈ S2, K y z|
        ≤ ∑ y ∈ S1, |∑ z ∈ S2, K y z| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S1, ∑ z ∈ S2, |K y z| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y ∈ S1, ∑ z ∈ S2, ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := by
          refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
          dsimp only [K]
          rw [abs_mul, abs_of_nonneg (by positivity)]
          calc
            ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * |Real.cos ((y - z) * Real.log x)|
              ≤ ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) * 1 :=
                mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
            _ = ((mult y * mult z : ℕ) : ℝ) * (4 / (4 + (y - z) ^ 2)) := mul_one _
      _ ≤ 65000 * (Real.log (U + 4)) ^ 3 :=
          cross_sum_bound hRH hU ht1_pos (ht12.trans ht2_le) hΓ
            (fun y hy => Finset.mem_filter.mp hy)
            (fun z hz => ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.1⟩)
  have hlow := (abs_le.mp hcross_abs).1
  linarith

private lemma prefix_eq {x U t : ℝ} {Γ : Finset ℝ}
    (hΓ : full (Set.Ioc 0 U) Γ) (ht : t ≤ U) :
    ZUpper.F x t =
      let S := Γ.filter (fun y => y ≤ t)
      ∑ y ∈ S, ∑ z ∈ S, ((mult y * mult z : ℕ) : ℝ) *
        (4 / (4 + (y - z) ^ 2)) * Real.cos ((y - z) * Real.log x) := by
  have hs : ZUpper.full (Set.Ioc 0 t) (Γ.filter (fun y => y ≤ t)) := by
    intro y
    rw [Finset.mem_filter, hΓ]
    constructor
    · rintro ⟨⟨⟨hy,_⟩,hm⟩,h⟩
      exact ⟨⟨hy,h⟩,hm⟩
    · rintro ⟨⟨hy,h⟩,hm⟩
      exact ⟨⟨⟨hy,h.trans ht⟩,hm⟩,h⟩
  rw [ZUpper.F_eq x t _ hs]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [ZUpper.weight, mul_div_assoc]
  rfl

private lemma endpoint (hrh : RiemannHypothesis) {x b t : ℝ}
    (hx : 0 < x) (hb : 1 ≤ b) (ht : b ≤ t) (hu : t ≤ 2*b) :
    ZUpper.F x t ≤ ZUpper.F x (2*b) + 7020000*b := by
  have hU : 3 ≤ 2*b+3 := by linarith
  obtain ⟨Γ,hΓ⟩ := ZUpper.full_exists (2*b+3)
  have h2 : 2*b ≤ 2*b+3 := by linarith
  rw [prefix_eq hΓ (hu.trans h2),prefix_eq hΓ h2]
  apply (F_step_bound hrh hx hU (by linarith : 0 < t) hu h2 hΓ).trans
  apply add_le_add le_rfl
  have h0 : 0 < 2*b+3+4 := by linarith
  have ha := Real.pow_div_factorial_le_exp _ (Real.log_nonneg (by linarith : 1 ≤ 2*b+3+4)) 3
  rw [Real.exp_log h0] at ha
  norm_num [Nat.factorial] at ha
  linarith

end RiskStep

private lemma risk_estimate {x b R : ℝ} (hb : 0 < b) (hr : 0 ≤ R)
    (h : ∀ t : ℝ, b ≤ t → t ≤ 2*b → ZUpper.F x t ≤ R*b) :
    ZUpper.risk x b ≤ 4*R := by
  have h₂ : b ≤ 2*b := by linarith
  have h1 := h b le_rfl h₂
  have h2 := h (2*b) h₂ le_rfl
  have ht : (ZUpper.F x (2*b) + ZUpper.F x b)/b ≤ 2*R :=
    (div_le_iff₀ hb).mpr (by linarith)
  have hi : (∫ u in b..2*b, (ZUpper.F x u + ZUpper.F x b)/u^2) ≤ 2*R := by
    calc
      _ ≤ ∫ _u in b..2*b, (2*R)/b := by
        apply intervalIntegral.integral_mono_on h₂ (ZUpper.f_int x b hb h₂) intervalIntegrable_const
        intro u hu
        have hu0 := hb.trans_le hu.1
        calc
          (ZUpper.F x u + ZUpper.F x b)/u^2 ≤ (2*R*u)/u^2 :=
            div_le_div_of_nonneg_right
              (by linarith [h u hu.1 hu.2, mul_le_mul_of_nonneg_left hu.1 hr]) (sq_nonneg _)
          _ = (2*R)/u := by field_simp
          _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hb hu.1
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]; field_simp; ring
  unfold ZUpper.risk
  linarith

theorem riskBound (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 < x → ∀ j : ℕ,
      ZUpper.risk x (Y j) ≤ C * (1 + P x (j+1)) := by
  refine ⟨28080000, by norm_num, ?_⟩
  intro x hx j
  have hb := ypos j
  have he : Y (j+1) = 2*Y j := by unfold Y; rw [pow_succ, mul_comm]
  have hp : 0 ≤ P x (j+1) :=
    div_nonneg (ZUpper.f_nonneg hx _) (ypos _).le
  apply (risk_estimate (x := x) (R := 2*P x (j+1)+7020000) hb (by positivity) ?_).trans
  · linarith
  intro t ht hu
  apply (RiskStep.endpoint hrh hx (ypos1 j) ht hu).trans_eq
  unfold P
  rw [he]
  field_simp

end WLo
