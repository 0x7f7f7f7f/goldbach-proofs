import Conjectures.TriangleLogSaving.Wp03.Defs
import Conjectures.TriangleLogSaving.Pc04

/- Adapted from lingfengalg, TriangleLogSaving.Pc04,
   pc04_part1 and pc04_part2. The middle endpoint sum is supplied
   directly by B1 and the comparison uses the full Pc01 integrals. -/
noncomputable section
namespace WTot
open MeasureTheory Set Finset
open Conjectures.TriangleLogSaving.Pc04Aux
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper

private lemma complete_iff {T : ℝ} {Γ : Finset ℝ} :
    complete Γ T ↔ full (Set.Ioc 0 T) Γ := by
  simp only [complete, full, Set.mem_Ioc, and_assoc, WTot.mult,
    Conjectures.TriangleLogSaving.Pc04Aux.mult]

private lemma F_eq_set (Γ : Finset ℝ) (x : ℝ) :
    F Γ (Real.log x) = Fset x Γ := by
  unfold F Fset
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => ?_
  rw [Nat.cast_mul, mul_comm (Real.log x)]
  rfl

theorem score (hrh : RiemannHypothesis) (h : B4) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ZUpper.A X ≤ C * (Real.log X)^2 := by
  obtain ⟨C0, hC0, hP1⟩ := h
  obtain ⟨hFull, hIntD02, _⟩ := d02d_clean hrh
  obtain ⟨Ctriv, hCtriv, hTriv⟩ := F_trivial_upper hrh
  have hA_large : ∀ x : ℝ, 16 ≤ x → AFn x ≤ C0 * (Real.log x) ^ 2 := by
    intro x hx
    obtain ⟨Γ, hcomp, hb⟩ := hP1 x hx
    have hΓ := complete_iff.mp hcomp
    dsimp only at hb
    simp only [F_eq_set] at hb
    have hM_eq : (Finset.range (⌊Real.logb 2 (2 * x ^ 2)⌋₊ + 1)).filter
        (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2) = levelsFn x := by
      unfold levelsFn
      exact Finset.filter_true_of_mem fun m hm =>
        two_pow_le_of_le_floor_logb (by nlinarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
    rw [hM_eq] at hb
    have heq : AFn x = ∑ m ∈ levelsFn x,
        (Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ m)) / (2 : ℝ) ^ m +
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2) := by
      unfold AFn
      refine Finset.sum_congr rfl fun m hm => ?_
      have h2m_le : (2 : ℝ) ^ m ≤ 2 * x ^ 2 :=
        two_pow_le_of_le_floor_logb (by nlinarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by rw [pow_succ]; linarith
      have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
      have h1 : F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m =
          Fset x (Γ.filter (fun y => y ≤ (2 : ℝ) ^ m)) / (2 : ℝ) ^ m := by
        rw [F_finsum_eq_Fset hΓ (by linarith [sq_nonneg x])]
      have h2 : (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) =
          ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            Fset x (Γ.filter (fun y => y ≤ t)) / t ^ 2 := by
        rw [intervalIntegral.integral_of_le hle, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
        refine MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        rw [F_finsum_eq_Fset hΓ (ht.2.trans h2m1_le)]
      rw [h1, h2]
    rw [heq]
    exact hb.2
  -- Uniform constant bound on AFn x for 2 ≤ x ≤ 32 using F_trivial_upper
  let U0 : ℝ := 4 * (32 : ℝ) ^ 2
  let M0 : ℝ := Ctriv * U0 * (Real.log (2 * U0)) ^ 2
  have hM0_nn : 0 ≤ M0 := by dsimp only [M0, U0]; positivity
  let K0 : ℕ := ⌊Real.logb 2 (2 * (32 : ℝ) ^ 2)⌋₊ + 1
  let B0 : ℝ := 2 * (K0 : ℝ) * M0
  have hB0_nn : 0 ≤ B0 := by positivity
  have hA_small : ∀ x : ℝ, 2 ≤ x → x ≤ 32 → AFn x ≤ B0 := by
    intro x hx2 hx32
    obtain ⟨Γ, hΓ⟩ := hFull U0 (by dsimp only [U0]; norm_num)
    have hF_le_M0 : ∀ t : ℝ, 1 ≤ t → t ≤ U0 → F_finsum x t ≤ M0 := by
      intro t ht1 htU
      rw [F_finsum_eq_Fset hΓ htU]
      have hb := hTriv x t (Γ.filter (fun y => y ≤ t)) ht1 (full_filter_full hΓ htU)
      have hlog : Real.log (2 * t) ≤ Real.log (2 * U0) :=
        Real.log_le_log (by positivity) (by linarith)
      have hsq : (Real.log (2 * t)) ^ 2 ≤ (Real.log (2 * U0)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog 2
      dsimp only [M0]
      exact hb.trans (mul_le_mul (mul_le_mul_of_nonneg_left htU hCtriv.le) hsq (sq_nonneg _) (by positivity))
    have hsub_lev : levelsFn x ⊆ Finset.range K0 := by
      unfold levelsFn
      refine Finset.range_mono (Nat.add_le_add_right (Nat.floor_mono ?_) 1)
      exact Real.logb_le_logb_of_le (by norm_num) (by positivity) (by nlinarith)
    have hterm_le : ∀ m ∈ levelsFn x,
        F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m +
          (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) ≤ 2 * M0 := by
      intro m hm
      have h2m_le : (2 : ℝ) ^ m ≤ 2 * x ^ 2 :=
        two_pow_le_of_le_floor_logb (by nlinarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ U0 := by
        rw [pow_succ]; dsimp only [U0]; nlinarith
      have h2m_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
        rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
      have hF1 : F_finsum x ((2 : ℝ) ^ m) / (2 : ℝ) ^ m ≤ M0 :=
        (div_le_div_of_nonneg_right (hF_le_M0 ((2 : ℝ) ^ m) h2m_ge1 (hle2.trans h2m1_le))
          (by positivity)).trans (div_le_self hM0_nn h2m_ge1)
      have hF2 : (∫ t in ((2 : ℝ) ^ m)..((2 : ℝ) ^ (m + 1)), F_finsum x t / t ^ 2) ≤ M0 := by
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)),
            F_finsum x t / t ^ 2 ≤ M0 / ((2 : ℝ) ^ m) ^ 2 := by
          intro t ht
          have ht1 : 1 ≤ t := h2m_ge1.trans ht.1
          have hsq : ((2 : ℝ) ^ m) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ (by positivity) ht.1 2
          exact (div_le_div_of_nonneg_right (hF_le_M0 t ht1 (ht.2.trans h2m1_le)) (sq_nonneg t)).trans
            (div_le_div_of_nonneg_left hM0_nn (by positivity) hsq)
        have hmono := intervalIntegral.integral_mono_on hle2 (hIntD02 x hx2 m hm)
          intervalIntegrable_const hpt
        rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
        have hval : ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) * (M0 / ((2 : ℝ) ^ m) ^ 2) =
            M0 / (2 : ℝ) ^ m := by
          have hne : (2 : ℝ) ^ m ≠ 0 := by positivity
          rw [pow_succ]; field_simp [hne]; ring
        rw [hval] at hmono
        exact hmono.trans (div_le_self hM0_nn h2m_ge1)
      linarith
    calc
      AFn x ≤ ∑ _m ∈ levelsFn x, (2 * M0) := Finset.sum_le_sum hterm_le
      _ = ((levelsFn x).card : ℝ) * (2 * M0) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (K0 : ℝ) * (2 * M0) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast (Finset.card_le_card hsub_lev).trans_eq (Finset.card_range K0)
      _ = B0 := by dsimp only [B0]; ring
  refine ⟨C0 + 4 * B0, by positivity, fun x hx => ?_⟩
  change AFn x ≤ _
  rw [add_mul]
  rcases le_total 16 x with h16 | h16
  · exact (hA_large x h16).trans (le_add_of_nonneg_right (by positivity))
  · have hl : (1/2 : ℝ) ≤ Real.log x :=
      le_trans (by linarith [Real.log_two_gt_d9]) (Real.log_le_log zero_lt_two hx)
    refine (hA_small x hx (by linarith)).trans (le_add_of_nonneg_of_le (by positivity) ?_)
    have hsq := pow_le_pow_left₀ (by norm_num) hl 2
    nlinarith [mul_le_mul_of_nonneg_left hsq hB0_nn]

theorem four (hrh : RiemannHypothesis) (h : B1) : B4 := by
  have hRH := hrh
  obtain ⟨Cmid, hCmid_pos, hCnt⟩ := h
  obtain ⟨Cp1, hCp1, hPc01⟩ := Conjectures.TriangleLogSaving.Pc01 hRH
  obtain ⟨Cd05, hCd05, hD05⟩ := Conjectures.TriangleLogSaving.D05a
  obtain ⟨Ctriv, hCtriv, hTriv⟩ := F_trivial_upper hRH
  obtain ⟨Cmont, hCmont, hMont⟩ := montgomery_F_upper hRH
  obtain ⟨hFull, hIntD02, _⟩ := d02d_clean hRH
  let Ctot : ℝ := Cd05 * (4 * Ctriv + Cmont) + (2 * Cmid + Cp1)
  refine ⟨Ctot, by dsimp only [Ctot]; positivity, fun x hx => ?_⟩
  obtain ⟨Γ, hΓ⟩ := hFull (4*x^2) (by positivity)
  refine ⟨Γ, complete_iff.mpr hΓ, ?_⟩
  dsimp only
  simp only [F_eq_set]
  set L : ℝ := Real.log x
  have hL_ge2 : 2 ≤ L := log_ge_two hx
  let Lmax : ℕ := ⌊Real.logb 2 (2 * x ^ 2)⌋₊
  let F : ℝ → ℝ := fun t => Fset x (Γ.filter (fun y => y ≤ t))
  let Fend : ℕ → ℝ := fun m => F ((2 : ℝ) ^ m) / (2 : ℝ) ^ m
  let Iblock : ℕ → ℝ := fun m =>
    ∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2
  have h2m_le : ∀ m : ℕ, m ≤ Lmax → (2 : ℝ) ^ m ≤ 2 * x ^ 2 := fun m hm =>
    two_pow_le_of_le_floor_logb (by nlinarith) hm
  have hMall_eq : (Finset.range (Lmax + 1)).filter (fun m : ℕ => (2 : ℝ) ^ m ≤ 2 * x ^ 2) =
      Finset.range (Lmax + 1) :=
    Finset.filter_true_of_mem fun m hm => h2m_le m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
  -- Integrability of F t / t^2 on Icc (2^m) (2^(m+1)) for all m ≤ Lmax
  have hIcc_int : ∀ m : ℕ, m ≤ Lmax →
      IntegrableOn (fun t : ℝ => F t / t ^ 2) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) := by
    intro m hm
    have hm_mem : m ∈ levelsFn x := Finset.mem_range.mpr (Nat.lt_succ_of_le hm)
    have hint := hIntD02 x (by linarith) m hm_mem
    have hle : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
      rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
    have hioc : IntegrableOn (fun t : ℝ => F_finsum x t / t ^ 2)
        (Set.Ioc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp hint
    have hicc : IntegrableOn (fun t : ℝ => F_finsum x t / t ^ 2)
        (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
      (integrableOn_Icc_iff_integrableOn_Ioc).mpr hioc
    have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
      rw [pow_succ]; linarith [h2m_le m hm]
    refine hicc.congr_fun (fun t ht => ?_) measurableSet_Icc
    dsimp only [F]
    rw [F_finsum_eq_Fset hΓ (ht.2.trans h2m1_le)]
  rw [hMall_eq]
  refine ⟨fun m hm => hIcc_int m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)), ?_⟩
  change (∑ m ∈ Finset.range (Lmax + 1), (Fend m + Iblock m)) ≤ Ctot * L ^ 2
  classical
  let pOuter : ℕ → Prop := fun m => (2 : ℝ) ^ m < Real.exp (L ^ (2 / 3 : ℝ)) ∨ x ≤ (2 : ℝ) ^ m
  let Mouter := (Finset.range (Lmax + 1)).filter pOuter
  let Mmid := (Finset.range (⌊Real.logb 2 x⌋₊ + 1)).filter (fun j : ℕ =>
    Real.exp (L ^ (2 / 3 : ℝ)) ≤ (2 : ℝ) ^ j ∧ (2 : ℝ) ^ j < x)
  have hcomp_eq : (Finset.range (Lmax + 1)).filter (fun m => ¬ pOuter m) = Mmid := by
    ext m
    simp only [Mmid, pOuter, Finset.mem_filter, Finset.mem_range, not_or, not_lt, not_le]
    constructor
    · rintro ⟨_, hlo, hhi⟩
      refine ⟨?_, hlo, hhi⟩
      have hlog : (m : ℝ) < Real.logb 2 x := by
        rw [Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith), Real.rpow_natCast]
        exact hhi
      have hfl : m ≤ ⌊Real.logb 2 x⌋₊ := Nat.le_floor hlog.le
      omega
    · rintro ⟨hm, hlo, hhi⟩
      refine ⟨?_, hlo, hhi⟩
      have hlog_le : Real.logb 2 x ≤ Real.logb 2 (2 * x ^ 2) :=
        Real.logb_le_logb_of_le (by norm_num) (by linarith) (by nlinarith)
      have hfl_le : ⌊Real.logb 2 x⌋₊ ≤ Lmax := Nat.floor_mono hlog_le
      omega
  -- Part A: Outer blocks via D05a + F_trivial_upper + montgomery_F_upper
  have hOuter : ∑ m ∈ Mouter, (Fend m + Iblock m) ≤ Cd05 * (4 * Ctriv + Cmont) * L ^ 2 := by
    have hnn_all : ∀ m : ℕ, m ≤ Lmax → 0 ≤ Fend m ∧ 0 ≤ Iblock m := by
      intro m _
      refine ⟨div_nonneg (Fset_nonneg x _) (by positivity), ?_⟩
      exact setIntegral_nonneg measurableSet_Icc fun t _ =>
        div_nonneg (Fset_nonneg x _) (sq_nonneg t)
    have hlo_all : ∀ m : ℕ, m ≤ Lmax → (2 : ℝ) ^ m < Real.exp (L ^ (2 / 3 : ℝ)) →
        Fend m ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 ∧
        Iblock m ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 := by
      intro m hm _
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
        rw [pow_succ]; linarith [h2m_le m hm]
      have hF_t : ∀ t : ℝ, (2 : ℝ) ^ m ≤ t → t ≤ (2 : ℝ) ^ (m + 1) →
          F t ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t := by
        intro t ht1 ht2
        have ht_ge1 : (1 : ℝ) ≤ t := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans ht1
        have hfull_t := full_filter_full hΓ (ht2.trans h2m1_le)
        have hb := hTriv x t (Γ.filter (fun y => y ≤ t)) ht_ge1 hfull_t
        have hlog_le : Real.log (2 * t) ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
          have h2t : 2 * t ≤ (2 : ℝ) ^ (m + 2) := by
            rw [pow_succ]; linarith
          have hl2 : Real.log 2 ≤ 1 := by
            linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          calc
            Real.log (2 * t) ≤ Real.log ((2 : ℝ) ^ (m + 2)) :=
              Real.log_le_log (by positivity) h2t
            _ = ((m + 2 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
            _ ≤ ((m + 2 : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hl2 (by positivity)
            _ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m]
        have hsq : (Real.log (2 * t)) ^ 2 ≤ 4 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (Real.log_nonneg (by linarith)) hlog_le 2
          linarith [show (2 * ((m + 1 : ℕ) : ℝ)) ^ 2 = 4 * ((m + 1 : ℕ) : ℝ) ^ 2 by ring]
        calc
          F t ≤ Ctriv * t * (Real.log (2 * t)) ^ 2 := hb
          _ ≤ Ctriv * t * (4 * ((m + 1 : ℕ) : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_left hsq (by positivity)
          _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t := by ring
      constructor
      · dsimp only [Fend]
        have h1 := hF_t ((2 : ℝ) ^ m) le_rfl (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])
        rw [div_le_iff₀ (by positivity)]
        exact h1
      · dsimp only [Iblock]
        have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        let B : ℝ := 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2 ≤ B := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          calc
            F t / t ^ 2 ≤ (4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 * t) / t ^ 2 :=
              div_le_div_of_nonneg_right (hF_t t ht.1 ht.2) (sq_nonneg t)
            _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / t := by field_simp [htpos.ne']
            _ ≤ 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) ht.1
        have hconst_int : IntegrableOn (fun _ : ℝ => B) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
          integrableOn_const (by simp [Real.volume_Icc])
        calc
          (∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)
            ≤ ∫ _t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), B :=
              setIntegral_mono_on (hIcc_int m hm) hconst_int measurableSet_Icc hpt
          _ = ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) * B := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith)]
          _ = 4 * Ctriv * ((m + 1 : ℕ) : ℝ) ^ 2 := by
              dsimp only [B]
              have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
              rw [pow_succ]
              field_simp [h2m_ne]
              ring
    have hhi_all : ∀ m : ℕ, m ≤ Lmax → x ≤ (2 : ℝ) ^ m →
        Fend m ≤ Cmont * L ∧ Iblock m ≤ Cmont * L := by
      intro m hm hxm
      have h2m1_le : (2 : ℝ) ^ (m + 1) ≤ 4 * x ^ 2 := by
        rw [pow_succ]; linarith [h2m_le m hm]
      have hF_t : ∀ t : ℝ, (2 : ℝ) ^ m ≤ t → t ≤ (2 : ℝ) ^ (m + 1) → F t ≤ Cmont * t * L := by
        intro t ht1 ht2
        have hfull_t := full_filter_full hΓ (ht2.trans h2m1_le)
        exact hMont x t (by linarith) (hxm.trans ht1) (by linarith [sq_nonneg x]) _ hfull_t
      constructor
      · dsimp only [Fend]
        have h1 := hF_t ((2 : ℝ) ^ m) le_rfl (by rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity])
        rw [div_le_iff₀ (by positivity)]
        linarith
      · dsimp only [Iblock]
        have hle2 : (2 : ℝ) ^ m ≤ (2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ m by positivity]
        let B : ℝ := Cmont * L / (2 : ℝ) ^ m
        have hpt : ∀ t ∈ Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2 ≤ B := by
          intro t ht
          have htpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
          calc
            F t / t ^ 2 ≤ (Cmont * t * L) / t ^ 2 :=
              div_le_div_of_nonneg_right (hF_t t ht.1 ht.2) (sq_nonneg t)
            _ = Cmont * L / t := by field_simp [htpos.ne']
            _ ≤ Cmont * L / (2 : ℝ) ^ m :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) ht.1
        have hconst_int : IntegrableOn (fun _ : ℝ => B) (Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1))) :=
          integrableOn_const (by simp [Real.volume_Icc])
        calc
          (∫ t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), F t / t ^ 2)
            ≤ ∫ _t in Set.Icc ((2 : ℝ) ^ m) ((2 : ℝ) ^ (m + 1)), B :=
              setIntegral_mono_on (hIcc_int m hm) hconst_int measurableSet_Icc hpt
          _ = ((2 : ℝ) ^ (m + 1) - (2 : ℝ) ^ m) * B := by
              rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Icc,
                  ENNReal.toReal_ofReal (by linarith)]
          _ = Cmont * L := by
              dsimp only [B]
              have h2m_ne : (2 : ℝ) ^ m ≠ 0 := by positivity
              rw [pow_succ]
              field_simp [h2m_ne]
              ring
    have hd := hD05 x (4 * Ctriv) Cmont Fend Iblock (by linarith) (by positivity) hCmont.le
      hnn_all hlo_all hhi_all
    convert hd using 1
  have hE_mid : ∑ j ∈ Mmid, Fend j ≤ Cmid * L ^ 2 := by
    obtain ⟨Γc, hΓc, hBcnt⟩ := hCnt x hx
    have hj_eq : J x = Mmid := by
      ext j
      simp only [J, cut, Mmid, Finset.mem_filter, L]
      have hpow : (0:ℝ) < 2 ^ j := by positivity
      rw [← Real.le_log_iff_exp_le hpow, ← Real.log_lt_log_iff hpow (show 0 < x by linarith),
        Real.log_pow]
    rw [hj_eq] at hBcnt
    refine le_trans (le_of_eq ?_) hBcnt
    refine Finset.sum_congr rfl fun j hj => ?_
    have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
    dsimp only [Fend, F]
    rw [F_eq_set, full_filter_eq hΓ (complete_iff.mp hΓc) (by nlinarith) h2j_lt.le]
  -- Part C: Middle block integrals I via Pc01
  have hI_mid : ∑ j ∈ Mmid, Iblock j ≤ (Cmid + Cp1) * L ^ 2 := by
    obtain ⟨Γ1, hΓ1, _, _, hI_le⟩ := hPc01 x hx
    have hE_eq : ∑ j ∈ Mmid, Fset x (Γ1.filter (fun y => y ≤ (2 : ℝ) ^ j)) / (2 : ℝ) ^ j =
        ∑ j ∈ Mmid, Fend j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
      dsimp only [Fend, F]
      rw [full_filter_eq hΓ1 hΓ (by linarith) (by nlinarith)]
    have hI_eq : ∑ j ∈ Mmid,
        (∫ t in Set.Icc ((2 : ℝ) ^ j) ((2 : ℝ) ^ (j + 1)),
          Fset x (Γ1.filter (fun y => y ≤ t)) / t ^ 2) =
        ∑ j ∈ Mmid, Iblock j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have h2j_lt : (2 : ℝ) ^ j < x := (Finset.mem_filter.mp hj).2.2
      have h2j1 : (2 : ℝ) ^ (j + 1) ≤ 2 * x := by rw [pow_succ]; linarith
      refine setIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      dsimp only [F]
      rw [full_filter_eq hΓ1 hΓ (ht.2.trans h2j1) (ht.2.trans (by nlinarith))]
    have hI_pc : ∑ j ∈ Mmid, Iblock j ≤ (∑ j ∈ Mmid, Fend j) + Cp1 * L ^ 2 := by
      rw [← hI_eq, ← hE_eq]
      exact hI_le
    linarith [hE_mid]
  -- Combine outer and middle
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (Lmax + 1)) pOuter, hcomp_eq]
  have hMid_sum : ∑ j ∈ Mmid, (Fend j + Iblock j) =
      (∑ j ∈ Mmid, Fend j) + ∑ j ∈ Mmid, Iblock j := Finset.sum_add_distrib
  rw [hMid_sum]
  dsimp only [Ctot]
  linarith
end WTot
