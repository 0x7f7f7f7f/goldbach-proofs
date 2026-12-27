import Conjectures.GaussianBeal.QuarticEleven.Dyadic
import Conjectures.GaussianBeal.CubeLargePair.PairD
import Conjectures.GaussianBeal.QuarticSevenHigh.DSplit

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticSevenHigh.DGlobal.

noncomputable section

namespace G347D
open SeventeenThreeHighMaster

open Real Filter Finset NumberField
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic
open OAI.NumberTheory.Transcendence.Arith
open OrderTriple OrderTriple.Quadratic OrderTriple.Completion
open Neighbours
open scoped BigOperators Classical
open PairN

open GaussDSharp (pair_split Estimate)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
lemma ineq_DEleven {a b c : GaussianInt} {l m n : ℕ}
    (el : l = 3 ∨ l = 4) (em : m = 3 ∨ m = 4) (en : n = 11)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hc0 : c ≠ 0)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (hbc : IsCoprime b c)
    (heqn : a ^ l + b ^ m = c ^ n)
    (hno_neg : ∀ (i : Qbar) (hi : i ^ 2 = -1),
      ¬ ∃ q : ℚ, embG i hi (c ^ n) = -3*(q : Qbar)^2 * embG i hi (b ^ m))
    {H : ℝ} (harch : ∀ x y : ℂ,
      ‖x‖ ^ 2 = Real.sqrt (gN (b ^ m) : ℝ) →
      ‖y‖ ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) →
      ‖x ^ 2 - y ^ 2‖ = Real.sqrt (gN (a ^ l) : ℝ) →
      termInfinity (x+y) (x-y) ≤ H) :
    rCEleven n * log (gN (c ^ n) : ℝ) + rB m * log (gN (b ^ m) : ℝ) -
      (d2Eleven c) * log 2 - d3 * log 3 ≤ H + log 3 / 4 - 0.3028927 := by
  have hl : 3 ≤ l := by omega
  have hm : 3 ≤ m := by omega
  have hn : 7 ≤ n := by omega
  have hn11 : 11 ≤ n := en.ge
  obtain ⟨i, hi⟩ := Shape.square.exists_root Qbar
  have hi2 : i ^ 2 = -1 := eq_neg_of_add_eq_zero_left (by simpa [Shape.Root, Shape.e] using hi)
  obtain ⟨w, hw⟩ := Shape.hex.exists_root Qbar
  let iB : Bool → Qbar := fun e => if e then i else -i
  have hiB (e : Bool) : iB e ^ 2 = -1 := by cases e <;> simp [iB, hi2]
  choose x hx using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (b ^ m)) (show 0 < 2 by decide)
  choose y hy using fun e : Bool =>
    IsAlgClosed.exists_pow_nat_eq (embG (iB e) (hiB e) (c ^ n)) (show 0 < 2 by decide)
  let A : Bool → Qbar := fun e => x e + y e
  let B : Bool → Qbar := fun e => x e - y e
  have hne : ∀ e : Bool, A e ≠ 0 ∧ B e ≠ 0 := by
    intro e
    have hdiff : x e ^ 2 - y e ^ 2 ≠ 0 := by
      rw [hx e, hy e, ← map_sub, show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn]
      exact embG_ne_zero _ _ (neg_ne_zero.mpr (pow_ne_zero l ha0))
    rw [sq_sub_sq] at hdiff
    exact ⟨left_ne_zero_of_mul hdiff, right_ne_zero_of_mul hdiff⟩
  have hcomp := comparison_PN (ι := Bool) i w A B H (dTargetGEleven b c m n) hi2 hw hne ?_
    (sum_dTargetGEleven b c m n).fin ?_ ?_
  · rwa [(sum_dTargetGEleven b c m n).eq] at hcomp
  · intro e u hu
    have hv : u ^ 3 * (x e - y e) = x e + y e := (eq_div_iff (hne e).2).mp hu
    have hsp := pair_split347 hw (hiB e) ha0 hb0 hc0 heqn (hno_neg (iB e) (hiB e)) (hx e) (hy e) hv
    refine ⟨hsp.1, ?_⟩
    rcases hsp.2 with hI | hW | hF
    · left
      intro σ τ hst
      have h1 := hI σ τ hst
      cases e
      · simp only [iB, Bool.false_eq_true, ↓reduceIte, map_neg] at h1
        exact neg_inj.mp h1
      · simpa [iB] using h1
    · exact Or.inr (Or.inl hW)
    · exact Or.inr (Or.inr hF)
  · intro σ
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hpt (e : Bool) : termInfinity (σ (A e)) (σ (B e)) ≤ H := by
      have hnx : ‖σ (x e)‖ ^ 2 = Real.sqrt (gN (b ^ m) : ℝ) := by
        rw [← norm_pow, ← map_pow, hx e, embG_map, embG_complex_norm]
      have hny : ‖σ (y e)‖ ^ 2 = Real.sqrt (gN (c ^ n) : ℝ) := by
        rw [← norm_pow, ← map_pow, hy e, embG_map, embG_complex_norm]
      simp only [A, B, map_add, map_sub]
      apply harch _ _ hnx hny
      rw [← map_pow, ← map_pow, hx e, hy e, ← map_sub, ← map_sub,
          show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn,
          map_neg, map_neg, norm_neg, embG_map, embG_complex_norm]
    calc ∑ e : Bool, termInfinity (σ (A e)) (σ (B e))
        ≤ ∑ _e : Bool, H := Finset.sum_le_sum fun e _ => hpt e
      _ = 2 * H := by simp [Finset.sum_const]
  · intro p σ
    have hσw : Shape.hex.Root (σ w) := hw.map σ
    have hσi : (σ i) ^ 2 = -1 := by rw [← map_pow, hi2, map_neg, map_one]
    have hσiB (e : Bool) : (σ (iB e)) ^ 2 = -1 := by rw [← map_pow, hiB e, map_neg, map_one]
    have hcard : (Fintype.card Bool : ℝ) = 2 := by simp
    rw [hcard]
    have hx_emb (e : Bool) : (σ (x e)) ^ 2 = embG (σ (iB e)) (hσiB e) (b ^ m) := by
      rw [← map_pow, hx e, embG_map]
    have hy_emb (e : Bool) : (σ (y e)) ^ 2 = embG (σ (iB e)) (hσiB e) (c ^ n) := by
      rw [← map_pow, hy e, embG_map]
    have hpair : (∃ dT dF : ℝ,
        LocalPN p (σ w) (σ (A true)) (σ (B true)) dT ∧
        LocalPN p (σ w) (σ (A false)) (σ (B false)) dF ∧
        2 * dTargetGEleven b c m n p ≤ dT + dF) →
        ∃ d : Bool → ℝ, (∀ e, LocalPN p (σ w) (σ (A e)) (σ (B e)) (d e)) ∧
          2 * dTargetGEleven b c m n p ≤ ∑ e, d e := by
      rintro ⟨dT, dF, hT, hF, hsum⟩
      refine ⟨fun e => if e then dT else dF, fun e => by cases e <;> simp [hT, hF], ?_⟩
      simp; linarith
    apply hpair
    rcases OrderTriple.prime_cases p.val with hp2 | hp3 | hp5
    ·
      by_cases hc2 : ¬ 2 ∣ gN c
      · have hfac_cn : (gN (c ^ n)).factorization p.val = 0 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
              Nat.factorization_eq_zero_of_not_dvd hc2, mul_zero]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetGEleven b c m n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          rcases two_div_one hl hm hc2 heqn with ⟨ha2, hb_nd⟩ | ⟨hb2, _⟩
          · have hbmJ : JExact ((σ (x e)) ^ 2) 0 (-1) := by
              rw [hx_emb e]
              apply embG_two_unit_rough hp2 (hσiB e)
              rw [gN_pow]
              exact fun h => hb_nd (Nat.prime_two.dvd_of_dvd_pow h)
            have hdiffJ : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2)
                ((l * (gN a).factorization 2 : ℕ) / 2 : ℝ)
                ((l * (gN a).factorization 2 : ℕ) / 2 -
                  (if Even ((gN a).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e, hy_emb e, ← map_sub,
                  show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
              exact (embG_two_pow_jet hp2 (hσiB e) a ha0 (by omega) ha2).neg
            have hk_pos : 1 ≤ (gN a).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr ha0).ne' ha2
            have hcnJ : JExact ((σ (y e)) ^ 2) 0 (-1) := by
              rw [hy_emb e]
              apply embG_two_unit_rough hp2 (hσiB e)
              rw [gN_pow]
              exact fun h => hc2 (Nat.prime_two.dvd_of_dvd_pow h)
            have hfac_bm : (gN (b ^ m)).factorization p.val = 0 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
                  Nat.factorization_eq_zero_of_not_dvd hb_nd, mul_zero]
            have hdT : dTargetGEleven b c m n p = -d2Eleven c := by
              unfold dTargetGEleven
              rw [hfac_cn, hfac_bm]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; norm_num
            rw [hdT]
            exact (localPN_D_two_a hp2 hσw el hk_pos hbmJ hcnJ hdiffJ).mono (by simp [d2Eleven,hc2])
          · have hbmJ : JExact ((σ (x e)) ^ 2) ((m * (gN b).factorization 2 : ℕ) / 2 : ℝ)
                ((m * (gN b).factorization 2 : ℕ) / 2 -
                  (if Even ((gN b).factorization 2) then (1 : ℝ) else 3 / 2)) := by
              rw [hx_emb e]; exact embG_two_pow_jet hp2 (hσiB e) b hb0 (by omega) hb2
            have hk_pos : 1 ≤ (gN b).factorization 2 :=
              Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hb0).ne' hb2
            have hfac_bm : (gN (b ^ m)).factorization p.val = m * (gN b).factorization 2 := by
              rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
            have hdT : dTargetGEleven b c m n p = rB m * (m * (gN b).factorization 2 : ℕ) - d2Eleven c := by
              unfold dTargetGEleven
              rw [hfac_cn, hfac_bm]
              simp only [hp2, show (2 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
            rw [hdT]
            have hcnJ : JExact ((σ (y e)) ^ 2) 0 (-1) := by
              rw [hy_emb e]
              apply embG_two_unit_rough hp2 (hσiB e)
              rw [gN_pow]
              exact fun h => hc2 (Nat.prime_two.dvd_of_dvd_pow h)
            exact (localPN_D_two_b hp2 hσw (j := (gN b).factorization 2) (k := m * (gN b).factorization 2) em hk_pos rfl hbmJ hcnJ).mono (by simp [d2Eleven,hc2])
        exact ⟨dTargetGEleven b c m n p, dTargetGEleven b c m n p, hconj true, hconj false, by linarith⟩
      · have hc2 : 2 ∣ gN c := not_not.mp hc2
        have hb_nd := not_two_dvd_both hbc.symm hc2
        have hbmnd : ¬2 ∣ gN (b^m) := by
          rw [gN_pow]
          exact fun hd => hb_nd (Nat.prime_two.dvd_of_dvd_pow hd)
        have hk : 1 ≤ (gN c).factorization 2 :=
          Nat.Prime.factorization_pos_of_dvd Nat.prime_two (gN_pos_iff.mpr hc0).ne' hc2
        have hfac_cn : (gN (c ^ n)).factorization p.val = n * (gN c).factorization 2 := by
          rw [hp2, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
        have hfac_bm : (gN (b ^ m)).factorization p.val = 0 := by
          rw [hp2, Nat.factorization_eq_zero_of_not_dvd hbmnd]
        have hdT : dTargetGEleven b c m n p = rCEleven n * (n * (gN c).factorization 2 : ℕ) - d2Eleven c := by
          unfold dTargetGEleven
          rw [hfac_cn, hfac_bm]
          simp [hp2]
        have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetGEleven b c m n p) := by
          intro e
          simp only [A, B, map_add, map_sub]
          let D : ℝ := if Even ((gN c).factorization 2) then 1 else 3/2
          have hcnJ : JExact ((σ (y e)) ^ 2) ((n * (gN c).factorization 2 : ℕ) / 2 : ℝ)
              ((n * (gN c).factorization 2 : ℕ) / 2 - D) := by
            rw [hy_emb e]
            exact embG_two_pow_jet hp2 (hσiB e) c hc0 (m:=n) (by omega) hc2
          have hbmJ : JExact ((σ (x e)) ^ 2) 0 (-1) := by
            rw [hx_emb e]
            exact embG_two_unit_rough hp2 (hσiB e) hbmnd
          rw [hdT]
          have hprod : n * (gN c).factorization 2 = 11 ∨ 22 ≤ n * (gN c).factorization 2 := by
            rw [en]
            omega
          have hD1 : 1 ≤ D := by unfold D; split <;> norm_num
          have hDu : D ≤ 3/2 := by unfold D; split <;> norm_num
          simp only [rCEleven,d2Eleven,if_pos hc2]
          exact localPN_D_two_c11 hp2 hσw hprod hD1 hDu hbmJ hcnJ
        exact ⟨dTargetGEleven b c m n p, dTargetGEleven b c m n p, hconj true, hconj false, by linarith⟩
    ·
      have hconj : ∀ e : Bool, LocalPN p (σ w) (σ (A e)) (σ (B e)) (dTargetGEleven b c m n p) := by
        intro e
        simp only [A, B, map_add, map_sub]
        obtain ⟨ka, _, hkaJ⟩ := embG_three_jet hp3 (hσiB e) a ha0
        obtain ⟨kb, hkb_eq, hkbJ⟩ := embG_three_jet hp3 (hσiB e) b hb0
        obtain ⟨kc, hkc_eq, hkcJ⟩ := embG_three_jet hp3 (hσiB e) c hc0
        have ha3J := embG_pow_jet (m := l) hkaJ
        have hbmJ := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hbmJ hcnJ
        rw [← hx_emb e] at hbmJ
        rw [← hy_emb e] at hcnJ
        have hfac_cn : (gN (c ^ n)).factorization p.val = 2 * (n * kc) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkc_eq]; ring
        have hfac_bm : (gN (b ^ m)).factorization p.val = 2 * (m * kb) := by
          rw [hp3, gN_pow, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul, ← hkb_eq]; ring
        have hdT : dTargetGEleven b c m n p =
            2 * rCEleven n * (n * kc : ℕ) + 2 * rB m * (m * kb : ℕ) - d3 := by
          unfold dTargetGEleven
          rw [hfac_cn, hfac_bm]
          simp only [hp3, show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
          push_cast; ring
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · rw [hdT, hkc0, hkb0]
            have hle : 2 * rCEleven n * ((n * 0 : ℕ) : ℝ) + 2 * rB m * ((m * 0 : ℕ) : ℝ) - d3 ≤
                -9 / 110 := by norm_num [d3]
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit (by omega) hσw (by simpa [hkb0] using hbmJ)
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (l * ka : ℕ) (((l * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd (by omega) hσw (m := l * ka) (by nlinarith [show 1 ≤ ka by omega])
                (by simpa [hkc0] using hcnJ) hdiff
              simp only [hp3, ↓reduceIte] at h
              exact h.mono hle
          · have hloc := localPN_D_long_odd (by omega) hσw hm (k := m * kb) (by nlinarith [show 1 ≤ kb by omega])
              (by simp only [hkb0, ↓reduceIte] at hbmJ; exact hbmJ) (by simpa [hkc0] using hcnJ)
            refine hloc.mono ?_
            rw [hdT, hkc0]; simp only [mul_zero, Nat.cast_zero, zero_add]
            simp only [hp3, ↓reduceIte] <;> linarith
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          have hloc := localPN_D_short_oddEleven (by omega) hσw hn11 (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hbmJ) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          refine hloc.mono ?_
          rw [hdT, hkb0]; unfold rB; norm_num [hp3] <;> linarith
      exact ⟨dTargetGEleven b c m n p, dTargetGEleven b c m n p, hconj true, hconj false, by linarith⟩
    ·
      have hp2 : p.val ≠ 2 := by omega
      have hp3 : p.val ≠ 3 := by omega
      obtain ⟨ka1, ka2, _, hka1, hka2⟩ := odd_p_embG_jets hp2 hσi a ha0
      obtain ⟨kb1, kb2, hkb_sum, hkb1, hkb2⟩ := odd_p_embG_jets hp2 hσi b hb0
      obtain ⟨kc1, kc2, hkc_sum, hkc1, hkc2⟩ := odd_p_embG_jets hp2 hσi c hc0
      have hconj : ∀ (e : Bool) (ka kb kc : ℕ),
          JExact (embG (σ (iB e)) (hσiB e) a) ka (if ka = 0 then 0 else (ka : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) b) kb (if kb = 0 then 0 else (kb : ℝ) - 1) →
          JExact (embG (σ (iB e)) (hσiB e) c) kc (if kc = 0 then 0 else (kc : ℝ) - 1) →
          LocalPN p (σ w) (σ (A e)) (σ (B e)) (2 * rCEleven n * (n * kc : ℕ) + 2 * rB m * (m * kb : ℕ)) := by
        intro e ka kb kc hkaJ hkbJ hkcJ
        simp only [A, B, map_add, map_sub]
        have ha3J := embG_pow_jet (m := l) hkaJ
        have hbmJ := embG_pow_jet (m := m) hkbJ
        have hcnJ := embG_pow_jet (m := n) hkcJ
        rw [← map_pow] at ha3J hbmJ hcnJ
        rw [← hx_emb e] at hbmJ
        rw [← hy_emb e] at hcnJ
        by_cases hkc0 : kc = 0
        · by_cases hkb0 : kb = 0
          · simp only [hkc0, hkb0, mul_zero, Nat.cast_zero, add_zero]
            by_cases hka0 : ka = 0
            · have hdiff : VExact p.val ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) 0 := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
                simpa [hka0] using ha3J.val.neg
              have h := localPN_D_unit hp2 hσw (by simpa [hkb0] using hbmJ)
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
            · have hdiff : JExact ((σ (x e)) ^ 2 - (σ (y e)) ^ 2) (l * ka : ℕ) (((l * ka : ℕ) : ℝ) - 1) := by
                rw [hx_emb e, hy_emb e, ← map_sub,
                    show b ^ m - c ^ n = -(a ^ l) by linear_combination heqn, map_neg]
                simp only [hka0, ↓reduceIte] at ha3J; exact ha3J.neg
              have h := localPN_D_away_odd hp2 hσw (m := l * ka) (by nlinarith [show 1 ≤ ka by omega])
                (by simpa [hkc0] using hcnJ) hdiff
              simpa [hp3] using h
          · simp only [hkc0, mul_zero, Nat.cast_zero, zero_add]
            have h := localPN_D_long_odd hp2 hσw hm (k := m * kb) (by nlinarith [show 1 ≤ kb by omega])
              (by simp only [hkb0, ↓reduceIte] at hbmJ; exact hbmJ) (by simpa [hkc0] using hcnJ)
            simpa [hp3] using h
        · have hkb0 : kb = 0 := by
            by_contra hne
            exact coprime_not_both_pos (hσiB e) hbc hkbJ.val hkcJ.val
              ⟨by exact_mod_cast (show 0 < kb by omega), by exact_mod_cast (show 0 < kc by omega)⟩
          simp only [hkb0, mul_zero, Nat.cast_zero, add_zero]
          have hloc := localPN_D_short_oddEleven hp2 hσw hn11 (m := n * kc) (by nlinarith [show 1 ≤ kc by omega])
            (by simpa [hkb0] using hbmJ) (by simp only [hkc0, ↓reduceIte] at hcnJ; exact hcnJ)
          simpa only [hp3, ↓reduceIte, sub_zero] using hloc
      have hT := hconj true ka1 kb1 kc1 (by simpa [iB] using hka1)
        (by simpa [iB] using hkb1) (by simpa [iB] using hkc1)
      have hF := hconj false ka2 kb2 kc2 (by simpa [iB] using hka2)
        (by simpa [iB] using hkb2) (by simpa [iB] using hkc2)
      refine ⟨_, _, hT, hF, ?_⟩
      unfold dTargetGEleven
      simp only [hp2, hp3, ↓reduceIte, sub_zero]
      rw [gN_pow, gN_pow, Nat.factorization_pow, Nat.factorization_pow,
          Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
          ← hkc_sum, ← hkb_sum]
      push_cast; ring_nf; exact le_rfl
end G347D
end
