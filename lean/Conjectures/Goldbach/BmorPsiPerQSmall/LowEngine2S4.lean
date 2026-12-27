import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine2S3

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

universe u

theorem count_same_axisDeg_le_470 {sp : SYSpec} (hqp3 : 3 ≤ sp.qp) (hs38 : sp.shiftK ≤ 39)
    (hoff : sp.offset = (scaledLog cutoff).1 / 2 ^ sp.shiftK) (br rotOff D u : ℕ) :
    (primeBox.filter (fun p => p % 6 = br ∧ axisDeg sp.shiftK sp.offset p = D ∧ (p / 6 + rotOff) % sp.qp = u)).card ≤ 470 := by
  set S := primeBox.filter (fun p => p % 6 = br ∧ axisDeg sp.shiftK sp.offset p = D ∧ (p / 6 + rotOff) % sp.qp = u)
  by_cases hne : S.Nonempty
  · set pMin := S.min' hne
    set pMax := S.max' hne
    have hpMin_mem : pMin ∈ S := Finset.min'_mem S hne
    have hpMax_mem : pMax ∈ S := Finset.max'_mem S hne
    have hpMin_box : pMin ∈ primeBox := (Finset.mem_filter.mp hpMin_mem).1
    have hpMax_box : pMax ∈ primeBox := (Finset.mem_filter.mp hpMax_mem).1
    have hD_min : axisDeg sp.shiftK sp.offset pMin = D := (Finset.mem_filter.mp hpMin_mem).2.2.1
    have hD_max : axisDeg sp.shiftK sp.offset pMax = D := (Finset.mem_filter.mp hpMax_mem).2.2.1
    have hle_mm : pMin ≤ pMax := Finset.min'_le S pMax hpMax_mem
    obtain ⟨hlo_min, _, hpr_min⟩ := mem_primeBox.mp hpMin_box
    obtain ⟨hlo_max, hhi_max, hpr_max⟩ := mem_primeBox.mp hpMax_box
    have hb_min := (axisDeg_bounds hoff hpMin_box).1
    have hb_max := (axisDeg_bounds hoff hpMax_box).2
    rw [hD_min] at hb_min; rw [hD_max] at hb_max
    have hdiff_le : pMax - pMin ≤ 8340 := by
      have hpMin_pos : (0 : ℝ) < (pMin : ℝ) := by exact_mod_cast hpr_min.pos
      have hpMax_pos : (0 : ℝ) < (pMax : ℝ) := by exact_mod_cast hpr_max.pos
      have hlog_diff : (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) ≤
          (2 ^ 39 : ℝ) + (syAxisErr : ℝ) := by
        rw [Real.log_div hpMax_pos.ne' hpMin_pos.ne', mul_sub]
        have hsh : (2 ^ sp.shiftK : ℝ) ≤ (2 ^ 39 : ℝ) := by
          exact_mod_cast Nat.pow_le_pow_right (by decide) hs38
        have h1 : ((2 ^ sp.shiftK * (sp.offset + D + 1) + syAxisErr : ℕ) : ℝ) -
            ((2 ^ sp.shiftK * (sp.offset + D) : ℕ) : ℝ) = (2 ^ sp.shiftK : ℝ) + (syAxisErr : ℝ) := by
          push_cast; ring
        linarith only [hb_min, hb_max, h1, hsh]
      have hlog_lb : 1 - (pMin : ℝ) / (pMax : ℝ) ≤ Real.log ((pMax : ℝ) / (pMin : ℝ)) := by
        have h := Real.log_le_sub_one_of_pos (div_pos hpMin_pos hpMax_pos)
        rw [Real.log_div hpMin_pos.ne' hpMax_pos.ne'] at h
        rw [Real.log_div hpMax_pos.ne' hpMin_pos.ne']
        linarith only [h]
      have hmul_sub : (logScale : ℝ) * ((pMax : ℝ) - (pMin : ℝ)) ≤
          (pMax : ℝ) * ((2 ^ 39 : ℝ) + (syAxisErr : ℝ)) := by
        have h1 := mul_le_mul_of_nonneg_left hlog_lb (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
        have h2 := mul_le_mul_of_nonneg_left (h1.trans hlog_diff) hpMax_pos.le
        have h3 : (pMax : ℝ) * ((logScale : ℝ) * (1 - (pMin : ℝ) / (pMax : ℝ))) =
            (logScale : ℝ) * ((pMax : ℝ) - (pMin : ℝ)) := by
          field_simp [hpMax_pos.ne']
        rwa [h3] at h2
      have hpMax_R : (pMax : ℝ) ≤ (pairMax : ℝ) := by exact_mod_cast hhi_max
      have hnum : (pairMax : ℝ) * ((2 ^ 39 : ℝ) + (syAxisErr : ℝ)) ≤ (logScale : ℝ) * (8340 : ℝ) := by
        norm_num [pairMax, upper, lastBlock, knotStep, cutoff, syAxisErr, syRoundErr, logFudge, curvErr, logScale]
      have hR : (pMax : ℝ) - (pMin : ℝ) ≤ (8340 : ℝ) := by
        have h1 : (logScale : ℝ) * ((pMax : ℝ) - (pMin : ℝ)) ≤ (logScale : ℝ) * (8340 : ℝ) :=
          hmul_sub.trans ((mul_le_mul_of_nonneg_right hpMax_R (by positivity)).trans hnum)
        exact le_of_mul_le_mul_left h1 (by unfold logScale; positivity)
      have hR' : (pMax : ℝ) ≤ (pMin : ℝ) + (8340 : ℝ) := by linarith only [hR]
      have hN : pMax ≤ pMin + 8340 := by exact_mod_cast hR'
      omega
    have hdvd_diff : ∀ p ∈ S, sp.qp ∣ (p / 6 - pMin / 6) := by
      intro p hp
      have hge : pMin ≤ p := Finset.min'_le S p hp
      have hu1 : (p / 6 + rotOff) % sp.qp = u := (Finset.mem_filter.mp hp).2.2.2
      have hu0 : (pMin / 6 + rotOff) % sp.qp = u := (Finset.mem_filter.mp hpMin_mem).2.2.2
      have hq : pMin / 6 ≤ p / 6 := Nat.div_le_div_right hge
      have h1 : (p / 6 + rotOff) % sp.qp = (pMin / 6 + rotOff) % sp.qp := hu1.trans hu0.symm
      have h2 : (pMin / 6 + rotOff + (p / 6 - pMin / 6)) % sp.qp = (pMin / 6 + rotOff) % sp.qp := by
        rw [show pMin / 6 + rotOff + (p / 6 - pMin / 6) = p / 6 + rotOff by omega]; exact h1
      exact Nat.dvd_of_mod_eq_zero (by
        have hmodeq : (pMin / 6 + rotOff + (p / 6 - pMin / 6)) ≡ (pMin / 6 + rotOff + 0) [MOD sp.qp] := by
          change (pMin / 6 + rotOff + (p / 6 - pMin / 6)) % sp.qp = (pMin / 6 + rotOff + 0) % sp.qp
          simpa only [Nat.add_zero] using h2
        exact Nat.ModEq.add_left_cancel' (pMin / 6 + rotOff) hmodeq)
    have hcard_le : S.card ≤ (Finset.range 470).card := by
      refine Finset.card_le_card_of_injOn (fun p => (p / 6 - pMin / 6) / sp.qp) ?_ ?_
      · intro p hp
        have hle : p ≤ pMax := Finset.le_max' S p hp
        have hq_diff : p / 6 - pMin / 6 ≤ 1391 := by omega
        have hlt : (p / 6 - pMin / 6) / sp.qp < 470 :=
          (Nat.div_lt_iff_lt_mul (by omega : 0 < sp.qp)).mpr (by omega)
        exact Finset.mem_range.mpr hlt
      · intro p1 hp1 p2 hp2 heq
        obtain ⟨k1, hk1⟩ := hdvd_diff p1 hp1
        obtain ⟨k2, hk2⟩ := hdvd_diff p2 hp2
        have hk1' : (p1 / 6 - pMin / 6) / sp.qp = k1 := by
          rw [hk1, Nat.mul_div_cancel_left k1 (by omega)]
        have hk2' : (p2 / 6 - pMin / 6) / sp.qp = k2 := by
          rw [hk2, Nat.mul_div_cancel_left k2 (by omega)]
        have hk : k1 = k2 := hk1'.symm.trans (heq.trans hk2')
        have hge1 : pMin / 6 ≤ p1 / 6 := Nat.div_le_div_right (Finset.min'_le S p1 hp1)
        have hge2 : pMin / 6 ≤ p2 / 6 := Nat.div_le_div_right (Finset.min'_le S p2 hp2)
        have hdiff_eq : p1 / 6 - pMin / 6 = p2 / 6 - pMin / 6 := hk1.trans (by rw [hk, ← hk2])
        have hdiv_eq : p1 / 6 = p2 / 6 := by omega
        have hmod1 : p1 % 6 = br := (Finset.mem_filter.mp hp1).2.1
        have hmod2 : p2 % 6 = br := (Finset.mem_filter.mp hp2).2.1
        omega
    simpa only [Finset.card_range] using hcard_le
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; omega

theorem octave_deg_span {sp : SYSpec} (hs38 : sp.shiftK ≤ 39)
    (hoff : sp.offset = (scaledLog cutoff).1 / 2 ^ sp.shiftK)
    {pMin pMax maskLog : ℕ} (hpMin : 65536 ≤ pMin) (hpMax_u : pMax ≤ upper)
    (hlog : (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) + 2 * (2 ^ 39 : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) <
      (2 ^ (sp.shiftK + maskLog) : ℝ)) :
    ∀ p ∈ primeBox, pMin ≤ p → p ≤ pMax →
      axisDeg sp.shiftK sp.offset p <
        (((scaledLog pMin).1 - curvErr) / 2 ^ sp.shiftK - sp.offset - 1) + 2 ^ maskLog := by
  intro p hp hge hle
  set dLo := ((scaledLog pMin).1 - curvErr) / 2 ^ sp.shiftK - sp.offset - 1
  have hpMin_pos : 0 < pMin := by omega
  have hp_pos : 0 < p := by omega
  have hpMax_pos : 0 < pMax := by omega
  have hlog2_lo : (0.69314718 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 ≤ (0.69314719 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hcurv_le : curvErr + (scaledLog cutoff).1 + 2 ^ 39 ≤ (scaledLog pMin).1 := by
    have hlm : (16 : ℝ) * 0.69314718 ≤ Real.log (pMin : ℝ) := by
      have hpow : (2 : ℝ) ^ 16 ≤ (pMin : ℝ) := by exact_mod_cast (by omega : 2 ^ 16 ≤ pMin)
      have := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Nat.cast_ofNat] at this
      exact (mul_le_mul_of_nonneg_left hlog2_lo (by norm_num)).trans this
    have hlc : Real.log (cutoff : ℝ) ≤ (12 : ℝ) * 0.69314719 := by
      have hpow : (cutoff : ℝ) ≤ (2 : ℝ) ^ 12 := by exact_mod_cast (by decide : cutoff ≤ 2 ^ 12)
      have := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Nat.cast_ofNat] at this
      exact this.trans (mul_le_mul_of_nonneg_left hlog2_hi (by norm_num))
    have hsc := (scaledLogSound (by decide : 0 < cutoff)).1
    have hsm := (scaledLogSound hpMin_pos).2
    have hgap_m := scaledLog_gap ((hge.trans hle).trans hpMax_u)
    have hsc' : ((scaledLog cutoff).1 : ℝ) ≤ (logScale : ℝ) * ((12 : ℝ) * 0.69314719) :=
      hsc.trans (mul_le_mul_of_nonneg_left hlc (by positivity))
    have hsm' : (logScale : ℝ) * ((16 : ℝ) * 0.69314718) ≤ ((scaledLog pMin).1 : ℝ) + (syRoundErr : ℝ) := by
      have h1 : ((scaledLog pMin).2 : ℝ) ≤ ((scaledLog pMin).1 : ℝ) + (syRoundErr : ℝ) := by exact_mod_cast hgap_m
      exact (mul_le_mul_of_nonneg_left hlm (by positivity)).trans (hsm.trans h1)
    have hnum : (curvErr : ℝ) + (logScale : ℝ) * ((12 : ℝ) * 0.69314719) + (2 ^ 39 : ℝ) + (syRoundErr : ℝ) ≤
        (logScale : ℝ) * ((16 : ℝ) * 0.69314718) := by
      norm_num [curvErr, syRoundErr, logFudge, logScale]
    have hR : ((curvErr + (scaledLog cutoff).1 + 2 ^ 39 : ℕ) : ℝ) ≤ ((scaledLog pMin).1 : ℝ) := by
      push_cast; linarith only [hsc', hsm', hnum]
    exact_mod_cast hR
  have hge_off : sp.offset + 1 ≤ ((scaledLog pMin).1 - curvErr) / 2 ^ sp.shiftK := by
    have h1 : 2 ^ sp.shiftK ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) hs38
    have h2 : sp.offset * 2 ^ sp.shiftK ≤ (scaledLog cutoff).1 := by
      rw [hoff]; exact Nat.div_mul_le_self _ _
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos sp.shiftK)).mpr (by rw [Nat.add_mul, Nat.one_mul]; omega)
  have hdLo_lt : (scaledLog pMin).1 - curvErr < 2 ^ sp.shiftK * (sp.offset + dLo + 2) := by
    have h1 : ((scaledLog pMin).1 - curvErr) / 2 ^ sp.shiftK = sp.offset + dLo + 1 := by
      dsimp only [dLo]; omega
    have hdm := Nat.div_add_mod ((scaledLog pMin).1 - curvErr) (2 ^ sp.shiftK)
    have hlt := Nat.mod_lt ((scaledLog pMin).1 - curvErr) (Nat.two_pow_pos sp.shiftK)
    rw [h1] at hdm; rw [Nat.mul_add, Nat.mul_add] at *; omega
  have hbp := (axisDeg_bounds hoff hp).1
  have hlp_le : Real.log (p : ℝ) ≤ Real.log (pMin : ℝ) + Real.log ((pMax : ℝ) / (pMin : ℝ)) := by
    rw [Real.log_div (by exact_mod_cast hpMax_pos.ne') (by exact_mod_cast hpMin_pos.ne')]
    have := Real.log_le_log (by exact_mod_cast hp_pos : (0 : ℝ) < (p : ℝ)) (by exact_mod_cast hle : (p : ℝ) ≤ (pMax : ℝ))
    linarith only [this]
  have hsm := (scaledLogSound hpMin_pos).2
  have hgap_m : ((scaledLog pMin).2 : ℝ) ≤ ((scaledLog pMin).1 : ℝ) + (syRoundErr : ℝ) := by
    exact_mod_cast scaledLog_gap ((hge.trans hle).trans hpMax_u)
  have hsh38 : (2 ^ sp.shiftK : ℝ) ≤ (2 ^ 39 : ℝ) := by exact_mod_cast Nat.pow_le_pow_right (by decide) hs38
  have hR_lt : ((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset p) : ℕ) : ℝ) <
      ((2 ^ sp.shiftK * (sp.offset + (dLo + 2 ^ maskLog)) : ℕ) : ℝ) := by
    have h1 : ((scaledLog pMin).1 : ℝ) ≤ ((2 ^ sp.shiftK * (sp.offset + dLo + 2) : ℕ) : ℝ) + (curvErr : ℝ) := by
      have : (scaledLog pMin).1 ≤ 2 ^ sp.shiftK * (sp.offset + dLo + 2) + curvErr := by omega
      exact_mod_cast this
    have h2 : (logScale : ℝ) * Real.log (p : ℝ) ≤
        ((2 ^ sp.shiftK * (sp.offset + dLo + 2) : ℕ) : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) +
        (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) := by
      have hm := mul_le_mul_of_nonneg_left hlp_le (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
      rw [mul_add] at hm
      calc (logScale : ℝ) * Real.log (p : ℝ)
          ≤ (logScale : ℝ) * Real.log (pMin : ℝ) + (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) := hm
        _ ≤ ((scaledLog pMin).2 : ℝ) + (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) := add_le_add hsm le_rfl
        _ ≤ (((scaledLog pMin).1 : ℝ) + (syRoundErr : ℝ)) + (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) := add_le_add hgap_m le_rfl
        _ ≤ ((((2 ^ sp.shiftK * (sp.offset + dLo + 2) : ℕ) : ℝ) + (curvErr : ℝ)) + (syRoundErr : ℝ)) +
            (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) := add_le_add (add_le_add h1 le_rfl) le_rfl
    have h3 : ((2 ^ sp.shiftK * (sp.offset + dLo + 2) : ℕ) : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) +
        (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) <
        ((2 ^ sp.shiftK * (sp.offset + (dLo + 2 ^ maskLog)) : ℕ) : ℝ) := by
      have hpow_eq : (2 ^ (sp.shiftK + maskLog) : ℝ) = (2 ^ sp.shiftK : ℝ) * (2 ^ maskLog : ℝ) := by
        rw [pow_add]
      have hdiff : ((2 ^ sp.shiftK * (sp.offset + (dLo + 2 ^ maskLog)) : ℕ) : ℝ) -
          ((2 ^ sp.shiftK * (sp.offset + dLo + 2) : ℕ) : ℝ) =
          (2 ^ sp.shiftK : ℝ) * (2 ^ maskLog : ℝ) - 2 * (2 ^ sp.shiftK : ℝ) := by
        push_cast; ring
      rw [hpow_eq] at hlog; linarith only [hlog, hsh38, hdiff]
    exact hbp.trans_lt (h2.trans_lt h3)
  have hNat_lt : 2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset p) <
      2 ^ sp.shiftK * (sp.offset + (dLo + 2 ^ maskLog)) := by exact_mod_cast hR_lt
  have := Nat.lt_of_mul_lt_mul_left hNat_lt
  omega

theorem poly10_to_scattered {sp : SYSpec} {degBits maskLog dLo d0 aVal br' : ℕ}
    (hq0 : 0 < sp.q) (hq105 : sp.q ≤ 105) (hqp3 : 3 ≤ sp.qp)
    (hqp10 : 10 * sp.qp ≤ degBits) (hdLo : aVal = 0 ∨ dLo ≤ d0)
    (S : Finset ℕ) (hS_box : ∀ p ∈ S, p ∈ primeBox)
    (rotFn : ℕ → ℕ)
    (hRes : ∀ p ∈ S, (6 * ((p / 6 + rotFn p) % sp.qp) + br') % sp.q = p % sp.q)
    (hDeg : ∀ p ∈ S, axisDeg sp.shiftK sp.offset p < dLo + 2 ^ maskLog)
    (hCnt : ∀ d < dLo + 2 ^ maskLog, ∀ u < sp.qp,
      (S.filter (fun p => axisDeg sp.shiftK sp.offset p = d ∧ (p / 6 + rotFn p) % sp.qp = u)).card < 2 ^ 10)
    (hEq : aVal * 2 ^ (degBits * d0) = ∑ p ∈ S, polyTerm10 sp.qp degBits sp.shiftK sp.offset (rotFn p) p) :
    scatterBranchGo sp.q degBits sp.cBitTbl br' (repK maskLog 1023 degBits) aVal sp.qp 0 * 2 ^ (degBits * d0) =
      ∑ p ∈ S, polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl p := by
  by_cases ha0 : aVal = 0
  · subst ha0
    have hS_empty : S = ∅ := by
      by_contra hne
      obtain ⟨p0, hp0⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have hpos : 0 < polyTerm10 sp.qp degBits sp.shiftK sp.offset (rotFn p0) p0 := Nat.two_pow_pos _
      have hle : polyTerm10 sp.qp degBits sp.shiftK sp.offset (rotFn p0) p0 ≤
          ∑ p ∈ S, polyTerm10 sp.qp degBits sp.shiftK sp.offset (rotFn p) p :=
        Finset.single_le_sum (f := fun p => polyTerm10 sp.qp degBits sp.shiftK sp.offset (rotFn p) p)
          (fun _ _ => Nat.zero_le _) hp0
      rw [← hEq, Nat.zero_mul] at hle; omega
    subst hS_empty
    have h0 : scatterBranchGo sp.q degBits sp.cBitTbl br' (repK maskLog 1023 degBits) 0 sp.qp 0 = 0 := by
      have hgen : ∀ m acc, scatterBranchGo sp.q degBits sp.cBitTbl br' (repK maskLog 1023 degBits) 0 m acc = acc := by
        intro m; induction m with
        | zero => intro acc; rfl
        | succ m ih =>
          intro acc
          change Bool.rec (motive := fun _ => ℕ)
            (scatterBranchGo sp.q degBits sp.cBitTbl br' (repK maskLog 1023 degBits) 0 m acc)
            (scatterBranchGo sp.q degBits sp.cBitTbl br' (repK maskLog 1023 degBits) 0 m
              (Nat.add acc (Nat.shiftLeft (Nat.land (Nat.shiftRight 0 (Nat.mul 10 m)) (repK maskLog 1023 degBits))
                (cBitOf sp.cBitTbl ((6 * m + br') % sp.q)))))
            (Nat.beq (Nat.gcd ((6 * m + br') % sp.q) sp.q) 1) = acc
          by_cases h : Nat.beq (Nat.gcd ((6 * m + br') % sp.q) sp.q) 1 = true
          · rw [h]; dsimp only
            have hz : Nat.land (Nat.shiftRight 0 (Nat.mul 10 m)) (repK maskLog 1023 degBits) = 0 := by
              change (0 >>> (10 * m)) &&& _ = 0; simp
            rw [hz, show Nat.shiftLeft 0 (cBitOf sp.cBitTbl ((6 * m + br') % sp.q)) = 0 by
              change 0 <<< _ = 0; rw [Nat.shiftLeft_eq, Nat.zero_mul]]
            change scatterBranchGo sp.q degBits sp.cBitTbl br' (repK maskLog 1023 degBits) 0 m (acc + 0) = acc
            rw [Nat.add_zero]
            exact ih acc
          · rw [Bool.eq_false_iff.mpr h]; dsimp only; exact ih acc
      exact hgen sp.qp 0
    rw [h0, Nat.zero_mul, Finset.sum_empty]
  · have hdLo_le : dLo ≤ d0 := hdLo.resolve_left ha0
    set M := dLo + 2 ^ maskLog
    set B := 2 ^ degBits
    have hB_pos : 0 < B := Nat.two_pow_pos degBits
    let cnt : ℕ → ℕ → ℕ := fun d u =>
      (S.filter (fun p => axisDeg sp.shiftK sp.offset p = d ∧ (p / 6 + rotFn p) % sp.qp = u)).card
    let F : ℕ → ℕ := fun d => slotSum 10 sp.qp (fun u => cnt d u)
    have hF_lt : ∀ d < M, F d < B := fun d hd =>
      (slotSum_lt (hCnt d hd)).trans_le (Nat.pow_le_pow_right (by decide) hqp10)
    have hsum_bp : (∑ p ∈ S, polyTerm10 sp.qp degBits sp.shiftK sp.offset (rotFn p) p) = basePoly B M F := by
      have hmapsD : ∀ p ∈ S, axisDeg sp.shiftK sp.offset p ∈ Finset.range M :=
        fun p hp => Finset.mem_range.mpr (hDeg p hp)
      rw [← Finset.sum_fiberwise_of_maps_to hmapsD]
      unfold basePoly F slotSum
      apply Finset.sum_congr rfl; intro d _
      rw [Finset.sum_mul]
      have hmapsU : ∀ p ∈ S.filter (fun p => axisDeg sp.shiftK sp.offset p = d),
          (p / 6 + rotFn p) % sp.qp ∈ Finset.range sp.qp :=
        fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      rw [← Finset.sum_fiberwise_of_maps_to hmapsU]
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.filter_filter]
      have hconst : ∀ p ∈ S.filter (fun p => axisDeg sp.shiftK sp.offset p = d ∧ (p / 6 + rotFn p) % sp.qp = u),
          polyTerm10 sp.qp degBits sp.shiftK sp.offset (rotFn p) p = 2 ^ (10 * u) * B ^ d := by
        intro p hp; obtain ⟨hD, hU⟩ := (Finset.mem_filter.mp hp).2
        unfold polyTerm10; rw [hD, hU, pow_add, show B ^ d = 2 ^ (degBits * d) by dsimp only [B]; rw [← pow_mul], Nat.mul_comm]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      ring
    have hd0_le_M : d0 ≤ M := by
      by_contra! hgt
      have hlt : basePoly B M F < B ^ d0 :=
        (basePoly_lt hB_pos hF_lt).trans (Nat.pow_lt_pow_right (by
          have : 1 ≤ degBits := by omega
          exact (by decide : 1 < 2 ^ 1).trans_le (Nat.pow_le_pow_right (by decide) this)) hgt)
      have h1 : B ^ d0 ≤ aVal * 2 ^ (degBits * d0) := by
        rw [show 2 ^ (degBits * d0) = B ^ d0 by dsimp only [B]; rw [← pow_mul]]
        exact Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero ha0)
      rw [hEq, hsum_bp] at h1; omega
    have hsplit : M = d0 + (M - d0) := by omega
    have hmd := basePoly_mod_div (B := B) (n := d0) (m := M - d0) (f := F) hB_pos (fun d hd => hF_lt d (by omega))
    have hEq' : aVal * B ^ d0 = basePoly B (d0 + (M - d0)) F := by
      rw [← hsplit, ← hsum_bp, ← hEq]; dsimp only [B]; rw [← pow_mul]
    have hF_zero : ∀ d < d0, F d = 0 := by
      have hmod0 : basePoly B d0 F = 0 := by
        rw [← hmd.1, ← hEq', Nat.mul_mod_left]
      intro d hd
      by_contra hne
      have hpos : 0 < F d * B ^ d := Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.pow_pos hB_pos)
      have hle : F d * B ^ d ≤ basePoly B d0 F :=
        Finset.single_le_sum (f := fun i => F i * B ^ i) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hd)
      omega
    have hcnt_zero : ∀ d < d0, ∀ u < sp.qp, cnt d u = 0 := by
      intro d hd u hu
      have hFz := hF_zero d hd
      by_contra hne
      have hpos : 0 < cnt d u * 2 ^ (10 * u) := Nat.mul_pos (Nat.pos_of_ne_zero hne) (Nat.two_pow_pos _)
      have hle : cnt d u * 2 ^ (10 * u) ≤ F d :=
        Finset.single_le_sum (f := fun j => cnt d j * 2 ^ (10 * j)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hu)
      omega
    have haVal_eq : aVal = slotSum degBits (M - d0) (fun d' => slotSum 10 sp.qp (fun u => cnt (d0 + d') u)) := by
      have hdiv : aVal = basePoly B (M - d0) (fun d' => F (d0 + d')) := by
        rw [← hmd.2, ← hEq', Nat.mul_div_cancel _ (Nat.pow_pos hB_pos)]
      rw [hdiv, slotSum_eq_basePoly]
    have hN_le : M - d0 ≤ 2 ^ maskLog := by omega
    rw [haVal_eq, scatterBranchGo_eq hqp10 hN_le (fun d' hd' u hu => hCnt (d0 + d') (by omega) u hu) sp.qp (le_refl _) 0,
        Nat.zero_add, Finset.sum_mul]
    have hmapsD : ∀ p ∈ S, axisDeg sp.shiftK sp.offset p ∈ Finset.range M :=
      fun p hp => Finset.mem_range.mpr (hDeg p hp)
    conv_rhs => rw [← Finset.sum_fiberwise_of_maps_to hmapsD, hsplit, Finset.sum_range_add]
    have hfront_zero : ∑ d ∈ Finset.range d0,
        ∑ p ∈ S.filter (fun p => axisDeg sp.shiftK sp.offset p = d),
          polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl p = 0 := by
      apply Finset.sum_eq_zero; intro d hd
      have hfilt_empty : S.filter (fun p => axisDeg sp.shiftK sp.offset p = d) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        obtain ⟨hpS, hD⟩ := Finset.mem_filter.mp hp
        have hu : (p / 6 + rotFn p) % sp.qp < sp.qp := Nat.mod_lt _ (by omega)
        have hcz := hcnt_zero d (Finset.mem_range.mp hd) _ hu
        have hmem : p ∈ S.filter (fun q => axisDeg sp.shiftK sp.offset q = d ∧ (q / 6 + rotFn q) % sp.qp = (p / 6 + rotFn p) % sp.qp) :=
          Finset.mem_filter.mpr ⟨hpS, hD, rfl⟩
        have hpos : 0 < cnt d ((p / 6 + rotFn p) % sp.qp) := Finset.card_pos.mpr ⟨p, hmem⟩
        omega
      rw [hfilt_empty, Finset.sum_empty]
    rw [hfront_zero, Nat.zero_add]
    apply Finset.sum_congr rfl; intro d' hd'
    rw [Nat.mul_assoc, ← pow_add, ← Nat.mul_add, Nat.add_comm d' d0]
    have hmapsU : ∀ p ∈ S.filter (fun p => axisDeg sp.shiftK sp.offset p = d0 + d'),
        (p / 6 + rotFn p) % sp.qp ∈ Finset.range sp.qp :=
      fun p _ => Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    rw [← Finset.sum_fiberwise_of_maps_to hmapsU, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro u hu
    rw [Finset.filter_filter]
    by_cases hcop : ((6 * u + br') % sp.q).Coprime sp.q
    · rw [ite_eq_left hcop]
      have hconst : ∀ p ∈ S.filter (fun p => axisDeg sp.shiftK sp.offset p = d0 + d' ∧ (p / 6 + rotFn p) % sp.qp = u),
          polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl p =
          2 ^ (cBitOf sp.cBitTbl ((6 * u + br') % sp.q)) * 2 ^ (degBits * (d0 + d')) := by
        intro p hp; obtain ⟨hpS, hD, hU⟩ := Finset.mem_filter.mp hp
        have hres := hRes p hpS
        rw [hU] at hres
        unfold polyTerm; rw [hD, ← hres, pow_add, Nat.mul_comm]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
      ring
    · rw [ite_eq_right hcop, Nat.zero_mul]
      symm; apply Finset.sum_eq_zero; intro p hp
      obtain ⟨hpS, _, hU⟩ := Finset.mem_filter.mp hp
      have hres := hRes p hpS; rw [hU] at hres
      have hcp : (p % sp.q).Coprime sp.q := coprime_mod_left (primeBox_coprime105 (hS_box p hpS) hq0 hq105)
      rw [← hres] at hcp
      exact absurd hcp hcop

theorem v4_buildOctaveBothPre_sound (ht : LogTableOK) {sp : SYSpec} (hsp : sySpecOk sp = true)
    {spFn : ℕ → ℕ} {tileLog tileLen degBits stride strideMask lQ10 mask10 maskLog d base w1 w5 pMin pMax : ℕ}
    (htLen : tileLen = 2 ^ tileLog) (ht2048 : tileLen ≤ 2048)
    (hspFn : ∀ y < 2 ^ tileLen, spFn y = slotSum 10 tileLen (fun j => if y.testBit j then 1 else 0))
    (hdegBits : degBits = sySlotW * sp.K)
    (hStr : stride = 2 ^ sp.shiftK) (hMask : strideMask = 2 ^ sp.shiftK - 1)
    (hlQ : lQ10 = 2 ^ (10 * sp.qp) - 1) (hmask10 : mask10 = repK maskLog 1023 degBits)
    (hdiv : tileLen ∣ base) (hpMin : 65536 ≤ pMin) (hpMax_u : pMax ≤ upper)
    (hslope : 6 * (logScale / pMin) ≤ 2 ^ sp.shiftK)
    (hge1 : pMin ≤ 6 * base + 1) (hle5 : 6 * (base + 2 ^ (tileLog + d)) + 5 ≤ upper)
    (hw1_hi : ∀ j, 2 ^ (tileLog + d) ≤ j → w1.testBit j = false)
    (hw5_hi : ∀ j, 2 ^ (tileLog + d) ≤ j → w5.testBit j = false)
    (hw1_box : ∀ i < 2 ^ (tileLog + d), w1.testBit i = true → 6 * (base + i) + 1 ∈ primeBox)
    (hw5_box : ∀ i < 2 ^ (tileLog + d), w5.testBit i = true → 6 * (base + i) + 5 ∈ primeBox)
    (hpMax1 : ∀ i < 2 ^ (tileLog + d), w1.testBit i = true → 6 * (base + i) + 1 ≤ pMax)
    (hpMax5 : ∀ i < 2 ^ (tileLog + d), w5.testBit i = true → 6 * (base + i) + 5 ≤ pMax)
    (hAx1 : ∀ kOff < 2 ^ (tileLog + d), tileLen ∣ kOff → ∀ i < tileLen,
      let b := base + kOff; let p0 := 6 * b + 1; let anchor' := (scaledLog p0).1 - curvErr
      axisDeg sp.shiftK sp.offset (6 * (b + i) + 1) =
        (anchor' / 2 ^ sp.shiftK - sp.offset) + ((anchor' % 2 ^ sp.shiftK + (6 * (logScale / p0)) * i) / 2 ^ sp.shiftK))
    (hAx5 : ∀ kOff < 2 ^ (tileLog + d), tileLen ∣ kOff → ∀ i < tileLen,
      let b := base + kOff; let p0 := 6 * b + 5; let anchor' := (scaledLog p0).1 - curvErr
      axisDeg sp.shiftK sp.offset (6 * (b + i) + 5) =
        (anchor' / 2 ^ sp.shiftK - sp.offset) + ((anchor' % 2 ^ sp.shiftK + (6 * (logScale / p0)) * i) / 2 ^ sp.shiftK))
    (hlog : (logScale : ℝ) * Real.log ((pMax : ℝ) / (pMin : ℝ)) + 2 * (2 ^ 39 : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) <
      (2 ^ (sp.shiftK + maskLog) : ℝ))
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α)
    (hk : ∀ d' p',
      p' * 2 ^ (degBits * d') =
        (∑ i ∈ Finset.range (2 ^ (tileLog + d)), if w1.testBit i then polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl (6 * (base + i) + 1) else 0) +
        (∑ i ∈ Finset.range (2 ^ (tileLog + d)), if w5.testBit i then polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl (6 * (base + i) + 5) else 0) →
      P (k d' p')) :
    P (v4_buildOctaveBothPre spFn tileLog tileLen sp degBits stride strideMask lQ10 mask10 d base w1 w5 k) := by
  obtain ⟨hq0, hq105, -, -, -, -, -, -, -, -, hqp, hqp3, hqp10, hsh5, -, -, hs32, hs38, hoff, -, -, -, -, -, -, -, -, -⟩ := sySpecOk_props ht hsp
  have hqp10' : 10 * sp.qp ≤ degBits := hdegBits ▸ hqp10
  set dLo := ((scaledLog pMin).1 - curvErr) / 2 ^ sp.shiftK - sp.offset - 1
  have hspan := octave_deg_span hs38 hoff hpMin hpMax_u hlog
  set S1 := chunkSet w1 base 1 (2 ^ (tileLog + d))
  set S5 := chunkSet w5 base 5 (2 ^ (tileLog + d))
  have hS1_mem (p : ℕ) : p ∈ S1 ↔ ∃ i < 2 ^ (tileLog + d), w1.testBit i = true ∧ 6 * (base + i) + 1 = p := by
    simp only [S1, chunkSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]; tauto
  have hS5_mem (p : ℕ) : p ∈ S5 ↔ ∃ i < 2 ^ (tileLog + d), w5.testBit i = true ∧ 6 * (base + i) + 5 = p := by
    simp only [S5, chunkSet, Finset.mem_image, Finset.mem_filter, Finset.mem_range]; tauto
  have hS1_box : ∀ p ∈ S1, p ∈ primeBox := fun p hp => by
    obtain ⟨i, hi, hbit, rfl⟩ := (hS1_mem p).mp hp; exact hw1_box i hi hbit
  have hS5_box : ∀ p ∈ S5, p ∈ primeBox := fun p hp => by
    obtain ⟨i, hi, hbit, rfl⟩ := (hS5_mem p).mp hp; exact hw5_box i hi hbit
  have hS1_mod : ∀ p ∈ S1, p % 6 = 1 := fun p hp => by
    obtain ⟨i, _, _, rfl⟩ := (hS1_mem p).mp hp; omega
  have hS5_mod : ∀ p ∈ S5, p % 6 = 5 := fun p hp => by
    obtain ⟨i, _, _, rfl⟩ := (hS5_mem p).mp hp; omega
  have hS1_rng : ∀ p ∈ S1, pMin ≤ p ∧ p ≤ pMax := fun p hp => by
    obtain ⟨i, hi, hbit, rfl⟩ := (hS1_mem p).mp hp; exact ⟨by omega, hpMax1 i hi hbit⟩
  have hS5_rng : ∀ p ∈ S5, pMin ≤ p ∧ p ≤ pMax := fun p hp => by
    obtain ⟨i, hi, hbit, rfl⟩ := (hS5_mem p).mp hp; exact ⟨by omega, hpMax5 i hi hbit⟩
  have hsum1 (f : ℕ → ℕ) : (∑ i ∈ Finset.range (2 ^ (tileLog + d)), if w1.testBit i then f (6 * (base + i) + 1) else 0) =
      ∑ p ∈ S1, f p := by rw [← Finset.sum_filter, ← chunkSet_sum]
  have hsum5 (f : ℕ → ℕ) : (∑ i ∈ Finset.range (2 ^ (tileLog + d)), if w5.testBit i then f (6 * (base + i) + 5) else 0) =
      ∑ p ∈ S5, f p := by rw [← Finset.sum_filter, ← chunkSet_sum]
  have hq6 : sp.q ∣ 6 * sp.qp := hqp
  have hmod6q (x : ℕ) : (6 * (x % sp.qp)) % sp.q = (6 * x) % sp.q := by
    have hdiv := Nat.div_add_mod x sp.qp
    have heq : 6 * x = 6 * (x % sp.qp) + (6 * sp.qp) * (x / sp.qp) := by
      have h6 := congrArg (6 * ·) hdiv
      linarith
    obtain ⟨c, hc⟩ := hq6
    rw [heq, hc, show sp.q * c * (x / sp.qp) = (c * (x / sp.qp)) * sp.q by ring, Nat.add_mul_mod_self_right]
  have hge5 : pMin ≤ 6 * base + 5 := by omega
  have hle1 : 6 * (base + 2 ^ (tileLog + d)) + 1 ≤ upper := by omega
  unfold v4_buildOctaveBothPre
  by_cases hsh0 : sp.sh5 = 0
  · rw [show Nat.beq sp.sh5 0 = true from Nat.beq_eq.mpr hsh0]
    refine v4_buildHiPre_sound ht htLen ht2048 hqp3 hlQ hs32 hStr hMask (Or.inl rfl) hpMin hslope hspFn d base w1 hdiv hge1 hle1 hw1_hi hAx1 P _ fun d1 a1 hl1 ha1 => ?_
    simp only [forceNat_eq]
    have hs1 : scatterBranchGo sp.q degBits sp.cBitTbl 1 mask10 a1 sp.qp 0 * 2 ^ (degBits * d1) =
        ∑ p ∈ S1, polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl p := by
      have ha1' : a1 * 2 ^ (degBits * d1) = ∑ p ∈ S1, polyTerm10 sp.qp degBits sp.shiftK sp.offset 0 p :=
        ha1.trans (hsum1 _)
      rw [hmask10]
      refine poly10_to_scattered hq0 hq105 hqp3 hqp10' hl1 S1 hS1_box (fun _ => 0) ?_ ?_ ?_ ha1'
      · intro p hp
        have hm := hS1_mod p hp
        have hd : 6 * (p / 6) + 1 = p := by omega
        simp only [Nat.add_zero]
        rw [Nat.add_mod, hmod6q, ← Nat.add_mod, hd]
      · intro p hp; have hr := hS1_rng p hp; exact hspan p (hS1_box p hp) hr.1 hr.2
      · intro deg _ u _
        have hsub : (S1.filter (fun p => axisDeg sp.shiftK sp.offset p = deg ∧ (p / 6 + 0) % sp.qp = u)) ⊆
            primeBox.filter (fun p => p % 6 = 1 ∧ axisDeg sp.shiftK sp.offset p = deg ∧ (p / 6 + 0) % sp.qp = u) := by
          intro p hp; obtain ⟨hp1, hD, hU⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hS1_box p hp1, hS1_mod p hp1, hD, hU⟩
        exact ((Finset.card_le_card hsub).trans (count_same_axisDeg_le_470 hqp3 hs38 hoff 1 0 deg u)).trans_lt (by decide)
    refine v4_buildHiPre_sound ht htLen ht2048 hqp3 hlQ hs32 hStr hMask (Or.inr rfl) hpMin hslope hspFn d base w5 hdiv hge5 hle5 hw5_hi hAx5 P _ fun d5 a5 hl5 ha5 => ?_
    have hs5 : scatterBranchGo sp.q degBits sp.cBitTbl 5 mask10 a5 sp.qp 0 * 2 ^ (degBits * d5) =
        ∑ p ∈ S5, polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl p := by
      have ha5' : a5 * 2 ^ (degBits * d5) = ∑ p ∈ S5, polyTerm10 sp.qp degBits sp.shiftK sp.offset 0 p :=
        ha5.trans (hsum5 _)
      rw [hmask10]
      refine poly10_to_scattered hq0 hq105 hqp3 hqp10' hl5 S5 hS5_box (fun _ => 0) ?_ ?_ ?_ ha5'
      · intro p hp
        have hm := hS5_mod p hp
        have hd : 6 * (p / 6) + 5 = p := by omega
        simp only [Nat.add_zero]
        rw [Nat.add_mod, hmod6q, ← Nat.add_mod, hd]
      · intro p hp; have hr := hS5_rng p hp; exact hspan p (hS5_box p hp) hr.1 hr.2
      · intro deg _ u _
        have hsub : (S5.filter (fun p => axisDeg sp.shiftK sp.offset p = deg ∧ (p / 6 + 0) % sp.qp = u)) ⊆
            primeBox.filter (fun p => p % 6 = 5 ∧ axisDeg sp.shiftK sp.offset p = deg ∧ (p / 6 + 0) % sp.qp = u) := by
          intro p hp; obtain ⟨hp5, hD, hU⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hS5_box p hp5, hS5_mod p hp5, hD, hU⟩
        exact ((Finset.card_le_card hsub).trans (count_same_axisDeg_le_470 hqp3 hs38 hoff 5 0 deg u)).trans_lt (by decide)
    refine mergePolyB_sound P k fun dAll pAll hpAll => hk dAll pAll ?_
    rw [hpAll, hs1, hs5, hsum1, hsum5]
  · rw [show Nat.beq sp.sh5 0 = false from Bool.eq_false_iff.mpr fun h => hsh0 (Nat.eq_of_beq_eq_true h)]
    have hsh5_mod : (6 * sp.sh5 + 1) % sp.q = 5 % sp.q := hsh5.resolve_left hsh0
    refine v4_buildHiPre_sound ht htLen ht2048 hqp3 hlQ hs32 hStr hMask (Or.inl rfl) hpMin hslope hspFn d base w1 hdiv hge1 hle1 hw1_hi hAx1 P _ fun d1 a1 hl1 ha1 => ?_
    refine v4_buildHiPre_sound ht htLen ht2048 hqp3 hlQ hs32 hStr hMask (Or.inr rfl) hpMin hslope hspFn d base w5 hdiv hge5 hle5 hw5_hi hAx5 P _ fun d5 a5 hl5 ha5 => ?_
    refine mergePolyB_sound_lo hl1 hl5 P _ fun dM aM hlM haM => ?_
    simp only [forceNat_eq]
    have hdj : Disjoint S1 S5 := Finset.disjoint_left.mpr fun p hp1 hp5 => by
      have h1 := hS1_mod p hp1; have h5 := hS5_mod p hp5; omega
    let rotOf (p : ℕ) : ℕ := if p % 6 = 1 then 0 else sp.sh5
    have haM' : aM * 2 ^ (degBits * dM) = ∑ p ∈ S1 ∪ S5, polyTerm10 sp.qp degBits sp.shiftK sp.offset (rotOf p) p := by
      rw [haM, ha1, ha5, hsum1, hsum5, Finset.sum_union hdj]
      congr 1
      · apply Finset.sum_congr rfl; intro p hp; simp only [rotOf, ite_eq_left (hS1_mod p hp)]
      · apply Finset.sum_congr rfl; intro p hp
        have hne : p % 6 ≠ 1 := by have := hS5_mod p hp; omega
        simp only [rotOf, ite_eq_right hne]
    have hsM : scatterBranchGo sp.q degBits sp.cBitTbl 1 mask10 aM sp.qp 0 * 2 ^ (degBits * dM) =
        ∑ p ∈ S1 ∪ S5, polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl p := by
      rw [hmask10]
      refine poly10_to_scattered (br' := 1) hq0 hq105 hqp3 hqp10' hlM (S1 ∪ S5) ?_ rotOf ?_ ?_ ?_ haM'
      · intro p hp; rcases Finset.mem_union.mp hp with h | h; exact hS1_box p h; exact hS5_box p h
      · intro p hp; rcases Finset.mem_union.mp hp with h | h
        · have h1 := hS1_mod p h
          have hd : 6 * (p / 6) + 1 = p := by omega
          simp only [rotOf, ite_eq_left h1, Nat.add_zero]
          rw [Nat.add_mod, hmod6q, ← Nat.add_mod, hd]
        · have h5 := hS5_mod p h
          have hne : p % 6 ≠ 1 := by omega
          have hd : 6 * (p / 6) + 5 = p := by omega
          simp only [rotOf, ite_eq_right hne]
          rw [Nat.add_mod, hmod6q, ← Nat.add_mod, Nat.mul_add, Nat.add_assoc,
              Nat.add_mod (6 * (p / 6)), hsh5_mod, ← Nat.add_mod, hd]
      · intro p hp; rcases Finset.mem_union.mp hp with h | h
        · have hr := hS1_rng p h; exact hspan p (hS1_box p h) hr.1 hr.2
        · have hr := hS5_rng p h; exact hspan p (hS5_box p h) hr.1 hr.2
      · intro deg _ u _
        have hsub1 : ((S1 ∪ S5).filter (fun p => axisDeg sp.shiftK sp.offset p = deg ∧ (p / 6 + rotOf p) % sp.qp = u)) ⊆
            (primeBox.filter (fun p => p % 6 = 1 ∧ axisDeg sp.shiftK sp.offset p = deg ∧ (p / 6 + 0) % sp.qp = u)) ∪
            (primeBox.filter (fun p => p % 6 = 5 ∧ axisDeg sp.shiftK sp.offset p = deg ∧ (p / 6 + sp.sh5) % sp.qp = u)) := by
          intro p hp; obtain ⟨hpu, hD, hU⟩ := Finset.mem_filter.mp hp
          rcases Finset.mem_union.mp hpu with hp1 | hp5
          · have h1 := hS1_mod p hp1; simp only [rotOf, h1] at hU
            exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hS1_box p hp1, h1, hD, hU⟩)
          · have h5 := hS5_mod p hp5; have hne : p % 6 ≠ 1 := by omega
            simp only [rotOf, ite_eq_right hne] at hU
            exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hS5_box p hp5, h5, hD, hU⟩)
        have hc := (Finset.card_le_card hsub1).trans (Finset.card_union_le _ _)
        have hc1 := count_same_axisDeg_le_470 hqp3 hs38 hoff 1 0 deg u
        have hc5 := count_same_axisDeg_le_470 hqp3 hs38 hoff 5 sp.sh5 deg u
        omega
    exact hk dM _ (by rw [hsM, Finset.sum_union hdj, hsum1, hsum5])

theorem buildSY0to64k_sound (ht : LogTableOK) {sp : SYSpec} (hsp : sySpecOk sp = true)
    {degBits stride strideMask lQ10 maskOct w10 w50 : ℕ}
    (hdegBits : degBits = sySlotW * sp.K)
    (hStr : stride = 2 ^ sp.shiftK) (hMask : strideMask = 2 ^ sp.shiftK - 1)
    (hlQ : lQ10 = 2 ^ (10 * sp.qp) - 1) (hmaskOct : maskOct = repK (48 - sp.shiftK) 1023 degBits)
    (hw10_box : ∀ i < 262144, w10.testBit i = true → 6 * i + 1 ∈ primeBox)
    (hw50_box : ∀ i < 262144, w50.testBit i = true → 6 * i + 5 ∈ primeBox)
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → α)
    (hk : ∀ d0 p0,
      p0 * 2 ^ (degBits * d0) =
        (∑ i ∈ Finset.range 65536, if w10.testBit i then polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl (6 * i + 1) else 0) +
        (∑ i ∈ Finset.range 65536, if w50.testBit i then polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl (6 * i + 5) else 0) →
      P (k d0 p0)) :
    P (buildSY0to64k sp degBits stride strideMask lQ10 maskOct w10 w50 k) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hs32, hs38, -, -, -, -, -, -, -, -, -, -⟩ := sySpecOk_props ht hsp
  have hslice (w off len : ℕ) :
      (∀ j, len ≤ j → (Nat.land (Nat.shiftRight w off) (2 ^ len - 1)).testBit j = false) ∧
      (∀ j < len, (Nat.land (Nat.shiftRight w off) (2 ^ len - 1)).testBit j = w.testBit (off + j)) := by
    constructor
    · intro j hj; change ((w >>> off) &&& (2 ^ len - 1)).testBit j = false
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega), Bool.and_false]
    · intro j hj; change ((w >>> off) &&& (2 ^ len - 1)).testBit j = _
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true, Nat.testBit_shiftRight]
  have hbit_and (w len : ℕ) :
      (∀ j, len ≤ j → (Nat.land w (2 ^ len - 1)).testBit j = false) ∧
      (∀ j < len, (Nat.land w (2 ^ len - 1)).testBit j = w.testBit j) := by
    have hs0 : Nat.shiftRight w 0 = w := Nat.shiftRight_zero
    simpa only [hs0, Nat.zero_add] using hslice w 0 len
  have hlog_oct : ∀ {pMin : ℕ}, 0 < pMin →
      (logScale : ℝ) * Real.log (((2 * pMin : ℕ) : ℝ) / (pMin : ℝ)) + 2 * (2 ^ 39 : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) <
        (2 ^ (sp.shiftK + (48 - sp.shiftK)) : ℝ) := by
    intro pMin hpMin
    have hpMinR : (pMin : ℝ) ≠ 0 := by exact_mod_cast hpMin.ne'
    have hdiv2 : ((2 * pMin : ℕ) : ℝ) / (pMin : ℝ) = 2 := by push_cast; field_simp [hpMinR]
    rw [hdiv2, show sp.shiftK + (48 - sp.shiftK) = 48 by omega]
    have hlog2 : Real.log 2 < (0.69314719 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hnum : (logScale : ℝ) * (0.69314719 : ℝ) + 2 * (2 ^ 39 : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) < (2 ^ 48 : ℝ) := by
      norm_num [logScale, curvErr, syRoundErr, logFudge]
    have hm := mul_lt_mul_of_pos_left hlog2 (show (0 : ℝ) < (logScale : ℝ) by unfold logScale; positivity)
    exact (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hm le_rfl) le_rfl) le_rfl).trans hnum
  have hAx_band1 (hs34 : 34 ≤ sp.shiftK) (br : ℕ) (hbr : br = 1 ∨ br = 5) :
      ∀ kOff < 2 ^ (6 + 8), 64 ∣ kOff → ∀ i < 64,
        let b := 16384 + kOff; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
        axisDeg sp.shiftK sp.offset (6 * (b + i) + br) =
          (anchor' / 2 ^ sp.shiftK - sp.offset) + ((anchor' % 2 ^ sp.shiftK + (6 * (logScale / p0)) * i) / 2 ^ sp.shiftK) := by
    intro kOff hkOff hkd i hi; dsimp only; unfold axisDeg; dsimp only
    obtain ⟨m, rfl⟩ := hkd
    have hd6 : (6 * (16384 + 64 * m + i) + br) / 6 = 16384 + 64 * m + i := by rcases hbr with rfl | rfl <;> omega
    have hm6 : (6 * (16384 + 64 * m + i) + br) % 6 = br := by rcases hbr with rfl | rfl <;> omega
    rw [hd6, hm6,
        ite_eq_right (by omega : ¬(524288 ≤ 16384 + 64 * m + i)),
        ite_eq_right (by omega : ¬(262144 ≤ 16384 + 64 * m + i)),
        ite_eq_right (by omega : ¬(131072 ≤ 16384 + 64 * m + i)),
        ite_eq_right (by omega : ¬(65536  ≤ 16384 + 64 * m + i)),
        ite_eq_right (by omega : ¬(33 ≤ sp.shiftK ∧ 32768 ≤ 16384 + 64 * m + i)),
        ite_eq_left  (by omega : 34 ≤ sp.shiftK ∧ 16384 ≤ 16384 + 64 * m + i),
        show (16384 + 64 * m + i) / 64 * 64 = 16384 + 64 * m by omega, Nat.add_sub_cancel_left]
  have hAx_band2 (hs33 : 33 ≤ sp.shiftK) (br : ℕ) (hbr : br = 1 ∨ br = 5) :
      ∀ kOff < 2 ^ (7 + 8), 128 ∣ kOff → ∀ i < 128,
        let b := 32768 + kOff; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
        axisDeg sp.shiftK sp.offset (6 * (b + i) + br) =
          (anchor' / 2 ^ sp.shiftK - sp.offset) + ((anchor' % 2 ^ sp.shiftK + (6 * (logScale / p0)) * i) / 2 ^ sp.shiftK) := by
    intro kOff hkOff hkd i hi; dsimp only; unfold axisDeg; dsimp only
    obtain ⟨m, rfl⟩ := hkd
    have hd6 : (6 * (32768 + 128 * m + i) + br) / 6 = 32768 + 128 * m + i := by rcases hbr with rfl | rfl <;> omega
    have hm6 : (6 * (32768 + 128 * m + i) + br) % 6 = br := by rcases hbr with rfl | rfl <;> omega
    rw [hd6, hm6,
        ite_eq_right (by omega : ¬(524288 ≤ 32768 + 128 * m + i)),
        ite_eq_right (by omega : ¬(262144 ≤ 32768 + 128 * m + i)),
        ite_eq_right (by omega : ¬(131072 ≤ 32768 + 128 * m + i)),
        ite_eq_right (by omega : ¬(65536  ≤ 32768 + 128 * m + i)),
        ite_eq_left  (by omega : 33 ≤ sp.shiftK ∧ 32768 ≤ 32768 + 128 * m + i),
        show (32768 + 128 * m + i) / 128 * 128 = 32768 + 128 * m by omega, Nat.add_sub_cancel_left]
  unfold buildSY0to64k; dsimp only
  rw [two_pow_sub_one_eq 16384, two_pow_sub_one_eq 32768, two_pow_sub_one_eq 65536]
  let g (p : ℕ) := polyTerm sp.q degBits sp.shiftK sp.offset sp.cBitTbl p
  by_cases h32 : sp.shiftK = 32
  · rw [show Nat.beq sp.shiftK 32 = true from Nat.beq_eq.mpr h32]; dsimp only
    refine v4_buildPolySmall_sound ht hs32 hMask (Or.inl rfl) 8 0 _ (dvd_zero _) (by simp [h32])
      (hbit_and w10 65536).1 (fun i hi _ => by unfold upper lastBlock knotStep; omega) P _ fun d01 p01 hp01 => ?_
    refine v4_buildPolySmall_sound ht hs32 hMask (Or.inr rfl) 8 0 _ (dvd_zero _) (by simp [h32])
      (hbit_and w50 65536).1 (fun i hi _ => by unfold upper lastBlock knotStep; omega) P _ fun d05 p05 hp05 => ?_
    refine mergePolyB_sound P k fun d0 p0 hp0 => hk d0 p0 ?_
    rw [hp0, hp01, hp05]
    rw [show 2 ^ (8 + 8) = 65536 by decide]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun i hi => by rw [(hbit_and w10 65536).2 i (Finset.mem_range.mp hi), Nat.zero_add])
      (Finset.sum_congr rfl fun i hi => by rw [(hbit_and w50 65536).2 i (Finset.mem_range.mp hi), Nat.zero_add])
  · rw [show Nat.beq sp.shiftK 32 = false from Bool.eq_false_iff.mpr fun h => h32 (Nat.eq_of_beq_eq_true h)]; dsimp only
    have hs33 : 33 ≤ sp.shiftK := by omega
    have hslope196 : 6 * (logScale / 196608) ≤ 2 ^ sp.shiftK :=
      (by unfold logScale; decide : 6 * (logScale / 196608) ≤ 2 ^ 33).trans (Nat.pow_le_pow_right (by decide) hs33)
    by_cases h33 : sp.shiftK = 33
    · rw [show Nat.beq sp.shiftK 33 = true from Nat.beq_eq.mpr h33]; dsimp only
      refine v4_buildPolySmall_sound ht hs32 hMask (Or.inl rfl) 7 0 _ (dvd_zero _) (by simp [h33])
        (hbit_and w10 32768).1 (fun i hi _ => by unfold upper lastBlock knotStep; omega) P _ fun d01 p01 hp01 => ?_
      refine v4_buildPolySmall_sound ht hs32 hMask (Or.inr rfl) 7 0 _ (dvd_zero _) (by simp [h33])
        (hbit_and w50 32768).1 (fun i hi _ => by unfold upper lastBlock knotStep; omega) P _ fun d05 p05 hp05 => ?_
      refine mergePolyB_sound P _ fun d0 p0 hp0 => ?_
      refine v4_buildOctaveBothPre_sound ht hsp (tileLog := 7) (tileLen := 128) (d := 8) (pMin := 196608) (pMax := 2 * 196608) (maskLog := 48 - sp.shiftK)
        (by decide) (by decide) (fun _ h => v4_spread10_128_eq h) hdegBits hStr hMask hlQ hmaskOct
        (by decide) (by decide) (by unfold upper lastBlock knotStep; decide) hslope196
        (by decide) (by unfold upper lastBlock knotStep; decide)
        (hslice w10 32768 32768).1 (hslice w50 32768 32768).1
        (fun i hi hb => hw10_box (32768 + i) (by have := hi.trans_eq (by decide : 2 ^ (7 + 8) = 32768); omega) ((hslice w10 32768 32768).2 i (hi.trans_eq (by decide)) ▸ hb))
        (fun i hi hb => hw50_box (32768 + i) (by have := hi.trans_eq (by decide : 2 ^ (7 + 8) = 32768); omega) ((hslice w50 32768 32768).2 i (hi.trans_eq (by decide)) ▸ hb))
        (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (7 + 8) = 32768); omega)
        (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (7 + 8) = 32768); omega)
        (hAx_band2 hs33 1 (Or.inl rfl)) (hAx_band2 hs33 5 (Or.inr rfl)) (hlog_oct (by decide)) P _ fun d2 p2 hp2 => ?_
      refine mergePolyB_sound P k fun dAll pAll hpAll => hk dAll pAll ?_
      rw [hpAll, hp0, hp01, hp05, hp2]
      rw [show 2 ^ (8 + 7) = 32768 by decide]
      have hjoin (w br : ℕ) :
          (∑ i ∈ Finset.range 32768, if (Nat.land w (2 ^ 32768 - 1)).testBit i then g (6 * (0 + i) + br) else 0) +
          (∑ i ∈ Finset.range 32768, if (Nat.land (Nat.shiftRight w 32768) (2 ^ 32768 - 1)).testBit i then g (6 * (32768 + i) + br) else 0) =
          ∑ i ∈ Finset.range 65536, if w.testBit i then g (6 * i + br) else 0 := by
        rw [show (65536 : ℕ) = 32768 + 32768 by decide, Finset.sum_range_add]
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun i hi => by rw [(hbit_and w 32768).2 i (Finset.mem_range.mp hi), Nat.zero_add])
          (Finset.sum_congr rfl fun i hi => by rw [(hslice w 32768 32768).2 i (Finset.mem_range.mp hi)])
      have j1 := hjoin w10 1; have j5 := hjoin w50 5
      dsimp only [g] at j1 j5; linarith
    · rw [show Nat.beq sp.shiftK 33 = false from Bool.eq_false_iff.mpr fun h => h33 (Nat.eq_of_beq_eq_true h)]; dsimp only
      have hs34 : 34 ≤ sp.shiftK := by omega
      have hslope98 : 6 * (logScale / 98304) ≤ 2 ^ sp.shiftK :=
        (by unfold logScale; decide : 6 * (logScale / 98304) ≤ 2 ^ 34).trans (Nat.pow_le_pow_right (by decide) hs34)
      refine v4_buildPolySmall_sound ht hs32 hMask (Or.inl rfl) 6 0 _ (dvd_zero _) (by simp [h32, h33])
        (hbit_and w10 16384).1 (fun i hi _ => by unfold upper lastBlock knotStep; omega) P _ fun d01 p01 hp01 => ?_
      refine v4_buildPolySmall_sound ht hs32 hMask (Or.inr rfl) 6 0 _ (dvd_zero _) (by simp [h32, h33])
        (hbit_and w50 16384).1 (fun i hi _ => by unfold upper lastBlock knotStep; omega) P _ fun d05 p05 hp05 => ?_
      refine mergePolyB_sound P _ fun d0 p0 hp0 => ?_
      refine v4_buildOctaveBothPre_sound ht hsp (tileLog := 6) (tileLen := 64) (d := 8) (pMin := 98304) (pMax := 2 * 98304) (maskLog := 48 - sp.shiftK)
        (by decide) (by decide) (fun _ h => spread10_64_eq h) hdegBits hStr hMask hlQ hmaskOct
        (by decide) (by decide) (by unfold upper lastBlock knotStep; decide) hslope98
        (by decide) (by unfold upper lastBlock knotStep; decide)
        (hslice w10 16384 16384).1 (hslice w50 16384 16384).1
        (fun i hi hb => hw10_box (16384 + i) (by have := hi.trans_eq (by decide : 2 ^ (6 + 8) = 16384); omega) ((hslice w10 16384 16384).2 i (hi.trans_eq (by decide)) ▸ hb))
        (fun i hi hb => hw50_box (16384 + i) (by have := hi.trans_eq (by decide : 2 ^ (6 + 8) = 16384); omega) ((hslice w50 16384 16384).2 i (hi.trans_eq (by decide)) ▸ hb))
        (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (6 + 8) = 16384); omega)
        (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (6 + 8) = 16384); omega)
        (hAx_band1 hs34 1 (Or.inl rfl)) (hAx_band1 hs34 5 (Or.inr rfl)) (hlog_oct (by decide)) P _ fun d1 p1 hp1 => ?_
      refine v4_buildOctaveBothPre_sound ht hsp (tileLog := 7) (tileLen := 128) (d := 8) (pMin := 196608) (pMax := 2 * 196608) (maskLog := 48 - sp.shiftK)
        (by decide) (by decide) (fun _ h => v4_spread10_128_eq h) hdegBits hStr hMask hlQ hmaskOct
        (by decide) (by decide) (by unfold upper lastBlock knotStep; decide) hslope196
        (by decide) (by unfold upper lastBlock knotStep; decide)
        (hslice w10 32768 32768).1 (hslice w50 32768 32768).1
        (fun i hi hb => hw10_box (32768 + i) (by have := hi.trans_eq (by decide : 2 ^ (7 + 8) = 32768); omega) ((hslice w10 32768 32768).2 i (hi.trans_eq (by decide)) ▸ hb))
        (fun i hi hb => hw50_box (32768 + i) (by have := hi.trans_eq (by decide : 2 ^ (7 + 8) = 32768); omega) ((hslice w50 32768 32768).2 i (hi.trans_eq (by decide)) ▸ hb))
        (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (7 + 8) = 32768); omega)
        (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (7 + 8) = 32768); omega)
        (hAx_band2 hs33 1 (Or.inl rfl)) (hAx_band2 hs33 5 (Or.inr rfl)) (hlog_oct (by decide)) P _ fun d2 p2 hp2 => ?_
      refine mergePolyB_sound P _ fun da pa hpa => ?_
      refine mergePolyB_sound P k fun dAll pAll hpAll => hk dAll pAll ?_
      rw [hpAll, hpa, hp0, hp01, hp05, hp1, hp2]
      rw [show 2 ^ (8 + 6) = 16384 by decide, show 2 ^ (7 + 8) = 32768 by decide]
      have hjoin (w br : ℕ) :
          (∑ i ∈ Finset.range 16384, if (Nat.land w (2 ^ 16384 - 1)).testBit i then g (6 * (0 + i) + br) else 0) +
          (∑ i ∈ Finset.range 16384, if (Nat.land (Nat.shiftRight w 16384) (2 ^ 16384 - 1)).testBit i then g (6 * (16384 + i) + br) else 0) +
          (∑ i ∈ Finset.range 32768, if (Nat.land (Nat.shiftRight w 32768) (2 ^ 32768 - 1)).testBit i then g (6 * (32768 + i) + br) else 0) =
          ∑ i ∈ Finset.range 65536, if w.testBit i then g (6 * i + br) else 0 := by
        conv_rhs => rw [show (65536 : ℕ) = 32768 + 32768 by decide, Finset.sum_range_add]
        conv_rhs => lhs; rw [show (32768 : ℕ) = 16384 + 16384 by decide, Finset.sum_range_add]
        exact congrArg₂ (· + ·)
          (congrArg₂ (· + ·)
            (Finset.sum_congr rfl fun i hi => by rw [(hbit_and w 16384).2 i (Finset.mem_range.mp hi), Nat.zero_add])
            (Finset.sum_congr rfl fun i hi => by rw [(hslice w 16384 16384).2 i (Finset.mem_range.mp hi)]))
          (Finset.sum_congr rfl fun i hi => by rw [(hslice w 32768 32768).2 i (Finset.mem_range.mp hi)])
      have j1 := hjoin w10 1; have j5 := hjoin w50 5
      dsimp only [g] at j1 j5; linarith


theorem withSYPolySq_sub_sound (ht : LogTableOK)
    {sp : SYSpec} (hsp : sySpecOk sp = true)
    {w10 w11 w12 w50 w51 w52 w11' w12' w51' w52' : ℕ}
    (hsieve : checkSYSieve w10 w11 w12 w50 w51 w52 = true)
    (hw11' : w11' < 2 ^ 262144) (hw12' : w12' < 2 ^ 181074)
    (hw51' : w51' < 2 ^ 262144) (hw52' : w52' < 2 ^ 181073)
    (hb11 : ∀ i < 262144, w11'.testBit i = true → w11.testBit i = true)
    (hb12 : ∀ i < 262144, w12'.testBit i = true → w12.testBit i = true)
    (hb51 : ∀ i < 262144, w51'.testBit i = true → w51.testBit i = true)
    (hb52 : ∀ i < 262144, w52'.testBit i = true → w52.testBit i = true)
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → ℕ → ℕ → ℕ → α)
    (hk :
      let degBits := Nat.mul sySlotW sp.K
      let pw := syPw sp.shiftK sp.hiSh
      let modB := Nat.sub (Nat.shiftLeft 1 degBits) 1
      let modB2 := Nat.mul modB modB
      let g := fun p => polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p
      let poly :=
        ((∑ p ∈ chunkSet w10 0 1 262144, g p) + (∑ p ∈ chunkSet w11' 262144 1 262144, g p) +
          (∑ p ∈ chunkSet w12' 524288 1 262144, g p)) +
        ((∑ p ∈ chunkSet w50 0 5 262144, g p) + (∑ p ∈ chunkSet w51' 262144 5 262144, g p) +
          (∑ p ∈ chunkSet w52' 524288 5 262144, g p))
      P (k degBits pw modB modB2 (poly * poly))) :
    P (withSYPolySq sp w10 w11' w12' w50 w51' w52' k) := by
  unfold checkSYSieve at hsieve
  rw [markFour2Branch_eq] at hsieve
  have h01 : 0 + 262144 = 262144 := rfl
  have h02 : 0 + 262144 + 262144 = 524288 := rfl
  rw [h01, h02] at hsieve
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsieve
  obtain ⟨⟨⟨⟨⟨ew10, ew11⟩, ew12⟩, ew50⟩, ew51⟩, ew52⟩ := hsieve
  subst ew10 ew11 ew12 ew50 ew51 ew52
  obtain ⟨hq0, hq105, hphi, hphi0, hm0, hm1, hm2, hphiM, hKM, hK0,
    hqp, hqp3, hqp10, hsh5, hsd0, hsdDvd, hs32, hs38, hoff, hhi5, hhi7, hd27, hoffLim, -, hh64, hu64, hc1, hc2⟩ := sySpecOk_props ht hsp
  unfold withSYPolySq; dsimp only; simp only [forceNat_eq]
  obtain ⟨hw10, hw11, hw12, hw50, hw51, hw52, _, _, _, _, _, _⟩ := primeBox_six_chunks
  have hStr : Nat.shiftLeft 1 sp.shiftK = 2 ^ sp.shiftK := shiftLeft_one_eq sp.shiftK
  have hMask : Nat.sub (Nat.shiftLeft 1 sp.shiftK) 1 = 2 ^ sp.shiftK - 1 := two_pow_sub_one_eq sp.shiftK
  have hlQ : Nat.sub (Nat.shiftLeft 1 (Nat.mul 10 sp.qp)) 1 = 2 ^ (10 * sp.qp) - 1 := two_pow_sub_one_eq _
  have hm64k : Nat.sub (Nat.shiftLeft 1 65536) 1 = 2 ^ 65536 - 1 := two_pow_sub_one_eq 65536
  have hw_sh_lt {w : ℕ} (hw : w < 2 ^ 262144) : Nat.shiftLeft (Nat.shiftRight w 360) 360 < 2 ^ 262144 :=
    shiftRight_shiftLeft_lt hw
  have hslice (w off len : ℕ) :
      (∀ j, len ≤ j → (Nat.land (Nat.shiftRight w off) (2 ^ len - 1)).testBit j = false) ∧
      (∀ j < len, (Nat.land (Nat.shiftRight w off) (2 ^ len - 1)).testBit j = w.testBit (off + j)) := by
    constructor
    · intro j hj; change ((w >>> off) &&& (2 ^ len - 1)).testBit j = false
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_false (by omega), Bool.and_false]
    · intro j hj; change ((w >>> off) &&& (2 ^ len - 1)).testBit j = _
      rw [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true hj, Bool.and_true, Nat.testBit_shiftRight]
  have hbit_hi {w len : ℕ} (hlen : len ≤ 262144) (hw : w < 2 ^ len) :
      ∀ j, 262144 ≤ j → w.testBit j = false :=
    fun j hj => Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) (hlen.trans hj)))
  have hbit_shr {w : ℕ} (hw : w < 2 ^ 262144) :
      (∀ j, 131072 ≤ j → (Nat.shiftRight w 131072).testBit j = false) ∧
      (∀ j < 131072, (Nat.shiftRight w 131072).testBit j = w.testBit (131072 + j)) := by
    constructor
    · intro j hj; change (w >>> 131072).testBit j = false; rw [Nat.testBit_shiftRight]
      exact hbit_hi (le_refl _) hw (131072 + j)
        (Nat.le_trans (by decide : 262144 ≤ 131072 + 131072) (Nat.add_le_add_left hj 131072))
    · intro j _; change (w >>> 131072).testBit j = _; exact Nat.testBit_shiftRight w
  have hlog_oct : ∀ {pMin : ℕ}, 0 < pMin →
      (logScale : ℝ) * Real.log (((2 * pMin : ℕ) : ℝ) / (pMin : ℝ)) + 2 * (2 ^ 39 : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) <
        (2 ^ (sp.shiftK + (48 - sp.shiftK)) : ℝ) := by
    intro pMin hpMin
    have hpMinR : (pMin : ℝ) ≠ 0 := by exact_mod_cast hpMin.ne'
    have hdiv2 : ((2 * pMin : ℕ) : ℝ) / (pMin : ℝ) = 2 := by push_cast; field_simp [hpMinR]
    rw [hdiv2, show sp.shiftK + (48 - sp.shiftK) = 48 by omega]
    have hlog2 : Real.log 2 < (0.69314719 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hnum : (logScale : ℝ) * (0.69314719 : ℝ) + 2 * (2 ^ 39 : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) < (2 ^ 48 : ℝ) := by
      norm_num [logScale, curvErr, syRoundErr, logFudge]
    have hm := mul_lt_mul_of_pos_left hlog2 (show (0 : ℝ) < (logScale : ℝ) by unfold logScale; positivity)
    exact (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le (add_lt_add_of_lt_of_le hm le_rfl) le_rfl) le_rfl).trans hnum
  have hlog_hi : (logScale : ℝ) * Real.log ((pairMax : ℝ) / (3145728 : ℝ)) + 2 * (2 ^ 39 : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) <
      (2 ^ (sp.shiftK + (47 - sp.shiftK)) : ℝ) := by
    rw [show sp.shiftK + (47 - sp.shiftK) = 47 by omega]
    have hlog_le : Real.log ((pairMax : ℝ) / (3145728 : ℝ)) ≤ (pairMax : ℝ) / (3145728 : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (by unfold pairMax upper lastBlock knotStep cutoff; positivity)
    have hm := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ (logScale : ℝ))
    have hnum : (logScale : ℝ) * ((pairMax : ℝ) / (3145728 : ℝ) - 1) + 2 * (2 ^ 39 : ℝ) + (curvErr : ℝ) + (syRoundErr : ℝ) <
        (2 ^ 47 : ℝ) := by
      norm_num [pairMax, upper, lastBlock, knotStep, cutoff, logScale, curvErr, syRoundErr, logFudge]
    linarith only [hm, hnum]
  set w10_s := Nat.shiftLeft (Nat.shiftRight (extractSurv (rawMark 262144 0 1 seeds2160 0) 0 262144) 360) 360
  set w50_s := Nat.shiftLeft (Nat.shiftRight (extractSurv (rawMark 262144 0 5 seeds2160 0) 0 262144) 360) 360
  have hw10_lt : w10_s < 2 ^ 262144 := hw_sh_lt (extractSurv_lt _ _ _)
  have hw50_lt : w50_s < 2 ^ 262144 := hw_sh_lt (extractSurv_lt _ _ _)
  have hw10_box (i : ℕ) (hi : i < 262144) (hb : w10_s.testBit i = true) : 6 * i + 1 ∈ primeBox := by
    simpa only [Nat.zero_add] using (hw10 i hi).mp hb
  have hw50_box (i : ℕ) (hi : i < 262144) (hb : w50_s.testBit i = true) : 6 * i + 5 ∈ primeBox := by
    simpa only [Nat.zero_add] using (hw50 i hi).mp hb
  have hw11'_box (i : ℕ) (hi : i < 262144) (hb : w11'.testBit i = true) : 6 * (262144 + i) + 1 ∈ primeBox :=
    (hw11 i hi).mp (hb11 i hi hb)
  have hw51'_box (i : ℕ) (hi : i < 262144) (hb : w51'.testBit i = true) : 6 * (262144 + i) + 5 ∈ primeBox :=
    (hw51 i hi).mp (hb51 i hi hb)
  have hw12'_box (i : ℕ) (hi : i < 262144) (hb : w12'.testBit i = true) : 6 * (524288 + i) + 1 ∈ primeBox :=
    (hw12 i hi).mp (hb12 i hi hb)
  have hw52'_box (i : ℕ) (hi : i < 262144) (hb : w52'.testBit i = true) : 6 * (524288 + i) + 5 ∈ primeBox :=
    (hw52 i hi).mp (hb52 i hi hb)
  have hAx_band3 (br : ℕ) (hbr : br = 1 ∨ br = 5) :
      ∀ kOff < 2 ^ (8 + 8), 256 ∣ kOff → ∀ i < 256,
        let b := 65536 + kOff; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
        axisDeg sp.shiftK sp.offset (6 * (b + i) + br) =
          (anchor' / 2 ^ sp.shiftK - sp.offset) + ((anchor' % 2 ^ sp.shiftK + (6 * (logScale / p0)) * i) / 2 ^ sp.shiftK) := by
    intro kOff hkOff hkd i hi; dsimp only; unfold axisDeg; dsimp only
    obtain ⟨m, rfl⟩ := hkd
    have hd6 : (6 * (65536 + 256 * m + i) + br) / 6 = 65536 + 256 * m + i := by rcases hbr with rfl | rfl <;> omega
    have hm6 : (6 * (65536 + 256 * m + i) + br) % 6 = br := by rcases hbr with rfl | rfl <;> omega
    rw [hd6, hm6,
        ite_eq_right (by omega : ¬(524288 ≤ 65536 + 256 * m + i)),
        ite_eq_right (by omega : ¬(262144 ≤ 65536 + 256 * m + i)),
        ite_eq_right (by omega : ¬(131072 ≤ 65536 + 256 * m + i)),
        ite_eq_left  (by omega : 65536 ≤ 65536 + 256 * m + i),
        show (65536 + 256 * m + i) / 256 * 256 = 65536 + 256 * m by omega, Nat.add_sub_cancel_left]
  have hAx_band4 (br : ℕ) (hbr : br = 1 ∨ br = 5) :
      ∀ kOff < 2 ^ (9 + 8), 512 ∣ kOff → ∀ i < 512,
        let b := 131072 + kOff; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
        axisDeg sp.shiftK sp.offset (6 * (b + i) + br) =
          (anchor' / 2 ^ sp.shiftK - sp.offset) + ((anchor' % 2 ^ sp.shiftK + (6 * (logScale / p0)) * i) / 2 ^ sp.shiftK) := by
    intro kOff hkOff hkd i hi; dsimp only; unfold axisDeg; dsimp only
    obtain ⟨m, rfl⟩ := hkd
    have hd6 : (6 * (131072 + 512 * m + i) + br) / 6 = 131072 + 512 * m + i := by rcases hbr with rfl | rfl <;> omega
    have hm6 : (6 * (131072 + 512 * m + i) + br) % 6 = br := by rcases hbr with rfl | rfl <;> omega
    rw [hd6, hm6,
        ite_eq_right (by omega : ¬(524288 ≤ 131072 + 512 * m + i)),
        ite_eq_right (by omega : ¬(262144 ≤ 131072 + 512 * m + i)),
        ite_eq_left  (by omega : 131072 ≤ 131072 + 512 * m + i),
        show (131072 + 512 * m + i) / 512 * 512 = 131072 + 512 * m by omega, Nat.add_sub_cancel_left]
  have hAx_band5 (br : ℕ) (hbr : br = 1 ∨ br = 5) :
      ∀ kOff < 2 ^ (10 + 8), 1024 ∣ kOff → ∀ i < 1024,
        let b := 262144 + kOff; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
        axisDeg sp.shiftK sp.offset (6 * (b + i) + br) =
          (anchor' / 2 ^ sp.shiftK - sp.offset) + ((anchor' % 2 ^ sp.shiftK + (6 * (logScale / p0)) * i) / 2 ^ sp.shiftK) := by
    intro kOff hkOff hkd i hi; dsimp only; unfold axisDeg; dsimp only
    obtain ⟨m, rfl⟩ := hkd
    have hd6 : (6 * (262144 + 1024 * m + i) + br) / 6 = 262144 + 1024 * m + i := by rcases hbr with rfl | rfl <;> omega
    have hm6 : (6 * (262144 + 1024 * m + i) + br) % 6 = br := by rcases hbr with rfl | rfl <;> omega
    rw [hd6, hm6,
        ite_eq_right (by omega : ¬(524288 ≤ 262144 + 1024 * m + i)),
        ite_eq_left  (by omega : 262144 ≤ 262144 + 1024 * m + i),
        show (262144 + 1024 * m + i) / 1024 * 1024 = 262144 + 1024 * m by omega, Nat.add_sub_cancel_left]
  have hAx_band6 (br : ℕ) (hbr : br = 1 ∨ br = 5) :
      ∀ kOff < 2 ^ (11 + 7), 2048 ∣ kOff → ∀ i < 2048,
        let b := 524288 + kOff; let p0 := 6 * b + br; let anchor' := (scaledLog p0).1 - curvErr
        axisDeg sp.shiftK sp.offset (6 * (b + i) + br) =
          (anchor' / 2 ^ sp.shiftK - sp.offset) + ((anchor' % 2 ^ sp.shiftK + (6 * (logScale / p0)) * i) / 2 ^ sp.shiftK) := by
    intro kOff hkOff hkd i hi; dsimp only; unfold axisDeg; dsimp only
    obtain ⟨m, rfl⟩ := hkd
    have hd6 : (6 * (524288 + 2048 * m + i) + br) / 6 = 524288 + 2048 * m + i := by rcases hbr with rfl | rfl <;> omega
    have hm6 : (6 * (524288 + 2048 * m + i) + br) % 6 = br := by rcases hbr with rfl | rfl <;> omega
    rw [hd6, hm6,
        ite_eq_left (by omega : 524288 ≤ 524288 + 2048 * m + i),
        show (524288 + 2048 * m + i) / 2048 * 2048 = 524288 + 2048 * m by omega, Nat.add_sub_cancel_left]
  rw [hm64k]
  have hslope393 (pMin : ℕ) (h393 : 393216 ≤ pMin) : 6 * (logScale / pMin) ≤ 2 ^ sp.shiftK :=
    ((Nat.mul_le_mul_left 6 (Nat.div_le_div_left h393 (by decide))).trans
      (by unfold logScale; decide : 6 * (logScale / 393216) ≤ 2 ^ 32)).trans (Nat.pow_le_pow_right (by decide) hs32)
  refine buildSY0to64k_sound ht hsp rfl hStr hMask hlQ rfl hw10_box hw50_box P _ fun d012 p012 hp012 => ?_
  refine v4_buildOctaveBothPre_sound ht hsp (tileLog := 8) (tileLen := 256) (d := 8) (pMin := 393216) (pMax := 2 * 393216) (maskLog := 48 - sp.shiftK)
    (by decide) (by decide) (fun _ h => spread10_256_eq h) rfl hStr hMask hlQ rfl (by decide) (by decide) (by unfold upper lastBlock knotStep; decide) (hslope393 _ (by decide))
    (by decide) (by unfold upper lastBlock knotStep; decide)
    (hslice w10_s 65536 65536).1 (hslice w50_s 65536 65536).1
    (fun i hi hb => hw10_box (65536 + i) (by have := hi.trans_eq (by decide : 2 ^ (8 + 8) = 65536); omega) ((hslice w10_s 65536 65536).2 i (hi.trans_eq (by decide)) ▸ hb))
    (fun i hi hb => hw50_box (65536 + i) (by have := hi.trans_eq (by decide : 2 ^ (8 + 8) = 65536); omega) ((hslice w50_s 65536 65536).2 i (hi.trans_eq (by decide)) ▸ hb))
    (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (8 + 8) = 65536); omega)
    (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (8 + 8) = 65536); omega)
    (hAx_band3 1 (Or.inl rfl)) (hAx_band3 5 (Or.inr rfl)) (hlog_oct (by decide)) P _ fun d3 p3 hp3 => ?_
  refine v4_buildOctaveBothPre_sound ht hsp (tileLog := 9) (tileLen := 512) (d := 8) (pMin := 786432) (pMax := 2 * 786432) (maskLog := 48 - sp.shiftK)
    (by decide) (by decide) (fun _ h => v4_spread10_512_eq h) rfl hStr hMask hlQ rfl (by decide) (by decide) (by unfold upper lastBlock knotStep; decide) (hslope393 _ (by decide))
    (by decide) (by unfold upper lastBlock knotStep; decide)
    (hbit_shr hw10_lt).1 (hbit_shr hw50_lt).1
    (fun i hi hb => hw10_box (131072 + i) (by have := hi.trans_eq (by decide : 2 ^ (9 + 8) = 131072); omega) ((hbit_shr hw10_lt).2 i (hi.trans_eq (by decide)) ▸ hb))
    (fun i hi hb => hw50_box (131072 + i) (by have := hi.trans_eq (by decide : 2 ^ (9 + 8) = 131072); omega) ((hbit_shr hw50_lt).2 i (hi.trans_eq (by decide)) ▸ hb))
    (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (9 + 8) = 131072); omega)
    (fun i hi _ => by have := hi.trans_eq (by decide : 2 ^ (9 + 8) = 131072); omega)
    (hAx_band4 1 (Or.inl rfl)) (hAx_band4 5 (Or.inr rfl)) (hlog_oct (by decide)) P _ fun d4 p4 hp4 => ?_
  refine v4_buildOctaveBothPre_sound ht hsp (pMin := 1572864) (pMax := 2 * 1572864) (maskLog := 48 - sp.shiftK)
    (by decide) (by decide) (fun _ h => v4_spread10_1024_eq h) rfl hStr hMask hlQ rfl (by decide) (by decide) (by unfold upper lastBlock knotStep; decide) (hslope393 _ (by decide))
    (by decide) (by unfold upper lastBlock knotStep; decide)
    (hbit_hi (le_refl _) hw11') (hbit_hi (le_refl _) hw51')
    hw11'_box hw51'_box (fun i hi _ => by omega) (fun i hi _ => by omega)
    (hAx_band5 1 (Or.inl rfl)) (hAx_band5 5 (Or.inr rfl)) (hlog_oct (by decide)) P _ fun d5 p5 hp5 => ?_
  refine v4_buildOctaveBothPre_sound ht hsp (pMin := 3145728) (pMax := pairMax) (maskLog := 47 - sp.shiftK)
    (by decide) (by decide) (fun _ h => v4_spread10_2048_eq h) rfl hStr hMask hlQ rfl (by decide) (by decide) (by unfold pairMax upper lastBlock knotStep cutoff; decide) (hslope393 _ (by decide))
    (by decide) (by unfold upper lastBlock knotStep; decide)
    (hbit_hi (by decide) hw12') (hbit_hi (by decide) hw52')
    hw12'_box hw52'_box
    (fun i hi hb => (mem_primeBox.mp (hw12'_box i hi hb)).2.1)
    (fun i hi hb => (mem_primeBox.mp (hw52'_box i hi hb)).2.1)
    (hAx_band6 1 (Or.inl rfl)) (hAx_band6 5 (Or.inr rfl)) hlog_hi P _ fun d6 p6 hp6 => ?_
  refine mergePolyB_sound P _ fun dc pc hpc => ?_
  refine mergePolyB_sound P _ fun dd pd hpd => ?_
  refine mergePolyB_sound P _ fun de pe hpe => ?_
  refine mergePolyB_sound P _ fun dAll pAll hpAll => ?_
  have hpoly_eq : Nat.shiftLeft pAll (Nat.mul (Nat.mul sySlotW sp.K) dAll) =
      ((∑ p ∈ chunkSet w10_s 0 1 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) +
       (∑ p ∈ chunkSet w11' 262144 1 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) +
       (∑ p ∈ chunkSet w12' 524288 1 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p)) +
      ((∑ p ∈ chunkSet w50_s 0 5 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) +
       (∑ p ∈ chunkSet w51' 262144 5 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) +
       (∑ p ∈ chunkSet w52' 524288 5 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p)) := by
    simp only [nat_mul_eq] at hp012 hp3 hp4 hp5 hp6 hpc hpd hpe hpAll
    change pAll <<< (sySlotW * sp.K * dAll) = _
    rw [Nat.shiftLeft_eq, hpAll, hpd, hpc, hp012, hpe, hp3, hp4, hp5, hp6]
    let g (p : ℕ) := polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p
    have hsplit_262 (w : ℕ) (hw : w < 2 ^ 262144) (br : ℕ) :
        (∑ i ∈ Finset.range 65536, if w.testBit i then g (6 * i + br) else 0) +
        (∑ i ∈ Finset.range 65536, if (Nat.land (Nat.shiftRight w 65536) (2 ^ 65536 - 1)).testBit i then g (6 * (65536 + i) + br) else 0) +
        (∑ i ∈ Finset.range 131072, if (Nat.shiftRight w 131072).testBit i then g (6 * (131072 + i) + br) else 0) =
        ∑ p ∈ chunkSet w 0 br 262144, g p := by
      rw [chunkSet_sum, Finset.sum_filter]
      have s0 : (∑ i ∈ Finset.range 65536, if w.testBit i then g (6 * i + br) else 0) =
          ∑ i ∈ Finset.range 65536, if w.testBit i then g (6 * (0 + i) + br) else 0 :=
        Finset.sum_congr rfl fun i _ => by rw [Nat.zero_add]
      have s3 : (∑ i ∈ Finset.range 65536, if (Nat.land (Nat.shiftRight w 65536) (2 ^ 65536 - 1)).testBit i then g (6 * (65536 + i) + br) else 0) =
          ∑ i ∈ Finset.range 65536, if w.testBit (65536 + i) then g (6 * (0 + (65536 + i)) + br) else 0 :=
        Finset.sum_congr rfl fun i hi => by rw [(hslice w 65536 65536).2 i (Finset.mem_range.mp hi), Nat.zero_add]
      have s4 : (∑ i ∈ Finset.range 131072, if (Nat.shiftRight w 131072).testBit i then g (6 * (131072 + i) + br) else 0) =
          ∑ i ∈ Finset.range 131072, if w.testBit (131072 + i) then g (6 * (0 + (131072 + i)) + br) else 0 :=
        Finset.sum_congr rfl fun i hi => by rw [(hbit_shr hw).2 i (Finset.mem_range.mp hi), Nat.zero_add]
      rw [s0, s3, s4,
          ← Finset.sum_range_add (fun i => if w.testBit i then g (6 * (0 + i) + br) else 0) 65536 65536,
          show 65536 + 65536 = 131072 by decide,
          ← Finset.sum_range_add (fun i => if w.testBit i then g (6 * (0 + i) + br) else 0) 131072 131072]
    have hc10 := hsplit_262 w10_s hw10_lt 1
    have hc50 := hsplit_262 w50_s hw50_lt 5
    have hc11 : (∑ i ∈ Finset.range 262144, if w11'.testBit i then g (6 * (262144 + i) + 1) else 0) =
        ∑ p ∈ chunkSet w11' 262144 1 262144, g p := by rw [← Finset.sum_filter, ← chunkSet_sum]
    have hc51 : (∑ i ∈ Finset.range 262144, if w51'.testBit i then g (6 * (262144 + i) + 5) else 0) =
        ∑ p ∈ chunkSet w51' 262144 5 262144, g p := by rw [← Finset.sum_filter, ← chunkSet_sum]
    have hc12 : (∑ i ∈ Finset.range 262144, if w12'.testBit i then g (6 * (524288 + i) + 1) else 0) =
        ∑ p ∈ chunkSet w12' 524288 1 262144, g p := by rw [← Finset.sum_filter, ← chunkSet_sum]
    have hc52 : (∑ i ∈ Finset.range 262144, if w52'.testBit i then g (6 * (524288 + i) + 5) else 0) =
        ∑ p ∈ chunkSet w52' 524288 5 262144, g p := by rw [← Finset.sum_filter, ← chunkSet_sum]
    rw [← hc10, ← hc50, ← hc11, ← hc51, ← hc12, ← hc52]
    simp only [show 2 ^ (8 + 8) = 65536 by decide, show 2 ^ (9 + 8) = 131072 by decide,
               show 2 ^ (10 + 8) = 262144 by decide]
    ring
  rw [hpoly_eq, nat_mul_eq]
  exact hk

theorem withSYPolySq_full_sound (ht : LogTableOK)
    {sp : SYSpec} (hsp : sySpecOk sp = true)
    {w10 w11 w12 w50 w51 w52 : ℕ}
    (hsieve : checkSYSieve w10 w11 w12 w50 w51 w52 = true)
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → ℕ → ℕ → ℕ → α)
    (hk :
      let degBits := Nat.mul sySlotW sp.K
      let B := 2 ^ degBits
      let pw := syPw sp.shiftK sp.hiSh
      let modB := Nat.sub (Nat.shiftLeft 1 degBits) 1
      let modB2 := Nat.mul modB modB
      P (k degBits pw modB modB2 (basePoly B syDLim (sliceVal sp)))) :
    P (withSYPolySq sp w10 w11 w12 w50 w51 w52 k) := by
  have hsieve' := hsieve
  unfold checkSYSieve at hsieve'
  rw [markFour2Branch_eq] at hsieve'
  have h01 : 0 + 262144 = 262144 := rfl
  have h02 : 0 + 262144 + 262144 = 524288 := rfl
  rw [h01, h02] at hsieve'
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsieve'
  obtain ⟨⟨⟨⟨⟨ew10, ew11⟩, ew12⟩, ew50⟩, ew51⟩, ew52⟩ := hsieve'
  obtain ⟨_, _, _, _, _, _, hunion, hdj1, hdj2, hdj3, hdj4, hdj5⟩ := primeBox_six_chunks
  have hw11_lt : w11 < 2 ^ 262144 := ew11 ▸ extractSurv_lt _ _ _
  have hw12_lt : w12 < 2 ^ 181074 := ew12 ▸ extractSurv_lt _ _ _
  have hw51_lt : w51 < 2 ^ 262144 := ew51 ▸ extractSurv_lt _ _ _
  have hw52_lt : w52 < 2 ^ 181073 := ew52 ▸ extractSurv_lt _ _ _
  refine withSYPolySq_sub_sound ht hsp hsieve hw11_lt hw12_lt hw51_lt hw52_lt
    (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) (fun _ _ h => h) P k ?_
  dsimp only at hk ⊢
  have hsum :
      ((∑ p ∈ chunkSet w10 0 1 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) +
       (∑ p ∈ chunkSet w11 262144 1 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) +
       (∑ p ∈ chunkSet w12 524288 1 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p)) +
      ((∑ p ∈ chunkSet w50 0 5 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) +
       (∑ p ∈ chunkSet w51 262144 5 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) +
       (∑ p ∈ chunkSet w52 524288 5 262144, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p)) =
      ∑ p ∈ primeBox, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p := by
    subst ew10 ew11 ew12 ew50 ew51 ew52
    rw [hunion, Finset.sum_union hdj5, Finset.sum_union hdj2, Finset.sum_union hdj1,
        Finset.sum_union hdj4, Finset.sum_union hdj3]
  rw [hsum, show (∑ p ∈ primeBox, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) *
    (∑ p ∈ primeBox, polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p) =
    basePoly (2 ^ Nat.mul sySlotW sp.K) syDLim (sliceVal sp) from poly_sq_eq ht hsp]
  exact hk

theorem withSYPolySq_trunc160k_sound (ht : LogTableOK)
    {sp : SYSpec} (hsp : sySpecOk sp = true)
    (hsh32 : sp.shiftK = 32) (hoff32 : sp.offset = 503176)
    {w10 w11 w12 w50 w51 w52 : ℕ}
    (hsieve : checkSYSieve w10 w11 w12 w50 w51 w52 = true)
    {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → ℕ → ℕ → ℕ → α)
    (hk : ∀ sq : ℕ,
      let degBits := Nat.mul sySlotW sp.K
      let B := 2 ^ degBits
      let pw := syPw sp.shiftK sp.hiSh
      let modB := Nat.sub (Nat.shiftLeft 1 degBits) 1
      let modB2 := Nat.mul modB modB
      sq % B ^ 462631 = (basePoly B syDLim (sliceVal sp)) % B ^ 462631 →
      P (k degBits pw modB modB2 sq)) :
    P (withSYPolySq sp w10 (Nat.land w11 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0
        w50 (Nat.land w51 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0 k) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hoff, _, _, _, _, _, _, _, _, _⟩ := sySpecOk_props ht hsp
  have hsieve' := hsieve
  unfold checkSYSieve at hsieve'
  rw [markFour2Branch_eq] at hsieve'
  have h01 : 0 + 262144 = 262144 := rfl
  have h02 : 0 + 262144 + 262144 = 524288 := rfl
  rw [h01, h02] at hsieve'
  simp only [Bool.and_eq_true, Nat.beq_eq] at hsieve'
  obtain ⟨⟨⟨⟨⟨ew10, ew11⟩, ew12⟩, ew50⟩, ew51⟩, ew52⟩ := hsieve'
  obtain ⟨_, _, _, _, _, _, hunion, hdj1, hdj2, hdj3, hdj4, hdj5⟩ := primeBox_six_chunks
  set m160 := Nat.sub (Nat.shiftLeft 1 163840) 1
  have hm_lt (w n : ℕ) : Nat.land w (Nat.sub (Nat.shiftLeft 1 n) 1) < 2 ^ n := by
    rw [two_pow_sub_one_eq]; change w &&& (2 ^ n - 1) < 2 ^ n
    rw [Nat.and_two_pow_sub_one_eq_mod]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hm160_lt (w : ℕ) : Nat.land w m160 < 2 ^ 262144 :=
    (hm_lt w 163840).trans_le (Nat.pow_le_pow_right (Nat.zero_lt_succ 1) (Nat.le_of_ble_eq_true rfl))
  have hm160_sub (w i : ℕ) : (Nat.land w m160).testBit i = (w.testBit i && decide (i < 163840)) :=
    testBit_land_mask_eq w 163840 i
  refine withSYPolySq_sub_sound ht hsp hsieve (hm160_lt w11) (Nat.two_pow_pos _) (hm160_lt w51) (Nat.two_pow_pos _)
    (fun i _ hb => by rw [hm160_sub] at hb; exact (Bool.and_eq_true_iff.mp hb).1)
    (fun i _ hb => by rw [Nat.zero_testBit] at hb; cases hb)
    (fun i _ hb => by rw [hm160_sub] at hb; exact (Bool.and_eq_true_iff.mp hb).1)
    (fun i _ hb => by rw [Nat.zero_testBit] at hb; cases hb) P k ?_
  dsimp only
  apply hk
  set degBits := Nat.mul sySlotW sp.K
  set B := 2 ^ degBits
  let g (p : ℕ) := polyTerm sp.q (sySlotW * sp.K) sp.shiftK sp.offset sp.cBitTbl p
  have hkeep_eq :
      ((∑ p ∈ chunkSet w10 0 1 262144, g p) + (∑ p ∈ chunkSet (Nat.land w11 m160) 262144 1 262144, g p) +
       (∑ p ∈ chunkSet 0 524288 1 262144, g p)) +
      ((∑ p ∈ chunkSet w50 0 5 262144, g p) + (∑ p ∈ chunkSet (Nat.land w51 m160) 262144 5 262144, g p) +
       (∑ p ∈ chunkSet 0 524288 5 262144, g p)) =
      ∑ p ∈ primeBox.filter (fun p => p < 2555905), g p := by
    have h0_empty (base br : ℕ) : chunkSet 0 base br 262144 = ∅ := by
      ext p; simp [chunkSet]
    have h0_filt (w br : ℕ) : (chunkSet w 524288 br 262144).filter (fun p => p < 2555905) = ∅ := by
      ext p; simp only [chunkSet, Finset.mem_filter, Finset.mem_image, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨i, _, _, rfl⟩; omega
    have h00_filt (w : ℕ) (br : ℕ) (hbr : br ≤ 5) : (chunkSet w 0 br 262144).filter (fun p => p < 2555905) = chunkSet w 0 br 262144 := by
      ext p; simp only [chunkSet, Finset.mem_filter, Finset.mem_image, Finset.mem_range, and_iff_left_iff_imp]
      rintro ⟨i, ⟨hi, _⟩, rfl⟩; omega
    have h11_filt (w : ℕ) (br : ℕ) (hbr : br = 1 ∨ br = 5) :
        chunkSet (Nat.land w m160) 262144 br 262144 = (chunkSet w 262144 br 262144).filter (fun p => p < 2555905) := by
      ext p; simp only [chunkSet, Finset.mem_filter, Finset.mem_image, Finset.mem_range, hm160_sub, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, ⟨hi, hb, h160⟩, rfl⟩
        exact ⟨⟨i, ⟨hi, hb⟩, rfl⟩, by rcases hbr with rfl | rfl <;> omega⟩
      · rintro ⟨⟨i, ⟨hi, hb⟩, rfl⟩, hlt⟩
        exact ⟨i, ⟨hi, hb, by rcases hbr with rfl | rfl <;> omega⟩, rfl⟩
    have h0_to_filt (w br : ℕ) :
        chunkSet 0 524288 br 262144 = (chunkSet w 524288 br 262144).filter (fun p => p < 2555905) := by
      rw [h0_empty, h0_filt]
    rw [h0_to_filt w12 1, h0_to_filt w52 5, h11_filt w11 1 (Or.inl rfl), h11_filt w51 5 (Or.inr rfl),
        ← h00_filt w10 1 (by decide), ← h00_filt w50 5 (by decide)]
    subst ew10 ew11 ew12 ew50 ew51 ew52
    rw [hunion,
        Finset.filter_union, Finset.sum_union (hdj5.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Finset.filter_union, Finset.sum_union (hdj2.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Finset.filter_union, Finset.sum_union (hdj1.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Finset.filter_union, Finset.sum_union (hdj4.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)),
        Finset.filter_union, Finset.sum_union (hdj3.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [hkeep_eq]
  set Pkeep := ∑ p ∈ primeBox.filter (fun p => p < 2555905), g p
  set Pdrop := ∑ p ∈ primeBox.filter (fun p => ¬(p < 2555905)), g p
  have hfull_split : (∑ p ∈ primeBox, g p) = Pkeep + Pdrop :=
    (Finset.sum_filter_add_sum_filter_not primeBox (fun p => p < 2555905) g).symm
  have hdvd_drop : B ^ 462631 ∣ Pdrop := by
    apply Finset.dvd_sum; intro p hp
    obtain ⟨hpB, hpGe⟩ := Finset.mem_filter.mp hp
    have hge : 2555905 ≤ p := by omega
    have hb2 := (axisDeg_bounds hoff hpB).2
    have hlog_ge : Real.log (2555905 : ℝ) ≤ Real.log (p : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hge)
    have hs_lo := (scaledLogSound (by decide : 0 < 2555905)).1
    have hfl : fastLogLo 2555905 = (scaledLog 2555905).1 := fastLogLo_eq ht 2555905
    have hR : (fastLogLo 2555905 : ℝ) ≤
        ((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset p + 1) + syAxisErr : ℕ) : ℝ) := by
      rw [hfl]
      exact hs_lo.trans ((mul_le_mul_of_nonneg_left hlog_ge (by unfold logScale; positivity)).trans hb2)
    have hNat : fastLogLo 2555905 ≤ 2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset p + 1) + syAxisErr := by
      exact_mod_cast hR
    rw [hsh32, hoff32] at hNat
    have hnum : 2 ^ 32 * (503176 + 462631 + 1) + syAxisErr < fastLogLo 2555905 := by decide
    have hdeg_ge : 462631 ≤ axisDeg sp.shiftK sp.offset p := by rw [hsh32, hoff32]; omega
    dsimp only [g, B, degBits]; rw [nat_mul_eq]; unfold polyTerm
    rw [← pow_mul]
    exact Nat.pow_dvd_pow 2 ((Nat.mul_le_mul_left _ hdeg_ge).trans (Nat.le_add_right _ _))
  obtain ⟨Q, hQ⟩ := hdvd_drop
  have hsq_full : (∑ p ∈ primeBox, g p) * (∑ p ∈ primeBox, g p) = basePoly B syDLim (sliceVal sp) :=
    poly_sq_eq ht hsp
  rw [← hsq_full, hfull_split, hQ]
  have hsq_alg : (Pkeep + B ^ 462631 * Q) * (Pkeep + B ^ 462631 * Q) =
      Pkeep * Pkeep + (2 * Pkeep * Q + B ^ 462631 * Q * Q) * B ^ 462631 := by ring
  rw [hsq_alg, Nat.add_mul_mod_self_right]

def ModZoneSYValid (q sD kSup jBaseS bS0 sS1 bS1 sS2 jA jB : ℕ) : Prop :=
  ∀ a < q, a.Coprime q →
    ∀ jj, sD * jA ≤ jj → jj ≤ sD * jB → (jj - sD * jA) % kSup = 0 →
      |(∑ u ∈ largePairs (knotSub sD jj) q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 -
        mValSub sD jj / (q.totient : ℝ)| ≤
        (bud2P bS0 sS1 bS1 sS2 (jj / sD - jBaseS) : ℝ)

theorem modZoneSYValid_sub {q sD kSup jBaseS bS0 sS1 bS1 sS2 wA wB zA zB : ℕ}
    (h : ModZoneSYValid q sD kSup jBaseS bS0 sS1 bS1 sS2 wA wB)
    (hlo : sD * wA ≤ sD * zA) (hhi : sD * zB ≤ sD * wB)
    (hdiv : (sD * zA - sD * wA) % kSup = 0) :
    ModZoneSYValid q sD kSup jBaseS bS0 sS1 bS1 sS2 zA zB := by
  intro a ha hcop jj hjLo hjHi hjMod
  have hwMod : (jj - sD * wA) % kSup = 0 := by
    have : jj - sD * wA = (sD * zA - sD * wA) + (jj - sD * zA) := by omega
    rw [this, Nat.add_mod, hdiv, hjMod]; simp
  exact h a ha hcop jj (hlo.trans hjLo) (hjHi.trans hhi) hwMod

theorem checkSYWinOnSqF_of_sq_mod (ht : LogTableOK) (hcard : primeBox.card ≤ 330000)
    {sp : SYSpec} (hsp : sySpecOk sp = true) {w : SYWinSpec} {jA jB sq : ℕ}
    (hsD0 : 0 < w.sD) (hsDdvd : w.sD ∣ knotStep)
    (hks : 0 < w.kSup) (hdiv : (w.jjEnd - w.jjStart) % w.kSup = 0)
    (hjS : w.jjStart = w.sD * jA) (hjE : w.jjEnd = w.sD * jB)
    (hjSE : w.jjStart ≤ w.jjEnd) (hjEnd : w.jjEnd ≤ w.sD * knotCount)
    (hdLim : w.dStart + 2 ^ w.sliceDepth ≤ 2 ^ (24 - sp.hiSh))
    (hsq_mod :
      let degBits := Nat.mul sySlotW sp.K
      let B := 2 ^ degBits
      sq % B ^ (w.dStart + 2 ^ w.sliceDepth) = (basePoly B syDLim (sliceVal sp)) % B ^ (w.dStart + 2 ^ w.sliceDepth))
    (hok :
      let degBits := Nat.mul sySlotW sp.K
      let pw := syPw sp.shiftK sp.hiSh
      let modB := Nat.sub (Nat.shiftLeft 1 degBits) 1
      let modB2 := Nat.mul modB modB
      checkSYWinOnSqF sp degBits pw modB modB2 sq w = true) :
    ModZoneSYValid sp.q w.sD w.kSup w.jBaseS w.b0 w.s1 w.b1 w.s2 jA jB := by
  dsimp only at hsq_mod hok
  unfold checkSYWinOnSqF at hok; dsimp only at hok; simp only [forceNat_eq] at hok
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhi5, _, _, _, _, _, _, _, _⟩ := sySpecOk_props ht hsp
  set degBits := Nat.mul sySlotW sp.K
  set B := 2 ^ degBits
  have hpow512 : 2 ^ (24 - sp.hiSh) ≤ 524288 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 24 - sp.hiSh ≤ 19)).trans (by decide)
  have hdlim_sy : w.dStart + 2 ^ w.sliceDepth ≤ syDLim := (hdLim.trans hpow512).trans (by unfold syDLim; decide)
  have hsplit1 : syDLim = w.dStart + (syDLim - w.dStart) :=
    (Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) hdlim_sy)).symm
  have hsplit2 : syDLim - w.dStart = 2 ^ w.sliceDepth + (syDLim - w.dStart - 2 ^ w.sliceDepth) :=
    (Nat.add_sub_of_le (Nat.le_sub_of_add_le' hdlim_sy)).symm
  have hmd1 := basePoly_mod_div (B := B) (n := w.dStart) (m := syDLim - w.dStart)
    (f := sliceVal sp) (Nat.two_pow_pos _) (fun i _ => sliceVal_lt_B hcard sp _)
  have hmd2 := basePoly_mod_div (B := B) (n := 2 ^ w.sliceDepth) (m := syDLim - w.dStart - 2 ^ w.sliceDepth)
    (f := fun m => sliceVal sp (w.dStart + m)) (Nat.two_pow_pos _) (fun i _ => sliceVal_lt_B hcard sp _)
  have hB_front : 2 ^ (degBits * w.dStart) = B ^ w.dStart := by dsimp only [B]; rw [← pow_mul]
  have hB_tail : 2 ^ (degBits * 2 ^ w.sliceDepth) = B ^ (2 ^ w.sliceDepth) := by dsimp only [B]; rw [← pow_mul]
  have hB_tot : B ^ w.dStart * B ^ (2 ^ w.sliceDepth) = B ^ (w.dStart + 2 ^ w.sliceDepth) := (pow_add B _ _).symm
  have hfront_eq : Nat.land sq (Nat.sub (Nat.shiftLeft 1 (Nat.mul degBits w.dStart)) 1) = basePoly B w.dStart (sliceVal sp) := by
    rw [two_pow_sub_one_eq, nat_mul_eq]
    change sq &&& (2 ^ (degBits * w.dStart) - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod, hB_front,
        ← Nat.mod_mod_of_dvd sq (hB_tot ▸ dvd_mul_right (B ^ w.dStart) _),
        hsq_mod, Nat.mod_mod_of_dvd _ (hB_tot ▸ dvd_mul_right (B ^ w.dStart) _), hsplit1]
    exact hmd1.1
  have htail_eq : Nat.land (Nat.shiftRight sq (Nat.mul degBits w.dStart))
      (Nat.sub (Nat.shiftLeft 1 (Nat.mul degBits (Nat.shiftLeft 1 w.sliceDepth))) 1) =
      basePoly B (2 ^ w.sliceDepth) (fun m => sliceVal sp (w.dStart + m)) := by
    rw [shiftLeft_one_eq w.sliceDepth, two_pow_sub_one_eq, nat_mul_eq, nat_mul_eq]
    change (sq >>> (degBits * w.dStart)) &&& (2 ^ (degBits * 2 ^ w.sliceDepth) - 1) = _
    rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, hB_front, hB_tail]
    have hdiv_mod (x a b : ℕ) (ha : 0 < a) (hb : 0 < b) : (x / a) % b = (x % (a * b)) / a := by
      have hlt : (x % (a * b)) / a < b :=
        (Nat.div_lt_iff_lt_mul ha).mpr (by rw [Nat.mul_comm b a]; exact Nat.mod_lt x (Nat.mul_pos ha hb))
      conv_lhs => rw [← Nat.div_add_mod x (a * b), Nat.mul_assoc, Nat.mul_add_div ha]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    have hBp1 : 0 < B ^ w.dStart := Nat.pow_pos (Nat.two_pow_pos _)
    have hBp2 : 0 < B ^ (2 ^ w.sliceDepth) := Nat.pow_pos (Nat.two_pow_pos _)
    rw [hdiv_mod sq (B ^ w.dStart) (B ^ (2 ^ w.sliceDepth)) hBp1 hBp2,
        hB_tot, hsq_mod, ← hB_tot, ← hdiv_mod _ _ _ hBp1 hBp2,
        hsplit1, hmd1.2, hsplit2]
    exact hmd2.1
  have hmodB_eq : Nat.sub (Nat.shiftLeft 1 degBits) 1 = B - 1 := two_pow_sub_one_eq degBits
  have hmodB2_eq : Nat.mul (Nat.sub (Nat.shiftLeft 1 degBits) 1) (Nat.sub (Nat.shiftLeft 1 degBits) 1) = (B - 1) ^ 2 := by
    rw [hmodB_eq, nat_mul_eq, pow_two]
  have ⟨hcnt0, hdeg0⟩ := front_mod_sound_at ht hcard hsp ((Nat.le_add_right w.dStart (2 ^ w.sliceDepth)).trans hdLim)
  have hg0 : OnWinGrid w w.jjStart := ⟨le_rfl, hjSE.trans (Nat.le_add_right _ _), by simp⟩
  have hInv0 : SYWinCursorInv sp w w.dStart
      (Nat.mod (Nat.mod (Nat.land sq (Nat.sub (Nat.shiftLeft 1 (Nat.mul degBits w.dStart)) 1))
        (Nat.mul (Nat.sub (Nat.shiftLeft 1 degBits) 1) (Nat.sub (Nat.shiftLeft 1 degBits) 1))) (Nat.sub (Nat.shiftLeft 1 degBits) 1))
      (Nat.div (Nat.mod (Nat.land sq (Nat.sub (Nat.shiftLeft 1 (Nat.mul degBits w.dStart)) 1))
        (Nat.mul (Nat.sub (Nat.shiftLeft 1 degBits) 1) (Nat.sub (Nat.shiftLeft 1 degBits) 1))) (Nat.sub (Nat.shiftLeft 1 degBits) 1))
      w.jjStart (syLoCutFast sp.shiftK (Nat.add (Nat.mul 2 sp.offset) 2) (Nat.add firstKnot (Nat.mul (Nat.div knotStep w.sD) w.jjStart)))
      w.jjStart (syHiCutFast sp.shiftK (Nat.mul 2 sp.offset) (Nat.add firstKnot (Nat.mul (Nat.div knotStep w.sD) w.jjStart))) := by
    refine ⟨?_, ?_, hg0, hg0,
      fun _ => by rw [syLoCutFast_eq, knotSub_raw_eq],
      fun _ => by rw [syHiCutFast_eq, knotSub_raw_eq],
      fun jj hgj hlt => by have := hgj.1; omega, fun jj hgj hlt => by have := hgj.1; omega⟩
    · rw [hfront_eq, hmodB2_eq, hmodB_eq]; exact hcnt0
    · rw [hfront_eq, hmodB2_eq, hmodB_eq]; exact hdeg0
  refine tailScanWinF_sound ht hcard hsp hsD0 hsDdvd hks hdiv hjEnd w.sliceDepth w.dStart _ _ _ w.jjStart _ w.jjStart _
    hdLim htail_eq hInv0 (fun b => b = true → ModZoneSYValid sp.q w.sD w.kSup w.jBaseS w.b0 w.s1 w.b1 w.s2 jA jB) _
    (fun _ _ jLo _ jHi _ ok hts htrue => ?_) hok
  simp only [Bool.and_eq_true, Nat.beq_eq, nat_add_eq] at htrue
  obtain ⟨⟨hok', hjLo_eq⟩, hjHi_eq⟩ := htrue
  obtain ⟨_, _, hLo_all, hHi_all, _⟩ := hts hok'
  intro a ha hcop jj hjLo hjHi hjMod
  have hgj : OnWinGrid w jj := ⟨hjS ▸ hjLo, (hjE ▸ hjHi).trans (Nat.le_add_right _ _), hjS ▸ hjMod⟩
  have hltLo : jj < jLo := by rw [hjLo_eq, hjE]; omega
  have hltHi : jj < jHi := by rw [hjHi_eq, hjE]; omega
  exact abs_le.mpr ⟨by linarith only [hLo_all jj hgj hltLo a ha hcop], by linarith only [hHi_all jj hgj hltHi a ha hcop]⟩

theorem checkSYMultiF_sound (ht : LogTableOK) (hcard : primeBox.card ≤ 330000)
    {w10 w11 w12 w50 w51 w52 : ℕ} (hsieve : checkSYSieve w10 w11 w12 w50 w51 w52 = true)
    {sp : SYSpec} (hsp : sySpecOk sp = true)
    {wins : List SYWinSpec} (hok : checkSYMultiF sp w10 w11 w12 w50 w51 w52 wins = true)
    {w : SYWinSpec} (hw : w ∈ wins) {jA jB : ℕ}
    (hsD0 : 0 < w.sD) (hsDdvd : w.sD ∣ knotStep)
    (hks : 0 < w.kSup) (hdiv : (w.jjEnd - w.jjStart) % w.kSup = 0)
    (hjS : w.jjStart = w.sD * jA) (hjE : w.jjEnd = w.sD * jB)
    (hjSE : w.jjStart ≤ w.jjEnd) (hjEnd : w.jjEnd ≤ w.sD * knotCount)
    (hdLim : w.dStart + 2 ^ w.sliceDepth ≤ 2 ^ (24 - sp.hiSh)) :
    ModZoneSYValid sp.q w.sD w.kSup w.jBaseS w.b0 w.s1 w.b1 w.s2 jA jB := by
  unfold checkSYMultiF at hok
  refine withSYPolySq_full_sound ht hsp hsieve
    (fun b => b = true → ModZoneSYValid sp.q w.sD w.kSup w.jBaseS w.b0 w.s1 w.b1 w.s2 jA jB) _
    (fun hwins => ?_) hok
  exact checkSYWinOnSqF_of_sq_mod ht hcard hsp hsD0 hsDdvd hks hdiv hjS hjE hjSE hjEnd hdLim rfl
    (List.all_eq_true.mp hwins w hw)

theorem checkSYMultiF_trunc160k_sound (ht : LogTableOK) (hcard : primeBox.card ≤ 330000)
    {w10 w11 w12 w50 w51 w52 : ℕ} (hsieve : checkSYSieve w10 w11 w12 w50 w51 w52 = true)
    {sp : SYSpec} (hsp : sySpecOk sp = true)
    (hsh32 : sp.shiftK = 32) (hoff32 : sp.offset = 503176)
    {wins : List SYWinSpec}
    (hok : checkSYMultiF sp w10 (Nat.land w11 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0
      w50 (Nat.land w51 (Nat.sub (Nat.shiftLeft 1 163840) 1)) 0 wins = true)
    {w : SYWinSpec} (hw : w ∈ wins) {jA jB : ℕ}
    (hsD0 : 0 < w.sD) (hsDdvd : w.sD ∣ knotStep)
    (hks : 0 < w.kSup) (hdiv : (w.jjEnd - w.jjStart) % w.kSup = 0)
    (hjS : w.jjStart = w.sD * jA) (hjE : w.jjEnd = w.sD * jB)
    (hjSE : w.jjStart ≤ w.jjEnd) (hjEnd : w.jjEnd ≤ w.sD * knotCount)
    (hdCut : w.dStart + 2 ^ w.sliceDepth ≤ 462631)
    (hdLim : w.dStart + 2 ^ w.sliceDepth ≤ 2 ^ (24 - sp.hiSh)) :
    ModZoneSYValid sp.q w.sD w.kSup w.jBaseS w.b0 w.s1 w.b1 w.s2 jA jB := by
  unfold checkSYMultiF at hok
  refine withSYPolySq_trunc160k_sound ht hsp hsh32 hoff32 hsieve
    (fun b => b = true → ModZoneSYValid sp.q w.sD w.kSup w.jBaseS w.b0 w.s1 w.b1 w.s2 jA jB) _
    (fun sq hsq_mod hwins => ?_) hok
  have hdvd : (2 ^ Nat.mul sySlotW sp.K) ^ (w.dStart + 2 ^ w.sliceDepth) ∣ (2 ^ Nat.mul sySlotW sp.K) ^ 462631 :=
    Nat.pow_dvd_pow _ hdCut
  have hmod_sub : sq % (2 ^ Nat.mul sySlotW sp.K) ^ (w.dStart + 2 ^ w.sliceDepth) =
      (basePoly (2 ^ Nat.mul sySlotW sp.K) syDLim (sliceVal sp)) % (2 ^ Nat.mul sySlotW sp.K) ^ (w.dStart + 2 ^ w.sliceDepth) := by
    rw [← Nat.mod_mod_of_dvd sq hdvd, hsq_mod, Nat.mod_mod_of_dvd _ hdvd]
  exact checkSYWinOnSqF_of_sq_mod ht hcard hsp hsD0 hsDdvd hks hdiv hjS hjE hjSE hjEnd hdLim hmod_sub
    (List.all_eq_true.mp hwins w hw)

theorem bud4At_le_zones (b4 : SYBud4) (j : ℕ) :
    (j ≤ 3362 → bud4At b4 j ≤ bud2P b4.b00 b4.s01 b4.b01 b4.s02 (j - 0)) ∧
    (3362 ≤ j → j ≤ 9122 → bud4At b4 j ≤ bud2P b4.b10 b4.s11 b4.b11 b4.s12 (j - 3362)) ∧
    (9122 ≤ j → j ≤ 12578 → bud4At b4 j ≤ bud2P b4.b20 b4.s21 b4.b21 b4.s22 (j - 9122)) ∧
    (12578 ≤ j → bud4At b4 j ≤ bud2P b4.b30 b4.s31 b4.b31 b4.s32 (j - 12578)) := by
  unfold bud4At
  simp only [bud2PF_eq, minFast_eq, nat_sub_eq]
  refine ⟨fun h1 => ?_, fun h1 h2 => ?_, fun h1 h2 => ?_, fun h1 => ?_⟩
  · rw [Nat.ble_eq.mpr h1]; dsimp only
    by_cases he : j = 3362
    · subst he; rw [show Nat.beq 3362 3362 = true by decide]; dsimp only; unfold Nat.min; exact Nat.min_le_left _ _
    · rw [show Nat.beq j 3362 = false from Bool.eq_false_iff.mpr fun h => he (Nat.beq_eq.mp h)]; dsimp only; simp
  · by_cases he0 : j = 3362
    · subst he0; rw [show Nat.ble 3362 3362 = true by decide, show Nat.beq 3362 3362 = true by decide]; dsimp only; unfold Nat.min; exact Nat.min_le_right _ _
    · have hnb0 : Nat.ble j 3362 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
      rw [hnb0, Nat.ble_eq.mpr h2]; dsimp only
      by_cases he1 : j = 9122
      · subst he1; rw [show Nat.beq 9122 9122 = true by decide]; dsimp only; unfold Nat.min; exact Nat.min_le_left _ _
      · rw [show Nat.beq j 9122 = false from Bool.eq_false_iff.mpr fun h => he1 (Nat.beq_eq.mp h)]
  · by_cases he1 : j = 9122
    · subst he1
      rw [show Nat.ble 9122 3362 = false by decide, show Nat.ble 9122 9122 = true by decide, show Nat.beq 9122 9122 = true by decide]
      dsimp only; unfold Nat.min; exact Nat.min_le_right _ _
    · have hnb0 : Nat.ble j 3362 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
      have hnb1 : Nat.ble j 9122 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
      rw [hnb0, hnb1, Nat.ble_eq.mpr h2]; dsimp only
      by_cases he2 : j = 12578
      · subst he2; rw [show Nat.beq 12578 12578 = true by decide]; dsimp only; unfold Nat.min; exact Nat.min_le_left _ _
      · rw [show Nat.beq j 12578 = false from Bool.eq_false_iff.mpr fun h => he2 (Nat.beq_eq.mp h)]
  · by_cases he2 : j = 12578
    · subst he2
      rw [show Nat.ble 12578 3362 = false by decide, show Nat.ble 12578 9122 = false by decide,
          show Nat.ble 12578 12578 = true by decide, show Nat.beq 12578 12578 = true by decide]
      dsimp only; unfold Nat.min; exact Nat.min_le_right _ _
    · have hnb0 : Nat.ble j 3362 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
      have hnb1 : Nat.ble j 9122 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
      have hnb2 : Nat.ble j 12578 = false := Bool.eq_false_iff.mpr fun h => by have := Nat.ble_eq.mp h; omega
      rw [hnb0, hnb1, hnb2]

theorem checkSYBud4F_zones (ht : LogTableOK) (hcard : primeBox.card ≤ 330000)
    {w10 w11 w12 w50 w51 w52 : ℕ} (hsieve : checkSYSieve w10 w11 w12 w50 w51 w52 = true)
    {sp : SYSpec} (hsp : sySpecOk sp = true)
    {b4 : SYBud4} (hok : checkSYBud4F sp b4 w10 w11 w12 w50 w51 w52 = true) :
    ModZoneSYValid sp.q 1 1 0 b4.b00 b4.s01 b4.b01 b4.s02 0 3362 ∧
    ModZoneSYValid sp.q 1 1 3362 b4.b10 b4.s11 b4.b11 b4.s12 3362 9122 ∧
    ModZoneSYValid sp.q 1 2 9122 b4.b20 b4.s21 b4.b21 b4.s22 9122 12578 ∧
    ModZoneSYValid sp.q 1 4 12578 b4.b30 b4.s31 b4.b31 b4.s32 12578 18162 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhi5, _, _, _, hdLim, _, _, _, _⟩ := sySpecOk_props ht hsp
  have hall_grid : ∀ j, OnBud4Grid j → j ≤ knotCount → ∀ a < sp.q, a.Coprime sp.q →
      |(∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 -
        mVal j / (sp.q.totient : ℝ)| ≤ (bud4At b4 j : ℝ) := by
    unfold checkSYBud4F at hok
    refine withSYPolySq_full_sound ht hsp hsieve
      (fun b => b = true → ∀ j, OnBud4Grid j → j ≤ knotCount → ∀ a < sp.q, a.Coprime sp.q →
        |(∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 -
          mVal j / (sp.q.totient : ℝ)| ≤ (bud4At b4 j : ℝ)) _
      (fun hscan => ?_) hok
    dsimp only at hscan; simp only [forceNat_eq] at hscan
    set degBits := Nat.mul sySlotW sp.K
    set B := 2 ^ degBits
    have hpow512 : 2 ^ (24 - sp.hiSh) ≤ 524288 :=
      (Nat.pow_le_pow_right (by decide) (by omega : 24 - sp.hiSh ≤ 19)).trans (by decide)
    have hdlim_sy : sp.dMin + 2 ^ sp.tailDepth ≤ syDLim := (hdLim.trans hpow512).trans (by unfold syDLim; decide)
    have hsplit1 : syDLim = sp.dMin + (syDLim - sp.dMin) :=
      (Nat.add_sub_of_le (le_trans (Nat.le_add_right _ _) hdlim_sy)).symm
    have hsplit2 : syDLim - sp.dMin = 2 ^ sp.tailDepth + (syDLim - sp.dMin - 2 ^ sp.tailDepth) :=
      (Nat.add_sub_of_le (Nat.le_sub_of_add_le' hdlim_sy)).symm
    have hmd1 := basePoly_mod_div (B := B) (n := sp.dMin) (m := syDLim - sp.dMin)
      (f := sliceVal sp) (Nat.two_pow_pos _) (fun i _ => sliceVal_lt_B hcard sp _)
    have hmd2 := basePoly_mod_div (B := B) (n := 2 ^ sp.tailDepth) (m := syDLim - sp.dMin - 2 ^ sp.tailDepth)
      (f := fun m => sliceVal sp (sp.dMin + m)) (Nat.two_pow_pos _) (fun i _ => sliceVal_lt_B hcard sp _)
    have hB_front : 2 ^ (degBits * sp.dMin) = B ^ sp.dMin := by dsimp only [B]; rw [← pow_mul]
    have hB_tail : 2 ^ (degBits * 2 ^ sp.tailDepth) = B ^ (2 ^ sp.tailDepth) := by dsimp only [B]; rw [← pow_mul]
    have hfront_eq : Nat.land (basePoly B syDLim (sliceVal sp)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul degBits sp.dMin)) 1) =
        basePoly B sp.dMin (sliceVal sp) := by
      rw [two_pow_sub_one_eq, nat_mul_eq]
      change basePoly B syDLim (sliceVal sp) &&& (2 ^ (degBits * sp.dMin) - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hB_front, hsplit1]; exact hmd1.1
    have htail_eq : Nat.land (Nat.shiftRight (basePoly B syDLim (sliceVal sp)) (Nat.mul degBits sp.dMin))
        (Nat.sub (Nat.shiftLeft 1 (Nat.mul degBits (Nat.shiftLeft 1 sp.tailDepth))) 1) =
        basePoly B (2 ^ sp.tailDepth) (fun m => sliceVal sp (sp.dMin + m)) := by
      rw [shiftLeft_one_eq sp.tailDepth, two_pow_sub_one_eq, nat_mul_eq, nat_mul_eq]
      change (basePoly B syDLim (sliceVal sp) >>> (degBits * sp.dMin)) &&& (2 ^ (degBits * 2 ^ sp.tailDepth) - 1) = _
      rw [Nat.shiftRight_eq_div_pow, Nat.and_two_pow_sub_one_eq_mod, hB_front, hB_tail, hsplit1, hmd1.2, hsplit2]
      exact hmd2.1
    have hmodB_eq : Nat.sub (Nat.shiftLeft 1 degBits) 1 = B - 1 := two_pow_sub_one_eq degBits
    have hmodB2_eq : Nat.mul (Nat.sub (Nat.shiftLeft 1 degBits) 1) (Nat.sub (Nat.shiftLeft 1 degBits) 1) = (B - 1) ^ 2 := by
      rw [hmodB_eq, nat_mul_eq, sq]
    have ⟨hcnt0, hdeg0⟩ := front_mod_sound_at ht hcard hsp ((Nat.le_add_right sp.dMin (2 ^ sp.tailDepth)).trans hdLim)
    have hg0 : OnBud4Grid 0 := ⟨by decide, fun h _ => by omega, fun h _ => by omega⟩
    have hInv0 : SYBud4CursorInv sp b4 sp.dMin
        (Nat.mod (Nat.mod (Nat.land (basePoly B syDLim (sliceVal sp)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul degBits sp.dMin)) 1))
          (Nat.mul (Nat.sub (Nat.shiftLeft 1 degBits) 1) (Nat.sub (Nat.shiftLeft 1 degBits) 1))) (Nat.sub (Nat.shiftLeft 1 degBits) 1))
        (Nat.div (Nat.mod (Nat.land (basePoly B syDLim (sliceVal sp)) (Nat.sub (Nat.shiftLeft 1 (Nat.mul degBits sp.dMin)) 1))
          (Nat.mul (Nat.sub (Nat.shiftLeft 1 degBits) 1) (Nat.sub (Nat.shiftLeft 1 degBits) 1))) (Nat.sub (Nat.shiftLeft 1 degBits) 1))
        0 (syLoCutFast sp.shiftK (Nat.add (Nat.mul 2 sp.offset) 2) firstKnot)
        0 (syHiCutFast sp.shiftK (Nat.mul 2 sp.offset) firstKnot) := by
      refine ⟨?_, ?_, hg0, hg0, fun _ => rfl, fun _ => rfl, fun j _ hlt => by omega, fun j _ hlt => by omega⟩
      · rw [hfront_eq, hmodB2_eq, hmodB_eq]; exact hcnt0
      · rw [hfront_eq, hmodB2_eq, hmodB_eq]; exact hdeg0
    refine tailScanBud4F_sound ht hcard hsp b4 sp.tailDepth sp.dMin _ _ _ 0 _ 0 _ hdLim htail_eq hInv0
      (fun b => b = true → _) _ (fun _ _ jLo _ jHi _ ok hts htrue => ?_) hscan
    simp only [Bool.and_eq_true, Nat.beq_eq] at htrue
    obtain ⟨⟨hok', hjLo_eq⟩, hjHi_eq⟩ := htrue
    obtain ⟨_, _, hLo_all, hHi_all, _⟩ := hts hok'
    intro j hgj hjk a ha hcop
    have hltLo : j < jLo := by unfold knotCount at hjk; omega
    have hltHi : j < jHi := by unfold knotCount at hjk; omega
    exact abs_le.mpr ⟨by linarith only [hLo_all j hgj hltLo a ha hcop], by linarith only [hHi_all j hgj hltHi a ha hcop]⟩
  have hkm (j : ℕ) : knotSub 1 j = knot j := by simpa only [Nat.one_mul] using knotSub_mul (sD := 1) (j := j) (by decide) (by decide)
  have hmm (j : ℕ) : mValSub 1 j = mVal j := by simpa only [Nat.one_mul] using mValSub_mul (sD := 1) (j := j) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha hcop j hj1 hj2 _
    simp only [Nat.one_mul, Nat.div_one] at hj1 hj2 ⊢
    rw [hkm, hmm]
    have hgj : OnBud4Grid j := ⟨by omega, fun h _ => False.elim (by omega), fun h _ => False.elim (by omega)⟩
    exact (hall_grid j hgj (by unfold knotCount; omega) a ha hcop).trans
      (by exact_mod_cast (bud4At_le_zones b4 j).1 hj2)
  · intro a ha hcop j hj1 hj2 _
    simp only [Nat.one_mul, Nat.div_one] at hj1 hj2 ⊢
    rw [hkm, hmm]
    have hgj : OnBud4Grid j := ⟨by omega, fun _ _ => by rw [show j = 9122 by omega], fun h _ => False.elim (by omega)⟩
    exact (hall_grid j hgj (by unfold knotCount; omega) a ha hcop).trans
      (by exact_mod_cast (bud4At_le_zones b4 j).2.1 hj1 hj2)
  · intro a ha hcop j hj1 hj2 hjmod
    simp only [Nat.one_mul, Nat.div_one] at hj1 hj2 hjmod ⊢
    rw [hkm, hmm]
    have hgj : OnBud4Grid j := ⟨by omega, fun _ _ => hjmod, fun _ _ => by rw [show j = 12578 by omega]⟩
    exact (hall_grid j hgj (by unfold knotCount; omega) a ha hcop).trans
      (by exact_mod_cast (bud4At_le_zones b4 j).2.2.1 hj1 hj2)
  · intro a ha hcop j hj1 hj2 hjmod
    simp only [Nat.one_mul, Nat.div_one] at hj1 hj2 hjmod ⊢
    rw [hkm, hmm]
    have hgj : OnBud4Grid j := ⟨by omega, fun _ _ => by rw [show j = 12578 by omega], fun _ _ => hjmod⟩
    exact (hall_grid j hgj (by unfold knotCount; omega) a ha hcop).trans
      (by exact_mod_cast (bud4At_le_zones b4 j).2.2.2 hj1)

theorem two_mul_bud2P (b0 s1 b1 s2 j : ℕ) :
    2 * (bud2P b0 s1 b1 s2 j : ℝ) = (bud2P (2 * b0) (2 * s1) (2 * b1) (2 * s2) j : ℝ) := by
  have h : 2 * bud2P b0 s1 b1 s2 j = bud2P (2 * b0) (2 * s1) (2 * b1) (2 * s2) j := by
    change 2 * min (b0 + s1 * j) (b1 + s2 * j) = min (2 * b0 + (2 * s1) * j) (2 * b1 + (2 * s2) * j)
    rw [Nat.mul_assoc 2 s1 j, Nat.mul_assoc 2 s2 j]
    omega
  exact_mod_cast h

theorem sy_submod_2x {n q Q a : ℕ} {mV B : ℝ}
    (hq0 : 0 < q) (hQ0 : 0 < Q) (hQ105 : Q ≤ 105) (hdvd : q ∣ Q) (ha : a < q)
    (hphi : Q.totient = 2 * q.totient)
    (hcard2 : ((Finset.range Q).filter (fun b => b % q = a ∧ b.Coprime Q)).card = 2)
    (hQ : ∀ b < Q, b.Coprime Q →
      |(∑ u ∈ largePairs n Q b, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 - mV / (Q.totient : ℝ)| ≤ B) :
    |(∑ u ∈ largePairs n q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 - mV / (q.totient : ℝ)| ≤ 2 * B := by
  obtain ⟨b1, b2, hne, hset⟩ := Finset.card_eq_two.mp hcard2
  have hb1_mem : b1 ∈ (Finset.range Q).filter (fun b => b % q = a ∧ b.Coprime Q) := by rw [hset]; simp
  have hb2_mem : b2 ∈ (Finset.range Q).filter (fun b => b % q = a ∧ b.Coprime Q) := by rw [hset]; simp
  have hb1_f := Finset.mem_filter.mp hb1_mem
  have hb1_lt : b1 < Q := Finset.mem_range.mp hb1_f.1
  have hb1_mod : b1 % q = a := hb1_f.2.1
  have hb1_cop : b1.Coprime Q := hb1_f.2.2
  have hb2_f := Finset.mem_filter.mp hb2_mem
  have hb2_lt : b2 < Q := Finset.mem_range.mp hb2_f.1
  have hb2_mod : b2 % q = a := hb2_f.2.1
  have hb2_cop : b2.Coprime Q := hb2_f.2.2
  have hunion : largePairs n q a = largePairs n Q b1 ∪ largePairs n Q b2 := by
    ext ⟨p1, p2⟩
    simp only [Finset.mem_union, mem_largePairs]
    constructor
    · rintro ⟨hp1, hlo1, hp2, hlo2, hle, hmod⟩
      have hcop1 : p1.Coprime Q := hp1.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd hQ0 hd; unfold cutoff at hlo1; omega
      have hcop2 : p2.Coprime Q := hp2.coprime_iff_not_dvd.mpr fun hd => by
        have := Nat.le_of_dvd hQ0 hd; unfold cutoff at hlo2; omega
      set b := (p1 * p2) % Q
      have hb_lt : b < Q := Nat.mod_lt _ hQ0
      have hb_cop : b.Coprime Q := coprime_mod_left (hcop1.mul_left hcop2)
      have hb_mod : b % q = a := by
        dsimp only [b]; rw [Nat.mod_mod_of_dvd _ hdvd]
        change (p1 * p2) % q = a % q at hmod
        rwa [Nat.mod_eq_of_lt ha] at hmod
      have hb_in : b ∈ ({b1, b2} : Finset ℕ) := by
        rw [← hset]; exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb_lt, hb_mod, hb_cop⟩
      rcases Finset.mem_insert.mp hb_in with hb_eq | hb_in2
      · left; refine ⟨hp1, hlo1, hp2, hlo2, hle, ?_⟩
        change (p1 * p2) % Q = b1 % Q; rw [Nat.mod_eq_of_lt hb1_lt]; exact hb_eq
      · right; refine ⟨hp1, hlo1, hp2, hlo2, hle, ?_⟩
        change (p1 * p2) % Q = b2 % Q; rw [Nat.mod_eq_of_lt hb2_lt]; exact Finset.mem_singleton.mp hb_in2
    · rintro (⟨hp1, hlo1, hp2, hlo2, hle, hmod⟩ | ⟨hp1, hlo1, hp2, hlo2, hle, hmod⟩)
      · refine ⟨hp1, hlo1, hp2, hlo2, hle, ?_⟩
        change (p1 * p2) % Q = b1 % Q at hmod
        rw [Nat.mod_eq_of_lt hb1_lt] at hmod
        change (p1 * p2) % q = a % q
        rw [← Nat.mod_mod_of_dvd (p1 * p2) hdvd, hmod, hb1_mod, Nat.mod_eq_of_lt ha]
      · refine ⟨hp1, hlo1, hp2, hlo2, hle, ?_⟩
        change (p1 * p2) % Q = b2 % Q at hmod
        rw [Nat.mod_eq_of_lt hb2_lt] at hmod
        change (p1 * p2) % q = a % q
        rw [← Nat.mod_mod_of_dvd (p1 * p2) hdvd, hmod, hb2_mod, Nat.mod_eq_of_lt ha]
  have hdj : Disjoint (largePairs n Q b1) (largePairs n Q b2) := by
    rw [Finset.disjoint_left]; intro ⟨p1, p2⟩ h1 h2
    have hm1 := (mem_largePairs.mp h1).2.2.2.2.2
    have hm2 := (mem_largePairs.mp h2).2.2.2.2.2
    change (p1 * p2) % Q = b1 % Q at hm1
    change (p1 * p2) % Q = b2 % Q at hm2
    rw [Nat.mod_eq_of_lt hb1_lt] at hm1
    rw [Nat.mod_eq_of_lt hb2_lt] at hm2
    exact hne (hm1.symm.trans hm2)
  rw [hunion, Finset.sum_union hdj]
  have hphiR : (Q.totient : ℝ) = 2 * (q.totient : ℝ) := by exact_mod_cast hphi
  have hqphi_ne : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq0).ne'
  have hsplit : ((∑ u ∈ largePairs n Q b1, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) +
      (∑ u ∈ largePairs n Q b2, Real.log ((u.1 : ℝ) * (u.2 : ℝ)))) / 2 - mV / (q.totient : ℝ) =
      ((∑ u ∈ largePairs n Q b1, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 - mV / (Q.totient : ℝ)) +
      ((∑ u ∈ largePairs n Q b2, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 - mV / (Q.totient : ℝ)) := by
    rw [hphiR]; field_simp [hqphi_ne]; ring
  rw [hsplit]
  have h1 := hQ b1 hb1_lt hb1_cop
  have h2 := hQ b2 hb2_lt hb2_cop
  calc |((∑ u ∈ largePairs n Q b1, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 - mV / (Q.totient : ℝ)) +
        ((∑ u ∈ largePairs n Q b2, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 - mV / (Q.totient : ℝ))|
      ≤ |(∑ u ∈ largePairs n Q b1, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 - mV / (Q.totient : ℝ)| +
        |(∑ u ∈ largePairs n Q b2, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 - mV / (Q.totient : ℝ)| := abs_add_le _ _
    _ ≤ B + B := add_le_add h1 h2
    _ = 2 * B := by ring


theorem modZoneSYValid_submod_2x {q Q kSup zA zB b0 s1 b1 s2 : ℕ}
    (hq0 : 0 < q) (hQ0 : 0 < Q) (hQ105 : Q ≤ 105) (hdvd : q ∣ Q)
    (hphi : Q.totient = 2 * q.totient)
    (hcard2 : ∀ a < q, a.Coprime q → ((Finset.range Q).filter (fun b => b % q = a ∧ b.Coprime Q)).card = 2)
    (hQ : ModZoneSYValid Q 1 kSup zA b0 s1 b1 s2 zA zB) :
    ModZoneSYValid q 1 kSup zA (2 * b0) (2 * s1) (2 * b1) (2 * s2) zA zB := by
  intro a ha hcop jj hj1 hj2 hjmod
  rw [← two_mul_bud2P b0 s1 b1 s2 (jj / 1 - zA)]
  exact sy_submod_2x hq0 hQ0 hQ105 hdvd ha hphi (hcard2 a ha hcop)
    (fun b hb hbcop => hQ b hb hbcop jj hj1 hj2 hjmod)

end Conjectures.Goldbach.BmorPsiPerQSmall
