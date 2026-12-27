import Conjectures.Goldbach.BmorPsiPerQSmall.LowEngine2S2

open scoped BigOperators

namespace Conjectures.Goldbach.BmorPsiPerQSmall

universe u

theorem fold3D64_sound {m0 m1 m2 : ℕ} {f : ℕ → ℕ}
    (hm0 : 0 < m0) (hm1 : 0 < m1) (hm2 : 0 < m2)
    (hf : ∀ c < (2 * m0 - 1) * (2 * m1 - 1) * (2 * m2 - 1), f c < 2 ^ 61) :
    fold3D64 m0 m1 m2 (slotSum 64 ((2 * m0 - 1) * (2 * m1 - 1) * (2 * m2 - 1)) f) =
      slotSum 64 (m0 * m1 * m2) (fun t =>
        ∑ c ∈ (Finset.range ((2 * m0 - 1) * (2 * m1 - 1) * (2 * m2 - 1))).filter
          (fun c => foldIdx3D m0 m1 m2 c = t), f c) := by
  set w1 := 2 * m1 - 1
  set w2 := 2 * m2 - 1
  set w12 := w1 * w2
  have hw1 : 0 < w1 := by omega
  have hw2 : 0 < w2 := by omega
  have hw12 : 0 < w12 := Nat.mul_pos hw1 hw2
  have hp12 : 0 < m1 * m2 := Nat.mul_pos hm1 hm2
  have hKassoc : (2 * m0 - 1) * w1 * w2 = (2 * m0 - 1) * w12 := Nat.mul_assoc _ _ _
  have hPassoc : m0 * m1 * m2 = m0 * (m1 * m2) := Nat.mul_assoc _ _ _
  unfold fold3D64
  by_cases hm0_1 : m0 = 1
  · subst hm0_1
    rw [show Nat.beq 1 1 = true from rfl]; dsimp only
    simp only [show 2 * 1 - 1 = 1 by decide, Nat.one_mul] at hf ⊢
    rw [fold2D64_sound hm1 hm2 (fun c hc => (hf c hc).trans (by decide))]
    apply slotSum_congr; intro t _
    apply Finset.sum_congr ?_ (fun _ _ => rfl); ext c
    dsimp only [w1, w2]
    simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]; intro _
    rw [foldIdx3D_eq, foldIdx2_eq, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
    have hc_lt : c / (2 * m2 - 1) < 2 * m1 - 1 := by
      have : c < (2 * m1 - 1) * (2 * m2 - 1) := by assumption
      exact (Nat.div_lt_iff_lt_mul hw2).mpr (by simpa only [w1, w2] using this)
    rw [Nat.mod_eq_of_lt hc_lt]
  · rw [show Nat.beq m0 1 = false from Bool.eq_false_iff.mpr fun h => hm0_1 (Nat.eq_of_beq_eq_true h)]
    dsimp only
    rw [hKassoc, hPassoc]
    have hf' : ∀ c < (2 * m0 - 1) * w12, f c < 2 ^ 61 := fun c hc => hf c (hKassoc.symm ▸ hc)
    change mapSlabs64 w12 (m1 * m2) (fold2D64 m1 m2) m0 (foldRow64 (m0 * w12) _) = _
    rw [foldRow64_slab_eq hm0 hw12 (fun j hj => (hf' j hj).trans (by decide))]
    let g : ℕ → ℕ := fun t => f t + if t + m0 * w12 < (2 * m0 - 1) * w12 then f (t + m0 * w12) else 0
    have hg_lt : ∀ t < m0 * w12, g t < 2 ^ 62 := by
      intro t ht; dsimp only [g]
      have h1 := hf' t (ht.trans_le (Nat.mul_le_mul_right w12 (by omega : m0 ≤ 2 * m0 - 1)))
      split_ifs with hlt
      · have h2 := hf' (t + m0 * w12) hlt; omega
      · omega
    rw [mapSlabs64_eq (cap := 2 ^ 62) hp12 (by decide)
      (F := fun slab t2 => ∑ r ∈ (Finset.range w12).filter (fun r => foldIdx2 m1 m2 r = t2), slab r)
      (fun slab hslab => fold2D64_sound hm1 hm2 hslab)
      m0 g hg_lt]
    apply slotSum_congr; intro t ht
    set s := t / (m1 * m2); set t2 := t % (m1 * m2)
    have hs : s < m0 := (Nat.div_lt_iff_lt_mul hp12).mpr ht
    have ht2 : t2 < m1 * m2 := Nat.mod_lt t hp12
    have htsr : s * (m1 * m2) + t2 = t := by dsimp only [s, t2]; rw [Nat.mul_comm]; exact Nat.div_add_mod t (m1 * m2)
    rw [← htsr]; conv_rhs => rw [sum_filter_mul_range]
    have hfi : ∀ a b, b < w12 → foldIdx3D m0 m1 m2 (a * w12 + b) = (a % m0) * (m1 * m2) + foldIdx2 m1 m2 b := by
      intro a b hb; rw [foldIdx3D_eq, foldIdx2_eq]
      rw [show 2 * m1 - 1 = w1 from rfl, show 2 * m2 - 1 = w2 from rfl]
      have hq2 : (a * w12 + b) / w2 = a * w1 + b / w2 := by
        have : a * w12 + b = w2 * (a * w1) + b := by dsimp only [w12]; ring
        rw [this, Nat.mul_add_div hw2]
      have hc2 : (a * w12 + b) % w2 = b % w2 := by
        have : a * w12 + b = w2 * (a * w1) + b := by dsimp only [w12]; ring
        rw [this, Nat.mul_add_mod]
      have hbq : b / w2 < w1 := (Nat.div_lt_iff_lt_mul hw2).mpr (by dsimp only [w12] at hb; omega)
      have hc0 : (a * w1 + b / w2) / w1 = a := by
        rw [Nat.mul_comm a w1, Nat.mul_add_div hw1, Nat.div_eq_of_lt hbq, Nat.add_zero]
      have hc1 : (a * w1 + b / w2) % w1 = b / w2 := by
        rw [Nat.mul_comm a w1, Nat.mul_add_mod, Nat.mod_eq_of_lt hbq]
      rw [hq2, hc2, hc0, hc1]; ring
    have hinner (a : ℕ) (ha : a < 2 * m0 - 1) :
        (∑ b ∈ Finset.range w12, if foldIdx3D m0 m1 m2 (a * w12 + b) = s * (m1 * m2) + t2 then f (a * w12 + b) else 0) =
          if a % m0 = s then ∑ r ∈ (Finset.range w12).filter (fun r => foldIdx2 m1 m2 r = t2), f (a * w12 + r) else 0 := by
      by_cases has : a % m0 = s
      · rw [ite_eq_left has, Finset.sum_filter]
        apply Finset.sum_congr rfl; intro b hb
        have hb' := Finset.mem_range.mp hb
        rw [hfi a b hb', has]
        by_cases hbt : foldIdx2 m1 m2 b = t2
        · rw [ite_eq_left (by omega), ite_eq_left hbt]
        · rw [ite_eq_right (by omega), ite_eq_right hbt]
      · rw [ite_eq_right has]
        apply Finset.sum_eq_zero; intro b hb
        have hb' := Finset.mem_range.mp hb
        rw [hfi a b hb']
        have hlt := foldIdx2_lt hm1 hm2 (c := b)
        have hne : (a % m0) * (m1 * m2) + foldIdx2 m1 m2 b ≠ s * (m1 * m2) + t2 := by
          intro heq
          have hdiv := congrArg (· / (m1 * m2)) heq
          rw [Nat.mul_comm (a % m0) (m1 * m2), Nat.mul_add_div hp12, Nat.div_eq_of_lt hlt, Nat.add_zero,
              Nat.mul_comm s (m1 * m2), Nat.mul_add_div hp12, Nat.div_eq_of_lt ht2, Nat.add_zero] at hdiv
          exact has hdiv
        rw [ite_eq_right hne]
    rw [Finset.sum_congr rfl fun a ha => hinner a (Finset.mem_range.mp ha), ← Finset.sum_filter,
        sum_filter_mod_eq hm0 (fun a => ∑ r ∈ (Finset.range w12).filter (fun r => foldIdx2 m1 m2 r = t2), f (a * w12 + r)) s hs]
    have hlt_iff (r : ℕ) (hr : r < w12) : s * w12 + r + m0 * w12 < (2 * m0 - 1) * w12 ↔ s + m0 < 2 * m0 - 1 := by
      have h1 : s * w12 + r + m0 * w12 = (s + m0) * w12 + r := by ring
      rw [h1]; constructor
      · intro h; by_contra hge
        have : (2 * m0 - 1) * w12 ≤ (s + m0) * w12 := Nat.mul_le_mul_right w12 (by omega)
        omega
      · intro h
        have : (s + m0 + 1) * w12 ≤ (2 * m0 - 1) * w12 := Nat.mul_le_mul_right w12 h
        rw [Nat.add_mul, Nat.one_mul] at this; omega
    dsimp only [g]
    by_cases hsm : s + m0 < 2 * m0 - 1
    · rw [ite_eq_left hsm, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      rw [ite_eq_left ((hlt_iff r hr').mpr hsm), show s * w12 + r + m0 * w12 = (s + m0) * w12 + r by ring]
    · rw [ite_eq_right hsm, Nat.add_zero]
      apply Finset.sum_congr rfl; intro r hr
      have hr' := Finset.mem_range.mp (Finset.mem_filter.mp hr).1
      rw [ite_eq_right (fun h => hsm ((hlt_iff r hr').mp h)), Nat.add_zero]

noncomputable def pairRange (sp : SYSpec) (curD a : ℕ) : Finset (ℕ × ℕ) :=
  (primeBox ×ˢ primeBox).filter (fun u =>
    axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 ≤ curD ∧ (u.1 * u.2) % sp.q = a)

theorem fold_sums_eq_pairRange (ht : LogTableOK) {sp : SYSpec} (hsp : sySpecOk sp = true)
    (curD a : ℕ) (ha : a < sp.q) (hcop : a.Coprime sp.q) :
    let cs := (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = codeOf sp.idxTbl a)
    (∑ c ∈ cs, ∑ D ∈ Finset.range (curD + 1), pairCount sp D c) = (pairRange sp curD a).card ∧
    (∑ c ∈ cs, ∑ D ∈ Finset.range (curD + 1), D * pairCount sp D c) =
      ∑ u ∈ pairRange sp curD a, (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) := by
  obtain ⟨hq0, hq105, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc2⟩ := sySpecOk_props ht hsp
  dsimp only
  set cs := (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = codeOf sp.idxTbl a)
  have hmaps : ∀ u ∈ pairRange sp curD a,
      (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2,
       codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q)) ∈ Finset.range (curD + 1) ×ˢ cs := by
    intro u hu
    obtain ⟨hprod, hD, hmod⟩ := Finset.mem_filter.mp hu
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    have hc1 := coprime_mod_left (primeBox_coprime105 hp1 hq0 hq105)
    have hc2' := coprime_mod_left (primeBox_coprime105 hp2 hq0 hq105)
    have hhom := hc2 _ (Nat.mod_lt _ hq0) _ (Nat.mod_lt _ hq0) hc1 hc2'
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, hhom.1, ?_⟩
    rw [hhom.2.1, ← Nat.mul_mod, hmod]
  have hfib_eq (D c : ℕ) (hD : D < curD + 1) (hc : c ∈ cs) :
      (pairRange sp curD a).filter (fun u =>
        (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2,
         codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q)) = (D, c)) =
      (primeBox ×ˢ primeBox).filter (fun u =>
        axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
        codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) = c) := by
    ext u
    simp only [pairRange, Finset.mem_filter, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨hp, _, _⟩, h1, h2⟩; exact ⟨hp, h1, h2⟩
    · rintro ⟨hp, h1, h2⟩
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      have hcop1 := coprime_mod_left (primeBox_coprime105 hp1 hq0 hq105)
      have hcop2 := coprime_mod_left (primeBox_coprime105 hp2 hq0 hq105)
      have hhom := (hc2 _ (Nat.mod_lt _ hq0) _ (Nat.mod_lt _ hq0) hcop1 hcop2).2.1
      have hca : foldIdx3D sp.m0 sp.m1 sp.m2 c = codeOf sp.idxTbl a := (Finset.mem_filter.mp hc).2
      have hcop_prod : ((u.1 * u.2) % sp.q).Coprime sp.q :=
        coprime_mod_left ((primeBox_coprime105 hp1 hq0 hq105).mul_left (primeBox_coprime105 hp2 hq0 hq105))
      have hinj := (hc2 ((u.1 * u.2) % sp.q) (Nat.mod_lt _ hq0) a ha hcop_prod hcop).2.2
      have heq_idx : codeOf sp.idxTbl ((u.1 * u.2) % sp.q) = codeOf sp.idxTbl a := by
        rw [Nat.mul_mod, ← hhom, h2, hca]
      exact ⟨⟨hp, by omega, hinj heq_idx⟩, h1, h2⟩
  have hsum_gen (g : ℕ → ℕ) :
      (∑ c ∈ cs, ∑ D ∈ Finset.range (curD + 1), g D * pairCount sp D c) =
      ∑ u ∈ pairRange sp curD a, g (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) := by
    rw [Finset.sum_comm, ← Finset.sum_product']
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    apply Finset.sum_congr rfl; intro ⟨D, c⟩ hDc
    obtain ⟨hD, hc⟩ := Finset.mem_product.mp hDc
    rw [hfib_eq D c (Finset.mem_range.mp hD) hc]
    have hconst : ∀ u ∈ (primeBox ×ˢ primeBox).filter (fun u =>
          axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
          codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) = c),
        g (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) = g D :=
      fun u hu => by rw [(Finset.mem_filter.mp hu).2.1]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    rfl
  constructor
  · have h1 := hsum_gen (fun _ => 1)
    simpa only [Nat.one_mul, Finset.sum_const, smul_eq_mul, Nat.mul_one] using h1
  · exact hsum_gen (fun D => D)

theorem knotSub_le_upper {sD jj : ℕ} (hdiv : sD ∣ knotStep) (hjj : jj ≤ sD * knotCount) :
    knotSub sD jj ≤ upper := by
  unfold knotSub upper firstKnot firstBlock knotStep knotCount lastBlock at *
  have hm : (393216 / sD) * jj ≤ (393216 / sD) * (sD * 18162) := Nat.mul_le_mul_left _ hjj
  have hc : (393216 / sD) * (sD * 18162) = 393216 * 18162 := by
    rw [← Nat.mul_assoc, Nat.div_mul_cancel hdiv]
  omega

theorem pairRange_sub_largePairs_sub (ht : LogTableOK) {sp : SYSpec} (hsp : sySpecOk sp = true)
    {jj a : ℕ} (hjj : jj ≤ sp.stepDiv * knotCount) (ha : a < sp.q) :
    pairRange sp (syLoCutA sp.shiftK sp.offset (knotSub sp.stepDiv jj)) a ⊆ largePairs (knotSub sp.stepDiv jj) sp.q a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsdDvd, -, hs38, hoff, -, -, -, -, -, -, -, -, -⟩ := sySpecOk_props ht hsp
  intro ⟨p1, p2⟩ hu
  obtain ⟨hprod, hD, hmod⟩ := Finset.mem_filter.mp hu
  obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
  dsimp only at hD hmod hp1 hp2
  have hb1 := (axisDeg_bounds hoff hp1).2
  have hb2 := (axisDeg_bounds hoff hp2).2
  obtain ⟨hlo1, -, hpr1⟩ := mem_primeBox.mp hp1
  obtain ⟨hlo2, -, hpr2⟩ := mem_primeBox.mp hp2
  have hkj_pos : 0 < knotSub sp.stepDiv jj := by unfold knotSub firstKnot firstBlock knotStep; omega
  have hkj_u : knotSub sp.stepDiv jj ≤ upper := knotSub_le_upper hsdDvd hjj
  have hsk := scaledLogSound hkj_pos
  have hcut : syLoCutA sp.shiftK sp.offset (knotSub sp.stepDiv jj) =
      ((scaledLog (knotSub sp.stepDiv jj)).1 - 2 * syAxisErr) / 2 ^ sp.shiftK - (2 * sp.offset + 2) := by
    unfold syLoCutA
    change (((fastLogLoKnot (knotSub sp.stepDiv jj)) - 2 * syAxisErr) >>> sp.shiftK) - (2 * sp.offset + 2) = _
    rw [fastLogLoKnot_eq, fastLogLo_eq ht, Nat.shiftRight_eq_div_pow]
  have hlog_k_gt : 2 ^ sp.shiftK * (2 * sp.offset + 2) + 2 * syAxisErr ≤ (scaledLog (knotSub sp.stepDiv jj)).1 := by
    have hk_ge : 2 ^ 30 ≤ knotSub sp.stepDiv jj := by unfold knotSub firstKnot firstBlock knotStep; omega
    have hlog2_lo : (0.69314718 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_hi : Real.log 2 ≤ (0.69314719 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hlk : (30 : ℝ) * 0.69314718 ≤ Real.log (knotSub sp.stepDiv jj : ℝ) := by
      have hpow : (2 : ℝ) ^ 30 ≤ (knotSub sp.stepDiv jj : ℝ) := by exact_mod_cast hk_ge
      have := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Nat.cast_ofNat] at this
      exact (mul_le_mul_of_nonneg_left hlog2_lo (by norm_num)).trans this
    have hlc : Real.log (cutoff : ℝ) ≤ (12 : ℝ) * 0.69314719 := by
      have hpow : (cutoff : ℝ) ≤ (2 : ℝ) ^ 12 := by exact_mod_cast (by decide : cutoff ≤ 2 ^ 12)
      have := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Nat.cast_ofNat] at this
      exact this.trans (mul_le_mul_of_nonneg_left hlog2_hi (by norm_num))
    have hsc := (scaledLogSound (by decide : 0 < cutoff)).1
    have hgap := scaledLog_gap hkj_u
    have hscale_pos : (0 : ℝ) < (logScale : ℝ) := by norm_num [logScale]
    have hoff_mul : 2 ^ sp.shiftK * sp.offset ≤ (scaledLog cutoff).1 := by
      rw [hoff]; exact Nat.mul_div_le _ _
    have hsh_le : 2 ^ sp.shiftK ≤ 2 ^ 39 := Nat.pow_le_pow_right (by decide) hs38
    have h1 : ((2 ^ sp.shiftK * (2 * sp.offset + 2) + 2 * syAxisErr : ℕ) : ℝ) ≤
        2 * ((scaledLog cutoff).1 : ℝ) + 2 * (2 ^ 39 : ℝ) + 2 * (syAxisErr : ℝ) := by
      have hnat : 2 ^ sp.shiftK * (2 * sp.offset + 2) + 2 * syAxisErr ≤
          2 * (scaledLog cutoff).1 + 2 * 2 ^ 39 + 2 * syAxisErr := by
        have : 2 ^ sp.shiftK * (2 * sp.offset + 2) = 2 * (2 ^ sp.shiftK * sp.offset) + 2 * 2 ^ sp.shiftK := by ring
        omega
      exact_mod_cast hnat
    have h2 : ((scaledLog (knotSub sp.stepDiv jj)).2 : ℝ) ≤ ((scaledLog (knotSub sp.stepDiv jj)).1 : ℝ) + (syRoundErr : ℝ) := by
      exact_mod_cast hgap
    have hnum : 2 * ((logScale : ℝ) * ((12 : ℝ) * 0.69314719)) + 2 * (2 ^ 39 : ℝ) + 2 * (syAxisErr : ℝ) + (syRoundErr : ℝ)
        ≤ (logScale : ℝ) * ((30 : ℝ) * 0.69314718) := by
      norm_num [logScale, syAxisErr, syRoundErr, logFudge, curvErr]
    have hR : ((2 ^ sp.shiftK * (2 * sp.offset + 2) + 2 * syAxisErr : ℕ) : ℝ) ≤ ((scaledLog (knotSub sp.stepDiv jj)).1 : ℝ) := by
      have hm1 := mul_le_mul_of_nonneg_left hlc hscale_pos.le
      have hm2 := mul_le_mul_of_nonneg_left hlk hscale_pos.le
      have hsc' : ((scaledLog cutoff).1 : ℝ) ≤ (logScale : ℝ) * ((12 : ℝ) * 0.69314719) := hsc.trans hm1
      have hstep : ((2 ^ sp.shiftK * (2 * sp.offset + 2) + 2 * syAxisErr : ℕ) : ℝ) + (syRoundErr : ℝ) ≤
          ((scaledLog (knotSub sp.stepDiv jj)).1 : ℝ) + (syRoundErr : ℝ) := by
        calc ((2 ^ sp.shiftK * (2 * sp.offset + 2) + 2 * syAxisErr : ℕ) : ℝ) + (syRoundErr : ℝ)
            ≤ (2 * ((scaledLog cutoff).1 : ℝ) + 2 * (2 ^ 39 : ℝ) + 2 * (syAxisErr : ℝ)) + (syRoundErr : ℝ) :=
                by exact add_le_add_left h1 _
          _ ≤ 2 * ((logScale : ℝ) * ((12 : ℝ) * 0.69314719)) + 2 * (2 ^ 39 : ℝ) + 2 * (syAxisErr : ℝ) + (syRoundErr : ℝ) := by
                have h2sc := mul_le_mul_of_nonneg_left hsc' (by norm_num : (0 : ℝ) ≤ 2)
                exact add_le_add_left (add_le_add_left (add_le_add_left h2sc _) _) _
          _ ≤ (logScale : ℝ) * ((30 : ℝ) * 0.69314718) := hnum
          _ ≤ (logScale : ℝ) * Real.log (knotSub sp.stepDiv jj : ℝ) := hm2
          _ ≤ ((scaledLog (knotSub sp.stepDiv jj)).2 : ℝ) := hsk.2
          _ ≤ ((scaledLog (knotSub sp.stepDiv jj)).1 : ℝ) + (syRoundErr : ℝ) := h2
      linarith only [hstep]
    exact_mod_cast hR
  have hD_le : 2 ^ sp.shiftK * (2 * sp.offset + axisDeg sp.shiftK sp.offset p1 + axisDeg sp.shiftK sp.offset p2 + 2) + 2 * syAxisErr ≤
      (scaledLog (knotSub sp.stepDiv jj)).1 := by
    have hposS : 0 < 2 ^ sp.shiftK := Nat.two_pow_pos sp.shiftK
    have hdiv_ge : 2 * sp.offset + 2 ≤ ((scaledLog (knotSub sp.stepDiv jj)).1 - 2 * syAxisErr) / 2 ^ sp.shiftK := by
      apply (Nat.le_div_iff_mul_le hposS).mpr
      rw [Nat.mul_comm]; omega
    have hsum_le : 2 * sp.offset + axisDeg sp.shiftK sp.offset p1 + axisDeg sp.shiftK sp.offset p2 + 2 ≤
        ((scaledLog (knotSub sp.stepDiv jj)).1 - 2 * syAxisErr) / 2 ^ sp.shiftK := by
      rw [hcut] at hD; omega
    have hmul := (Nat.mul_le_mul_left (2 ^ sp.shiftK) hsum_le).trans (Nat.mul_div_le _ _)
    omega
  have hprod_le : p1 * p2 ≤ knotSub sp.stepDiv jj := by
    have hscale_pos : (0 : ℝ) < (logScale : ℝ) := by norm_num [logScale]
    have hlog_add : Real.log ((p1 * p2 : ℕ) : ℝ) = Real.log (p1 : ℝ) + Real.log (p2 : ℝ) := by
      rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hpr1.ne_zero) (by exact_mod_cast hpr2.ne_zero)]
    have hR1 : (logScale : ℝ) * Real.log ((p1 * p2 : ℕ) : ℝ) ≤ ((scaledLog (knotSub sp.stepDiv jj)).1 : ℝ) := by
      have hD_R : ((2 ^ sp.shiftK * (2 * sp.offset + axisDeg sp.shiftK sp.offset p1 + axisDeg sp.shiftK sp.offset p2 + 2) + 2 * syAxisErr : ℕ) : ℝ) ≤
          ((scaledLog (knotSub sp.stepDiv jj)).1 : ℝ) := by exact_mod_cast hD_le
      have halg : ((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset p1 + 1) + syAxisErr : ℕ) : ℝ) +
          ((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset p2 + 1) + syAxisErr : ℕ) : ℝ) =
          ((2 ^ sp.shiftK * (2 * sp.offset + axisDeg sp.shiftK sp.offset p1 + axisDeg sp.shiftK sp.offset p2 + 2) + 2 * syAxisErr : ℕ) : ℝ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]; ring
      rw [hlog_add, mul_add]
      exact (add_le_add hb1 hb2).trans (halg.le.trans hD_R)
    have hlog_le : Real.log ((p1 * p2 : ℕ) : ℝ) ≤ Real.log (knotSub sp.stepDiv jj : ℝ) :=
      le_of_mul_le_mul_left (hR1.trans hsk.1) hscale_pos
    have hreal_le : ((p1 * p2 : ℕ) : ℝ) ≤ (knotSub sp.stepDiv jj : ℝ) :=
      (Real.log_le_log_iff (by exact_mod_cast Nat.mul_pos hpr1.pos hpr2.pos) (by exact_mod_cast hkj_pos)).mp hlog_le
    exact_mod_cast hreal_le
  refine mem_largePairs.mpr ⟨hpr1, hlo1, hpr2, hlo2, hprod_le, ?_⟩
  change (p1 * p2) % sp.q = a % sp.q
  rw [Nat.mod_eq_of_lt ha]; exact hmod

theorem largePairs_sub_pairRange_sub (ht : LogTableOK) {sp : SYSpec} (hsp : sySpecOk sp = true)
    {jj a : ℕ} (hjj : jj ≤ sp.stepDiv * knotCount) (ha : a < sp.q) :
    largePairs (knotSub sp.stepDiv jj) sp.q a ⊆ pairRange sp (syHiCut sp.shiftK sp.offset (knotSub sp.stepDiv jj)) a := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsdDvd, -, -, hoff, -, -, -, -, -, -, -, -, -⟩ := sySpecOk_props ht hsp
  intro ⟨p1, p2⟩ hu
  obtain ⟨hpr1, hlo1, hpr2, hlo2, hle, hmod⟩ := mem_largePairs.mp hu
  have hkj_u : knotSub sp.stepDiv jj ≤ upper := knotSub_le_upper hsdDvd hjj
  have hp1_le : p1 ≤ pairMax := by
    unfold pairMax
    apply (Nat.le_div_iff_mul_le (by decide : 0 < cutoff)).mpr
    have : p1 * cutoff ≤ p1 * p2 := Nat.mul_le_mul_left p1 hlo2.le
    omega
  have hp2_le : p2 ≤ pairMax := by
    unfold pairMax
    apply (Nat.le_div_iff_mul_le (by decide : 0 < cutoff)).mpr
    have : p2 * cutoff ≤ p2 * p1 := Nat.mul_le_mul_left p2 hlo1.le
    rw [Nat.mul_comm p2 p1] at this; omega
  have hp1 : p1 ∈ primeBox := mem_primeBox.mpr ⟨hlo1, hp1_le, hpr1⟩
  have hp2 : p2 ∈ primeBox := mem_primeBox.mpr ⟨hlo2, hp2_le, hpr2⟩
  have hb1 := (axisDeg_bounds hoff hp1).1
  have hb2 := (axisDeg_bounds hoff hp2).1
  have hkj_pos : 0 < knotSub sp.stepDiv jj := by unfold knotSub firstKnot firstBlock knotStep; omega
  have hsk := (scaledLogSound hkj_pos).2
  have hlog_le : Real.log ((p1 * p2 : ℕ) : ℝ) ≤ Real.log (knotSub sp.stepDiv jj : ℝ) :=
    Real.log_le_log (by exact_mod_cast Nat.mul_pos hpr1.pos hpr2.pos) (by exact_mod_cast hle)
  have hlog_add : Real.log ((p1 * p2 : ℕ) : ℝ) = Real.log (p1 : ℝ) + Real.log (p2 : ℝ) := by
    rw [Nat.cast_mul, Real.log_mul (by exact_mod_cast hpr1.ne_zero) (by exact_mod_cast hpr2.ne_zero)]
  have hscale_nn : (0 : ℝ) ≤ (logScale : ℝ) := by positivity
  have hR : ((2 ^ sp.shiftK * (2 * sp.offset + axisDeg sp.shiftK sp.offset p1 + axisDeg sp.shiftK sp.offset p2) : ℕ) : ℝ) ≤
      ((scaledLog (knotSub sp.stepDiv jj)).2 : ℝ) := by
    have hm := mul_le_mul_of_nonneg_left hlog_le hscale_nn
    have halg : ((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset p1) : ℕ) : ℝ) +
        ((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset p2) : ℕ) : ℝ) =
        ((2 ^ sp.shiftK * (2 * sp.offset + axisDeg sp.shiftK sp.offset p1 + axisDeg sp.shiftK sp.offset p2) : ℕ) : ℝ) := by
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; ring
    rw [hlog_add, mul_add] at hm
    exact halg.symm.le.trans ((add_le_add hb1 hb2).trans (hm.trans hsk))
  have hNat : 2 ^ sp.shiftK * (2 * sp.offset + axisDeg sp.shiftK sp.offset p1 + axisDeg sp.shiftK sp.offset p2) ≤
      (scaledLog (knotSub sp.stepDiv jj)).2 := by exact_mod_cast hR
  have hdiv : 2 * sp.offset + axisDeg sp.shiftK sp.offset p1 + axisDeg sp.shiftK sp.offset p2 ≤
      (scaledLog (knotSub sp.stepDiv jj)).2 / 2 ^ sp.shiftK :=
    (Nat.le_div_iff_mul_le (Nat.two_pow_pos sp.shiftK)).mpr (by rw [Nat.mul_comm]; exact hNat)
  have hcut : syHiCut sp.shiftK sp.offset (knotSub sp.stepDiv jj) = (scaledLog (knotSub sp.stepDiv jj)).2 / 2 ^ sp.shiftK - 2 * sp.offset := by
    unfold syHiCut; change ((fastLogHiKnot (knotSub sp.stepDiv jj)) >>> sp.shiftK) - 2 * sp.offset = _
    rw [fastLogHiKnot_eq, fastLogHi_eq ht, Nat.shiftRight_eq_div_pow]
  refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp1, hp2⟩, by dsimp only; rw [hcut]; omega, ?_⟩
  change (p1 * p2) % sp.q = a % sp.q at hmod
  rwa [Nat.mod_eq_of_lt ha] at hmod

theorem syPw_mul_ge {shiftK hiSh : ℕ} (hle : hiSh ≤ shiftK) :
    2 * 2 ^ shiftK + 2 * syAxisErr ≤ syPw shiftK hiSh * 2 ^ (shiftK - hiSh) := by
  unfold syPw
  rw [shiftLeft_one_eq, shiftLeft_one_eq]
  set u := 2 ^ (shiftK - hiSh)
  have hu_pos : 0 < u := Nat.two_pow_pos _
  have h2p : 2 ^ (hiSh + 1) * u = 2 * 2 ^ shiftK := by
    dsimp only [u]; rw [pow_succ', Nat.mul_assoc, ← pow_add, show hiSh + (shiftK - hiSh) = shiftK by omega]
  have hceil : 2 * syAxisErr ≤ ((2 * syAxisErr + (u - 1)) / u) * u := by
    have hdm := Nat.div_add_mod (2 * syAxisErr + (u - 1)) u
    have hlt := Nat.mod_lt (2 * syAxisErr + (u - 1)) hu_pos
    rw [Nat.mul_comm] at hdm; omega
  change 2 * 2 ^ shiftK + 2 * syAxisErr ≤ (2 ^ (hiSh + 1) + (2 * syAxisErr + (u - 1)) / u) * u
  rw [Nat.add_mul, h2p]; omega

theorem syPw_le_310 {shiftK hiSh : ℕ} (hhi7 : hiSh ≤ 7) (hd27 : 27 ≤ shiftK - hiSh) :
    syPw shiftK hiSh ≤ 310 := by
  unfold syPw; rw [shiftLeft_one_eq, shiftLeft_one_eq]
  set u := 2 ^ (shiftK - hiSh)
  have hu : 2 ^ 27 ≤ u := Nat.pow_le_pow_right (by decide) hd27
  have h1 : 2 * syAxisErr + (u - 1) ≤ 50 * u - 1 := by
    have : 2 * syAxisErr < 49 * 2 ^ 27 := by decide
    omega
  have hdiv : (2 * syAxisErr + (u - 1)) / u ≤ 49 := by
    have hlt : (2 * syAxisErr + (u - 1)) / u < 50 :=
      (Nat.div_lt_iff_lt_mul (by omega : 0 < u)).mpr (by omega)
    omega
  have hp2 : 2 ^ (hiSh + 1) ≤ 256 := (Nat.pow_le_pow_right (by decide) (by omega : hiSh + 1 ≤ 8)).trans (by decide)
  change 2 ^ (hiSh + 1) + (2 * syAxisErr + (u - 1)) / u ≤ 310
  omega

theorem syLoNeedSub_sound {sp : SYSpec} {jj rawLo : ℕ} {val : ℝ}
    (hphi : 0 < sp.phi) (hsd : 0 < sp.stepDiv) (hs38 : sp.shiftK ≤ 39)
    (hle : syLoNeedSub sp jj ≤ rawLo)
    (hval : (rawLo : ℝ) * (2 ^ sp.shiftK : ℝ) ≤ (logScale : ℝ) * val) :
    mValSub sp.stepDiv jj / (sp.phi : ℝ) - (bud2P sp.bud0 sp.s1 sp.bud1 sp.s2 (jj / sp.stepDiv) : ℝ) ≤ val / 2 := by
  set den := sp.phi * sp.stepDiv * sp.stepDiv * mDen
  set budS := bud2P sp.bud0 sp.s1 sp.bud1 sp.s2 (jj / sp.stepDiv)
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hphi hsd) hsd) (by decide)
  have hnat : mNumSub sp.stepDiv jj * 2 ^ 49 ≤ (budS * den) * 2 ^ 49 + rawLo * 2 ^ sp.shiftK * den := by
    unfold syLoNeedSub at hle; dsimp only at hle
    by_cases hmb : mNumSub sp.stepDiv jj ≤ budS * den
    · exact (Nat.mul_le_mul_right (2 ^ 49) hmb).trans (Nat.le_add_right _ _)
    · change Bool.rec (motive := fun _ => ℕ)
        ((((mNumSub sp.stepDiv jj - budS * den) <<< (49 - sp.shiftK)) + (den - 1)) / den) 0
        (Nat.ble (mNumSub sp.stepDiv jj) (budS * den)) ≤ rawLo at hle
      rw [show Nat.ble (mNumSub sp.stepDiv jj) (budS * den) = false from
        Bool.eq_false_iff.mpr fun h => hmb (Nat.ble_eq.mp h)] at hle
      dsimp only at hle
      rw [Nat.shiftLeft_eq] at hle
      have hceil : (mNumSub sp.stepDiv jj - budS * den) * 2 ^ (49 - sp.shiftK) ≤
          (((mNumSub sp.stepDiv jj - budS * den) * 2 ^ (49 - sp.shiftK) + (den - 1)) / den) * den := by
        have hdm := Nat.div_add_mod ((mNumSub sp.stepDiv jj - budS * den) * 2 ^ (49 - sp.shiftK) + (den - 1)) den
        have hlt := Nat.mod_lt ((mNumSub sp.stepDiv jj - budS * den) * 2 ^ (49 - sp.shiftK) + (den - 1)) hden_pos
        rw [Nat.mul_comm] at hdm; omega
      have h1 : (mNumSub sp.stepDiv jj - budS * den) * 2 ^ (49 - sp.shiftK) ≤ rawLo * den :=
        hceil.trans (Nat.mul_le_mul_right den hle)
      have h2 := Nat.mul_le_mul_right (2 ^ sp.shiftK) h1
      conv_lhs at h2 => rw [Nat.mul_assoc, ← pow_add, show 49 - sp.shiftK + sp.shiftK = 49 by omega]
      have h3 : mNumSub sp.stepDiv jj * 2 ^ 49 = budS * den * 2 ^ 49 + (mNumSub sp.stepDiv jj - budS * den) * 2 ^ 49 := by
        rw [← Nat.add_mul, Nat.add_sub_of_le (by omega)]
      have h4 : rawLo * den * 2 ^ sp.shiftK = rawLo * 2 ^ sp.shiftK * den := by ring
      rw [h3, ← h4]; exact Nat.add_le_add_left h2 _
  have h49N : (2 ^ 49 : ℕ) = 2 * logScale := by unfold logScale; ring
  rw [h49N] at hnat
  have hR : (mNumSub sp.stepDiv jj : ℝ) * (2 * (logScale : ℝ)) ≤
      (budS : ℝ) * (den : ℝ) * (2 * (logScale : ℝ)) + (rawLo : ℝ) * (2 ^ sp.shiftK : ℝ) * (den : ℝ) := by
    exact_mod_cast hnat
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hscale_pos : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; positivity
  have hmul := mul_le_mul_of_nonneg_right hval hdenR.le
  have h2 : (mNumSub sp.stepDiv jj : ℝ) * (2 * (logScale : ℝ)) ≤
      (budS : ℝ) * (den : ℝ) * (2 * (logScale : ℝ)) + (logScale : ℝ) * val * (den : ℝ) := by
    linarith only [hR, hmul]
  have hmul' : (mNumSub sp.stepDiv jj : ℝ) / (den : ℝ) - (budS : ℝ) ≤ val / 2 := by
    rw [sub_le_iff_le_add, div_le_iff₀ hdenR]
    have h3 : (mNumSub sp.stepDiv jj : ℝ) * (2 * (logScale : ℝ)) ≤
        (val / 2 + (budS : ℝ)) * (den : ℝ) * (2 * (logScale : ℝ)) := by
      calc (mNumSub sp.stepDiv jj : ℝ) * (2 * (logScale : ℝ))
          ≤ (budS : ℝ) * (den : ℝ) * (2 * (logScale : ℝ)) + (logScale : ℝ) * val * (den : ℝ) := h2
        _ = (val / 2 + (budS : ℝ)) * (den : ℝ) * (2 * (logScale : ℝ)) := by ring
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hden_eq : (den : ℝ) = ((sp.stepDiv * sp.stepDiv * mDen : ℕ) : ℝ) * (sp.phi : ℝ) := by
    dsimp only [den]; push_cast; ring
  rw [hden_eq, ← div_div] at hmul'
  exact hmul'

theorem syHiAllowSub_sound {sp : SYSpec} {jj rawHi : ℕ} {val : ℝ}
    (hphi : 0 < sp.phi) (hsd : 0 < sp.stepDiv) (hhi : sp.hiSh ≤ sp.shiftK) (hs38 : sp.shiftK ≤ 39)
    (hle : rawHi ≤ syHiAllowSub sp jj)
    (hval : (logScale : ℝ) * val ≤ (rawHi : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ)) :
    val / 2 ≤ mValSub sp.stepDiv jj / (sp.phi : ℝ) + (bud2P sp.bud0 sp.s1 sp.bud1 sp.s2 (jj / sp.stepDiv) : ℝ) := by
  set den := sp.phi * sp.stepDiv * sp.stepDiv * mDen
  set budS := bud2P sp.bud0 sp.s1 sp.bud1 sp.s2 (jj / sp.stepDiv)
  have hden_pos : 0 < den := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hphi hsd) hsd) (by decide)
  have hnat : rawHi * 2 ^ (sp.shiftK - sp.hiSh) * den ≤
      (mNumSub sp.stepDiv jj + budS * den) * 2 ^ 49 := by
    unfold syHiAllowSub at hle
    change rawHi ≤ ((mNumSub sp.stepDiv jj + budS * den) <<< (49 + sp.hiSh - sp.shiftK)) / den at hle
    rw [Nat.shiftLeft_eq] at hle
    have h1 := (Nat.mul_le_mul_right den hle).trans (Nat.div_mul_le_self _ _)
    have h2 := Nat.mul_le_mul_right (2 ^ (sp.shiftK - sp.hiSh)) h1
    conv_rhs at h2 => rw [Nat.mul_assoc, ← pow_add, show 49 + sp.hiSh - sp.shiftK + (sp.shiftK - sp.hiSh) = 49 by omega]
    have h3 : rawHi * den * 2 ^ (sp.shiftK - sp.hiSh) = rawHi * 2 ^ (sp.shiftK - sp.hiSh) * den := by ring
    rwa [h3] at h2
  have h49N : (2 ^ 49 : ℕ) = 2 * logScale := by unfold logScale; ring
  rw [h49N] at hnat
  have hR : (rawHi : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ) * (den : ℝ) ≤
      ((mNumSub sp.stepDiv jj : ℝ) + (budS : ℝ) * (den : ℝ)) * (2 * (logScale : ℝ)) := by
    exact_mod_cast hnat
  have hdenR : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden_pos
  have hscale_pos : (0 : ℝ) < (logScale : ℝ) := by unfold logScale; positivity
  have hmul := mul_le_mul_of_nonneg_right hval hdenR.le
  have h2 : (logScale : ℝ) * val * (den : ℝ) ≤
      ((mNumSub sp.stepDiv jj : ℝ) + (budS : ℝ) * (den : ℝ)) * (2 * (logScale : ℝ)) := by
    linarith only [hR, hmul]
  have hmul' : val / 2 ≤ (mNumSub sp.stepDiv jj : ℝ) / (den : ℝ) + (budS : ℝ) := by
    rw [← sub_le_iff_le_add, le_div_iff₀ hdenR]
    have h3 : (val / 2 - (budS : ℝ)) * (den : ℝ) * (2 * (logScale : ℝ)) ≤
        (mNumSub sp.stepDiv jj : ℝ) * (2 * (logScale : ℝ)) := by
      have h2' : (logScale : ℝ) * val * (den : ℝ) - (budS : ℝ) * (den : ℝ) * (2 * (logScale : ℝ)) ≤
          (mNumSub sp.stepDiv jj : ℝ) * (2 * (logScale : ℝ)) := by linarith only [h2]
      calc (val / 2 - (budS : ℝ)) * (den : ℝ) * (2 * (logScale : ℝ))
          = (logScale : ℝ) * val * (den : ℝ) - (budS : ℝ) * (den : ℝ) * (2 * (logScale : ℝ)) := by ring
        _ ≤ (mNumSub sp.stepDiv jj : ℝ) * (2 * (logScale : ℝ)) := h2'
    exact le_of_mul_le_mul_right h3 (by positivity)
  have hden_eq : (den : ℝ) = ((sp.stepDiv * sp.stepDiv * mDen : ℕ) : ℝ) * (sp.phi : ℝ) := by
    dsimp only [den]; push_cast; ring
  rw [hden_eq, ← div_div] at hmul'
  exact hmul'

theorem nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
theorem nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
theorem nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
theorem nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl

theorem nat_le_max_left (a b : ℕ) : a ≤ Nat.max a b := by unfold Nat.max; omega
theorem nat_le_max_right (a b : ℕ) : b ≤ Nat.max a b := by unfold Nat.max; omega

def sySpecWith (sp : SYSpec) (sD bud : ℕ) : SYSpec :=
  { sp with stepDiv := sD, bud0 := bud, s1 := 0, bud1 := bud, s2 := 0 }

theorem sySpecOk_with {sp : SYSpec} (hsp : sySpecOk sp = true) {sD : ℕ} (hsD0 : 0 < sD) (hdiv : sD ∣ knotStep) (bud : ℕ) :
    sySpecOk (sySpecWith sp sD bud) = true := by
  unfold sySpecOk at hsp
  unfold sySpecOk sySpecWith
  dsimp only
  have h1 : Nat.blt 0 sD = true := Nat.blt_eq.mpr hsD0
  have h2 : Nat.beq (Nat.mod knotStep sD) 0 = true := Nat.beq_eq.mpr (Nat.mod_eq_zero_of_dvd hdiv)
  rw [h1, h2]
  simp only [Bool.and_eq_true] at hsp ⊢
  tauto

theorem bud2P_const (bud u : ℕ) : bud2P bud 0 bud 0 u = bud := by
  unfold bud2P Nat.min; simp

theorem add_if_nz_eq (cntV slice : ℕ) :
    Bool.rec (Nat.add cntV slice) cntV (Nat.beq slice 0) = Nat.add cntV slice := by
  by_cases h : slice = 0
  · subst h; rfl
  · rw [show Nat.beq slice 0 = false from Bool.eq_false_iff.mpr fun hb => h (Nat.beq_eq.mp hb)]

theorem add_mul_if_nz_eq (degV slice curD : ℕ) :
    Bool.rec (Nat.add degV (Nat.mul slice curD)) degV (Nat.beq slice 0) = Nat.add degV (Nat.mul slice curD) := by
  by_cases h : slice = 0
  · subst h; rw [nat_mul_eq, Nat.zero_mul]; rfl
  · rw [show Nat.beq slice 0 = false from Bool.eq_false_iff.mpr fun hb => h (Nat.beq_eq.mp hb)]

theorem syLoNeedWin_eq_sub (sp : SYSpec) (w : SYWinSpec) (jj : ℕ) :
    syLoNeedWin w (Nat.mul (Nat.mul (Nat.mul sp.phi w.sD) w.sD) mDen) (Nat.sub 49 sp.shiftK) jj =
      syLoNeedSub (sySpecWith sp w.sD (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS))) jj := by
  unfold syLoNeedWin syLoNeedSub sySpecWith
  dsimp only
  rw [mNumSubF_eq, bud2PF_eq, bud2P_const, nat_sub_eq]
  rfl

theorem syHiAllowWin_eq_sub (sp : SYSpec) (w : SYWinSpec) (jj : ℕ) :
    syHiAllowWin w (Nat.mul (Nat.mul (Nat.mul sp.phi w.sD) w.sD) mDen) (Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK) jj =
      syHiAllowSub (sySpecWith sp w.sD (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS))) jj := by
  unfold syHiAllowWin syHiAllowSub sySpecWith
  dsimp only
  rw [mNumSubF_eq, bud2PF_eq, bud2P_const, nat_sub_eq]
  rfl

theorem mNumSub_one_eq (j : ℕ) : mNumSub 1 j = mNum j := by
  unfold mNumSub mNum
  have h1 : Nat.div j 1 = j := Nat.div_one j
  have h2 (x : ℕ) : Nat.mul 1 x = x := Nat.one_mul x
  have h3 (x : ℕ) : Nat.mul (Nat.mul 1 1) x = x := Nat.one_mul x
  dsimp only; rw [h1, h2, h2, h3]

theorem syLoNeedBud4_eq_sub (sp : SYSpec) (b4 : SYBud4) (j : ℕ) :
    syLoNeedBud4 b4 (Nat.mul sp.phi mDen) (Nat.sub 49 sp.shiftK) j =
      syLoNeedSub (sySpecWith sp 1 (bud4At b4 j)) j := by
  unfold syLoNeedBud4 syLoNeedSub sySpecWith
  dsimp only
  have hden : Nat.mul (Nat.mul (Nat.mul sp.phi 1) 1) mDen = Nat.mul sp.phi mDen := by
    simp only [nat_mul_eq, Nat.mul_one]
  rw [mNumF_eq, ← mNumSub_one_eq, bud2P_const, hden]

theorem syHiAllowBud4_eq_sub (sp : SYSpec) (b4 : SYBud4) (j : ℕ) :
    syHiAllowBud4 b4 (Nat.mul sp.phi mDen) (Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK) j =
      syHiAllowSub (sySpecWith sp 1 (bud4At b4 j)) j := by
  unfold syHiAllowBud4 syHiAllowSub sySpecWith
  dsimp only
  have hden : Nat.mul (Nat.mul (Nat.mul sp.phi 1) 1) mDen = Nat.mul sp.phi mDen := by
    simp only [nat_mul_eq, Nat.mul_one]
  rw [mNumF_eq, ← mNumSub_one_eq, bud2P_const, hden]

theorem tailLeafVec_sound (ht : LogTableOK) (hcard : primeBox.card ≤ 330000)
    {sp : SYSpec} (hsp : sySpecOk sp = true) {curD cntV' degV' : ℕ}
    (hcurD1 : curD + 1 ≤ 2 ^ (24 - sp.hiSh))
    (hcnt' : cntV' = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range (curD + 1), pairCount sp D c))
    (hdeg' : degV' = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range (curD + 1), D * pairCount sp D c)) :
    let cF := fold3D64 sp.m0 sp.m1 sp.m2 cntV'
    let dF := fold3D64 sp.m0 sp.m1 sp.m2 degV'
    let rawLo := Nat.add (Nat.mul (Nat.mul 2 sp.offset) cF) dF
    let rawHi := Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul (syPw sp.shiftK sp.hiSh) cF)
    (∀ {M sD m bud : ℕ}, M < 2 ^ 63 → simdLe64 sp.h64Phi (Nat.mul M sp.u64Phi) rawLo = true →
      0 < sD → sD ∣ knotStep → m ≤ sD * knotCount →
      syLoCutA sp.shiftK sp.offset (knotSub sD m) = curD →
      syLoNeedSub (sySpecWith sp sD bud) m ≤ M →
      ∀ a < sp.q, a.Coprime sp.q →
        mValSub sD m / (sp.q.totient : ℝ) - (bud : ℝ) ≤
          (∑ u ∈ largePairs (knotSub sD m) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2) ∧
    (∀ {M sD m bud : ℕ}, M < 2 ^ 63 → simdLe64 sp.h64Phi rawHi (Nat.mul M sp.u64Phi) = true →
      0 < sD → sD ∣ knotStep → m ≤ sD * knotCount →
      syHiCut sp.shiftK sp.offset (knotSub sD m) = curD →
      M ≤ syHiAllowSub (sySpecWith sp sD bud) m →
      ∀ a < sp.q, a.Coprime sp.q →
        (∑ u ∈ largePairs (knotSub sD m) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
          mValSub sD m / (sp.q.totient : ℝ) + (bud : ℝ)) := by
  obtain ⟨hq0, hq105, hphi, hphi0, hm0, hm1, hm2, hphiM, hKM, hK0,
    -, -, -, -, -, -, hs32, hs38, hoff, hhi5, hhi7, hd27, hoffLim, -, hh64, hu64, hc1, -⟩ := sySpecOk_props ht hsp
  dsimp only
  set pw := syPw sp.shiftK sp.hiSh
  have hpow512 : 2 ^ (24 - sp.hiSh) ≤ 524288 :=
    (Nat.pow_le_pow_right (by decide) (by omega : 24 - sp.hiSh ≤ 19)).trans (by decide)
  have hpow24 : 2 ^ (24 - sp.hiSh) * 2 ^ sp.hiSh = 2 ^ 24 := by
    rw [← pow_add, show 24 - sp.hiSh + sp.hiSh = 24 by omega]
  let cFun : ℕ → ℕ := fun t => ∑ c ∈ (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t),
    ∑ D ∈ Finset.range (curD + 1), pairCount sp D c
  let dFun : ℕ → ℕ := fun t => ∑ c ∈ (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t),
    ∑ D ∈ Finset.range (curD + 1), D * pairCount sp D c
  have hcF_eq : fold3D64 sp.m0 sp.m1 sp.m2 cntV' = slotSum 64 sp.phi cFun := by
    dsimp only [cFun]; rw [hcnt', hKM, hphiM]; unfold sySlotW
    exact fold3D64_sound (f := fun c => ∑ D ∈ Finset.range (curD + 1), pairCount sp D c) hm0 hm1 hm2 (fun c _ => by
      have h1 := pairCount_sum_le sp (curD + 1) c
      have h2 : primeBox.card ^ 2 ≤ 330000 ^ 2 := Nat.pow_le_pow_left hcard 2
      exact (h1.trans h2).trans_lt (by decide))
  have hdF_eq : fold3D64 sp.m0 sp.m1 sp.m2 degV' = slotSum 64 sp.phi dFun := by
    dsimp only [dFun]; rw [hdeg', hKM, hphiM]; unfold sySlotW
    exact fold3D64_sound (f := fun c => ∑ D ∈ Finset.range (curD + 1), D * pairCount sp D c) hm0 hm1 hm2 (fun c _ => by
      have h1 := pairCount_weighted_sum_le sp (curD + 1) c
      have h2 : primeBox.card ^ 2 ≤ 330000 ^ 2 := Nat.pow_le_pow_left hcard 2
      have h3 : (curD + 1) * primeBox.card ^ 2 ≤ 524288 * 330000 ^ 2 := Nat.mul_le_mul (hcurD1.trans hpow512) h2
      exact (h1.trans h3).trans_lt (by decide))
  have hcFun_le : ∀ t, cFun t ≤ primeBox.card ^ 2 := by
    intro t; dsimp only [cFun]; rw [Finset.sum_comm]
    have hsumD : ∀ D, (∑ c ∈ (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t), pairCount sp D c) =
        ((primeBox ×ˢ primeBox).filter (fun u =>
          axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
          codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) ∈
            (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t))).card := by
      intro D; unfold pairCount
      have hdisj : Set.PairwiseDisjoint ↑((Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t))
          (fun c => (primeBox ×ˢ primeBox).filter (fun u =>
            axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
            codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) = c)) := by
        intro c1 _ c2 _ hne; change Disjoint _ _
        rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hne (h1.2.symm.trans h2.2)
      rw [← Finset.card_biUnion hdisj]
      congr 1; ext u; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨c, hc, hu, hD, hC⟩; exact ⟨hu, hD, hC ▸ hc⟩
      · rintro ⟨hu, hD, hc⟩; exact ⟨_, hc, hu, hD, rfl⟩
    rw [Finset.sum_congr rfl fun D _ => hsumD D]
    have hdisjD : Set.PairwiseDisjoint ↑(Finset.range (curD + 1)) (fun D =>
        (primeBox ×ˢ primeBox).filter (fun u =>
          axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
          codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) ∈
            (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t))) := by
      intro d1 _ d2 _ hne; change Disjoint _ _
      rw [Finset.disjoint_filter]; intro u _ h1 h2; exact hne (h1.1.symm.trans h2.1)
    rw [← Finset.card_biUnion hdisjD]
    have hsub : (Finset.range (curD + 1)).biUnion (fun D =>
        (primeBox ×ˢ primeBox).filter (fun u =>
          axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2 = D ∧
          codeOf sp.codeTbl (u.1 % sp.q) + codeOf sp.codeTbl (u.2 % sp.q) ∈
            (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t))) ⊆ primeBox ×ˢ primeBox := by
      intro u hu; obtain ⟨_, _, hu'⟩ := Finset.mem_biUnion.mp hu; exact (Finset.mem_filter.mp hu').1
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_product, sq])
  have hdFun_le : ∀ t, dFun t ≤ (curD + 1) * primeBox.card ^ 2 := by
    intro t; dsimp only [dFun]
    calc (∑ c ∈ (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t),
          ∑ D ∈ Finset.range (curD + 1), D * pairCount sp D c)
        ≤ ∑ c ∈ (Finset.range sp.K).filter (fun c => foldIdx3D sp.m0 sp.m1 sp.m2 c = t),
          ∑ D ∈ Finset.range (curD + 1), (curD + 1) * pairCount sp D c :=
          Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun D hD => Nat.mul_le_mul_right _ (Finset.mem_range.mp hD).le
      _ = (curD + 1) * cFun t := by
          dsimp only [cFun]; rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro c _; rw [Finset.mul_sum]
      _ ≤ (curD + 1) * primeBox.card ^ 2 := Nat.mul_le_mul_left _ (hcFun_le t)
  let rawLoFun : ℕ → ℕ := fun t => 2 * sp.offset * cFun t + dFun t
  let rawHiFun : ℕ → ℕ := fun t => rawLoFun t * 2 ^ sp.hiSh + pw * cFun t
  have hrawLo_le : ∀ t, rawLoFun t ≤ 3 * 2 ^ (24 - sp.hiSh) * 330000 ^ 2 := by
    intro t; dsimp only [rawLoFun]
    have h1 := hcFun_le t; have h2 := hdFun_le t
    have hcard2 : primeBox.card ^ 2 ≤ 330000 ^ 2 := Nat.pow_le_pow_left hcard 2
    have h3 : 2 * sp.offset * cFun t ≤ 2 * 2 ^ (24 - sp.hiSh) * 330000 ^ 2 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 2 hoffLim) (h1.trans hcard2)
    have h4 : dFun t ≤ 2 ^ (24 - sp.hiSh) * 330000 ^ 2 := h2.trans (Nat.mul_le_mul hcurD1 hcard2)
    have : 2 * 2 ^ (24 - sp.hiSh) * 330000 ^ 2 + 2 ^ (24 - sp.hiSh) * 330000 ^ 2 = 3 * 2 ^ (24 - sp.hiSh) * 330000 ^ 2 := by ring
    omega
  have hrawLo_lt : ∀ t < sp.phi, rawLoFun t < 2 ^ 63 := by
    intro t _
    have h1 := hrawLo_le t
    have h2 : 3 * 2 ^ (24 - sp.hiSh) * 330000 ^ 2 ≤ 3 * 524288 * 330000 ^ 2 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hpow512)
    have h3 : 3 * 524288 * 330000 ^ 2 < 2 ^ 63 := by decide
    omega
  have hrawHi_lt : ∀ t < sp.phi, rawHiFun t < 2 ^ 63 := by
    intro t _; dsimp only [rawHiFun]
    have h1 := hcFun_le t
    have hcard2 : primeBox.card ^ 2 ≤ 330000 ^ 2 := Nat.pow_le_pow_left hcard 2
    have hpw : pw ≤ 310 := syPw_le_310 hhi7 hd27
    have h2 : rawLoFun t * 2 ^ sp.hiSh ≤ 3 * 2 ^ (24 - sp.hiSh) * 330000 ^ 2 * 2 ^ sp.hiSh :=
      Nat.mul_le_mul_right _ (hrawLo_le t)
    have h3 : 3 * 2 ^ (24 - sp.hiSh) * 330000 ^ 2 * 2 ^ sp.hiSh = 3 * 2 ^ 24 * 330000 ^ 2 := by
      calc 3 * 2 ^ (24 - sp.hiSh) * 330000 ^ 2 * 2 ^ sp.hiSh
          = 3 * (2 ^ (24 - sp.hiSh) * 2 ^ sp.hiSh) * 330000 ^ 2 := by ring
        _ = 3 * 2 ^ 24 * 330000 ^ 2 := by rw [hpow24]
    have h4 : pw * cFun t ≤ 310 * 330000 ^ 2 := Nat.mul_le_mul hpw (h1.trans hcard2)
    have h5 : 3 * 2 ^ 24 * 330000 ^ 2 + 310 * 330000 ^ 2 < 2 ^ 63 := by decide
    omega
  have hrawLo_vec : Nat.add (Nat.mul (Nat.mul 2 sp.offset) (fold3D64 sp.m0 sp.m1 sp.m2 cntV'))
      (fold3D64 sp.m0 sp.m1 sp.m2 degV') = slotSum 64 sp.phi rawLoFun := by
    rw [hcF_eq, hdF_eq]
    change (2 * sp.offset) * slotSum 64 sp.phi cFun + slotSum 64 sp.phi dFun = _
    rw [Nat.mul_comm, slotSum_mul, slotSum_add]
    exact slotSum_congr fun t _ => by dsimp only [rawLoFun]; ring
  have hrawHi_vec : Nat.add (Nat.shiftLeft (Nat.add (Nat.mul (Nat.mul 2 sp.offset) (fold3D64 sp.m0 sp.m1 sp.m2 cntV'))
      (fold3D64 sp.m0 sp.m1 sp.m2 degV')) sp.hiSh)
      (Nat.mul pw (fold3D64 sp.m0 sp.m1 sp.m2 cntV')) = slotSum 64 sp.phi rawHiFun := by
    rw [hrawLo_vec, hcF_eq]
    change (slotSum 64 sp.phi rawLoFun <<< sp.hiSh) + pw * slotSum 64 sp.phi cFun = _
    rw [Nat.shiftLeft_eq, slotSum_mul, Nat.mul_comm pw, slotSum_mul, slotSum_add]
    exact slotSum_congr fun t _ => by dsimp only [rawHiFun]; ring
  constructor
  · intro M sD m bud hM63 hsimd hsD0 hdiv hm hcut hneed_le a ha hcop
    rw [hh64, hu64, hrawLo_vec] at hsimd
    have hmul_u : Nat.mul M (slotSum 64 sp.phi (fun _ => 1)) = slotSum 64 sp.phi (fun _ => M) := by
      change M * slotSum 64 sp.phi (fun _ => 1) = _; rw [Nat.mul_comm, slotSum_mul]
      exact slotSum_congr fun _ _ => Nat.one_mul _
    rw [hmul_u] at hsimd
    have hle_all := simdLe64_sound (fun _ _ => hM63) hrawLo_lt hsimd
    have hle_a : syLoNeedSub (sySpecWith sp sD bud) m ≤ rawLoFun (codeOf sp.idxTbl a) :=
      hneed_le.trans (hle_all _ (hc1 a ha hcop).2.2)
    have hgrp_eq := fold_sums_eq_pairRange ht hsp curD a ha hcop
    have hraw_eq : rawLoFun (codeOf sp.idxTbl a) =
        2 * sp.offset * (pairRange sp curD a).card +
        ∑ u ∈ pairRange sp curD a, (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) := by
      dsimp only [rawLoFun, cFun, dFun]; rw [hgrp_eq.1, hgrp_eq.2]
    have hsp' := sySpecOk_with hsp hsD0 hdiv bud
    have hsub : pairRange sp curD a ⊆ largePairs (knotSub sD m) sp.q a := by
      have := pairRange_sub_largePairs_sub ht hsp' (jj := m) (a := a) hm ha
      simpa only [sySpecWith, pairRange, hcut] using this
    have hlo_sum : ((rawLoFun (codeOf sp.idxTbl a) : ℝ) * (2 ^ sp.shiftK : ℝ)) ≤
        (logScale : ℝ) * ∑ u ∈ largePairs (knotSub sD m) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ)) := by
      rw [hraw_eq]
      have hnn : ∀ u ∈ largePairs (knotSub sD m) sp.q a, 0 ≤ Real.log ((u.1 : ℝ) * (u.2 : ℝ)) := by
        intro u hu; obtain ⟨hp1, _, hp2, _⟩ := mem_largePairs.mp hu
        have h1 : (1 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hp1.one_le
        have h2 : (1 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hp2.one_le
        exact Real.log_nonneg (by nlinarith only [h1, h2])
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hnn u hu)
      have hpr_le : (((2 * sp.offset * (pairRange sp curD a).card +
          ∑ u ∈ pairRange sp curD a, (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) : ℕ) : ℝ) *
          (2 ^ sp.shiftK : ℝ)) ≤
          (logScale : ℝ) * ∑ u ∈ pairRange sp curD a, Real.log ((u.1 : ℝ) * (u.2 : ℝ)) := by
        have hlhs : (((2 * sp.offset * (pairRange sp curD a).card +
            ∑ u ∈ pairRange sp curD a, (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) : ℕ) : ℝ) *
            (2 ^ sp.shiftK : ℝ)) =
            ∑ u ∈ pairRange sp curD a, (((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset u.1) : ℕ) : ℝ) +
              ((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset u.2) : ℕ) : ℝ)) := by
          conv_rhs => rw [Finset.sum_add_distrib]
          have : ∀ (f : ℕ × ℕ → ℕ), (∑ u ∈ pairRange sp curD a, ((2 ^ sp.shiftK * (sp.offset + f u) : ℕ) : ℝ)) =
              (2 ^ sp.shiftK : ℝ) * ((sp.offset : ℝ) * ((pairRange sp curD a).card : ℝ) + ∑ u ∈ pairRange sp curD a, (f u : ℝ)) := by
            intro f; simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm ((pairRange sp curD a).card : ℝ)]
          rw [this (fun u => axisDeg sp.shiftK sp.offset u.1), this (fun u => axisDeg sp.shiftK sp.offset u.2)]
          simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_ofNat, Finset.sum_add_distrib]; ring
        rw [hlhs, Finset.mul_sum]
        apply Finset.sum_le_sum; intro u hu
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
        obtain ⟨_, _, hpr1⟩ := mem_primeBox.mp hp1; obtain ⟨_, _, hpr2⟩ := mem_primeBox.mp hp2
        rw [Real.log_mul (by exact_mod_cast hpr1.ne_zero) (by exact_mod_cast hpr2.ne_zero), mul_add (logScale : ℝ)]
        exact add_le_add (axisDeg_bounds hoff hp1).1 (axisDeg_bounds hoff hp2).1
      exact hpr_le.trans (mul_le_mul_of_nonneg_left hle_sum (by positivity))
    rw [← hphi, ← bud2P_const bud (m / sD)]
    exact syLoNeedSub_sound (sp := sySpecWith sp sD bud) hphi0 hsD0 hs38 hle_a hlo_sum
  · intro M sD m bud hM63 hsimd hsD0 hdiv hm hcut hallw_ge a ha hcop
    rw [hh64, hu64, hrawHi_vec] at hsimd
    have hmul_u : Nat.mul M (slotSum 64 sp.phi (fun _ => 1)) = slotSum 64 sp.phi (fun _ => M) := by
      change M * slotSum 64 sp.phi (fun _ => 1) = _; rw [Nat.mul_comm, slotSum_mul]
      exact slotSum_congr fun _ _ => Nat.one_mul _
    rw [hmul_u] at hsimd
    have hle_all := simdLe64_sound hrawHi_lt (fun _ _ => hM63) hsimd
    have hle_a : rawHiFun (codeOf sp.idxTbl a) ≤ syHiAllowSub (sySpecWith sp sD bud) m :=
      (hle_all _ (hc1 a ha hcop).2.2).trans hallw_ge
    have hgrp_eq := fold_sums_eq_pairRange ht hsp curD a ha hcop
    have hsp' := sySpecOk_with hsp hsD0 hdiv bud
    have hsub : largePairs (knotSub sD m) sp.q a ⊆ pairRange sp curD a := by
      have := largePairs_sub_pairRange_sub ht hsp' (jj := m) (a := a) hm ha
      simpa only [sySpecWith, pairRange, hcut] using this
    have hhi_sum : (logScale : ℝ) * ∑ u ∈ largePairs (knotSub sD m) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ)) ≤
        (rawHiFun (codeOf sp.idxTbl a) : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ) := by
      have hnn : ∀ u ∈ pairRange sp curD a, 0 ≤ Real.log ((u.1 : ℝ) * (u.2 : ℝ)) := by
        intro u hu; obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
        obtain ⟨_, _, hpr1⟩ := mem_primeBox.mp hp1; obtain ⟨_, _, hpr2⟩ := mem_primeBox.mp hp2
        have h1 : (1 : ℝ) ≤ (u.1 : ℝ) := by exact_mod_cast hpr1.one_le
        have h2 : (1 : ℝ) ≤ (u.2 : ℝ) := by exact_mod_cast hpr2.one_le
        exact Real.log_nonneg (by nlinarith only [h1, h2])
      have hle_sum := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u hu _ => hnn u hu)
      have hpw_ge : ((2 * 2 ^ sp.shiftK + 2 * syAxisErr : ℕ) : ℝ) ≤ (pw : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ) := by
        exact_mod_cast syPw_mul_ge (by omega)
      have h2hi : (2 ^ sp.hiSh : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ) = (2 ^ sp.shiftK : ℝ) := by
        have : 2 ^ sp.hiSh * 2 ^ (sp.shiftK - sp.hiSh) = 2 ^ sp.shiftK := by
          rw [← pow_add, show sp.hiSh + (sp.shiftK - sp.hiSh) = sp.shiftK by omega]
        exact_mod_cast this
      have hpr_le : (logScale : ℝ) * ∑ u ∈ pairRange sp curD a, Real.log ((u.1 : ℝ) * (u.2 : ℝ)) ≤
          (((2 * sp.offset * (pairRange sp curD a).card +
            ∑ u ∈ pairRange sp curD a, (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) : ℕ) : ℝ) *
            (2 ^ sp.shiftK : ℝ) +
            ((2 * 2 ^ sp.shiftK + 2 * syAxisErr : ℕ) : ℝ) * ((pairRange sp curD a).card : ℝ)) := by
        have hrhs : (((2 * sp.offset * (pairRange sp curD a).card +
            ∑ u ∈ pairRange sp curD a, (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) : ℕ) : ℝ) *
            (2 ^ sp.shiftK : ℝ) +
            ((2 * 2 ^ sp.shiftK + 2 * syAxisErr : ℕ) : ℝ) * ((pairRange sp curD a).card : ℝ)) =
            ∑ u ∈ pairRange sp curD a, (((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset u.1 + 1) + syAxisErr : ℕ) : ℝ) +
              ((2 ^ sp.shiftK * (sp.offset + axisDeg sp.shiftK sp.offset u.2 + 1) + syAxisErr : ℕ) : ℝ)) := by
          conv_rhs => rw [Finset.sum_add_distrib]
          have : ∀ (f : ℕ × ℕ → ℕ), (∑ u ∈ pairRange sp curD a, ((2 ^ sp.shiftK * (sp.offset + f u + 1) + syAxisErr : ℕ) : ℝ)) =
              (2 ^ sp.shiftK : ℝ) * ((sp.offset : ℝ) * ((pairRange sp curD a).card : ℝ) + ∑ u ∈ pairRange sp curD a, (f u : ℝ) + ((pairRange sp curD a).card : ℝ)) +
              (syAxisErr : ℝ) * ((pairRange sp curD a).card : ℝ) := by
            intro f; simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib,
                Finset.sum_const, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
            ring
          rw [this (fun u => axisDeg sp.shiftK sp.offset u.1), this (fun u => axisDeg sp.shiftK sp.offset u.2)]
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_add_distrib]; ring
        rw [hrhs, Finset.mul_sum]
        apply Finset.sum_le_sum; intro u hu
        obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hu).1
        obtain ⟨_, _, hpr1⟩ := mem_primeBox.mp hp1; obtain ⟨_, _, hpr2⟩ := mem_primeBox.mp hp2
        rw [Real.log_mul (by exact_mod_cast hpr1.ne_zero) (by exact_mod_cast hpr2.ne_zero), mul_add]
        exact add_le_add (axisDeg_bounds hoff hp1).2 (axisDeg_bounds hoff hp2).2
      have hstep_pw : (((2 * sp.offset * (pairRange sp curD a).card +
          ∑ u ∈ pairRange sp curD a, (axisDeg sp.shiftK sp.offset u.1 + axisDeg sp.shiftK sp.offset u.2) : ℕ) : ℝ) *
          (2 ^ sp.shiftK : ℝ) +
          ((2 * 2 ^ sp.shiftK + 2 * syAxisErr : ℕ) : ℝ) * ((pairRange sp curD a).card : ℝ)) ≤
          (rawHiFun (codeOf sp.idxTbl a) : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ) := by
        dsimp only [rawHiFun, rawLoFun, cFun, dFun]
        rw [hgrp_eq.1, hgrp_eq.2]; push_cast
        have hm1 : ((2 * 2 ^ sp.shiftK + 2 * syAxisErr : ℕ) : ℝ) * ((pairRange sp curD a).card : ℝ) ≤
            (pw : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ) * ((pairRange sp curD a).card : ℝ) :=
          mul_le_mul_of_nonneg_right hpw_ge (by positivity)
        have hcast : ((2 * 2 ^ sp.shiftK + 2 * syAxisErr : ℕ) : ℝ) =
            2 * (2 ^ sp.shiftK : ℝ) + 2 * (syAxisErr : ℝ) := by push_cast; ring
        have heq_r : ((2 * (sp.offset : ℝ) * ((pairRange sp curD a).card : ℝ) +
            (∑ u ∈ pairRange sp curD a, ((axisDeg sp.shiftK sp.offset u.1 : ℝ) + (axisDeg sp.shiftK sp.offset u.2 : ℝ)))) * (2 ^ sp.hiSh : ℝ) +
            (pw : ℝ) * ((pairRange sp curD a).card : ℝ)) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ) =
            (2 * (sp.offset : ℝ) * ((pairRange sp curD a).card : ℝ) +
            (∑ u ∈ pairRange sp curD a, ((axisDeg sp.shiftK sp.offset u.1 : ℝ) + (axisDeg sp.shiftK sp.offset u.2 : ℝ)))) *
            ((2 ^ sp.hiSh : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ)) +
            (pw : ℝ) * (2 ^ (sp.shiftK - sp.hiSh) : ℝ) * ((pairRange sp curD a).card : ℝ) := by ring
        rw [heq_r, h2hi]; rw [hcast] at hm1
        convert add_le_add le_rfl hm1 using 1; ring
      exact ((mul_le_mul_of_nonneg_left hle_sum (by positivity)).trans hpr_le).trans hstep_pw
    rw [← hphi, ← bud2P_const bud (m / sD)]
    exact syHiAllowSub_sound (sp := sySpecWith sp sD bud) hphi0 hsD0 (by dsimp only [sySpecWith]; omega) hs38 hle_a hhi_sum

def OnWinGrid (w : SYWinSpec) (m : ℕ) : Prop :=
  w.jjStart ≤ m ∧ m ≤ w.jjEnd + w.kSup ∧ (m - w.jjStart) % w.kSup = 0

theorem onWinGrid_step {w : SYWinSpec} {j : ℕ}
    (hks : 0 < w.kSup) (_hdiv : (w.jjEnd - w.jjStart) % w.kSup = 0)
    (hg : OnWinGrid w j) (hle : j ≤ w.jjEnd) :
    OnWinGrid w (j + w.kSup) ∧ ∀ m, OnWinGrid w m → j ≤ m → m < j + w.kSup → m = j := by
  obtain ⟨hjS, _, hjM⟩ := hg
  have hnext_le : j + w.kSup ≤ w.jjEnd + w.kSup := Nat.add_le_add_right hle _
  have hnext_mod : (j + w.kSup - w.jjStart) % w.kSup = 0 := by
    have : j + w.kSup - w.jjStart = (j - w.jjStart) + w.kSup := by omega
    rw [this, Nat.add_mod_right]; exact hjM
  refine ⟨⟨by omega, hnext_le, hnext_mod⟩, fun m hm hjm hmlt => ?_⟩
  obtain ⟨u1, hu1⟩ := Nat.dvd_of_mod_eq_zero hjM
  obtain ⟨u2, hu2⟩ := Nat.dvd_of_mod_eq_zero hm.2.2
  have hlt_u : w.kSup * u2 < w.kSup * (u1 + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
  have hle_u : w.kSup * u1 ≤ w.kSup * u2 := by omega
  have hu2_lt : u2 < u1 + 1 := Nat.lt_of_mul_lt_mul_left hlt_u
  have hu1_le : u1 ≤ u2 := Nat.le_of_mul_le_mul_left hle_u hks
  have : u1 = u2 := by omega
  subst this; omega

theorem syLoCutFast_eq (sh off x : ℕ) :
    syLoCutFast sh (Nat.add (Nat.mul 2 off) 2) x = syLoCutA sh off x := rfl

theorem syHiCutFast_eq (sh off x : ℕ) :
    syHiCutFast sh (Nat.mul 2 off) x = syHiCut sh off x := rfl

theorem knotSub_raw_eq (sD u : ℕ) :
    Nat.add firstKnot (Nat.mul (Nat.div knotStep sD) u) = knotSub sD u := by
  unfold knotSub
  rw [nat_add_eq firstKnot, nat_mul_eq, nat_div_eq]

theorem advanceLoGrid_sound (h64Phi u64Phi maxJ : ℕ)
    (OnGrid : ℕ → Prop) (nextFn cutFn needFn : ℕ → ℕ) (curD rawLo : ℕ)
    (hstep : ∀ j, OnGrid j → j ≤ maxJ →
      OnGrid (nextFn j) ∧ j < nextFn j ∧ ∀ m, OnGrid m → j ≤ m → m < nextFn j → m = j) :
    ∀ (fuel j maxNeed : ℕ),
      OnGrid j → j ≤ maxJ → cutFn j = curD →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → Bool → α),
        (∀ j' c' ok,
          (ok = true →
            OnGrid j' ∧ j ≤ j' ∧
            (j' ≤ maxJ → c' = cutFn j') ∧
            ∃ M < 2 ^ 63, simdLe64 h64Phi (Nat.mul M u64Phi) rawLo = true ∧ maxNeed ≤ M ∧
              ∀ m, OnGrid m → j ≤ m → m < j' →
                m ≤ maxJ ∧ cutFn m = curD ∧ needFn m ≤ M) →
          P (k j' c' ok)) →
        P (advanceLoGrid h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo fuel j maxNeed k) := by
  intro fuel; induction fuel with
  | zero =>
    intro j maxNeed hg hj hcut α P k hk
    change P (forceSmall (cutFn j) fun c =>
      k j c (Nat.blt maxNeed (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed u64Phi) rawLo))
    rw [forceSmall_eq]
    refine hk j (cutFn j) _ fun hok => ?_
    simp only [Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq 63] at hok
    exact ⟨hg, le_rfl, fun _ => rfl, maxNeed, hok.1, hok.2, le_rfl, fun m _ h1 h2 => by omega⟩
  | succ fuel ih =>
    intro j maxNeed hg hj hcut α P k hk
    change P (
      forceSmall (maxFast maxNeed (needFn j)) fun maxNeed' =>
      forceSmall (nextFn j) fun j1 =>
      Bool.rec
        (k j1 0 (Nat.blt maxNeed' (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed' u64Phi) rawLo))
        (forceSmall (cutFn j1) fun cut1 =>
         Bool.rec
           (k j1 cut1 (Nat.blt maxNeed' (Nat.shiftLeft 1 63) && simdLe64 h64Phi (Nat.mul maxNeed' u64Phi) rawLo))
           (brk (advanceLoGrid h64Phi u64Phi maxJ nextFn cutFn needFn curD rawLo fuel j1 maxNeed' k))
           (Nat.beq cut1 curD))
        (Nat.ble j1 maxJ))
    simp only [forceSmall_eq, brk_eq, maxFast_eq]
    obtain ⟨hg1, hjlt1, hnogap⟩ := hstep j hg hj
    set mn' := Nat.max maxNeed (needFn j)
    have hmn1 : maxNeed ≤ mn' := nat_le_max_left _ _
    have hmn2 : needFn j ≤ mn' := nat_le_max_right _ _
    by_cases hj1 : nextFn j ≤ maxJ
    · rw [show Nat.ble (nextFn j) maxJ = true from Nat.ble_eq.mpr hj1]; dsimp only
      by_cases hc1 : cutFn (nextFn j) = curD
      · rw [show Nat.beq (cutFn (nextFn j)) curD = true from Nat.beq_eq.mpr hc1]; dsimp only
        refine ih (nextFn j) mn' hg1 hj1 hc1 P k fun j' c' ok hrec => hk j' c' ok fun hok => ?_
        obtain ⟨hgj', hj1j', hcut', M, hM63, hsimd, hmnM, hall⟩ := hrec hok
        refine ⟨hgj', by omega, hcut', M, hM63, hsimd, hmn1.trans hmnM, fun m hgm hjm hmj' => ?_⟩
        by_cases hlt1 : m < nextFn j
        · have heq := hnogap m hgm hjm hlt1; subst heq; exact ⟨hj, hcut, hmn2.trans hmnM⟩
        · exact hall m hgm (by omega) hmj'
      · rw [show Nat.beq (cutFn (nextFn j)) curD = false from Bool.eq_false_iff.mpr fun h => hc1 (Nat.beq_eq.mp h)]; dsimp only
        refine hk (nextFn j) (cutFn (nextFn j)) _ fun hok => ?_
        simp only [Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq 63] at hok
        refine ⟨hg1, by omega, fun _ => rfl, mn', hok.1, hok.2, hmn1, fun m hgm hjm hlt1 => ?_⟩
        have heq := hnogap m hgm hjm hlt1; subst heq; exact ⟨hj, hcut, hmn2⟩
    · rw [show Nat.ble (nextFn j) maxJ = false from Bool.eq_false_iff.mpr fun h => hj1 (Nat.ble_eq.mp h)]; dsimp only
      refine hk (nextFn j) 0 _ fun hok => ?_
      simp only [Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq 63] at hok
      refine ⟨hg1, by omega, fun h => False.elim (hj1 h), mn', hok.1, hok.2, hmn1, fun m hgm hjm hlt1 => ?_⟩
      have heq := hnogap m hgm hjm hlt1; subst heq; exact ⟨hj, hcut, hmn2⟩

theorem advanceLoMax_sound (sp : SYSpec) (w : SYWinSpec) (den shLo curD rawLo : ℕ)
    (hks : 0 < w.kSup) (hdiv : (w.jjEnd - w.jjStart) % w.kSup = 0) :
    let stepX := Nat.div knotStep w.sD
    let twoOff2 := Nat.add (Nat.mul 2 sp.offset) 2
    ∀ (fuel j maxNeed : ℕ),
      OnWinGrid w j → j ≤ w.jjEnd → syLoCutA sp.shiftK sp.offset (knotSub w.sD j) = curD →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → Bool → α),
        (∀ j' c' ok,
          (ok = true →
            OnWinGrid w j' ∧ j ≤ j' ∧
            (j' ≤ w.jjEnd → c' = syLoCutA sp.shiftK sp.offset (knotSub w.sD j')) ∧
            ∃ M < 2 ^ 63,
              simdLe64 sp.h64Phi (Nat.mul M sp.u64Phi) rawLo = true ∧ maxNeed ≤ M ∧
              ∀ m, OnWinGrid w m → j ≤ m → m < j' →
                m ≤ w.jjEnd ∧ syLoCutA sp.shiftK sp.offset (knotSub w.sD m) = curD ∧
                syLoNeedWin w den shLo m ≤ M) →
          P (k j' c' ok)) →
        P (advanceLoMax sp w den shLo stepX twoOff2 curD rawLo fuel j maxNeed k) := by
  dsimp only
  have hcut_eq (u : ℕ) :
      syLoCutFast sp.shiftK (Nat.add (Nat.mul 2 sp.offset) 2)
        (Nat.add firstKnot (Nat.mul (Nat.div knotStep w.sD) u)) =
      syLoCutA sp.shiftK sp.offset (knotSub w.sD u) := by
    rw [syLoCutFast_eq, knotSub_raw_eq]
  intro fuel j maxNeed hg hj hcut α P k hk
  refine advanceLoGrid_sound sp.h64Phi sp.u64Phi w.jjEnd (OnWinGrid w)
    (fun u => Nat.add u w.kSup)
    (fun u => syLoCutFast sp.shiftK (Nat.add (Nat.mul 2 sp.offset) 2)
      (Nat.add firstKnot (Nat.mul (Nat.div knotStep w.sD) u)))
    (syLoNeedWin w den shLo) curD rawLo
    (fun u hgu hleu => by
      rw [nat_add_eq]
      obtain ⟨hg1, hng⟩ := onWinGrid_step hks hdiv hgu hleu
      exact ⟨hg1, Nat.lt_add_of_pos_right hks, hng⟩)
    fuel j maxNeed hg hj (by rw [hcut_eq]; exact hcut) P k
    fun j' c' ok hrec => hk j' c' ok fun hok => ?_
  obtain ⟨hg', hjj', hc', M, hM63, hsimd, hmn, hall⟩ := hrec hok
  refine ⟨hg', hjj', fun hle => (hc' hle).trans (hcut_eq j'), M, hM63, hsimd, hmn,
    fun m hgm hjm hmj' => ?_⟩
  obtain ⟨hm1, hm2, hm3⟩ := hall m hgm hjm hmj'
  exact ⟨hm1, (hcut_eq m).symm.trans hm2, hm3⟩

theorem advanceHiGrid_sound (h64Phi u64Phi maxJ : ℕ)
    (OnGrid : ℕ → Prop) (nextFn cutFn allowFn : ℕ → ℕ) (curD rawHi : ℕ)
    (hstep : ∀ j, OnGrid j → j ≤ maxJ →
      OnGrid (nextFn j) ∧ j < nextFn j ∧ ∀ m, OnGrid m → j ≤ m → m < nextFn j → m = j) :
    ∀ (fuel j minAllow : ℕ) (all63 : Bool),
      OnGrid j → j ≤ maxJ → cutFn j = curD →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → Bool → α),
        (∀ j' c' ok,
          (ok = true →
            all63 = true ∧ OnGrid j' ∧ j ≤ j' ∧
            (j' ≤ maxJ → c' = cutFn j') ∧
            ∃ M ≤ minAllow, simdLe64 h64Phi rawHi (Nat.mul M u64Phi) = true ∧
              ∀ m, OnGrid m → j ≤ m → m < j' →
                m ≤ maxJ ∧ cutFn m = curD ∧ M ≤ allowFn m ∧ allowFn m < 2 ^ 63) →
          P (k j' c' ok)) →
        P (advanceHiGrid h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi fuel j minAllow all63 k) := by
  intro fuel; induction fuel with
  | zero =>
    intro j minAllow all63 hg hj hcut α P k hk
    change P (forceSmall (cutFn j) fun c =>
      k j c (all63 && simdLe64 h64Phi rawHi (Nat.mul minAllow u64Phi)))
    rw [forceSmall_eq]
    refine hk j (cutFn j) _ fun hok => ?_
    simp only [Bool.and_eq_true] at hok
    exact ⟨hok.1, hg, le_rfl, fun _ => rfl, minAllow, le_rfl, hok.2, fun m _ h1 h2 => by omega⟩
  | succ fuel ih =>
    intro j minAllow all63 hg hj hcut α P k hk
    change P (
      forceSmall (allowFn j) fun alw =>
      let all63' := all63 && Nat.blt alw (Nat.shiftLeft 1 63)
      forceSmall (minFast minAllow alw) fun minAllow' =>
      forceSmall (nextFn j) fun j1 =>
      Bool.rec
        (k j1 0 (all63' && simdLe64 h64Phi rawHi (Nat.mul minAllow' u64Phi)))
        (forceSmall (cutFn j1) fun cut1 =>
         Bool.rec
           (k j1 cut1 (all63' && simdLe64 h64Phi rawHi (Nat.mul minAllow' u64Phi)))
           (brk (advanceHiGrid h64Phi u64Phi maxJ nextFn cutFn allowFn curD rawHi fuel j1 minAllow' all63' k))
           (Nat.beq cut1 curD))
        (Nat.ble j1 maxJ))
    simp only [forceSmall_eq, brk_eq, minFast_eq]
    obtain ⟨hg1, hjlt1, hnogap⟩ := hstep j hg hj
    set alw := allowFn j
    set ma' := Nat.min minAllow alw
    have hma1 : ma' ≤ minAllow := by dsimp only [ma']; unfold Nat.min; exact Nat.min_le_left _ _
    have hma2 : ma' ≤ alw := by dsimp only [ma']; unfold Nat.min; exact Nat.min_le_right _ _
    by_cases hj1 : nextFn j ≤ maxJ
    · rw [show Nat.ble (nextFn j) maxJ = true from Nat.ble_eq.mpr hj1]; dsimp only
      by_cases hc1 : cutFn (nextFn j) = curD
      · rw [show Nat.beq (cutFn (nextFn j)) curD = true from Nat.beq_eq.mpr hc1]; dsimp only
        refine ih (nextFn j) ma' (all63 && Nat.blt alw (Nat.shiftLeft 1 63)) hg1 hj1 hc1 P k fun j' c' ok hrec => hk j' c' ok fun hok => ?_
        obtain ⟨ha63', hgj', hj1j', hcut', M, hMma, hsimd, hall⟩ := hrec hok
        simp only [Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq 63] at ha63'
        refine ⟨ha63'.1, hgj', by omega, hcut', M, hMma.trans hma1, hsimd, fun m hgm hjm hmj' => ?_⟩
        by_cases hlt1 : m < nextFn j
        · have heq := hnogap m hgm hjm hlt1; subst heq; exact ⟨hj, hcut, hMma.trans hma2, ha63'.2⟩
        · exact hall m hgm (by omega) hmj'
      · rw [show Nat.beq (cutFn (nextFn j)) curD = false from Bool.eq_false_iff.mpr fun h => hc1 (Nat.beq_eq.mp h)]; dsimp only
        refine hk (nextFn j) (cutFn (nextFn j)) _ fun hok => ?_
        simp only [Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq 63] at hok
        refine ⟨hok.1.1, hg1, by omega, fun _ => rfl, ma', hma1, hok.2, fun m hgm hjm hlt1 => ?_⟩
        have heq := hnogap m hgm hjm hlt1; subst heq; exact ⟨hj, hcut, hma2, hok.1.2⟩
    · rw [show Nat.ble (nextFn j) maxJ = false from Bool.eq_false_iff.mpr fun h => hj1 (Nat.ble_eq.mp h)]; dsimp only
      refine hk (nextFn j) 0 _ fun hok => ?_
      simp only [Bool.and_eq_true, Nat.blt_eq, shiftLeft_one_eq 63] at hok
      refine ⟨hok.1.1, hg1, by omega, fun h => False.elim (hj1 h), ma', hma1, hok.2, fun m hgm hjm hlt1 => ?_⟩
      have heq := hnogap m hgm hjm hlt1; subst heq; exact ⟨hj, hcut, hma2, hok.1.2⟩

theorem advanceHiMin_sound (sp : SYSpec) (w : SYWinSpec) (curD rawHi : ℕ)
    (hks : 0 < w.kSup) (hdiv : (w.jjEnd - w.jjStart) % w.kSup = 0) :
    let den := Nat.mul (Nat.mul (Nat.mul sp.phi w.sD) w.sD) mDen
    let shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
    let stepX := Nat.div knotStep w.sD
    let twoOff := Nat.mul 2 sp.offset
    ∀ (fuel j minAllow : ℕ) (all63 : Bool),
      OnWinGrid w j → j ≤ w.jjEnd → syHiCut sp.shiftK sp.offset (knotSub w.sD j) = curD →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → Bool → α),
        (∀ j' c' ok,
          (ok = true →
            all63 = true ∧ OnWinGrid w j' ∧ j ≤ j' ∧
            (j' ≤ w.jjEnd → c' = syHiCut sp.shiftK sp.offset (knotSub w.sD j')) ∧
            ∃ M ≤ minAllow, simdLe64 sp.h64Phi rawHi (Nat.mul M sp.u64Phi) = true ∧
              ∀ m, OnWinGrid w m → j ≤ m → m < j' →
                m ≤ w.jjEnd ∧ syHiCut sp.shiftK sp.offset (knotSub w.sD m) = curD ∧
                M ≤ syHiAllowWin w den shHi m ∧ syHiAllowWin w den shHi m < 2 ^ 63) →
          P (k j' c' ok)) →
        P (advanceHiMin sp w den shHi stepX twoOff curD rawHi fuel j minAllow all63 k) := by
  dsimp only
  have hcut_eq (u : ℕ) :
      syHiCutFast sp.shiftK (Nat.mul 2 sp.offset)
        (Nat.add firstKnot (Nat.mul (Nat.div knotStep w.sD) u)) =
      syHiCut sp.shiftK sp.offset (knotSub w.sD u) := by
    rw [syHiCutFast_eq, knotSub_raw_eq]
  intro fuel j minAllow all63 hg hj hcut α P k hk
  refine advanceHiGrid_sound sp.h64Phi sp.u64Phi w.jjEnd (OnWinGrid w)
    (fun u => Nat.add u w.kSup)
    (fun u => syHiCutFast sp.shiftK (Nat.mul 2 sp.offset)
      (Nat.add firstKnot (Nat.mul (Nat.div knotStep w.sD) u)))
    (syHiAllowWin w (Nat.mul (Nat.mul (Nat.mul sp.phi w.sD) w.sD) mDen) (Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK))
    curD rawHi
    (fun u hgu hleu => by
      rw [nat_add_eq]
      obtain ⟨hg1, hng⟩ := onWinGrid_step hks hdiv hgu hleu
      exact ⟨hg1, Nat.lt_add_of_pos_right hks, hng⟩)
    fuel j minAllow all63 hg hj (by rw [hcut_eq]; exact hcut) P k
    fun j' c' ok hrec => hk j' c' ok fun hok => ?_
  obtain ⟨ha63, hg', hjj', hc', M, hMma, hsimd, hall⟩ := hrec hok
  refine ⟨ha63, hg', hjj', fun hle => (hc' hle).trans (hcut_eq j'), M, hMma, hsimd,
    fun m hgm hjm hmj' => ?_⟩
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hall m hgm hjm hmj'
  exact ⟨hm1, (hcut_eq m).symm.trans hm2, hm3, hm4⟩

def SYWinCursorInv (sp : SYSpec) (w : SYWinSpec) (curD cntV degV jLo loCut jHi hiCut : ℕ) : Prop :=
  cntV = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range curD, pairCount sp D c) ∧
  degV = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range curD, D * pairCount sp D c) ∧
  OnWinGrid w jLo ∧ OnWinGrid w jHi ∧
  (jLo ≤ w.jjEnd → loCut = syLoCutA sp.shiftK sp.offset (knotSub w.sD jLo)) ∧
  (jHi ≤ w.jjEnd → hiCut = syHiCut sp.shiftK sp.offset (knotSub w.sD jHi)) ∧
  (∀ jj, OnWinGrid w jj → jj < jLo → ∀ a < sp.q, a.Coprime sp.q →
    mValSub w.sD jj / (sp.q.totient : ℝ) - (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS) : ℝ) ≤
      (∑ u ∈ largePairs (knotSub w.sD jj) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2) ∧
  (∀ jj, OnWinGrid w jj → jj < jHi → ∀ a < sp.q, a.Coprime sp.q →
    (∑ u ∈ largePairs (knotSub w.sD jj) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
      mValSub w.sD jj / (sp.q.totient : ℝ) + (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS) : ℝ))

theorem tailScanWinF_sound (ht : LogTableOK) (hcard : primeBox.card ≤ 330000)
    {sp : SYSpec} (hsp : sySpecOk sp = true) {w : SYWinSpec}
    (hsD0 : 0 < w.sD) (hsDdvd : w.sD ∣ knotStep)
    (hks : 0 < w.kSup) (hdiv : (w.jjEnd - w.jjStart) % w.kSup = 0)
    (hjEnd : w.jjEnd ≤ w.sD * knotCount) (d : ℕ) :
    let degBits := Nat.mul sySlotW sp.K
    let B := 2 ^ degBits
    let pw := syPw sp.shiftK sp.hiSh
    let den := Nat.mul (Nat.mul (Nat.mul sp.phi w.sD) w.sD) mDen
    let shLo := Nat.sub 49 sp.shiftK
    let shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
    let stepX := Nat.div knotStep w.sD
    let twoOff := Nat.mul 2 sp.offset
    let twoOff2 := Nat.add twoOff 2
    ∀ (curD chunk cntV degV jLo loCut jHi hiCut : ℕ),
      curD + 2 ^ d ≤ 2 ^ (24 - sp.hiSh) →
      chunk = basePoly B (2 ^ d) (fun m => sliceVal sp (curD + m)) →
      SYWinCursorInv sp w curD cntV degV jLo loCut jHi hiCut →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → α),
        (∀ cnt' deg' jLo' loCut' jHi' hiCut' ok,
          (ok = true →
            OnWinGrid w jLo' ∧ OnWinGrid w jHi' ∧
            (∀ jj, OnWinGrid w jj → jj < jLo' → ∀ a < sp.q, a.Coprime sp.q →
              mValSub w.sD jj / (sp.q.totient : ℝ) - (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS) : ℝ) ≤
                (∑ u ∈ largePairs (knotSub w.sD jj) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2) ∧
            (∀ jj, OnWinGrid w jj → jj < jHi' → ∀ a < sp.q, a.Coprime sp.q →
              (∑ u ∈ largePairs (knotSub w.sD jj) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
                mValSub w.sD jj / (sp.q.totient : ℝ) + (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS) : ℝ)) ∧
            ((jLo' ≤ w.jjEnd ∨ jHi' ≤ w.jjEnd) → SYWinCursorInv sp w (curD + 2 ^ d) cnt' deg' jLo' loCut' jHi' hiCut')) →
          P (k cnt' deg' jLo' loCut' jHi' hiCut' ok)) →
        P (tailScanWinF sp w pw degBits den shLo shHi stepX twoOff twoOff2 d curD chunk cntV degV jLo loCut jHi hiCut k) := by
  dsimp only
  set degBits := Nat.mul sySlotW sp.K
  set B := 2 ^ degBits
  set pw := syPw sp.shiftK sp.hiSh
  set den := Nat.mul (Nat.mul (Nat.mul sp.phi w.sD) w.sD) mDen
  set shLo := Nat.sub 49 sp.shiftK
  set shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
  set stepX := Nat.div knotStep w.sD
  set twoOff := Nat.mul 2 sp.offset
  set twoOff2 := Nat.add twoOff 2
  induction d with
  | zero =>
    intro curD chunk cntV degV jLo loCut jHi hiCut hDLim hchunk hInv α P k hk
    obtain ⟨hcnt, hdeg, hgLo, hgHi, hloCut, hhiCut, hprevLo, hprevHi⟩ := hInv
    change P (
      forceNat (Bool.rec (Nat.add cntV chunk) cntV (Nat.beq chunk 0)) fun cntV' =>
      forceNat (Bool.rec (Nat.add degV (Nat.mul chunk curD)) degV (Nat.beq chunk 0)) fun degV' =>
      let needLo := Nat.ble jLo w.jjEnd && Nat.beq loCut curD
      let needHi := Nat.ble jHi w.jjEnd && Nat.beq hiCut curD
      Bool.rec (k cntV' degV' jLo loCut jHi hiCut true)
        (forceNat (fold3D64 sp.m0 sp.m1 sp.m2 cntV') fun cF =>
         forceNat (fold3D64 sp.m0 sp.m1 sp.m2 degV') fun dF =>
         forceNat (Nat.add (Nat.mul twoOff cF) dF) fun rawLo =>
         Bool.rec
           (forceNat (Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)) fun rawHi =>
            advanceHiMin sp w den shHi stepX twoOff curD rawHi 256 jHi (Nat.shiftLeft 1 63) true fun jHi' hiCut' okHi =>
              k cntV' degV' jLo loCut jHi' hiCut' okHi)
           (advanceLoMax sp w den shLo stepX twoOff2 curD rawLo 256 jLo 0 fun jLo' loCut' okLo =>
             Bool.rec
               (k cntV' degV' jLo' loCut' jHi hiCut false)
               (Bool.rec
                 (k cntV' degV' jLo' loCut' jHi hiCut true)
                 (forceNat (Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)) fun rawHi =>
                  advanceHiMin sp w den shHi stepX twoOff curD rawHi 256 jHi (Nat.shiftLeft 1 63) true fun jHi' hiCut' okHi =>
                    k cntV' degV' jLo' loCut' jHi' hiCut' okHi)
                 needHi)
               okLo)
           needLo)
        (needLo || needHi))
    simp only [forceNat_eq, add_if_nz_eq, add_mul_if_nz_eq]
    have hchunk_eq : chunk = sliceVal sp curD := by rw [hchunk]; unfold basePoly; simp
    have hcnt' : Nat.add cntV chunk = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range (curD + 1), pairCount sp D c) := by
      change cntV + chunk = _; rw [hcnt, hchunk_eq]; unfold sliceVal; rw [slotSum_add]
      exact slotSum_congr fun c _ => (Finset.sum_range_succ (fun D => pairCount sp D c) curD).symm
    have hdeg' : Nat.add degV (Nat.mul chunk curD) =
        slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range (curD + 1), D * pairCount sp D c) := by
      change degV + chunk * curD = _; rw [hdeg, hchunk_eq]; unfold sliceVal; rw [slotSum_mul, slotSum_add]
      exact slotSum_congr fun c _ => by rw [Finset.sum_range_succ (fun D => D * pairCount sp D c) curD, Nat.mul_comm curD]
    have hcurD1 : curD + 1 ≤ 2 ^ (24 - sp.hiSh) := by simpa only [pow_zero] using hDLim
    obtain ⟨hLeafLo, hLeafHi⟩ := tailLeafVec_sound ht hcard hsp hcurD1 hcnt' hdeg'
    cases hNL : (Nat.ble jLo w.jjEnd && Nat.beq loCut curD) <;>
    cases hNH : (Nat.ble jHi w.jjEnd && Nat.beq hiCut curD)
    · simp only [Bool.or_false]
      exact hk _ _ jLo loCut jHi hiCut true fun _ =>
        ⟨hgLo, hgHi, hprevLo, hprevHi, fun _ => ⟨hcnt', hdeg', hgLo, hgHi, hloCut, hhiCut, hprevLo, hprevHi⟩⟩
    · simp only [Bool.false_or]
      have hNH' := hNH; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hNH'
      have hcutHi : syHiCut sp.shiftK sp.offset (knotSub w.sD jHi) = curD := (hhiCut hNH'.1).symm.trans hNH'.2
      refine advanceHiMin_sound sp w curD _ hks hdiv 256 jHi (Nat.shiftLeft 1 63) true hgHi hNH'.1 hcutHi P _ fun jHi' hiCut' okHi hHi => ?_
      refine hk _ _ jLo loCut jHi' hiCut' okHi fun htrue => ?_
      obtain ⟨_, hgHi', hjHi_le', hcutHi', M, _, hsimd, hall⟩ := hHi htrue
      have hnewHi : ∀ jj, OnWinGrid w jj → jj < jHi' → ∀ a < sp.q, a.Coprime sp.q →
          (∑ u ∈ largePairs (knotSub w.sD jj) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
            mValSub w.sD jj / (sp.q.totient : ℝ) + (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS) : ℝ) := by
        intro jj hgj hlt a ha hcop
        by_cases hprev : jj < jHi
        · exact hprevHi jj hgj hprev a ha hcop
        · obtain ⟨hmEnd, hmCut, hMalw, halw63⟩ := hall jj hgj (by omega) hlt
          rw [syHiAllowWin_eq_sub sp w jj] at hMalw halw63
          exact hLeafHi (hMalw.trans_lt halw63) hsimd hsD0 hsDdvd (hmEnd.trans hjEnd) hmCut hMalw a ha hcop
      exact ⟨hgLo, hgHi', hprevLo, hnewHi, fun _ => ⟨hcnt', hdeg', hgLo, hgHi', hloCut, hcutHi', hprevLo, hnewHi⟩⟩
    · simp only [Bool.true_or]
      have hNL' := hNL; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hNL'
      have hcutLo : syLoCutA sp.shiftK sp.offset (knotSub w.sD jLo) = curD := (hloCut hNL'.1).symm.trans hNL'.2
      refine advanceLoMax_sound sp w den shLo curD _ hks hdiv 256 jLo 0 hgLo hNL'.1 hcutLo P _ fun jLo' loCut' okLo hLo => ?_
      cases okLo with
      | false => dsimp only; exact hk _ _ jLo' loCut' jHi hiCut false (fun h => by cases h)
      | true =>
        dsimp only
        refine hk _ _ jLo' loCut' jHi hiCut true fun _ => ?_
        obtain ⟨hgLo', _, hcutLo', M, hM63', hsimd, _, hall⟩ := hLo rfl
        have hnewLo : ∀ jj, OnWinGrid w jj → jj < jLo' → ∀ a < sp.q, a.Coprime sp.q →
            mValSub w.sD jj / (sp.q.totient : ℝ) - (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS) : ℝ) ≤
              (∑ u ∈ largePairs (knotSub w.sD jj) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 := by
          intro jj hgj hlt a ha hcop
          by_cases hprev : jj < jLo
          · exact hprevLo jj hgj hprev a ha hcop
          · obtain ⟨hmEnd, hmCut, hneedM⟩ := hall jj hgj (by omega) hlt
            rw [syLoNeedWin_eq_sub sp w jj] at hneedM
            exact hLeafLo hM63' hsimd hsD0 hsDdvd (hmEnd.trans hjEnd) hmCut hneedM a ha hcop
        exact ⟨hgLo', hgHi, hnewLo, hprevHi, fun _ => ⟨hcnt', hdeg', hgLo', hgHi, hcutLo', hhiCut, hnewLo, hprevHi⟩⟩
    · simp only [Bool.true_or]
      have hNL' := hNL; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hNL'
      have hNH' := hNH; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hNH'
      have hcutLo : syLoCutA sp.shiftK sp.offset (knotSub w.sD jLo) = curD := (hloCut hNL'.1).symm.trans hNL'.2
      have hcutHi : syHiCut sp.shiftK sp.offset (knotSub w.sD jHi) = curD := (hhiCut hNH'.1).symm.trans hNH'.2
      refine advanceLoMax_sound sp w den shLo curD _ hks hdiv 256 jLo 0 hgLo hNL'.1 hcutLo P _ fun jLo' loCut' okLo hLo => ?_
      cases okLo with
      | false => dsimp only; exact hk _ _ jLo' loCut' jHi hiCut false (fun h => by cases h)
      | true =>
        dsimp only
        refine advanceHiMin_sound sp w curD _ hks hdiv 256 jHi (Nat.shiftLeft 1 63) true hgHi hNH'.1 hcutHi P _ fun jHi' hiCut' okHi hHi => ?_
        refine hk _ _ jLo' loCut' jHi' hiCut' okHi fun htrue => ?_
        obtain ⟨hgLo', _, hcutLo', MLo, hMLo63', hsimdLo, _, hallLo⟩ := hLo rfl
        obtain ⟨_, hgHi', _, hcutHi', MHi, _, hsimdHi, hallHi⟩ := hHi htrue
        have hnewLo : ∀ jj, OnWinGrid w jj → jj < jLo' → ∀ a < sp.q, a.Coprime sp.q →
            mValSub w.sD jj / (sp.q.totient : ℝ) - (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS) : ℝ) ≤
              (∑ u ∈ largePairs (knotSub w.sD jj) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 := by
          intro jj hgj hlt a ha hcop
          by_cases hprev : jj < jLo
          · exact hprevLo jj hgj hprev a ha hcop
          · obtain ⟨hmEnd, hmCut, hneedM⟩ := hallLo jj hgj (by omega) hlt
            rw [syLoNeedWin_eq_sub sp w jj] at hneedM
            exact hLeafLo hMLo63' hsimdLo hsD0 hsDdvd (hmEnd.trans hjEnd) hmCut hneedM a ha hcop
        have hnewHi : ∀ jj, OnWinGrid w jj → jj < jHi' → ∀ a < sp.q, a.Coprime sp.q →
            (∑ u ∈ largePairs (knotSub w.sD jj) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
              mValSub w.sD jj / (sp.q.totient : ℝ) + (bud2P w.b0 w.s1 w.b1 w.s2 (jj / w.sD - w.jBaseS) : ℝ) := by
          intro jj hgj hlt a ha hcop
          by_cases hprev : jj < jHi
          · exact hprevHi jj hgj hprev a ha hcop
          · obtain ⟨hmEnd, hmCut, hMalw, halw63⟩ := hallHi jj hgj (by omega) hlt
            rw [syHiAllowWin_eq_sub sp w jj] at hMalw halw63
            exact hLeafHi (hMalw.trans_lt halw63) hsimdHi hsD0 hsDdvd (hmEnd.trans hjEnd) hmCut hMalw a ha hcop
        exact ⟨hgLo', hgHi', hnewLo, hnewHi, fun _ => ⟨hcnt', hdeg', hgLo', hgHi', hcutLo', hcutHi', hnewLo, hnewHi⟩⟩
  | succ d ih =>
    intro curD chunk cntV degV jLo loCut jHi hiCut hDLim hchunk hInv α P k hk
    change P (let half := Nat.shiftLeft 1 d
      let halfBits := Nat.mul degBits half
      forceNat (Nat.land chunk (Nat.sub (Nat.shiftLeft 1 halfBits) 1)) fun loChunk =>
      forceNat (Nat.shiftRight chunk halfBits) fun hiChunk =>
      brk (tailScanWinF sp w pw degBits den shLo shHi stepX twoOff twoOff2 d curD loChunk cntV degV jLo loCut jHi hiCut fun cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 ok1 =>
        Bool.rec (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 false)
          (Bool.rec
            (brk (tailScanWinF sp w pw degBits den shLo shHi stepX twoOff twoOff2 d (Nat.add curD half) hiChunk cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 k))
            (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 true)
            (Nat.blt w.jjEnd jLo1 && Nat.blt w.jjEnd jHi1))
          ok1))
    dsimp only; simp only [forceNat_eq, brk_eq, shiftLeft_one_eq]
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hB_pow : 2 ^ (degBits * 2 ^ d) = B ^ (2 ^ d) := by dsimp only [B]; rw [← pow_mul]
    have hmod_div := basePoly_mod_div (B := B) (n := 2 ^ d) (m := 2 ^ d)
      (f := fun m => sliceVal sp (curD + m)) (Nat.two_pow_pos _) (fun i _ => sliceVal_lt_B hcard sp _)
    have hlo_eq : Nat.land chunk (Nat.sub (2 ^ (Nat.mul degBits (2 ^ d))) 1) =
        basePoly B (2 ^ d) (fun m => sliceVal sp (curD + m)) := by
      rw [nat_mul_eq]
      change chunk &&& (2 ^ (degBits * 2 ^ d) - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hB_pow, hchunk, hpow2]; exact hmod_div.1
    have hhi_eq : Nat.shiftRight chunk (Nat.mul degBits (2 ^ d)) =
        basePoly B (2 ^ d) (fun m => sliceVal sp (curD + 2 ^ d + m)) := by
      rw [nat_mul_eq]; change chunk >>> (degBits * 2 ^ d) = _
      rw [Nat.shiftRight_eq_div_pow, hB_pow, hchunk, hpow2, hmod_div.2]
      unfold basePoly; apply Finset.sum_congr rfl; intro m _; dsimp only; rw [Nat.add_assoc]
    have hD1 : curD + 2 ^ d ≤ 2 ^ (24 - sp.hiSh) :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right (2 ^ d) (2 ^ d)) curD) (hpow2 ▸ hDLim)
    have hD2 : curD + 2 ^ d + 2 ^ d ≤ 2 ^ (24 - sp.hiSh) := by rw [Nat.add_assoc, ← hpow2]; exact hDLim
    refine ih curD _ cntV degV jLo loCut jHi hiCut hD1 hlo_eq hInv P _ fun cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 ok1 h1 => ?_
    cases ok1 with
    | false => exact hk _ _ _ _ _ _ false (fun h => by cases h)
    | true =>
      obtain ⟨hgLo1, hgHi1, hLo1, hHi1, hInv1⟩ := h1 rfl
      cases hdone : (Nat.blt w.jjEnd jLo1 && Nat.blt w.jjEnd jHi1) with
      | true =>
        simp only [Bool.and_eq_true, Nat.blt_eq] at hdone
        exact hk _ _ _ _ _ _ true (fun _ => ⟨hgLo1, hgHi1, hLo1, hHi1, fun h => by omega⟩)
      | false =>
        dsimp only; rw [nat_add_eq]
        have hnot : jLo1 ≤ w.jjEnd ∨ jHi1 ≤ w.jjEnd := by
          by_contra! hboth
          have : (Nat.blt w.jjEnd jLo1 && Nat.blt w.jjEnd jHi1) = true :=
            Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr hboth.1, Nat.blt_eq.mpr hboth.2⟩
          rw [this] at hdone; cases hdone
        exact ih (curD + 2 ^ d) _ cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 hD2 hhi_eq (hInv1 hnot) P k
          (fun cnt2 deg2 jLo2 loCut2 jHi2 hiCut2 ok2 h2 =>
            hk _ _ _ _ _ _ ok2 fun htrue => by
              obtain ⟨hgLo2, hgHi2, hLo2, hHi2, hInv2⟩ := h2 htrue
              exact ⟨hgLo2, hgHi2, hLo2, hHi2, fun hn => by simpa only [Nat.add_assoc, hpow2] using hInv2 hn⟩)

def OnBud4Grid (m : ℕ) : Prop :=
  m ≤ 18163 ∧ (9122 ≤ m → m ≤ 12578 → (m - 9122) % 2 = 0) ∧ (12578 ≤ m → m ≤ 18162 → (m - 12578) % 4 = 0)

set_option maxRecDepth 65536 in
theorem onBud4Grid_step {j : ℕ} (hg : OnBud4Grid j) (hle : j ≤ knotCount) :
    OnBud4Grid (nextGrid124 j) ∧ j < nextGrid124 j ∧ ∀ m, OnBud4Grid m → j ≤ m → m < nextGrid124 j → m = j := by
  unfold knotCount at hle
  obtain ⟨_, h2, h4⟩ := hg
  unfold nextGrid124
  by_cases h9 : j < 9122
  · rw [show Nat.blt j 9122 = true from Nat.blt_eq.mpr h9]; dsimp only
    rw [nat_add_eq]
    refine ⟨⟨by omega, fun ha _ => by omega, fun ha _ => by omega⟩, by omega, fun m _ _ _ => by omega⟩
  · rw [show Nat.blt j 9122 = false from Bool.eq_false_iff.mpr fun h => h9 (Nat.blt_eq.mp h)]; dsimp only
    by_cases h12 : j < 12578
    · rw [show Nat.blt j 12578 = true from Nat.blt_eq.mpr h12]; dsimp only
      rw [nat_add_eq]
      have hj2 := h2 (by omega) (by omega)
      refine ⟨⟨by omega, fun _ _ => by omega, fun ha _ => by omega⟩, by omega, fun m hm _ _ => ?_⟩
      have hm2 := hm.2.1 (by omega) (by omega)
      omega
    · rw [show Nat.blt j 12578 = false from Bool.eq_false_iff.mpr fun h => h12 (Nat.blt_eq.mp h)]; dsimp only
      by_cases h18 : j < 18162
      · rw [show Nat.blt j 18162 = true from Nat.blt_eq.mpr h18]; dsimp only
        rw [nat_add_eq]
        have hj4 := h4 (by omega) (by omega)
        refine ⟨⟨by omega, fun _ hb => by omega, fun _ _ => by omega⟩, by omega, fun m hm _ _ => ?_⟩
        have hm4 := hm.2.2 (by omega) (by omega)
        omega
      · rw [show Nat.blt j 18162 = false from Bool.eq_false_iff.mpr fun h => h18 (Nat.blt_eq.mp h)]; dsimp only
        refine ⟨⟨by omega, fun _ hb => by omega, fun _ hb => by omega⟩, by omega, fun m _ _ _ => by omega⟩

theorem advanceLoBud4_sound (sp : SYSpec) (b4 : SYBud4) (den shLo curD rawLo : ℕ) :
    let twoOff2 := Nat.add (Nat.mul 2 sp.offset) 2
    ∀ (fuel j maxNeed : ℕ),
      OnBud4Grid j → j ≤ knotCount → syLoCutA sp.shiftK sp.offset (knot j) = curD →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → Bool → α),
        (∀ j' c' ok,
          (ok = true →
            OnBud4Grid j' ∧ j ≤ j' ∧
            (j' ≤ knotCount → c' = syLoCutA sp.shiftK sp.offset (knot j')) ∧
            ∃ M < 2 ^ 63,
              simdLe64 sp.h64Phi (Nat.mul M sp.u64Phi) rawLo = true ∧ maxNeed ≤ M ∧
              ∀ m, OnBud4Grid m → j ≤ m → m < j' →
                m ≤ knotCount ∧ syLoCutA sp.shiftK sp.offset (knot m) = curD ∧
                syLoNeedBud4 b4 den shLo m ≤ M) →
          P (k j' c' ok)) →
        P (advanceLoBud4 sp b4 den shLo twoOff2 curD rawLo fuel j maxNeed k) := by
  dsimp only
  have hcut_eq (u : ℕ) :
      syLoCutFast sp.shiftK (Nat.add (Nat.mul 2 sp.offset) 2) (knot u) =
      syLoCutA sp.shiftK sp.offset (knot u) :=
    syLoCutFast_eq sp.shiftK sp.offset (knot u)
  intro fuel j maxNeed hg hj hcut α P k hk
  refine advanceLoGrid_sound sp.h64Phi sp.u64Phi knotCount OnBud4Grid
    nextGrid124
    (fun u => syLoCutFast sp.shiftK (Nat.add (Nat.mul 2 sp.offset) 2) (knot u))
    (syLoNeedBud4 b4 den shLo) curD rawLo
    (fun _ hgu hleu => onBud4Grid_step hgu hleu)
    fuel j maxNeed hg hj (by rw [hcut_eq]; exact hcut) P k
    fun j' c' ok hrec => hk j' c' ok fun hok => ?_
  obtain ⟨hg', hjj', hc', M, hM63, hsimd, hmn, hall⟩ := hrec hok
  refine ⟨hg', hjj', fun hle => (hc' hle).trans (hcut_eq j'), M, hM63, hsimd, hmn,
    fun m hgm hjm hmj' => ?_⟩
  obtain ⟨hm1, hm2, hm3⟩ := hall m hgm hjm hmj'
  exact ⟨hm1, (hcut_eq m).symm.trans hm2, hm3⟩

theorem advanceHiBud4_sound (sp : SYSpec) (b4 : SYBud4) (curD rawHi : ℕ) :
    let den := Nat.mul sp.phi mDen
    let shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
    let twoOff := Nat.mul 2 sp.offset
    ∀ (fuel j minAllow : ℕ) (all63 : Bool),
      OnBud4Grid j → j ≤ knotCount → syHiCut sp.shiftK sp.offset (knot j) = curD →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → Bool → α),
        (∀ j' c' ok,
          (ok = true →
            all63 = true ∧ OnBud4Grid j' ∧ j ≤ j' ∧
            (j' ≤ knotCount → c' = syHiCut sp.shiftK sp.offset (knot j')) ∧
            ∃ M ≤ minAllow, simdLe64 sp.h64Phi rawHi (Nat.mul M sp.u64Phi) = true ∧
              ∀ m, OnBud4Grid m → j ≤ m → m < j' →
                m ≤ knotCount ∧ syHiCut sp.shiftK sp.offset (knot m) = curD ∧
                M ≤ syHiAllowBud4 b4 den shHi m ∧ syHiAllowBud4 b4 den shHi m < 2 ^ 63) →
          P (k j' c' ok)) →
        P (advanceHiBud4 sp b4 den shHi twoOff curD rawHi fuel j minAllow all63 k) := by
  dsimp only
  have hcut_eq (u : ℕ) :
      syHiCutFast sp.shiftK (Nat.mul 2 sp.offset) (knot u) =
      syHiCut sp.shiftK sp.offset (knot u) :=
    syHiCutFast_eq sp.shiftK sp.offset (knot u)
  intro fuel j minAllow all63 hg hj hcut α P k hk
  refine advanceHiGrid_sound sp.h64Phi sp.u64Phi knotCount OnBud4Grid
    nextGrid124
    (fun u => syHiCutFast sp.shiftK (Nat.mul 2 sp.offset) (knot u))
    (syHiAllowBud4 b4 (Nat.mul sp.phi mDen) (Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK))
    curD rawHi
    (fun _ hgu hleu => onBud4Grid_step hgu hleu)
    fuel j minAllow all63 hg hj (by rw [hcut_eq]; exact hcut) P k
    fun j' c' ok hrec => hk j' c' ok fun hok => ?_
  obtain ⟨ha63, hg', hjj', hc', M, hMma, hsimd, hall⟩ := hrec hok
  refine ⟨ha63, hg', hjj', fun hle => (hc' hle).trans (hcut_eq j'), M, hMma, hsimd,
    fun m hgm hjm hmj' => ?_⟩
  obtain ⟨hm1, hm2, hm3, hm4⟩ := hall m hgm hjm hmj'
  exact ⟨hm1, (hcut_eq m).symm.trans hm2, hm3, hm4⟩

def SYBud4CursorInv (sp : SYSpec) (b4 : SYBud4) (curD cntV degV jLo loCut jHi hiCut : ℕ) : Prop :=
  cntV = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range curD, pairCount sp D c) ∧
  degV = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range curD, D * pairCount sp D c) ∧
  OnBud4Grid jLo ∧ OnBud4Grid jHi ∧
  (jLo ≤ knotCount → loCut = syLoCutA sp.shiftK sp.offset (knot jLo)) ∧
  (jHi ≤ knotCount → hiCut = syHiCut sp.shiftK sp.offset (knot jHi)) ∧
  (∀ j, OnBud4Grid j → j < jLo → ∀ a < sp.q, a.Coprime sp.q →
    mVal j / (sp.q.totient : ℝ) - (bud4At b4 j : ℝ) ≤
      (∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2) ∧
  (∀ j, OnBud4Grid j → j < jHi → ∀ a < sp.q, a.Coprime sp.q →
    (∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
      mVal j / (sp.q.totient : ℝ) + (bud4At b4 j : ℝ))

theorem tailScanBud4F_sound (ht : LogTableOK) (hcard : primeBox.card ≤ 330000)
    {sp : SYSpec} (hsp : sySpecOk sp = true) (b4 : SYBud4) (d : ℕ) :
    let degBits := Nat.mul sySlotW sp.K
    let B := 2 ^ degBits
    let pw := syPw sp.shiftK sp.hiSh
    let den := Nat.mul sp.phi mDen
    let shLo := Nat.sub 49 sp.shiftK
    let shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
    let twoOff := Nat.mul 2 sp.offset
    let twoOff2 := Nat.add twoOff 2
    ∀ (curD chunk cntV degV jLo loCut jHi hiCut : ℕ),
      curD + 2 ^ d ≤ 2 ^ (24 - sp.hiSh) →
      chunk = basePoly B (2 ^ d) (fun m => sliceVal sp (curD + m)) →
      SYBud4CursorInv sp b4 curD cntV degV jLo loCut jHi hiCut →
      ∀ {α : Sort u} (P : α → Prop) (k : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool → α),
        (∀ cnt' deg' jLo' loCut' jHi' hiCut' ok,
          (ok = true →
            OnBud4Grid jLo' ∧ OnBud4Grid jHi' ∧
            (∀ j, OnBud4Grid j → j < jLo' → ∀ a < sp.q, a.Coprime sp.q →
              mVal j / (sp.q.totient : ℝ) - (bud4At b4 j : ℝ) ≤
                (∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2) ∧
            (∀ j, OnBud4Grid j → j < jHi' → ∀ a < sp.q, a.Coprime sp.q →
              (∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
                mVal j / (sp.q.totient : ℝ) + (bud4At b4 j : ℝ)) ∧
            ((jLo' ≤ knotCount ∨ jHi' ≤ knotCount) → SYBud4CursorInv sp b4 (curD + 2 ^ d) cnt' deg' jLo' loCut' jHi' hiCut')) →
          P (k cnt' deg' jLo' loCut' jHi' hiCut' ok)) →
        P (tailScanBud4F sp b4 pw degBits den shLo shHi twoOff twoOff2 d curD chunk cntV degV jLo loCut jHi hiCut k) := by
  dsimp only
  set degBits := Nat.mul sySlotW sp.K
  set B := 2 ^ degBits
  set pw := syPw sp.shiftK sp.hiSh
  set den := Nat.mul sp.phi mDen
  set shLo := Nat.sub 49 sp.shiftK
  set shHi := Nat.sub (Nat.add 49 sp.hiSh) sp.shiftK
  set twoOff := Nat.mul 2 sp.offset
  set twoOff2 := Nat.add twoOff 2
  have hkm (m : ℕ) : knotSub 1 m = knot m := by
    simpa only [Nat.one_mul] using knotSub_mul (sD := 1) (j := m) (by decide) (by decide)
  have hmm (m : ℕ) : mValSub 1 m = mVal m := by
    simpa only [Nat.one_mul] using mValSub_mul (sD := 1) (j := m) (by decide)
  induction d with
  | zero =>
    intro curD chunk cntV degV jLo loCut jHi hiCut hDLim hchunk hInv α P k hk
    obtain ⟨hcnt, hdeg, hgLo, hgHi, hloCut, hhiCut, hprevLo, hprevHi⟩ := hInv
    change P (
      forceNat (Bool.rec (Nat.add cntV chunk) cntV (Nat.beq chunk 0)) fun cntV' =>
      forceNat (Bool.rec (Nat.add degV (Nat.mul chunk curD)) degV (Nat.beq chunk 0)) fun degV' =>
      let needLo := Nat.ble jLo knotCount && Nat.beq loCut curD
      let needHi := Nat.ble jHi knotCount && Nat.beq hiCut curD
      Bool.rec (k cntV' degV' jLo loCut jHi hiCut true)
        (forceNat (fold3D64 sp.m0 sp.m1 sp.m2 cntV') fun cF =>
         forceNat (fold3D64 sp.m0 sp.m1 sp.m2 degV') fun dF =>
         forceNat (Nat.add (Nat.mul twoOff cF) dF) fun rawLo =>
         Bool.rec
           (forceNat (Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)) fun rawHi =>
            advanceHiBud4 sp b4 den shHi twoOff curD rawHi 256 jHi (Nat.shiftLeft 1 63) true fun jHi' hiCut' okHi =>
              k cntV' degV' jLo loCut jHi' hiCut' okHi)
           (advanceLoBud4 sp b4 den shLo twoOff2 curD rawLo 256 jLo 0 fun jLo' loCut' okLo =>
             Bool.rec
               (k cntV' degV' jLo' loCut' jHi hiCut false)
               (Bool.rec
                 (k cntV' degV' jLo' loCut' jHi hiCut true)
                 (forceNat (Nat.add (Nat.shiftLeft rawLo sp.hiSh) (Nat.mul pw cF)) fun rawHi =>
                  advanceHiBud4 sp b4 den shHi twoOff curD rawHi 256 jHi (Nat.shiftLeft 1 63) true fun jHi' hiCut' okHi =>
                    k cntV' degV' jLo' loCut' jHi' hiCut' okHi)
                 needHi)
               okLo)
           needLo)
        (needLo || needHi))
    simp only [forceNat_eq, add_if_nz_eq, add_mul_if_nz_eq]
    have hchunk_eq : chunk = sliceVal sp curD := by rw [hchunk]; unfold basePoly; simp
    have hcnt' : Nat.add cntV chunk = slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range (curD + 1), pairCount sp D c) := by
      change cntV + chunk = _; rw [hcnt, hchunk_eq]; unfold sliceVal; rw [slotSum_add]
      exact slotSum_congr fun c _ => (Finset.sum_range_succ (fun D => pairCount sp D c) curD).symm
    have hdeg' : Nat.add degV (Nat.mul chunk curD) =
        slotSum sySlotW sp.K (fun c => ∑ D ∈ Finset.range (curD + 1), D * pairCount sp D c) := by
      change degV + chunk * curD = _; rw [hdeg, hchunk_eq]; unfold sliceVal; rw [slotSum_mul, slotSum_add]
      exact slotSum_congr fun c _ => by rw [Finset.sum_range_succ (fun D => D * pairCount sp D c) curD, Nat.mul_comm curD]
    have hcurD1 : curD + 1 ≤ 2 ^ (24 - sp.hiSh) := by simpa only [pow_zero] using hDLim
    obtain ⟨hLeafLo, hLeafHi⟩ := tailLeafVec_sound ht hcard hsp hcurD1 hcnt' hdeg'
    cases hNL : (Nat.ble jLo knotCount && Nat.beq loCut curD) <;>
    cases hNH : (Nat.ble jHi knotCount && Nat.beq hiCut curD)
    · simp only [Bool.or_false]
      exact hk _ _ jLo loCut jHi hiCut true fun _ =>
        ⟨hgLo, hgHi, hprevLo, hprevHi, fun _ => ⟨hcnt', hdeg', hgLo, hgHi, hloCut, hhiCut, hprevLo, hprevHi⟩⟩
    · simp only [Bool.false_or]
      have hNH' := hNH; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hNH'
      have hcutHi : syHiCut sp.shiftK sp.offset (knot jHi) = curD := (hhiCut hNH'.1).symm.trans hNH'.2
      refine advanceHiBud4_sound sp b4 curD _ 256 jHi (Nat.shiftLeft 1 63) true hgHi hNH'.1 hcutHi P _ fun jHi' hiCut' okHi hHi => ?_
      refine hk _ _ jLo loCut jHi' hiCut' okHi fun htrue => ?_
      obtain ⟨_, hgHi', _, hcutHi', M, _, hsimd, hall⟩ := hHi htrue
      have hnewHi : ∀ j, OnBud4Grid j → j < jHi' → ∀ a < sp.q, a.Coprime sp.q →
          (∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
            mVal j / (sp.q.totient : ℝ) + (bud4At b4 j : ℝ) := by
        intro j hgj hlt a ha hcop
        by_cases hprev : j < jHi
        · exact hprevHi j hgj hprev a ha hcop
        · obtain ⟨hmEnd, hmCut, hMalw, halw63⟩ := hall j hgj (by omega) hlt
          rw [syHiAllowBud4_eq_sub sp b4 j] at hMalw halw63
          have h1 := hLeafHi (sD := 1) (m := j) (bud := bud4At b4 j) (hMalw.trans_lt halw63) hsimd (by decide) (by decide)
            (by simpa only [Nat.one_mul] using hmEnd) (by rwa [hkm]) hMalw a ha hcop
          simpa only [hkm, hmm] using h1
      exact ⟨hgLo, hgHi', hprevLo, hnewHi, fun _ => ⟨hcnt', hdeg', hgLo, hgHi', hloCut, hcutHi', hprevLo, hnewHi⟩⟩
    · simp only [Bool.true_or]
      have hNL' := hNL; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hNL'
      have hcutLo : syLoCutA sp.shiftK sp.offset (knot jLo) = curD := (hloCut hNL'.1).symm.trans hNL'.2
      refine advanceLoBud4_sound sp b4 den shLo curD _ 256 jLo 0 hgLo hNL'.1 hcutLo P _ fun jLo' loCut' okLo hLo => ?_
      cases okLo with
      | false => dsimp only; exact hk _ _ jLo' loCut' jHi hiCut false (fun h => by cases h)
      | true =>
        dsimp only
        refine hk _ _ jLo' loCut' jHi hiCut true fun _ => ?_
        obtain ⟨hgLo', _, hcutLo', M, hM63', hsimd, _, hall⟩ := hLo rfl
        have hnewLo : ∀ j, OnBud4Grid j → j < jLo' → ∀ a < sp.q, a.Coprime sp.q →
            mVal j / (sp.q.totient : ℝ) - (bud4At b4 j : ℝ) ≤
              (∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 := by
          intro j hgj hlt a ha hcop
          by_cases hprev : j < jLo
          · exact hprevLo j hgj hprev a ha hcop
          · obtain ⟨hmEnd, hmCut, hneedM⟩ := hall j hgj (by omega) hlt
            rw [syLoNeedBud4_eq_sub sp b4 j] at hneedM
            have h1 := hLeafLo (sD := 1) (m := j) (bud := bud4At b4 j) hM63' hsimd (by decide) (by decide)
              (by simpa only [Nat.one_mul] using hmEnd) (by rwa [hkm]) hneedM a ha hcop
            simpa only [hkm, hmm] using h1
        exact ⟨hgLo', hgHi, hnewLo, hprevHi, fun _ => ⟨hcnt', hdeg', hgLo', hgHi, hcutLo', hhiCut, hnewLo, hprevHi⟩⟩
    · simp only [Bool.true_or]
      have hNL' := hNL; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hNL'
      have hNH' := hNH; simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at hNH'
      have hcutLo : syLoCutA sp.shiftK sp.offset (knot jLo) = curD := (hloCut hNL'.1).symm.trans hNL'.2
      have hcutHi : syHiCut sp.shiftK sp.offset (knot jHi) = curD := (hhiCut hNH'.1).symm.trans hNH'.2
      refine advanceLoBud4_sound sp b4 den shLo curD _ 256 jLo 0 hgLo hNL'.1 hcutLo P _ fun jLo' loCut' okLo hLo => ?_
      cases okLo with
      | false => dsimp only; exact hk _ _ jLo' loCut' jHi hiCut false (fun h => by cases h)
      | true =>
        dsimp only
        refine advanceHiBud4_sound sp b4 curD _ 256 jHi (Nat.shiftLeft 1 63) true hgHi hNH'.1 hcutHi P _ fun jHi' hiCut' okHi hHi => ?_
        refine hk _ _ jLo' loCut' jHi' hiCut' okHi fun htrue => ?_
        obtain ⟨hgLo', _, hcutLo', MLo, hMLo63', hsimdLo, _, hallLo⟩ := hLo rfl
        obtain ⟨_, hgHi', _, hcutHi', MHi, _, hsimdHi, hallHi⟩ := hHi htrue
        have hnewLo : ∀ j, OnBud4Grid j → j < jLo' → ∀ a < sp.q, a.Coprime sp.q →
            mVal j / (sp.q.totient : ℝ) - (bud4At b4 j : ℝ) ≤
              (∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 := by
          intro j hgj hlt a ha hcop
          by_cases hprev : j < jLo
          · exact hprevLo j hgj hprev a ha hcop
          · obtain ⟨hmEnd, hmCut, hneedM⟩ := hallLo j hgj (by omega) hlt
            rw [syLoNeedBud4_eq_sub sp b4 j] at hneedM
            have h1 := hLeafLo (sD := 1) (m := j) (bud := bud4At b4 j) hMLo63' hsimdLo (by decide) (by decide)
              (by simpa only [Nat.one_mul] using hmEnd) (by rwa [hkm]) hneedM a ha hcop
            simpa only [hkm, hmm] using h1
        have hnewHi : ∀ j, OnBud4Grid j → j < jHi' → ∀ a < sp.q, a.Coprime sp.q →
            (∑ u ∈ largePairs (knot j) sp.q a, Real.log ((u.1 : ℝ) * (u.2 : ℝ))) / 2 ≤
              mVal j / (sp.q.totient : ℝ) + (bud4At b4 j : ℝ) := by
          intro j hgj hlt a ha hcop
          by_cases hprev : j < jHi
          · exact hprevHi j hgj hprev a ha hcop
          · obtain ⟨hmEnd, hmCut, hMalw, halw63⟩ := hallHi j hgj (by omega) hlt
            rw [syHiAllowBud4_eq_sub sp b4 j] at hMalw halw63
            have h1 := hLeafHi (sD := 1) (m := j) (bud := bud4At b4 j) (hMalw.trans_lt halw63) hsimdHi (by decide) (by decide)
              (by simpa only [Nat.one_mul] using hmEnd) (by rwa [hkm]) hMalw a ha hcop
            simpa only [hkm, hmm] using h1
        exact ⟨hgLo', hgHi', hnewLo, hnewHi, fun _ => ⟨hcnt', hdeg', hgLo', hgHi', hcutLo', hcutHi', hnewLo, hnewHi⟩⟩
  | succ d ih =>
    intro curD chunk cntV degV jLo loCut jHi hiCut hDLim hchunk hInv α P k hk
    change P (let half := Nat.shiftLeft 1 d
      let halfBits := Nat.mul degBits half
      forceNat (Nat.land chunk (Nat.sub (Nat.shiftLeft 1 halfBits) 1)) fun loChunk =>
      forceNat (Nat.shiftRight chunk halfBits) fun hiChunk =>
      brk (tailScanBud4F sp b4 pw degBits den shLo shHi twoOff twoOff2 d curD loChunk cntV degV jLo loCut jHi hiCut fun cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 ok1 =>
        Bool.rec (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 false)
          (Bool.rec
            (brk (tailScanBud4F sp b4 pw degBits den shLo shHi twoOff twoOff2 d (Nat.add curD half) hiChunk cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 k))
            (k cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 true)
            (Nat.blt knotCount jLo1 && Nat.blt knotCount jHi1))
          ok1))
    dsimp only; simp only [forceNat_eq, brk_eq, shiftLeft_one_eq]
    have hpow2 : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; ring
    have hB_pow : 2 ^ (degBits * 2 ^ d) = B ^ (2 ^ d) := by dsimp only [B]; rw [← pow_mul]
    have hmod_div := basePoly_mod_div (B := B) (n := 2 ^ d) (m := 2 ^ d)
      (f := fun m => sliceVal sp (curD + m)) (Nat.two_pow_pos _) (fun i _ => sliceVal_lt_B hcard sp _)
    have hlo_eq : Nat.land chunk (Nat.sub (2 ^ (Nat.mul degBits (2 ^ d))) 1) =
        basePoly B (2 ^ d) (fun m => sliceVal sp (curD + m)) := by
      rw [nat_mul_eq]
      change chunk &&& (2 ^ (degBits * 2 ^ d) - 1) = _
      rw [Nat.and_two_pow_sub_one_eq_mod, hB_pow, hchunk, hpow2]; exact hmod_div.1
    have hhi_eq : Nat.shiftRight chunk (Nat.mul degBits (2 ^ d)) =
        basePoly B (2 ^ d) (fun m => sliceVal sp (curD + 2 ^ d + m)) := by
      rw [nat_mul_eq]; change chunk >>> (degBits * 2 ^ d) = _
      rw [Nat.shiftRight_eq_div_pow, hB_pow, hchunk, hpow2, hmod_div.2]
      unfold basePoly; apply Finset.sum_congr rfl; intro m _; dsimp only; rw [Nat.add_assoc]
    have hD1 : curD + 2 ^ d ≤ 2 ^ (24 - sp.hiSh) :=
      Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right (2 ^ d) (2 ^ d)) curD) (hpow2 ▸ hDLim)
    have hD2 : curD + 2 ^ d + 2 ^ d ≤ 2 ^ (24 - sp.hiSh) := by rw [Nat.add_assoc, ← hpow2]; exact hDLim
    refine ih curD _ cntV degV jLo loCut jHi hiCut hD1 hlo_eq hInv P _ fun cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 ok1 h1 => ?_
    cases ok1 with
    | false => exact hk _ _ _ _ _ _ false (fun h => by cases h)
    | true =>
      obtain ⟨hgLo1, hgHi1, hLo1, hHi1, hInv1⟩ := h1 rfl
      cases hdone : (Nat.blt knotCount jLo1 && Nat.blt knotCount jHi1) with
      | true =>
        simp only [Bool.and_eq_true, Nat.blt_eq] at hdone
        exact hk _ _ _ _ _ _ true (fun _ => ⟨hgLo1, hgHi1, hLo1, hHi1, fun h => by omega⟩)
      | false =>
        dsimp only; rw [nat_add_eq]
        have hnot : jLo1 ≤ knotCount ∨ jHi1 ≤ knotCount := by
          by_contra! hboth
          have : (Nat.blt knotCount jLo1 && Nat.blt knotCount jHi1) = true :=
            Bool.and_eq_true_iff.mpr ⟨Nat.blt_eq.mpr hboth.1, Nat.blt_eq.mpr hboth.2⟩
          rw [this] at hdone; cases hdone
        exact ih (curD + 2 ^ d) _ cnt1 deg1 jLo1 loCut1 jHi1 hiCut1 hD2 hhi_eq (hInv1 hnot) P k
          (fun cnt2 deg2 jLo2 loCut2 jHi2 hiCut2 ok2 h2 =>
            hk _ _ _ _ _ _ ok2 fun htrue => by
              obtain ⟨hgLo2, hgHi2, hLo2, hHi2, hInv2⟩ := h2 htrue
              exact ⟨hgLo2, hgHi2, hLo2, hHi2, fun hn => by simpa only [Nat.add_assoc, hpow2] using hInv2 hn⟩)

end Conjectures.Goldbach.BmorPsiPerQSmall
