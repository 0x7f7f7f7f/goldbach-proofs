import Conjectures.TriangleLogSaving.Is5.Z03Mangoldt

noncomputable section
namespace Swing
open Shape IntegerGenerator Finset Filter
open scoped Classical Topology

private theorem selected_log_lower (R : ℕ → Bool) {p K : ℕ} (hp : p ∈ sectionAt R K) :
    Real.log 2 ≤ L R p := by
  obtain ⟨h2,_,hr⟩ := mem_section.mp hp
  have hlog : Real.log 2 ≤ Real.log (p:ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have he : ((Icc 1 p).filter (fun k : ℕ => p^k = p)).card > 0 :=
    card_pos.mpr ⟨1,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,pow_one p⟩⟩
  unfold L
  apply hlog.trans
  have hnon (a : ℕ) (_ : a ∈ Icc 2 p) :
      0 ≤ (if R a ∧ ((Icc 1 p).filter (fun k : ℕ => a^k = p)).card > 0 then
        Real.log a else 0) := by
    split
    · exact Real.log_natCast_nonneg _
    · exact le_rfl
  simpa only [ite_eq_left (And.intro hr he)] using
    single_le_sum hnon (mem_Icc.mpr ⟨h2,le_rfl⟩)

private theorem tail_eventual_factor (q s C : ℝ) (hs : q < s) :
    ∀ᶠ m : ℕ in atTop,
      C * w s (2^m) * ((2:ℝ)^q)^m * Real.log ((2^m : ℕ):ℝ) < 1 := by
  have hlog := (isLittleO_log_rpow_atTop (sub_pos.mpr hs)).tendsto_div_nhds_zero
  have hpow : Tendsto (fun m : ℕ => (2:ℝ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have ht := (hlog.comp hpow).const_mul C
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with m hm
  have hpos : 0 < (2:ℝ)^m := by positivity
  change C * (Real.log ((2:ℝ)^m) / ((2:ℝ)^m)^(s-q)) < 1 at hm
  rw [w, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_mul_natCast (by norm_num),
    mul_comm q, Real.rpow_natCast_mul (by norm_num)]
  rw [div_eq_mul_inv, ← Real.rpow_neg hpos.le, neg_sub, sub_eq_neg_add, Real.rpow_add hpos] at hm
  exact (by convert hm using 1; ring)

private theorem cw_positive (s : ℝ) {p : ℕ} (hp : 1 ≤ p) : 0 < w s p :=
  Real.rpow_pos_of_pos (by positivity) _

private theorem tail_term {R : ℕ → Bool} {s c B : ℝ} {T K N p : ℕ} {P : ℕ → ℝ}
    (hL : 0 ≤ L R p) (hs : 0 < s) (hc : 0 < c) (hT : 1 ≤ T)
    (hl : ∀ n ≥ T, P n ≤ -c) (hB : 0 < B) (hb : ∀ n < T, P n ≤ B)
    (hK : T*K ≤ N) (hp : p ∈ Icc 1 N) :
    L R p * w s p * P (N / p) ≤
      B / w s T * w s N * L R p -
        (if p ∈ sectionAt R K then c * Real.log 2 * w s p else 0) := by
  obtain ⟨hp1,hpN⟩ := mem_Icc.mp hp
  have hw := cw_positive s hp1
  have hN := cw_positive s (hp1.trans hpN)
  have hT' := cw_positive s hT
  have hcost : 0 < B / w s T := div_pos hB hT'
  have hterm : 0 ≤ B / w s T * w s N * L R p :=
    mul_nonneg (mul_pos hcost hN).le hL
  rcases le_or_gt T (N / p) with ht|ht
  · have hsub := mul_le_mul_of_nonneg_left (hl _ ht) (mul_nonneg hL hw.le)
    apply hsub.trans
    split
    next hin =>
      have hpos := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (selected_log_lower R hin) hc.le) hw.le
      linarith only [hterm,hpos]
    next =>
      rw [sub_zero]
      exact le_trans (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hL hw.le)
        (neg_nonpos.mpr hc.le)) hterm
  · have hnt : N < T*p := (Nat.div_lt_iff_lt_mul hp1).mp ht
    have hout : p ∉ sectionAt R K := fun hin =>
      hnt.not_ge ((Nat.mul_le_mul_left T (mem_section.mp hin).2.1).trans hK)
    rw [ite_eq_right hout, sub_zero]
    have hmon : w s (T*p) ≤ w s N :=
      Real.rpow_le_rpow_of_nonpos (Nat.cast_pos.mpr (hp1.trans hpN)) (Nat.cast_le.mpr hnt.le) (neg_nonpos.mpr hs.le)
    have hmul : w s (T*p) = w s T * w s p := by
      simp only [w,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    calc
      _ ≤ L R p * w s p * B := mul_le_mul_of_nonneg_left (hb _ ht) (mul_nonneg hL hw.le)
      _ = B / w s T * w s (T*p) * L R p := by rw [hmul]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hmon hcost.le) hL

private theorem tail_dominates {R : ℕ → Bool} {s c B : ℝ} {T K N : ℕ} {P : ℕ → ℝ}
    (hL : ∀ p, 0 ≤ L R p) (hs : 0 < s) (hc : 0 < c) (hT : 1 ≤ T)
    (hl : ∀ n ≥ T, P n ≤ -c) (hB : 0 < B) (hb : ∀ n < T, P n ≤ B)
    (hK : T*K ≤ N) (hN : 1 ≤ N)
    (hm : (∑ p ∈ Icc 1 N, L R p) ≤ (sectionAt R N).card * Real.log N) :
    (∑ p ∈ Icc 1 N, L R p * w s p * P (N / p)) ≤
      B / w s T * w s N * ((sectionAt R N).card * Real.log N) -
      c * Real.log 2 * (∑ p ∈ sectionAt R K, w s p) := by
  have hsub : sectionAt R K ⊆ Icc 1 N := by
    intro p hp
    have hle := (Nat.mul_le_mul_right K hT).trans hK
    obtain ⟨h1,h2,_⟩ := mem_section.mp hp
    exact mem_Icc.mpr ⟨by omega,by omega⟩
  apply (sum_le_sum (s := Icc 1 N) fun p hp =>
    tail_term (hL p) hs hc hT hl hB hb hK hp).trans
  rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.mpr hsub, ← mul_sum, ← mul_sum]
  exact sub_le_sub (mul_le_mul_of_nonneg_left hm
    (mul_pos (div_pos hB (cw_positive s hT)) (cw_positive s hN)).le) le_rfl

private theorem tail_required {R : ℕ → Bool} {s q : ℝ} (hs : q < s) (hs0 : 0 < s)
    (hL : ∀ p, 0 ≤ L R p)
    (hm : ∀ N, (∑ p ∈ Icc 1 N, L R p) ≤ (sectionAt R N).card * Real.log N)
    (hex : ∀ x : ℝ, ∃ K, x < ∑ p ∈ sectionAt R K, w s p)
    (P : ℕ → ℝ) {l : ℝ} (hp : Tendsto P atTop (𝓝 l)) (hl : l < 0)
    (h : ∃ A : ℝ, ∀ N : ℕ, A ≤ ∑ p ∈ Icc 1 N, L R p * w s p * P (N / p)) :
    ∀ᶠ m : ℕ in atTop, ((2:ℝ)^q)^m < ((sectionAt R (2^m)).card:ℝ) := by
  obtain ⟨A,hA⟩ := h
  let c := -l/2
  have hc : 0 < c := by unfold c; linarith
  obtain ⟨t,ht⟩ := eventually_atTop.mp
    (hp.eventually (gt_mem_nhds (show l < -c by unfold c; linarith)))
  let T := t+1
  have ht' : ∀ n ≥ T, P n ≤ -c := fun n hn =>
    (ht n ((Nat.le_succ t).trans hn)).le
  have hT : 1 ≤ T := Nat.succ_pos _
  let B := 1 + ∑ n ∈ range T, |P n|
  have hB : 0 < B := add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun _ _ => abs_nonneg _)
  have hb : ∀ n < T, P n ≤ B := by
    intro n hn
    exact (le_abs_self _).trans ((single_le_sum (f := fun i => |P i|) (fun _ _ => abs_nonneg _)
      (mem_range.mpr hn)).trans (le_add_of_nonneg_left zero_le_one))
  have hx : 0 < c * Real.log 2 := mul_pos hc (Real.log_pos (by norm_num))
  obtain ⟨K,hK⟩ := hex ((1-A)/(c * Real.log 2))
  rw [div_lt_iff₀ hx, mul_comm] at hK
  have hpow : Tendsto (fun m : ℕ => (2:ℕ)^m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [tail_eventual_factor q s (B / w s T) hs,
    hpow.eventually (eventually_ge_atTop (T*K))] with m hm' hmK
  have hn : 1 ≤ (2:ℕ)^m := Nat.one_le_pow _ _ (by decide)
  have hcon := (hA (2^m)).trans (tail_dominates hL hs0 hc hT ht' hB hb hmK hn (hm _))
  by_contra! hsmall
  have hpos := mul_pos (div_pos hB (cw_positive s hT)) (cw_positive s hn)
  have hub := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall
    (Real.log_natCast_nonneg (2^m))) hpos.le
  rw [← mul_assoc] at hub
  linarith only [hcon,hK,hub,hm']

open Extend

theorem tail_full {R : ℕ → Bool} {s : ℝ} (hs : q < s) (hu : s < beta)
    (hn : value (quotient R) < 0) (P : ℕ → ℝ) {l : ℝ}
    (hp : Tendsto P atTop (𝓝 l)) (hl : l < 0)
    (h : ∃ A : ℝ, ∀ N : ℕ, A ≤ ∑ p ∈ Icc 1 N, L R p * w s p * P (N / p)) :
    ∀ᶠ m : ℕ in atTop, rate ^ m < size R m := by
  have hs0 : 0 < s := by linarith [q_lower]
  exact tail_required hs hs0 (L_nn R) (mass_upper R) (exceed hn hs0 hu) P hp hl h

end Swing
end
