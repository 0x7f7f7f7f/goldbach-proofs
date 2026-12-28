import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06ModelDivisor.Dual.Bend
import Mathlib
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01PrimeMassProof

-- Engine.Congruence
section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real Classical
namespace HolShift.Sieve
variable {H d e n p q : ℕ} {h b : ℤ} {A : ℕ → ℕ → ℝ} {S : Finset ℕ}
def slice (h b : ℤ) (q H : ℕ) := (link h H).filter fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)]
def occ (h b : ℤ) (q H d e : ℕ) := (slice h b q H).filter fun n => d ∣ n ∧ e ∣ hop h n
def len (h : ℤ) (q H : ℕ) : ℝ := (link h H).card/(q:ℝ)
lemma len_nn (h : ℤ) (q H : ℕ) : 0 ≤ len h q H := by unfold len; positivity
lemma len_le (h : ℤ) (q H : ℕ) : len h q H ≤ H/(q:ℝ) := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg q)
  rw [Nat.cast_le]
  simpa using card_le_card (link_left h H)
lemma len_cap (h : ℤ) (hq : 0 < q) (H : ℕ) : len h q H ≤ H := by
  exact (len_le h q H).trans (div_le_self (Nat.cast_nonneg H) (by exact_mod_cast hq))
lemma partial_est (h : ℤ) (H : ℕ) (hd : 0 < d) (r : ℕ) :
    |(∑ j ∈ link h H, part plain d r j) - (link h H).card/(d:ℝ)| ≤ 4 := by
  let U := H-h.toNat
  let L := min U (-h).toNat
  have hl : L ≤ U := min_le_left _ _
  have hs : Icc 1 L ⊆ Icc 1 U := Icc_subset_Icc_right hl
  have he : link h H = Icc 1 U \ Icc 1 L := by
    rw [link_interval]
    ext n
    simp only [Finset.mem_sdiff,Finset.mem_Icc]
    unfold L U
    omega
  rw [he,sum_sdiff_eq_sub hs,card_sdiff_of_subset hs,
    Nat.cast_sub (card_le_card hs),Nat.card_Icc,Nat.card_Icc,
    Nat.add_sub_cancel,Nat.add_sub_cancel,sub_div,sub_sub_sub_comm]
  exact (abs_sub _ _).trans ((add_le_add (plain_partial hd r U)
    (plain_partial hd r L)).trans (by norm_num))
lemma crt (h b : ℤ) (hq : 0 < q) (he : 0 < e) (hg : d.Coprime e)
    (hdq : d.Coprime q) (heq : e.Coprime q) (H : ℕ) :
    ∃ r : ℕ, ∀ n ∈ link h H, ((n:ℤ) ≡ b [ZMOD (q:ℤ)] ∧ d ∣ n ∧ e ∣ hop h n) ↔
      n ≡ r [MOD q*(d.lcm e)] := by
  obtain ⟨c,hc⟩ := joint_class (h:=h) he (show d.gcd e ∣ h.natAbs by rw [hg.gcd_eq_one];simp) H
  have hco : q.Coprime (d.lcm e) := by
    rw [hg.lcm_eq_mul]
    exact hdq.symm.mul_right heq.symm
  let r := Nat.chineseRemainder hco (residue q (-b)) c
  refine ⟨r,fun n hn => ?_⟩
  have hn' : (residue q (-b):ℤ) ≡ b [ZMOD (q:ℤ)] := by
    simpa using residue_ok hq (-b)
  rw [← hco.lcm_eq_mul,← Nat.modEq_and_modEq_iff_modEq_lcm,hc n hn]
  refine and_congr ?_ ⟨fun u => u.trans r.property.2.symm,fun u => u.trans r.property.2⟩
  rw [← Int.natCast_modEq_iff]
  have hr := (Int.natCast_modEq_iff.mpr r.property.1).trans hn'
  exact ⟨fun u => u.trans hr.symm,fun u => u.trans hr⟩
lemma occ_est (h b : ℤ) (hq : 0 < q) (H : ℕ) (hd : 0 < d) (he : 0 < e)
    (hdq : d.Coprime q) (heq : e.Coprime q) (heh : e.Coprime h.natAbs) :
    |((occ h b q H d e).card:ℝ) - len h q H * coincidence 1 d e| ≤ 4 := by
  by_cases hg : d.Coprime e
  · obtain ⟨r,hr⟩ := crt h b hq he hg hdq heq H
    have hh : ((occ h b q H d e).card:ℝ) =
        ∑ n ∈ link h H, part plain (q*(d.lcm e)) r n := by
      rw [← mul_one ((occ h b q H d e).card:ℝ),← nsmul_eq_mul,← sum_const,occ,slice,
        filter_filter,sum_filter]
      refine sum_congr rfl fun n hn => ?_
      by_cases hi : n ≡ r [MOD q*(d.lcm e)] <;> simp [part,OGP.Model.select,plain,hr n hn,hi]
    rw [hh,coincidence,ite_eq_left (show d.gcd e ∣ Int.natAbs 1 by rw [hg.gcd_eq_one];simp),
      len,← mul_div_assoc,mul_one,div_div,← Nat.cast_mul]
    exact partial_est h H (Nat.mul_pos hq (Nat.lcm_pos hd he)) r
  have hz : occ h b q H d e = ∅ := by
    refine eq_empty_of_forall_notMem fun n hn => ?_
    obtain ⟨hn,h₁,h₂⟩ := mem_filter.mp hn
    exact hg ((heh.of_dvd_left (Nat.gcd_dvd_right d e)).eq_one_of_dvd
      (joint_soluble (mem_filter.mp hn).1 h₁ h₂))
  have hne : ¬d.gcd e ∣ Int.natAbs 1 := fun hs => hg (Nat.eq_one_of_dvd_one hs)
  rw [hz,card_empty,Nat.cast_zero,coincidence,ite_eq_right hne]
  norm_num
def Flat (A : ℕ → ℕ → ℝ) (q : ℕ) : Prop := ∀ p, Nat.Prime p → p ∣ q → ∀ j, A p j = 1
lemma Flat.coprime (hf : Flat A q) (hd : smooth S d)
    (hz : profile S (difference A) d ≠ 0) : d.Coprime q := by
  refine Nat.coprime_of_dvd' fun p hp hpd hpq => False.elim (hz ?_)
  have hmem := hd.2 (Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.1.ne'⟩)
  refine prod_eq_zero hmem ?_
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero
    (show d.factorization p ≠ 0 from Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization];exact Nat.mem_primeFactors.mpr ⟨hp,hpd,hd.1.ne'⟩))
  rw [hi,difference,hf p hp hpq,hf p hp hpq,sub_self]
end HolShift.Sieve
end
end

-- Engine.Brief
section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (exp log)
namespace HolShift.Sieve
variable {H d e n p q M : ℕ} {h b : ℤ} {δ : ℝ} {A B₀ U V₀ : ℕ → ℕ → ℝ} {S T : Finset ℕ}
def apSum (h b : ℤ) (q H : ℕ) (W V : ℕ → ℝ) :=
  ∑ n ∈ slice h b q H, W n * V (hop h n)
lemma brief_prod (h b : ℤ) (q H : ℕ) (A B : ℕ → ℕ → ℝ) :
    apSum h b q H (brief H A) (brief H B) =
    ∑ d ∈ shortBox H, ∑ e ∈ shortBox H,
      profile (baseSet H) (difference A) d * profile (baseSet H) (difference B) e *
        ((occ h b q H d e).card:ℝ) := by
  unfold apSum brief
  simp_rw [sum_mul,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun d _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_comm _ ((occ h b q H d e).card:ℝ),← nsmul_eq_mul,← sum_const,occ,sum_filter]
  refine sum_congr rfl fun n _ => ?_
  by_cases hd : d ∣ n <;> by_cases he : e ∣ hop h n <;> simp [hd,he]
lemma brief_error (h b : ℤ) (hq : 0 < q) (hu : Rising U) (hv : Rising V₀) (ha : Under A U)
    (hb : Under B₀ V₀) (hA : Flat A q) (hB : Flat B₀ q) (hBh : Flat B₀ h.natAbs) (H : ℕ) :
    |apSum h b q H (brief H A) (brief H B₀) -
      len h q H * jointMean 1 (baseSet H) A B₀ (shortBox H)| ≤
    4 * (∑ d ∈ shortBox H, profile (baseSet H) U d) *
      (∑ e ∈ shortBox H, profile (baseSet H) V₀ e) := by
  rw [brief_prod,jointMean,mul_sum,← sum_sub_distrib]
  conv_lhs => simp only [mul_sum,← sum_sub_distrib]
  refine sum_dom fun d hd e he => ?_
  rw [jointTerm,mul_left_comm (len h q H),← mul_sub,abs_mul,abs_mul]
  have hs := head_primes H
  by_cases h₁ : profile (baseSet H) (difference A) d = 0
  · rw [h₁,abs_zero,zero_mul,zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (hu.under.pos hs d)) (hv.under.pos hs e)
  by_cases h₂ : profile (baseSet H) (difference B₀) e = 0
  · rw [h₂,abs_zero,mul_zero,zero_mul]
    exact mul_nonneg (mul_nonneg (by norm_num) (hu.under.pos hs d)) (hv.under.pos hs e)
  have hd' := short_smooth hd
  have he' := short_smooth he
  refine (mul_le_mul (mul_le_mul (ha.coeff hu hs d) (hb.coeff hv hs e) (abs_nonneg _)
    (hu.under.pos hs d)) (occ_est h b hq H hd'.1 he'.1 (hA.coprime hd' h₁)
      (hB.coprime he' h₂) (hBh.coprime he' h₂))
    (abs_nonneg _) (mul_nonneg (hu.under.pos hs d) (hv.under.pos hs e))).trans_eq ?_
  ring
lemma brief_est (hu : Rising U) (hv : Rising V₀) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ (h b : ℤ) (q : ℕ), 0 < q →
      ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B V₀ →
      Flat A q → Flat B q → Flat B h.natAbs →
      |apSum h b q H (brief H A) (brief H B) - len h q H * jointMean 1 (baseSet H) A B (fullBox H)| ≤
        rate H E := by
  obtain ⟨K,_,h₁⟩ := boxed hu
  obtain ⟨L,_,h₂⟩ := boxed hv
  filter_upwards [h₁ 0,h₂ 0,box_change (h:=1) one_ne_zero hu hv (E-1),
    absorb_rate 4 (E-1) (show (2:ℝ)/5 < 1 by norm_num),
    rate_compare 2 (show E-1 < E by linarith),eventually_gt_atTop 0]
    with H h₁ h₂ he hs hd hH h b q hq A B ha hb hA hB hBh
  have hn : 0 ≤ ∑ e ∈ shortBox H, profile (baseSet H) V₀ e :=
    sum_nonneg fun _ _ => hv.under.pos (head_primes H) _
  have x := brief_error h b hq hu hv ha hb hA hB hBh H
  have h₃ := (mul_le_mul (mul_le_mul_of_nonneg_left h₁.left
    (by positivity : (0:ℝ) ≤ 4)) h₂.left hn (by positivity))
  rw [mul_assoc _ ((H:ℝ)^(1/5:ℝ)),← Real.rpow_add (Nat.cast_pos.mpr hH),
    show (1:ℝ)/5+1/5=2/5 by norm_num] at h₃
  rw [two_mul] at hd
  refine (abs_sub_le _ _ _).trans (le_trans (add_le_add (x.trans (h₃.trans hs)) ?_) hd)
  rw [← mul_sub,abs_mul,abs_of_nonneg (len_nn h q H)]
  exact mul_le_mul (len_cap h hq H) (he _ _ ha hb) (abs_nonneg _) (Nat.cast_nonneg _)
end HolShift.Sieve
end
end

-- Engine.Transfer
section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (exp log)
namespace HolShift.Sieve
variable {H d e n p q M : ℕ} {h b : ℤ} {δ : ℝ} {A B₀ U V₀ : ℕ → ℕ → ℝ} {S T : Finset ℕ}
lemma except_on {x y v : ℕ → ℝ}
    (h₁ : ∀ n ∈ T, n ∉ S → x n ≤ y n)
    (h₂ : ∀ n ∈ T, x n - y n ≤ v n) :
    (∑ n ∈ T, x n) ≤
      (∑ n ∈ T, y n) + ∑ n ∈ T ∩ S, v n := by
  rw [← sub_le_iff_le_add',← sum_sub_distrib]
  have he : T ∩ S = (T).filter fun n => n ∈ S := by ext;simp
  rw [he,sum_filter]
  refine sum_le_sum fun n hn => ?_
  split
  · exact h₂ n hn
  next h' => exact sub_nonpos.mpr (h₁ n hn h')
lemma light_union {W V : ℕ → ℝ} (hw : Light W V) {F G : ℕ → Finset ℕ}
    (hf : Sparse F) (hg : Sparse G) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ h : ℤ, ∀ T ⊆ link h H, T ⊆ F H ∪ shiftedSet h G H →
      ∑ n ∈ T, W n * V (hop h n) ≤ rate H E := by
  obtain ⟨D,hd⟩ := hw E
  filter_upwards [hd,hf (D-1),hg (D-1),rate_compare 2 (show D-1 < D by linarith)]
    with H hw hf hg hh h T ht ht'
  refine hw h T ht ((Nat.cast_le.mpr ((card_le_card ht').trans (card_union_le _ _))).trans ?_)
  rw [Nat.cast_add]
  exact (add_le_add hf ((Nat.cast_le.mpr (link_count h H (G H))).trans hg)).trans
    ((two_mul _).symm.le.trans hh)
lemma slice_le (h b : ℤ) (q H : ℕ) : slice h b q H ⊆ link h H := filter_subset _ _
lemma transfer_brief (hu : Rising U) (M : ℕ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ (h b : ℤ) (q : ℕ), ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      apSum h b q H (profile (baseSet H) A) (profile (baseSet H) B) ≤
        apSum h b q H (brief H A) (brief H B) + rate H E := by
  have hv := poly_envelope M
  have hs := sparse_over horizon_fit horizon_zoom tenth_zoom
  filter_upwards [light_union (pad_light hu M) hs hs (E-1),
    rate_compare 2 (show E-1 < E by linarith)] with H he hh h b q A B ha hb
  let T := slice h b q H ∩ removed h H
  have hx : (∑ n ∈ T, 2*(prodAt (pad U 1) n * prodAt (pad (poly M) 1) (hop h n))) ≤
      rate H E := by
    rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (he h T (Subset.trans inter_subset_left (slice_le h b q H)) inter_subset_right)
      (by norm_num : (0:ℝ) ≤ 2)).trans hh
  refine le_trans ?_ (add_le_add le_rfl hx)
  refine except_on ?_ ?_
  · intro n hn h'
    have hn := slice_le _ _ _ _ hn
    have ht : n ∉ oversized horizon tenth H := fun e => h' (mem_union_left _ e)
    have ht' : hop h n ∉ oversized horizon tenth H := fun e =>
      h' (mem_union_right _ (mem_filter.mpr ⟨hn,e⟩))
    rw [brief_eq (link_left _ _ hn) ht,brief_eq (link_right hn) ht']
  intro n hn
  have hn := slice_le _ _ _ _ hn
  have hn' := link_mem.mp hn
  have h₁ := mul_le_mul (under_pad ha hu H n) (under_pad hb hv H (hop h n))
    (hb.pos (head_primes H) _) (zero_le_one.trans ((hu.pad 1).one_le _))
  have h₂ := mul_le_mul (brief_abs ha hu H hn'.1.1) (brief_abs hb hv H hn'.2.1)
    (abs_nonneg _) (zero_le_one.trans ((hu.pad 1).one_le _))
  rw [← abs_mul] at h₂
  linarith only [h₁,(abs_le.mp h₂).1]
lemma transfer_outer (hu : Rising U) (M : ℕ) (hd : 0 < δ) (E : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ (h b : ℤ) (q : ℕ), ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      apSum h b q H (prodAt A) (prodAt B) ≤
        log H ^ (2*δ) * apSum h b q H (profile (baseSet H) A) (profile (baseSet H) B) + rate H E := by
  have hv := poly_envelope M
  let F (h : ℤ) (H : ℕ) := oversizedOuter U δ H ∪ shiftedSet h (oversizedOuter (poly M) δ) H
  filter_upwards [light_union (hu.light M) (sparse_outer hu hd) (sparse_outer hv hd) E,horizon_zoom.cap,logs.eventually_gt_atTop 0]
    with H he hz hl h b q A B ha hb
  have hx := he h (slice h b q H ∩ F h H) (Subset.trans inter_subset_left (slice_le h b q H)) inter_subset_right
  refine le_trans ?_ (add_le_add le_rfl hx)
  rw [apSum,apSum,mul_sum]
  refine except_on ?_ ?_
  · intro n hn h'
    have hn := slice_le _ _ _ _ hn
    have ht : n ∉ oversizedOuter U δ H := fun e => h' (mem_union_left _ e)
    have ht' : hop h n ∉ oversizedOuter (poly M) δ H := fun e =>
      h' (mem_union_right _ (mem_filter.mpr ⟨hn,e⟩))
    refine (mul_le_mul (ha.drop_outer (link_left _ _ hn) hz ht) (hb.drop_outer (link_right hn) hz ht')
      (hb.prod_nn _) (mul_nonneg (ha.pos (head_primes H) _) (by positivity))).trans_eq ?_
    rw [two_mul,Real.rpow_add hl]
    ring
  intro n hn
  refine (sub_le_self _ (mul_nonneg (by positivity)
    (mul_nonneg (ha.pos (head_primes H) _) (hb.pos (head_primes H) _)))).trans ?_
  exact mul_le_mul (ha.prod_le _) (hb.prod_le _) (hb.prod_nn _) (hu.under.prod_nn _)
lemma small_joint (hu : Rising U) (M : ℕ) (E : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ H : ℕ in atTop, ∀ (h b : ℤ) (q : ℕ), 0 < q →
      ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      Flat A q → Flat B q → Flat B h.natAbs →
    apSum h b q H (profile (baseSet H) A) (profile (baseSet H) B) ≤
      (H/(q:ℝ)) * exp (C+loadSum A B (baseSet H)) + rate H E := by
  have hv := poly_envelope M
  obtain ⟨C,hC,hc⟩ := joint_upper (h:=1) one_ne_zero hu hv
  refine ⟨C,hC,?_⟩
  filter_upwards [brief_est hu hv (E-1),transfer_brief hu M (E-1),
    rate_compare 2 (show E-1 < E by linarith),eventually_ge_atTop 2]
    with H he ht hl hH h b q hq A B ha hb hA hB hBh
  have hu' := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
    (hc _ (head_primes H) _ _ ha hb H hH)) (len_nn h q H)
  change len h q H * jointMean 1 (baseSet H) A B (fullBox H) ≤ _ at hu'
  have htop := hu'.trans (mul_le_mul_of_nonneg_right (len_le h q H) (Real.exp_pos _).le)
  linarith only [htop,hl,ht h b q _ _ ha hb,(abs_le.mp (he h b q hq _ _ ha hb hA hB hBh)).2]
end HolShift.Sieve
end
end

-- Engine.Sieve
section
noncomputable section
open Finset Filter OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (exp log)
namespace HolShift.Sieve
variable {H q : ℕ} {δ : ℝ} {U : ℕ → ℕ → ℝ}
lemma scale (hl : 0 < log H) (hq : 0 < q) {R : ℝ} (hr : (q:ℝ) ≤ log H ^ R) (E : ℝ) :
    rate H (E-R) ≤ H/(q:ℝ) * exp (E*center H) := by
  rw [← log_power hl,rate,Real.rpow_sub hl,div_mul_eq_mul_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hr
theorem sieve (hu : Rising U) (M : ℕ) (hd : 0 < δ) (R : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ (h b : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ log H ^ R →
      ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      Flat A q → Flat B q → Flat B h.natAbs →
      apSum h b q H (prodAt A) (prodAt B) ≤
        H/(q:ℝ) * exp (loadSum A B (primes H)+δ*center H) := by
  let γ := δ/6
  have hγ : 0 < γ := by unfold γ;positivity
  obtain ⟨C,hC,hc⟩ := small_joint hu M (-4-R-2*γ)
  filter_upwards [hc,transfer_outer hu M hγ (-4-R),load_nontrivial,center_top hγ C,
    center_top hγ 2,outer_mass 2 (by norm_num) hγ,horizon_zoom.cap,logs.eventually_gt_atTop 0]
    with H h₁ h₂ h₃ h₄ h₅ h₆ hz hl h b q hq hr A B ha hb hf hg hh
  refine (h₂ h b q _ _ ha hb).trans ((add_le_add
    (mul_le_mul_of_nonneg_left (h₁ h b q hq _ _ ha hb hf hg hh) (by positivity)) le_rfl).trans ?_)
  have ht : log H ^ (2*γ) * rate H (-4-R-2*γ) = rate H (-4-R) := by
    rw [mul_comm,rate_mul hl,sub_add_cancel]
  rw [mul_add,ht,log_power hl,mul_assoc 2,
    show δ*center H = 6*(γ*center H) by unfold γ;ring]
  have hs := scale hl hq hr (-4)
  refine (add_le_add (add_le_add le_rfl hs) hs).trans ?_
  exact squeeze_exp (by positivity)
    (by linarith only [h₄,h₆,loadSet ha hb hz]) (h₃ _ _ _ _ ha hb) h₅
theorem sieve_log (hu : Rising U) (M : ℕ) (hd : 0 < δ) (R : ℝ) :
    ∀ᶠ H : ℕ in atTop, ∀ (h b : ℤ) (q : ℕ), 0 < q → (q:ℝ) ≤ log H ^ R →
      ∀ A B : ℕ → ℕ → ℝ, Under A U → Under B (poly M) →
      Flat A q → Flat B q → Flat B h.natAbs →
      ∀ E : ℝ, loadSum A B (primes H) ≤ E*center H →
        apSum h b q H (prodAt A) (prodAt B) ≤ rate H (E+δ) / q := by
  filter_upwards [sieve hu M hd R,logs.eventually_gt_atTop 0]
    with H hs hl h b q hq hr A B ha hb hf hg hh E he
  rw [rate_exp hl,add_mul,← div_mul_eq_mul_div]
  exact (hs h b q hq hr _ _ ha hb hf hg hh).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (add_le_add he le_rfl)) (by positivity))
end HolShift.Sieve
end
end

-- Engine.Coverage
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift
variable {k N p q H : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {X δ R α : ℝ}
  {h : ℤ} {S : Finset ℕ}
def absolute (k : ℕ) (a : ℕ → ℂ) (n : ℕ) := ‖OGP.normalized k a n‖
def extent (X : ℝ) := ⌊2*X⌋₊
lemma ext_top : Tendsto extent atTop atTop :=
  tendsto_nat_floor_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ) < 2))
lemma ext_bounds (hx : 1 ≤ X) : X ≤ (extent X:ℝ) ∧ (extent X:ℝ) ≤ 2*X :=
  ⟨by unfold extent;linarith [Nat.lt_floor_add_one (2*X)], Nat.floor_le (by linarith)⟩
lemma ext_logs (hx : 2 ≤ X) :
    log X ≤ log (extent X) ∧ log (extent X) ≤ 2*log X ∧
    center X ≤ center (extent X) ∧ center (extent X) ≤ center X + 1 := by
  have hx₀ : 0 < X := by linarith
  have h₁ := ext_bounds (by linarith : 1 ≤ X)
  have hl := Real.log_pos (by linarith : 1 < X)
  have hlo := Real.log_le_log hx₀ h₁.1
  have hhi : log (extent X) ≤ 2*log X := by
    refine (Real.log_le_log (hx₀.trans_le h₁.1) h₁.2).trans ?_
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith only [Real.log_le_log (by norm_num : (0:ℝ) < 2) hx]
  refine ⟨hlo,hhi,Real.log_le_log hl hlo,(Real.log_le_log (hl.trans_le hlo) hhi).trans ?_⟩
  rw [Real.log_mul (by norm_num) hl.ne',center]
  linarith only [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
def Covers (δ : ℝ) (H : ℕ) (S : Finset ℕ) : Prop :=
  S ⊆ primes H ∧ unionMass plain (primes H \ S) ≤ δ * center H
lemma prime_density (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
      (1-δ)*center X ≤ unionMass plain (sievePrimes 1 X h) := by
  have h₀ := sieve_density (N:=1) (by norm_num) (δ:=1) (by norm_num) (L:=1) (by norm_num)
    hd (ρ:=fun p => 1/(p:ℝ)) (by
      intro p hp _
      refine ⟨by positivity,(div_le_one (Nat.cast_pos.mpr hp.pos)).mpr (by exact_mod_cast hp.one_le),?_⟩
      rw [sub_self,abs_zero]
      positivity)
  filter_upwards [h₀] with X hd h hh hx
  exact (hd h hh hx).1
lemma center_grow : Tendsto center atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
lemma coverage (hd : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
      Covers δ (extent X) (sievePrimes 1 X h) := by
  have hd' : 0 < δ/2 := half_pos hd
  obtain ⟨C,_,hm⟩ := plain_mertens
  filter_upwards [ext_top.eventually (tendsto_natCast_atTop_atTop.eventually hm),
    prime_density hd',eventually_ge_atTop (2:ℝ),center_grow.eventually_ge_atTop 1,
    (center_grow.const_mul_atTop hd').eventually_ge_atTop (C+1)]
    with X hc hl hx hy hz h hh hhX
  have hx' : 1 < X := by linarith
  have hw : ceilingZ X ≤ X := by
    exact (Real.exp_le_exp.mpr (div_le_self (Real.log_pos hx').le
      (one_le_pow₀ hy (n:=2)))).trans_eq (Real.exp_log (zero_lt_one.trans hx'))
  have hs : sievePrimes 1 X h ⊆ primes (extent X) := by
    intro p hp
    have ht := pool_mem (mem_filter.mp hp).1
    exact (mem_primes (Nat.cast_nonneg _)).mpr ⟨ht.1,
      ht.2.2.trans (hw.trans (ext_bounds hx'.le).1)⟩
  refine ⟨hs,?_⟩
  have he : unionMass plain (primes (extent X) \ sievePrimes 1 X h) =
      unionMass plain (primes (extent X)) - unionMass plain (sievePrimes 1 X h) :=
    sum_sdiff_eq_sub hs
  rw [he]
  have hb := (ext_logs hx).2.2
  linarith only [(abs_le.mp hc).2,hl h hh hhX,hb.2,hz,mul_le_mul_of_nonneg_left hb.1 hd.le]
end HolShift
end
end

-- Engine.Thin
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift.Sieve
variable {H M p j n : ℕ} {h : ℤ} {X δ E : ℝ} {S : Finset ℕ}
def outside (S : Finset ℕ) (M p j : ℕ) : ℝ := if p ∈ S then 1 else poly M p j
end HolShift.Sieve
end
end

-- Engine.Local
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift
variable {k N H M p q j n : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {h b : ℤ} {S : Finset ℕ} {X C : ℝ}
lemma absolute_nn (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : 0 ≤ absolute k a n := norm_nonneg _
lemma abs_one (f : Form N k χ a) : absolute k a 1 = 1 := by
  simp [absolute,OGP.normalized,f.one]
namespace Sieve
def localB (S : Finset ℕ) (p j : ℕ) : ℝ :=
  if p ∈ S ∧ j ≠ 0 then 0 else 1
lemma under_b (S : Finset ℕ) : Under (localB S) (poly 0) := by
  constructor
  · intro p _
    simp [localB]
  · intro p _ j
    unfold localB
    split <;> simp
  · intro p _ j
    unfold localB
    split <;> simp [poly]
lemma flat_b (hs : ∀ p ∈ S, ¬p ∣ q) : Flat (localB S) q := by
  intro p hp hd j
  simp [localB,show p ∉ S from fun hm => hs p hm hd]
lemma unmarked_outside (hs : S ⊆ pool X) (ht : tags (pool X) n = 0)
    (M : ℕ) : prodAt (poly M) n = prodAt (outside S M) n ∧ prodAt (localB S) n = 1 := by
  have hm : ∀ p ∈ n.primeFactors, p ∉ S := by
    intro p hp h
    have hv : 0 < tags (pool X) n := card_pos.mpr
      ⟨p,mem_filter.mpr ⟨hs h,(Nat.mem_primeFactors.mp hp).2.1⟩⟩
    exact hv.ne' ht
  unfold prodAt profile
  exact ⟨prod_congr rfl (fun p hp => by simp [outside,hm p hp]),
    prod_eq_one fun p hp => by simp [localB,hm p hp]⟩
end Sieve
end HolShift
end
end

-- Engine.Load
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift.Sieve
variable {k N H p q : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {h b : ℤ} {S : Finset ℕ} {X δ R α : ℝ}
lemma plain_lower (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, (1-δ)*center H ≤ unionMass plain (primes H) := by
  obtain ⟨C,_,hc⟩ := plain_mertens
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hc,OGP.Model.center_top hd C]
    with H h₁ h₂
  linarith only [h₂,(abs_le.mp h₁).1]
end HolShift.Sieve
end
end

end Ogp01PrimeMassProof
