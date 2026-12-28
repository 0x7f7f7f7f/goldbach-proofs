import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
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
-- Engine.Series
section
noncomputable section
open Finset Filter MeasureTheory MaassMode MaassReduction MaassReduction.Harcos
open scoped Real Topology
namespace HolShift
def dress (k : ℕ) (F : ℂ → ℂ) (z : ℂ) : ℂ :=
  F z * (z.im ^ ((k : ℝ)/2) : ℝ)
def lift (k : ℕ) (a : ℕ → ℂ) : ℂ → ℂ := dress k (OGP.series a)
def hol (F : ℂ → ℂ) := DifferentiableOn ℂ F {z : ℂ | 0 < z.im}
def bounded (F : ℂ → ℂ) (J : ℝ) := ∀ z : ℂ, 0 < z.im → ‖F z‖ ≤ J
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {F : ℂ → ℂ}
  {z : ℂ} {J : ℝ}
lemma upper_open : IsOpen {z : ℂ | 0 < z.im} :=
  isOpen_lt continuous_const Complex.continuous_im
lemma dress_norm (k : ℕ) (F : ℂ → ℂ) (hz : 0 < z.im) :
    ‖dress k F z‖ = ‖F z‖ * z.im ^ ((k : ℝ)/2) := by
  rw [dress,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]
lemma lift_bound (H : OGP.Form N k χ a) : ∃ J : ℝ, 0 < J ∧ bounded (lift k a) J := by
  obtain ⟨J,hJ,h⟩ := H.bound
  exact ⟨J,hJ,fun z hz => (dress_norm _ _ hz).trans_le (h _ hz)⟩
lemma periodic (k : ℕ) (a : ℕ → ℂ) (z : ℂ) (r : ℕ) :
    lift k a (z + r) = lift k a z := by
  have h : Function.Periodic (OGP.series a) 1 := fun x =>
    (congrArg _ (add_comm x (1:ℂ))).trans (OGP.series_period a x)
  simp [lift,dress,show OGP.series a (z + r) = OGP.series a z by
    simpa using h.nat_mul r z]
lemma smooth (H : OGP.Form N k χ a) :
    ContDiffOn ℝ 2 (lift k a) {z : ℂ | 0 < z.im} := by
  have hh : ContDiffOn ℂ 2 (OGP.series a) _ := H.wave.diff_series.contDiffOn upper_open
  apply (hh.restrict_scalars ℝ).mul
  apply Complex.ofRealCLM.contDiff.comp_contDiffOn
  exact Complex.imCLM.contDiff.contDiffOn.rpow_const_of_ne
    (fun _ h => ne_of_gt h)
lemma phase_norm (r : ℝ) : ‖e r‖ = 1 := by
  rw [e,Complex.norm_exp]
  simp
lemma translate (a : ℕ → ℂ) (z : ℂ) (n l : ℕ) (t : ℝ) :
    e (n*t) * OGP.term a (z+t) l =
      OGP.term a z l * e ((((n:ℤ)-l:ℤ):ℝ)*t) := by
  unfold OGP.term e
  rw [mul_comm (Complex.exp _) (a l * _),mul_assoc (a l),mul_assoc (a l),← Complex.exp_add,← Complex.exp_add]
  push_cast
  congr 2
  ring
lemma raw_mode (H : OGP.Form N k χ a) (hz : 0 < z.im) (n : ℕ) :
    mode (horizontal (OGP.series a) z) n = OGP.term a z n := by
  let f (l : ℕ) (t : ℝ) := OGP.term a z l * e ((((n:ℤ)-l:ℤ):ℝ)*t)
  have h (t : ℝ) : HasSum (fun l => f l t) (e (n*t) * OGP.series a (z+t)) := by
    simpa only [translate,f,OGP.series] using
      (H.summ (z+t) (by simpa using hz)).hasSum.mul_left (e (n*t))
  have hv : HasSum (fun l => ∫ t in (0:ℝ)..1, f l t)
      (mode (horizontal (OGP.series a) z) n) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun l _ => ‖OGP.term a z l‖) (fun l => ?_) (fun l => ?_)
      (ae_of_all _ fun _ _ => (H.summ z hz).norm) intervalIntegrable_const (ae_of_all _ fun t _ => h t)
    · exact (continuous_const.mul (e_cont.comp (continuous_const.mul continuous_id'))).aestronglyMeasurable
    · exact ae_of_all _ fun t _ => by simp only [f,norm_mul,phase_norm,mul_one,le_refl]
  rw [← hv.tsum_eq]
  simp only [f,intervalIntegral.integral_const_mul,e_orthogonal,sub_eq_zero,Int.ofNat_inj]
  simp
lemma lift_mode (H : OGP.Form N k χ a) (hz : 0 < z.im) (n : ℕ) :
    mode (horizontal (lift k a) z) n =
      OGP.term a z n * (z.im ^ ((k : ℝ)/2) : ℝ) := by
  rw [← raw_mode H hz n]
  simp only [mode,horizontal,lift,dress,Complex.add_im,Complex.ofReal_im,add_zero,← mul_assoc]
  rw [intervalIntegral.integral_mul_const]
lemma normalized (H : OGP.Form N k χ a) :
    Normalized (lift k a) (OGP.normalized k a) := by
  constructor
  · refine ⟨Complex.I,by simp,?_⟩
    rw [lift_mode H (by simp)]
    simp [OGP.term,H.one,Complex.exp_ne_zero]
  intro n hn z hz
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hnz : 0 < ((n:ℂ)*z).im := by simp; positivity
  have hc : (n:ℝ)^((k:ℝ)/2) = Real.sqrt n * (n:ℝ)^(((k:ℝ)-1)/2) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hn']
    congr 1
    ring
  have hu : (↑((n:ℝ)^(((k:ℝ)-1)/2)) : ℂ) ≠ 0 := by exact_mod_cast (Real.rpow_pos_of_pos hn' _).ne'
  rw [lift_mode H hz,lift_mode H hnz,OGP.normalized,OGP.term,OGP.term,H.one,
    Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,add_zero,
    Real.mul_rpow hn'.le hz.le,hc]
  rw [Nat.cast_one,mul_one,show (2:ℂ)*π*Complex.I*(n*z)=2*π*Complex.I*n*z by ring]
  simp only [Complex.ofReal_mul]
  field_simp
lemma second (H : OGP.Form N k χ a) : MaassMode.LinearSecond (OGP.normalized k a) := by
  obtain ⟨J,hJ,h⟩ := H.wave.mean
  refine ⟨J,hJ,fun X hx s hs => ?_⟩
  have ht : s ⊆ Ioc 0 ⌊X⌋₊ := fun n hn =>
    mem_Ioc.mpr ⟨(hs n hn).1,Nat.le_floor (hs n hn).2⟩
  exact (sum_le_sum_of_subset_of_nonneg ht (f := OGP.wt k a)
    (fun _ _ _ => OGP.wt_nonneg _)).trans ((h _).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le hx) hJ.le))
end HolShift
end
end
-- Engine.Interpolation
section
noncomputable section
open Finset Filter MaassMode MaassReduction MaassReduction.Harcos
open scoped Real Topology ContDiff ComplexConjugate
namespace HolShift
structure PeriodicWave (f : ℂ → ℂ) : Prop where
  smooth : ContDiffOn ℝ 2 f {z : ℂ | 0 < z.im}
  translate : ∀ z : ℂ, ∀ r : ℕ, f (z+r) = f z
variable {f : ℂ → ℂ} {a : ℕ → ℂ} {r R T : ℕ} {J K : ℝ} {W : ℝ → ℝ}
lemma shifted_mode (H : PeriodicWave f) (n r : ℕ) {z : ℂ} (_hz : 0 < z.im) (x : ℝ) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), e (n*t) * f ((r:ℂ)*x + z + t)) =
    e ((r:ℝ)*n*(-x)) * mode (horizontal f z) n := by
  let F (y : ℝ) := e (n*y) * horizontal f z y
  have hp : Function.Periodic (horizontal f z) 1 := by
    intro t
    simpa only [horizontal,Complex.ofReal_add,Complex.ofReal_one,← add_assoc,Nat.cast_one]
      using H.translate (z+t) 1
  have hf : Function.Periodic F 1 := by
    intro t
    simp only [F, hp t, mul_add, mul_one, e_add, e_nat]
  have he (t : ℝ) : e (n*t) * f ((r:ℂ)*x + z + t) =
      e ((r:ℝ)*n*(-x)) * F (t + r*x) := by
    rw [show F (t + r*x) = e (n*(t+r*x)) * f (z+((t+r*x:ℝ):ℂ)) from rfl,
      ← mul_assoc, ← e_add, show (r:ℝ)*n*(-x) + n*(t+r*x) = n*t by ring]
    push_cast
    rw [show (r:ℂ)*x+z+t = z+(t+r*x) by ring]
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_add_right,
    show (1/2:ℝ)+r*x = -(1/2:ℝ)+r*x+1 by ring,
    hf.intervalIntegral_add_eq _ 0, zero_add]
  rfl
lemma expand_kernel (H : PeriodicWave f) (T r : ℕ) {z : ℂ} (hz : 0 < z.im)
    (c : ℕ → ℂ) (x : ℝ) :
    (∫ t in (-(1/2:ℝ))..(1/2:ℝ), kernel T c t * f ((r:ℂ)*x + z + t)) =
    ∑ n ∈ Icc 1 T, c n * (e ((r:ℝ)*n*(-x)) * mode (horizontal f z) n) := by
  have hf : Continuous (fun t : ℝ => f ((r:ℂ)*x + z + t)) := by
    exact H.smooth.continuousOn.comp_continuous (continuous_const.add Complex.continuous_ofReal)
      (fun t => by simpa using hz)
  simp_rw [kernel, sum_mul, mul_assoc]
  rw [intervalIntegral.integral_finsetSum
    (f := fun n t => c n * (e (n*t) * f ((r:ℂ)*x + z + t)))
    (fun n _ => (continuous_const.mul
      ((e_cont.comp (continuous_const.mul continuous_id')).mul hf)).intervalIntegrable _ _)]
  refine sum_congr rfl fun n _ => ?_
  rw [intervalIntegral.integral_const_mul, shifted_mode H n r hz x, mul_assoc (r:ℝ)]
theorem evaluate_kernel (H : PeriodicWave f) (hn : Normalized f a) (T r : ℕ) (W : ℝ → ℝ)
    (s : Finset ℕ) (z : ℕ → ℂ) (c : ℕ → ℕ → ℂ) (hz : ∀ i ∈ s, 0 < (z i).im)
    (hc : ∀ n ∈ Icc 1 T, ∑ i ∈ s, c i n * mode (horizontal f (n*z i)) 1 =
      (W (r*n) : ℂ) * Real.sqrt n) (x : ℝ) :
    packet a T r W (-x) = ∑ i ∈ s, ∫ t in (-(1/2:ℝ))..(1/2:ℝ),
      kernel T (c i) t * f ((r:ℂ)*x + z i + t) := by
  refine Eq.trans ?_ (sum_congr rfl (fun i hi => (expand_kernel H T r (hz i hi) (c i) x).symm))
  rw [sum_comm (s := s)]
  unfold packet
  refine sum_congr rfl fun n h => ?_
  have hn' : 0 < n := (mem_Icc.mp h).1
  have hp : (Real.sqrt (n:ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr
    (show 0 < (n:ℝ) by positivity)).ne'
  apply mul_left_cancel₀ hp
  calc
    _ = (W (r*n) * (Real.sqrt n : ℂ)) * a n * e ((r:ℝ)*n*(-x)) := by ring
    _ = _ := by
      rw [← hc n h, sum_mul, sum_mul, mul_sum]
      refine sum_congr rfl fun i hi => ?_
      linear_combination -c i n * e ((r:ℝ)*n*(-x)) * hn.2 n hn' (z i) (hz i hi)
lemma continuous_integrand (H : PeriodicWave f) {z : ℂ} (hz : 0 < z.im) (c : ℕ → ℂ) :
    Continuous (Function.uncurry (integrand f r T z c)) := by
  unfold Function.uncurry integrand kernel
  apply Continuous.mul
  · exact continuous_finsetSum _ fun n _ =>
      continuous_const.mul (e_cont.comp (continuous_const.mul continuous_snd))
  · apply H.smooth.continuousOn.comp_continuous
    · fun_prop
    · intro x
      simpa using hz
lemma periodic_integrand (H : PeriodicWave f) {z : ℂ} (_hz : 0 < z.im) (c : ℕ → ℂ) (t : ℝ) :
    Function.Periodic (fun x => integrand f r T z c x t) 1 := by
  intro x
  have h := H.translate ((r:ℂ)*x+z+t) r
  simp only [integrand]
  rw [Complex.ofReal_add,Complex.ofReal_one,show (r:ℂ)*(x+1)+z+t = r*x+z+t+r by ring,h]
theorem build_model (H : PeriodicWave f) (hn : Normalized f a) (hr : 0 < r)
    (hb : KernelBudget f r R T J K W) : Model f r R J K (packet a T r W) := by
  obtain ⟨s,z,c,hz,hc,hbudget⟩ := hb
  let F (x t : ℝ) := ∑ i ∈ s, integrand f r T (z i) (c i) x t
  have hcont : Continuous (Function.uncurry F) :=
    continuous_finsetSum s (fun i hi => continuous_integrand H (hz i hi) (c i))
  have hper (t : ℝ) : Function.Periodic (fun x => F x t) 1 := by
    intro x
    exact sum_congr rfl (fun i hi => periodic_integrand H (hz i hi) (c i) t x)
  obtain ⟨L,⟨hw,hw'⟩,hL⟩ := (hbudget.and (uniform_quadrature F hcont hper)).exists
  let E := Nat.pairEquiv
  let S := s ×ˢ range L
  refine ⟨S.map E.toEmbedding, sampleZ r L z ∘ E.symm, sampleC T L c ∘ E.symm, ?_, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hi
    have h := hz v.1 (mem_product.mp hv).1
    simp only [Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply,sampleZ]
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,Complex.add_im,Complex.ofReal_im,add_zero]
    exact div_pos h (by positivity)
  · intro x
    have he : packet a T r W (-x) = ∫ t in (-(1/2:ℝ))..(1/2:ℝ), F x t := by
      rw [evaluate_kernel H hn T r W s z c hz hc]
      unfold F
      rw [intervalIntegral.integral_finsetSum]
      · rfl
      intro i hi
      exact ((continuous_integrand (r := r) (T := T) H (hz i hi) (c i)).comp
        (continuous_const.prodMk continuous_id')).intervalIntegrable _ _
    rw [he,sum_map]
    simp only [Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply]
    have h := hL x
    unfold F at h
    simp_rw [mul_sum] at h
    rw [sum_comm] at h
    refine le_trans (le_of_eq (congrArg norm (congrArg (fun v : ℂ => (∫ t in (-(1/2:ℝ))..(1/2:ℝ), F x t) - v) ?_))) h
    rw [sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [sampleC,sampleZ,integrand,mul_add,mul_div_cancel₀ _
      (show (r:ℂ) ≠ 0 by exact_mod_cast hr.ne'),← add_assoc,mul_assoc]
  · simpa only [sum_map,Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hw
  · intro q hq hq'
    simpa only [sum_map,Function.comp_apply,Equiv.toEmbedding_apply,Equiv.symm_apply_apply] using hw' q hq hq'
end HolShift
end
end
-- Engine.Packets
section
noncomputable section
open Finset Filter MaassMode MaassReduction MaassReduction.Harcos
open scoped Real Topology ContDiff ComplexConjugate
namespace HolShift
open MaassReduction.Harcos.KernelAux
lemma smooth_wave {f : ℂ → ℂ}
    (H : PeriodicWave f) {z : ℂ} (hz : 0 < z.im) :
    ContDiffOn ℝ 2 (wave f z) (Set.Ioi 0) := by
  apply ContDiffOn.parametric_intervalIntegral (n := 2)
    (f := fun x t : ℝ => e (↑(1:ℕ)*t) * f (x*z+t)) isOpen_Ioi
  unfold Function.uncurry
  apply ContDiffOn.mul
  · unfold e
    simp only [← Complex.ofRealCLM_apply]
    fun_prop
  · apply H.smooth.comp
    · simp only [← Complex.ofRealCLM_apply]
      fun_prop
    · intro p hp
      have h : 0 < p.1 := hp.1
      simpa using mul_pos h hz
lemma make_window {f : ℂ → ℂ} {a : ℕ → ℂ}
    (H : PeriodicWave f) (hn : Normalized f a) : Nonempty (Window f) := by
  obtain ⟨z,hz,h⟩ := hn.1
  obtain ⟨l,c,hl,hu,hc,hw⟩ := window H.smooth.continuousOn hz h
  have hs : 1 < Real.sqrt (1/l) := by
    rw [Real.lt_sqrt (by norm_num),one_pow,one_lt_div hl]; exact hu
  exact ⟨⟨z,hz,_,hs,l,hl,by rw [Real.sq_sqrt (by positivity),one_div,inv_mul_cancel₀ hl.ne'],
    fun x hx => norm_pos_iff.mp (hc.trans_le (hw x hx.1 hx.2)),smooth_wave H hz⟩⟩
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem construct_smooth :
  ∀ {N : ℕ} {f : ℂ → ℂ} {a : ℕ → ℂ},
    PeriodicWave f → Normalized f a →
    ∀ D : ℕ → ℝ, ∀ J K : ℝ, 0 < J → 0 < K → ∃ k L : ℕ, ∀ R : ℕ, L ≤ R →
    ∀ U M : ℝ, (R:ℝ)^430 ≤ U → U ≤ 2*(R:ℝ)^430 → 1 ≤ M → M^k ≤ U →
    ∀ T r : ℕ, 0 < r → (r:ℝ) ≤ M → (r:ℝ)*T ≤ U → ∀ W : ℝ → ℝ, Test D M U W →
    (∀ n : ℕ, T < n → W (r*n) = 0) →
    N*r ≤ R^254 ∧ KernelBudget f r R T J K W := by
  intro N f a H hn D J K hj hk
  obtain ⟨w⟩ := make_window H hn
  obtain ⟨C,hc,hd⟩ := w.decay_all D
  let A := 48*w.b*C
  let P := max (J*(2*w.b)) (K*(2*w.b+heightConst w.z))
  have hb := zero_lt_one.trans w.hb
  have hA : 0 < A := by unfold A; positivity
  have hp : 0 < P := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  obtain ⟨L,hL⟩ := KernelAux.scales w.hb (show 0 < 2*A*P by positivity) N
  refine ⟨1724,L,?_⟩
  intro R hR U M hu hv hm hm' T r hr hrM hrU W ht hend
  obtain ⟨m,h₂,hN,hM,hcover,hsize,hcost⟩ := hL R hR M hm (hm'.trans hv)
  have h₁ : 1 ≤ (R:ℝ) := by linarith
  have hu' : 0 < U := lt_of_lt_of_le (by positivity) hu
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hnr : (N:ℝ)*r ≤ (R:ℝ)^254 := by
    refine (mul_le_mul hN (hrM.trans hM) (by positivity) (by positivity)).trans ?_
    rw [← sq]
    exact pow_le_pow_right₀ h₁ (by decide)
  refine ⟨by exact_mod_cast hnr,range m,w.node,w.seq W r,fun i _ => w.node_pos i,?_,?_⟩
  · intro n hn'
    obtain ⟨hlo,hhi⟩ := mem_Icc.mp hn'
    have hnU : (n:ℝ) ≤ U := (Nat.cast_le.mpr hhi).trans
      ((le_mul_of_one_le_left (Nat.cast_nonneg T) hr').trans hrU)
    exact w.reconstruct W r m n hlo
      ((mul_le_mul_of_nonneg_left (hnU.trans hv) hb.le).trans hcover)
  have hdec := hd ht hm hu' hr hend
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (w.b^m)] with l hl
  constructor
  · have hplain := w.weighted (F := fun _ => J) (X := P*(R:ℝ)^215) hc
      (by positivity) hl hdec (fun i hi j => ⟨hj.le,
        plain_weight w hi h₁ hj (le_max_left _ _) hsize (mesh l j)⟩)
    exact (add_le_add_right hplain 1).trans (finish_sum hcost h₂ 215)
  · intro q _ hq
    have hweight := w.weighted
      (F := fun v => K * Harcos.cost q r (sampleZ r l w.node v))
      (X := P*(R:ℝ)^257) hc (by positivity) hl hdec (fun i hi j => by
        refine ⟨?_,height_weight w hi h₁ hk (le_max_right _ _) hsize
          hr (by exact_mod_cast hq : (q:ℝ) ≤ (R:ℝ)^257) (mesh l j)⟩
        unfold Harcos.cost
        positivity)
    refine hweight.trans (le_trans ?_ (pow_le_pow_right₀ h₁ (by decide : 258 ≤ 259)))
    exact (le_add_of_nonneg_left zero_le_one).trans (finish_sum hcost h₂ 257)
theorem synthesize {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    (H : OGP.Form N k χ a) : Synthesis N (lift k a) (OGP.normalized k a) := by
  intro D J K hJ hK
  have hp : PeriodicWave (lift k a) := ⟨smooth H,periodic k a⟩
  obtain ⟨κ,L,h⟩ := construct_smooth (N := N) hp (normalized H) D J K hJ hK
  refine ⟨κ,L,?_⟩
  intro R hR U M hu hv hm hk T r hr W hw hw'
  obtain ⟨hsize,hb⟩ := h R hR U M hu hv hm hk T r hr.1.pos hr.2.2.2.1 hr.2.2.2.2 W hw hw'
  exact ⟨hsize,build_model hp (normalized H) hr.1.pos hb⟩
end HolShift
end
end
-- Engine.Cusp
section
noncomputable section
open Finset Filter MaassReduction MaassReduction.Harcos
open scoped Real Topology
namespace HolShift
def flip (k : ℕ) (F : ℂ → ℂ) (z : ℂ) := F (-1 / z) / z^k
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {F : ℂ → ℂ}
  {z : ℂ} {J : ℝ}
lemma nz (hz : 0 < z.im) : z ≠ 0 := fun h => by simp [h] at hz
lemma flip_hol (k : ℕ) (H : hol F) : hol (flip k F) := by
  intro z hz
  have hn := nz hz
  have hf := DifferentiableOn.differentiableAt H (upper_open.mem_nhds (negative_inverse_pos hz))
  have hd : DifferentiableAt ℂ (fun w : ℂ => -1 / w) z :=
    (differentiableAt_const _).div differentiableAt_id hn
  exact ((hf.comp z hd).div (differentiableAt_id.pow k) (pow_ne_zero _ hn)).differentiableWithinAt
lemma flip_norm (k : ℕ) (F : ℂ → ℂ) (hz : 0 < z.im) :
    ‖dress k (flip k F) z‖ = ‖dress k F (-1/z)‖ := by
  rw [dress_norm k _ hz,dress_norm k _ (negative_inverse_pos hz),flip,norm_div,norm_pow]
  have h : (-1/z).im = z.im / ‖z‖^2 := by
    rw [neg_div,one_div,Complex.neg_im,Complex.inv_im,neg_div,neg_neg,Complex.sq_norm]
  rw [h,Real.div_rpow hz.le (sq_nonneg _),← Real.rpow_natCast_mul (norm_nonneg _) 2,
    Nat.cast_ofNat,show 2*((k:ℝ)/2) = k by ring,Real.rpow_natCast]
  ring
lemma flip_period (H : OGP.Form N k χ a) (hz : 0 < z.im) :
    flip k (OGP.series a) (z + N) = flip k (OGP.series a) z := by
  have hd := nz hz
  have hd' : z + N ≠ 0 := nz (by simpa using hz)
  have h := H.modular 1 0 (-N) 1 (by ring) (dvd_neg.mpr (dvd_refl _))
    _ (negative_inverse_pos hz)
  have ht : -(N:ℂ) * (-1/z) + 1 = (z+N)/z := by field_simp; ring
  have ha : -1/z / ((z+N)/z) = -1/(z+N) := div_div_div_cancel_right₀ hd _ _
  simp only [Int.cast_neg,Int.cast_natCast,Int.cast_one,Int.cast_zero,one_mul,add_zero,
    map_one,ht,ha] at h
  rw [flip,flip,h,div_pow]
  field_simp
lemma derivative_bound (H : hol F) (hb : bounded (dress k F) J)
    (hz : 0 < z.im) {w : ℂ} (hw : z.im ≤ w.im) :
    ‖deriv F w‖ ≤ (J / (z.im/2) ^ ((k:ℝ)/2)) / (z.im/2) := by
  have hh (x : ℂ) (hx : x ∈ Metric.closedBall w (z.im / 2)) : z.im/2 ≤ x.im := by
    rw [Metric.mem_closedBall,dist_eq_norm] at hx
    have ht := (Complex.abs_im_le_norm _).trans hx
    rw [Complex.sub_im] at ht
    linarith [(abs_le.mp ht).1]
  refine Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos hz) ?_ ?_
  · apply DifferentiableOn.diffContOnCl
    exact DifferentiableOn.mono H (fun x hx =>
      (half_pos hz).trans_le (hh x (Metric.closure_ball_subset_closedBall hx)))
  intro x hx
  have h := hh x (Metric.sphere_subset_closedBall hx)
  have hx' := (half_pos hz).trans_le h
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) h
    (by positivity : 0 ≤ (k:ℝ)/2)) (norm_nonneg _)).trans ?_
  rw [← dress_norm _ _ hx']
  exact hb _ hx'
lemma horizontal_change (H : hol F) (hb : bounded (dress k F) J)
    (hz : 0 < z.im) (t : ℝ) :
    ‖dress k F (z+t) - dress k F z‖ ≤
      (2 * J * 2^((k:ℝ)/2)) * |t| / z.im := by
  have hs : Convex ℝ {w : ℂ | z.im ≤ w.im} :=
    convex_halfSpace_ge Complex.imCLM.isLinear _
  have h := hs.norm_image_sub_le_of_norm_deriv_le
    (f := F) (fun w hw => DifferentiableOn.differentiableAt H
      (upper_open.mem_nhds (hz.trans_le hw)))
    (fun _ hw => derivative_bound H hb hz hw) (show z.im ≤ z.im from le_rfl)
    (show z.im ≤ (z+t).im by simp)
  rw [add_sub_cancel_left,Complex.norm_real,Real.norm_eq_abs] at h
  rw [dress,dress,Complex.add_im,Complex.ofReal_im,add_zero,← sub_mul,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [Real.div_rpow hz.le (by norm_num)]
  field_simp
def dualLift (k : ℕ) (a : ℕ → ℂ) := dress k (flip k (OGP.series a))
lemma dual_period (H : OGP.Form N k χ a) (hz : 0 < z.im) :
    dualLift k a (z + N) = dualLift k a z := by
  simp only [dualLift,dress,flip_period H hz,Complex.add_im,Complex.natCast_im,add_zero]
lemma dual_bound (h : bounded (lift k a) J) : bounded (dualLift k a) J :=
  fun _ hz => (flip_norm _ _ hz).trans_le (h _ (negative_inverse_pos hz))
end HolShift
end
end
-- Engine.Transport
section
noncomputable section
open Finset Filter MaassReduction MaassReduction.Harcos DeltaShift
open scoped Real Topology
namespace HolShift
variable {N k q r m : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {z : ℂ} {J : ℝ}
def rotate (χ : DirichletCharacter ℂ N) (k q r : ℕ) (z : ℂ) : ℂ :=
  χ (q : ZMod N) * ((-1 / ((q:ℂ)*(r*z))) * ‖(q:ℂ)*(r*z)‖)^k
lemma rotate_norm (χ : DirichletCharacter ℂ N) (k q r : ℕ) (z : ℂ) :
    ‖rotate χ k q r z‖ ≤ 1 := by
  let x := (q:ℂ) * (r*z)
  have hx : ‖(-1/x) * (‖x‖:ℂ)‖ ≤ 1 := by
    rw [norm_mul,norm_div,norm_neg,norm_one,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h : ‖x‖ = 0
    · simp [h]
    rw [div_mul_cancel₀ _ h]
  rw [rotate,norm_mul,norm_pow]
  exact (mul_le_of_le_one_left (by positivity) (χ.norm_le_one _)).trans
    (pow_le_one₀ (norm_nonneg _) hx)
lemma dual_height (c : ℤ) (q r : ℕ) (z : ℂ) :
    (cuspZero q r c z).im = ((r:ℂ)*z).im / ‖(q:ℂ)*(r*z)‖^2 := by
  rw [cuspZero_eq,inverted_im,norm_mul,mul_pow,Complex.norm_natCast,Complex.sq_norm,
    div_div, mul_comm (Complex.normSq _)]
lemma dual_denom (c : ℤ) (hq : 0 < q) (hr : 0 < r) (hz : 0 < z.im) :
    ((c:ℂ)*(-1/cuspZero q r c z) + q) * cuspZero q r c z =
      -1 / ((q:ℂ)*(r*z)) := by
  have hw := nz (cuspZero_pos c hq hr hz)
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hz' := nz hz
  rw [add_mul,mul_assoc,div_mul_cancel₀ _ hw,cuspZero]
  field_simp
  ring
lemma point_im (u : ℤ) (q r : ℕ) (z : ℂ) :
    ((r:ℂ)*((u:ℂ)/q+z)).im = ((r:ℂ)*z).im := by
  rw [← Complex.ofReal_natCast (n := q)]
  simp
lemma move_weight (k : ℕ) (c : ℤ) (hq : 0 < q) (hr : 0 < r) (hz : 0 < z.im) (A : ℂ) :
    ((c:ℂ)*(-1/cuspZero q r c z) + q)^k * A *
        (↑(((r:ℂ)*z).im ^ ((k:ℝ)/2)) : ℂ) =
    ((-1 / ((q:ℂ)*(r*z))) * ‖(q:ℂ)*(r*z)‖)^k *
      ((A / cuspZero q r c z ^ k) *
      (↑((cuspZero q r c z).im ^ ((k:ℝ)/2)) : ℂ)) := by
  have hw := nz (cuspZero_pos c hq hr hz)
  have hz' := nz hz
  have hnon : (↑‖(q:ℂ)*(r*z)‖ : ℂ) ≠ 0 := by
    simp [hq.ne',hr.ne',hz']
  have hnon' := hnon
  rw [← mul_assoc] at hnon'
  have hh : 0 ≤ ((r:ℂ)*z).im := by simp; positivity
  rw [dual_height,Real.div_rpow hh (sq_nonneg _),← Real.rpow_natCast_mul (norm_nonneg _) 2,
    Nat.cast_ofNat,show 2*((k:ℝ)/2) = k by ring,Real.rpow_natCast,
    Complex.ofReal_div,Complex.ofReal_pow,← dual_denom c hq hr hz,mul_pow,mul_pow]
  field_simp
lemma transport (H : OGP.Form N k χ a) {u c : ℤ} (hq : 0 < q) (hr : 0 < r)
    (hc : (N:ℤ) ∣ c) (huc : c*(r*u) ≡ -1 [ZMOD (q:ℤ)]) (hz : 0 < z.im) :
    lift k a (r*((u:ℂ)/q+z)) = rotate χ k q r z * dualLift k a (cuspZero q r c z) := by
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp huc
  have hd : -v*(q:ℤ)-(r*u)*c = 1 := by linear_combination hv
  have h := H.modular _ _ _ _ hd hc _ (negative_inverse_pos (cuspZero_pos c hq hr hz))
  rw [Int.cast_natCast,Int.cast_natCast,cusp_action hq hr hv hz] at h
  rw [lift,dress,h,point_im,rotate,dualLift,dress,flip,
    mul_assoc (χ _),mul_assoc (χ _),mul_assoc (χ _),move_weight k c hq hr hz]
lemma sample (H : OGP.Form N k χ a) (hq : q.Prime) (hNr : N*r < q) (hm : 1 ≤ m)
    (hm' : m < q) (hr : 0 < r) (hz : 0 < z.im) :
    lift k a (r*((m:ℂ)/q + z)) = rotate χ k q r z *
      dualLift k a (cuspZero q r (N * (invLift q (-(N*r:ℤ)) * invLift q m)) z) := by
  simpa only [Int.cast_natCast] using transport H hq.pos hr (dvd_mul_right _ _)
    (sample_congruence hq hNr hm hm' hr H.level) hz
end HolShift
end
end
-- Engine.Spectrum
section
noncomputable section
open Finset Filter MaassReduction MaassReduction.Harcos DeltaShift
open scoped Real Topology
namespace HolShift
variable {N k q r m R : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {z w : ℂ} {J K : ℝ} {P : ℝ → ℂ}
def dualRow (N k : ℕ) (a : ℕ → ℂ) (w : ℂ) (x : ℝ) := dualLift k a (w+N*(x:ℂ))
lemma dualRow_period (H : OGP.Form N k χ a) (hw : 0 < w.im) :
    Function.Periodic (dualRow N k a w) 1 := by
  intro x
  unfold dualRow
  rw [Complex.ofReal_add,Complex.ofReal_one,mul_add,mul_one,← add_assoc]
  exact dual_period H (by simpa using hw)
lemma dualRow_change (H : OGP.Form N k χ a) (hj : bounded (lift k a) J)
    (hw : 0 < w.im) (hq : 0 < q) (x : ℝ) :
    ‖dualRow N k a w (x+1/(q:ℝ)) - dualRow N k a w x‖ ≤
      (2*J*2^((k:ℝ)/2))*N / ((q:ℝ)*w.im) := by
  have h := horizontal_change (flip_hol k (F := OGP.series a) H.wave.diff_series)
    (dual_bound hj) (z := w+N*(x:ℂ)) (by simpa using hw) ((N:ℝ)/q)
  rw [abs_of_nonneg (by positivity : 0 ≤ (N:ℝ)/q)] at h
  have he : (w+N*(x:ℂ)).im = w.im := by simp
  rw [he,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast] at h
  unfold dualRow
  rw [Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_one,Complex.ofReal_natCast,
    mul_add,← add_assoc,← mul_div_assoc,mul_one]
  exact h.trans_eq (by ring)
def AtZero (N k : ℕ) (a : ℕ → ℂ) (K : ℝ) : Prop :=
  ∀ q r : ℕ, q.Prime → N*r < q → 0 < r → ∀ z : ℂ, 0 < z.im → ∀ A : ℤ,
    Spectrum q (fun m => dualLift k a (cuspZero q r (N * (A * invLift q m)) z)) (K * cost q r z)
theorem at_zero (H : OGP.Form N k χ a) : ∃ K : ℝ, 0 < K ∧ AtZero N k a K := by
  obtain ⟨C,hC,hg⟩ := grid_fourier_of_scalar grid_scalar
  obtain ⟨J,hJ,hj⟩ := lift_bound H
  let M := max J ((2*J*2^((k:ℝ)/2))*N)
  have hM : 0 < M := hJ.trans_le (le_max_left _ _)
  refine ⟨C*M,by positivity,?_⟩
  intro q r hq _ hr z hz A
  let w := cuspZero q r 0 z
  have hw : 0 < w.im := cuspZero_pos _ hq.pos hr hz
  obtain ⟨c,hc,he⟩ := hg q hq M w.im hM hw (dualRow N k a w) (dualRow_period H hw)
    (fun x => (dual_bound hj _ (show 0 < (w+N*(x:ℂ)).im by simpa using hw)).trans
      (le_max_left _ _))
    (fun x => (dualRow_change H hj hw hq.pos x).trans
      (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))
  have hfun : (fun m : ℕ => dualLift k a (cuspZero q r (N * (A * invLift q m)) z)) =
      fun m : ℕ => ∑ n ∈ range q, c n * phase q (n*(A*invLift q m)) := by
    funext m
    rw [← he (A*invLift q m)]
    unfold dualRow w cuspZero
    push_cast
    congr 1
    ring
  rw [hfun]
  exact spectrum_reindex hq.pos A hc
theorem atom (H : OGP.Form N k χ a) (hc : AtZero N k a K)
    (hq : q.Prime) (hNr : N*r < q) (hr : 0 < r) (hz : 0 < z.im) :
    Spectrum q (fun m : ℕ => lift k a (r*((m:ℂ)/q + z))) (K * cost q r z) := by
  obtain ⟨c,hc₁,hc₂⟩ := hc q r hq hNr hr z hz (invLift q (-(N*r:ℤ)))
  refine ⟨fun n => rotate χ k q r z * c n, ?_, ?_⟩
  · refine le_trans (sum_le_sum ?_) hc₁
    intro i _
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (rotate_norm _ _ _ _ _)
  · intro m hm hm'
    dsimp only at hc₂ ⊢
    rw [sample H hq hNr hm hm' hr hz, hc₂ m hm hm',mul_sum]
    exact sum_congr rfl fun _ _ => (mul_assoc _ _ _).symm
theorem spectrum (H : OGP.Form N k χ a) (hc : AtZero N k a K)
    (hr : 0 < r) (hn : N*r ≤ R^254) (h : Model (lift k a) r R J K P)
    (hq : q.Prime) (hl : R^254 < q) (hu : q ≤ R^257) :
    ∃ v : ℕ → ℂ, (∀ m : ℕ, ‖P (-(m:ℝ)/q) - v m‖ ≤ 1) ∧ Spectrum q v ((R:ℝ)^259) := by
  obtain ⟨s,z,c,hz,hx,_,hw⟩ := h
  let F (i m : ℕ) := lift k a (r*((m:ℂ)/q+z i))
  have hs := spectrum_sum (s := s) (c := c) (F := F) (B := fun i => K * cost q r (z i))
    (fun i hi => atom H hc hq (hn.trans_lt hl) hr (hz i hi))
  obtain ⟨d,hd,he⟩ := hs
  refine ⟨_,?_,d,hd.trans (hw q hq.pos hu),he⟩
  intro m
  simpa only [F,Complex.ofReal_div,Complex.ofReal_natCast,neg_div] using hx ((m:ℝ)/q)
end HolShift
end
end
-- Engine.Grid
section
noncomputable section
open Finset Filter MaassMode MaassReduction MaassReduction.Harcos
open scoped Real Topology ContDiff ComplexConjugate
namespace HolShift
open DeltaShift
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a b₀ : ℕ → ℂ}
    {K J : ℝ} {p r T R : ℕ} {W G : ℝ → ℝ}
theorem packet_grid (H : OGP.Form N k χ b₀)
    (hj : ∀ z : ℂ, 0 < z.im → ‖lift k b₀ z‖ ≤ J) (hc : AtZero N k b₀ K)
    (hR : 4000 ≤ R) (hp : 0 < p) (hr : 0 < r)
    (hW : N*r ≤ R^254 ∧ Model (lift k b₀) r R J K (packet a T r W))
    (hG : N*p ≤ R^254 ∧ Model (lift k b₀) p R J K (packet a T p G))
    {b : ℤ} (hb : b ≠ 0) (hD : (r+p)*T + b.natAbs ≤ 6*R^430) :
    ‖∫ x in (0:ℝ)..1, MaassMode.e (-(b:ℝ)*x) *
        (packet a T r W x * conj (packet a T p G x))‖ ≤ (R:ℝ)^394 := by
  obtain ⟨c,he,heval⟩ := grid_identity a T p r b W G _ hD
  have hu := model_uniform hj hr hW.2
  have hv := model_uniform hj hp hG.2
  have h1 : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  rw [he]
  refine grid_budget hR hb (le_trans (Nat.le_add_left _ _) hD) le_rfl c ?_ ?_
  · intro q m _
    rw [heval,gridSample,norm_mul,DeltaShift.phase_norm,one_mul,norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hu _) (hv _) (norm_nonneg _) (by positivity)).trans_eq (by ring)
  intro q hq hl hq' hnd
  obtain ⟨u',heu,hsu⟩ := spectrum H hc hr hW.1 hW.2 hq hl hq'
  obtain ⟨v',hev,hsv⟩ := spectrum H hc hp hG.1 hG.2 hq hl hq'
  rw [heval]
  have h := mixed_average hq hnd (one_le_pow₀ h1 (n := 216)) (by positivity : 0 ≤ (R:ℝ)^259)
    (u := fun m : ℕ => packet a T r W (-(m:ℝ)/q))
    (v := fun m : ℕ => packet a T p G (-(m:ℝ)/q))
    (fun _ => hu _) (fun _ => hv _) heu hev hsu hsv
  rw [← pow_add,show 216+216 = (432:ℕ) from rfl] at h
  exact h.trans (prime_budget (by exact_mod_cast hR) (by exact_mod_cast hl.le))
def SmoothShift (N : ℕ) (a : ℕ → ℂ) : Prop :=
    ∀ D : ℕ → ℝ, ∃ C : ℝ, 0 < C ∧ ∃ k : ℕ, ∀ᶠ U : ℝ in atTop,
    ∀ M : ℝ, 1 ≤ M → M^k ≤ U → ∀ T p r : ℕ,
    Dilation N M U T p → Dilation N M U T r → p.Coprime r →
    ∀ b : ℤ, 0 < b → (b:ℝ) ≤ U →
    ∀ W G : ℝ → ℝ, Test D M U W → Test D M U G →
    (∀ n : ℕ, T < n → W (r*n) = 0) → (∀ n : ℕ, T < n → G (p*n) = 0) →
    ‖∑ uv ∈ ((Icc 1 T) ×ˢ (Icc 1 T)).filter (fun uv => (r:ℤ)*uv.1 - (p:ℤ)*uv.2 = b),
      ((W (r*uv.1) * G (p*uv.2) : ℝ) : ℂ) * (a uv.1 * conj (a uv.2))‖ ≤
      C * price M (r*p) U U
theorem smooth_shift (H : OGP.Form N k χ a) : SmoothShift N (OGP.normalized k a) := by
  intro D
  obtain ⟨J,hJ,hj⟩ := lift_bound H
  obtain ⟨K,hK,hc⟩ := at_zero H
  obtain ⟨κ,L,hs⟩ := synthesize H D J K hJ hK
  refine ⟨1,one_pos,κ,?_⟩
  filter_upwards [grid_scale (max L 4000)] with U hu M hm hk T p r hp hr _ b hb hb' W G hw hg hw' hg'
  obtain ⟨R,hR,hlo,hhi⟩ := hu
  obtain ⟨hl,hR'⟩ := max_le_iff.mp hR
  have hd : (r+p)*T + b.natAbs ≤ 6*R^430 := by
    have hb'' : (b.natAbs:ℝ) ≤ U := by
      rw [← Int.cast_natCast, Int.natCast_natAbs, abs_of_pos hb]
      exact hb'
    apply Nat.cast_le (α := ℝ) |>.mp
    push_cast
    linarith only [hr.2.2.2.2,hp.2.2.2.2,hb'',hhi]
  rw [packet_identity,one_mul]
  exact (packet_grid H hj hc hR' hp.1.pos hr.1.pos
    (hs R hl U M hlo hhi hm hk T r hr W hw hw')
    (hs R hl U M hlo hhi hm hk T p hp G hg hg') hb.ne' hd).trans
    (grid_price (by omega) hp.1.pos hr.1.pos hm hlo)
open MaassReduction.Edge
theorem edge_bound (hN : 0 < N) (hs : SmoothShift N a) : EdgeBound a := by
  obtain ⟨D,hD⟩ := Edge.tests
  obtain ⟨C,hC,k,h⟩ := hs D
  have hu : Tendsto (fun X => 2*ceilingZ X*X) atTop atTop :=
    tendsto_atTop_mono' _ ((scale_large k).mono fun _ hh => hh.1) tendsto_id
  unfold EdgeBound
  filter_upwards [uniform_price C hC,scales,eventually_gt_atTop 1,hu.eventually h,
      admissible N hN,scale_large k]
    with X hcost hsc hx hh hDilation hk p r hp hr hne b hb l u _ _ hu t ht
  obtain ⟨hd,hz⟩ := hsc
  have hx0 := zero_lt_one.trans hx
  have hz1 : 1 ≤ ceilingZ X := by linarith
  have hd' : (0:ℝ) < width X := by positivity
  have pp := (pool_mem hp).1
  have pr := (pool_mem hr).1
  have hp' : (0:ℝ) < p := by exact_mod_cast pp.pos
  have hr' : (0:ℝ) < r := by exact_mod_cast pr.pos
  have hcop := (Nat.coprime_primes pp pr).mpr hne
  let M := 2 * ceilingZ X ^ 12
  let U := 2 * ceilingZ X * X
  let W := firstWeight r l u X t
  let G := left p l u (width X)
  have hM : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ hz1)
  have dp := hDilation p hp
  have dr := hDilation r hr
  by_cases hline : (fullLine X p r b).Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hline,sum_empty,norm_zero]
    positivity
  have hbU := shift_range dp.2.2.2.2 dr.2.2.2.2 hline
  specialize hh M hM hk.2 ⌊2*X⌋₊
  obtain ⟨hw,hg⟩ := hD X hx0 hd hz1 p r hp hr l u hu t ht
  have hw0 (i : ℕ) (hi : ⌊2*X⌋₊ < i) : W (r*i) = 0 := by
    have hi' : 2*X < i := Nat.lt_of_floor_lt hi
    unfold W firstWeight
    rw [Pi.mul_apply,left_vanish hr' hu hd' (mul_lt_mul_of_pos_left (by linarith) hr'),mul_zero]
  have hg0 (i : ℕ) (hi : ⌊2*X⌋₊ < i) : G (p*i) = 0 := by
    have hi' : 2*X < i := Nat.lt_of_floor_lt hi
    exact left_vanish hp' hu hd' (mul_lt_mul_of_pos_left (by linarith) hp')
  have he : (∑ uv ∈ fullLine X p r b,
       factor X l u t uv * (a uv.1 * conj (a uv.2))) = weighted X p r b W G a := by
    refine sum_congr rfl fun uv _ => ?_
    unfold W G firstWeight
    rw [Pi.mul_apply,left_eval hr' _ _ _ _ hd',left_eval hp' _ _ _ _ hd',affine,
      show 1 / ((r:ℝ)*X) * (r*uv.1) + (t:ℝ)/X = (uv.1+t)/X by field_simp]
    rfl
  rw [he]
  rcases lt_or_gt_of_ne hb with hn | hn
  · rw [← Complex.norm_conj,← swap]
    have hneg : ((-b:ℤ):ℝ) ≤ U := by
      rw [Int.cast_neg]
      exact (neg_le_abs _).trans hbU
    exact (hh r p dr dp hcop.symm (-b) (neg_pos.mpr hn)
      hneg G W hg hw hg0 hw0).trans (hcost r p hr hp)
  · exact (hh p r dp dr hcop b hn (abs_le.mp hbU).2 W G hw hg hw0 hg0).trans
      (hcost p r hp hr)
theorem off_diagonal (H : OGP.Form N k χ a) : EdgeBound (OGP.normalized k a) :=
  edge_bound H.level (smooth_shift H)
end HolShift
end
end
-- Engine.Window
section
open private MaassReduction.window_polynomial MaassReduction.window_growth from
  Conjectures.Goldbach.Ogp01Maass.Part2Window
noncomputable section
open Finset Filter MaassReduction
namespace HolShift
lemma resize {A B t : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) (ht : 1 ≤ t) :
    (↑(1 + ⌈A / t⁻¹^4 + B / t⁻¹^2⌉₊ : ℕ) : ℝ) ≤
    2 * ↑(1 + ⌈A / (1:ℝ)^4 + B / (1:ℝ)^2⌉₊ : ℕ) * t^4 := by
  have ht0 := zero_lt_one.trans_le ht
  rw [inv_pow,inv_pow,div_inv_eq_mul,div_inv_eq_mul,one_pow,one_pow,div_one,div_one,
    Nat.cast_add,Nat.cast_one,Nat.cast_add,Nat.cast_one]
  have hh := (Nat.ceil_lt_add_one (by positivity : 0 ≤ A*t^4+B*t^2)).le
  have hu := mul_le_mul_of_nonneg_right (Nat.le_ceil (A+B)) (by positivity : 0 ≤ t^4)
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht (by decide : 2 ≤ 4)) hb
  have hn := Nat.cast_nonneg (α := ℝ) ⌈A+B⌉₊
  linarith only [hh,hu,hc,one_le_pow₀ ht (n := 4),mul_nonneg hn (pow_nonneg ht0.le 4)]
theorem budget (D : ℕ) (B : ℝ) {C : ℝ} (hC : 1 ≤ C) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, (q:ℝ) ≤ Real.log X ^ B →
      (threshold q ⌊2*X⌋₊ C X (Real.log X ^ D)⁻¹ : ℝ) ≤ floorW X ∧
      2 * (harmonic ⌊2*X⌋₊ C * q * C^2) ≤ (ceilingZ X)^2 * ((Real.log X ^ D)⁻¹)^2 := by
  obtain ⟨i,hi⟩ := MaassReduction.window_polynomial B hC (by norm_num : (0:ℝ)<1)
  let j := 1+i+D*4
  filter_upwards [hi, MaassReduction.window_growth j,Real.tendsto_log_atTop.eventually_ge_atTop 2,
    eventually_gt_atTop (1:ℝ)] with X hx hw hl hx1 q hq
  have hL : 1 ≤ Real.log X := by linarith
  have hL0 : 0 < Real.log X := by linarith
  have hn : 0 ≤ harmonic ⌊2*X⌋₊ C := sum_nonneg fun _ _ => by positivity
  obtain ⟨ht,ha⟩ := hx q hq
  rw [neg_add_cancel,Real.rpow_zero] at ht
  have hb : 2 * Real.log X ^ i * (Real.log X ^ D)^4 ≤ Real.log X ^ j := by
    rw [show j = 1+i+D*4 from rfl,pow_add,pow_add,pow_mul,pow_one]
    gcongr
  constructor
  · have hp : 0 ≤ MaassMode.loss C X := by
      have := Real.log_nonneg (show 1 ≤ 2*X by linarith)
      unfold MaassMode.loss
      positivity
    refine (resize (by positivity) (by positivity) (one_le_pow₀ hL (n := D))).trans ?_
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht (by norm_num))
      (by positivity)).trans (hb.trans hw.1)
  · rw [inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity)]
    have hz : Real.log X ^ j ≤ ceilingZ X :=
      (pow_le_pow_right₀ hL (by omega : j ≤ j+2)).trans hw.2
    exact (mul_le_mul (mul_le_mul_of_nonneg_left ha (by norm_num))
      (pow_le_pow_right₀ (one_le_pow₀ hL (n := D)) (by decide : 2 ≤ 4))
        (by positivity) (by positivity)).trans
          (hb.trans (hz.trans (le_self_pow₀ ((one_le_pow₀ hL).trans hz) (by decide))))
end HolShift
end
end
-- Engine.Marked
section
noncomputable section
open Finset Filter MaassReduction MaassReduction.Edge
namespace HolShift
def project (X : ℝ) (h : ℤ) (a : ℕ → ℂ) (n : ℕ) :=
  if tags (pool X) ((n:ℤ)+h).toNat = 0 then 0 else a n
lemma proj_le (X : ℝ) (h : ℤ) (a : ℕ → ℂ) (n : ℕ) :
    ‖project X h a n‖ ≤ ‖a n‖ := by
  unfold project
  split <;> simp
lemma proj_eq {X : ℝ} {h : ℤ} {a : ℕ → ℂ} {l u t : ℕ} (ht : t ∈ support (Icc l u) h) :
    shifted (tapered X l u (project X h a)) h t =
    if tags (pool X) t = 0 then 0 else shifted (tapered X l u a) h t := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp ht
  have hp := (mem_filter.mp hn).2
  simp only [shifted,tapered,project,Int.toNat_of_nonneg hp.le,add_sub_cancel_right,
    Int.toNat_natCast,mul_ite,mul_zero]
lemma rows_eq (X : ℝ) (h : ℤ) (a : ℕ → ℂ) (l u : ℕ) {p : ℕ} (hp : p ∈ pool X) :
    row (support (Icc l u) h) (shifted (tapered X l u (project X h a)) h) p =
    row (support (Icc l u) h) (shifted (tapered X l u a) h) p := by
  funext m
  have ht : tags (pool X) (p*m) ≠ 0 :=
    (card_pos.mpr ⟨p,mem_filter.mpr ⟨hp,dvd_mul_right p m⟩⟩).ne'
  unfold row
  split
  next hc => rw [proj_eq hc,ite_eq_right ht]
  rfl
lemma off_eq (X : ℝ) (h : ℤ) (a : ℕ → ℂ) (l u M : ℕ) :
    offdiag (pool X) M (row (support (Icc l u) h) (shifted (tapered X l u (project X h a)) h)) =
    offdiag (pool X) M (row (support (Icc l u) h) (shifted (tapered X l u a) h)) := by
  refine sum_congr rfl fun p hp => sum_congr rfl fun r hr => ?_
  unfold corr
  rw [rows_eq _ _ _ _ _ hp,rows_eq _ _ _ _ _ (mem_erase.mp hr).2]
def tests (C : ℝ) (g : ℕ → ℂ) : Prop :=
  (∀ m n : ℕ, 0 < m → 0 < n → m.Coprime n → g (m*n) = g m*g n) ∧
    ∀ n : ℕ, 0 < n → ‖g n‖ ≤ tau C n
def domain (I : Finset ℕ) (h b : ℤ) (q : ℕ) :=
  I.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h)
def Marked (a : ℕ → ℂ) : Prop :=
    ∀ (D : ℕ) (B C : ℝ), 1 ≤ C → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → |(h:ℝ)| ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    tests C g → ‖∑ n ∈ domain I h b q,
      project X h a n * g ((n : ℤ)+h).toNat‖ ≤ K*X*(Real.log X ^ D)⁻¹
set_option maxHeartbeats 1000000 in
theorem marked_of_edge {a : ℕ → ℂ} (h₂ : MaassMode.LinearSecond a) (hb : EdgeBound a) :
    Marked a := by
  classical
  intro D B C hC
  obtain ⟨A,hA,hsecond⟩ := h₂
  have hC' : 0 < C := by linarith
  obtain ⟨X₀,h0⟩ := eventually_atTop.1 ((eventually_gt_atTop (1:ℝ)).and
    ((budget D B hC).and ((offdiag_estimate hb).and (scales.and large_z))))
  refine ⟨(A+1)+(A+1+1)*(2+C),X₀,by positivity,?_⟩
  rintro X h b q I g hx hh hhX hq hqx hi ho ⟨hmul,hg⟩
  obtain ⟨hx1,hw,hoF,⟨hwidth,hz'⟩,hz⟩ := h0 X hx
  have hx0 := zero_lt_one.trans hx1
  have hz1 : 1 ≤ ceilingZ X := by linarith
  obtain ⟨hw,hwin⟩ := hw q hqx
  let R := (Real.log X ^ D)⁻¹
  have hr : 0 < R := inv_pos.mpr (pow_pos (Real.log_pos hx1) _)
  unfold domain
  let J := I.filter (fun n : ℕ => 0 < (n:ℤ)+h)
  have hfilter : I.filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)] ∧ 0 < (n:ℤ)+h) =
      J.filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)]) := by
    ext n
    simp only [J,mem_filter]
    tauto
  rw [hfilter]
  by_cases hJ : J.Nonempty
  case neg =>
    rw [not_nonempty_iff_eq_empty.mp hJ,filter_empty,sum_empty,norm_zero]
    exact le_of_lt (mul_pos (by positivity) hr)
  let l := J.min' hJ
  let u := J.max' hJ
  obtain ⟨hli,hpos⟩ := mem_filter.mp (show l ∈ J from min'_mem J hJ)
  have hui := (mem_filter.mp (show u ∈ J from max'_mem J hJ)).1
  have hlu : l ≤ u := min'_le J _ (max'_mem _ _)
  have hl := (hi l hli).1
  have hup := (hi u hui).2
  have heq : J = Icc l u := by
    ext n
    constructor
    · intro hn
      exact mem_Icc.mpr ⟨min'_le J _ hn,le_max' J _ hn⟩
    · intro hn
      obtain ⟨hn,hn'⟩ := mem_Icc.mp hn
      exact mem_filter.mpr ⟨ho.out hli hui ⟨hn,hn'⟩, by omega⟩
  rw [heq]
  have hi' (n) (hn : n ∈ Icc l u) : 1 ≤ n ∧ (n:ℝ) ≤ X :=
    hi n (mem_filter.mp (show n ∈ J by rwa [heq])).1
  have hj' (n) (hn : n ∈ Icc l u) : (n:ℝ) ≤ X ∧ 0 < (n:ℤ)+h :=
    ⟨(hi' n hn).2,(mem_filter.mp (show n ∈ J by rwa [heq])).2⟩
  have ha' : ∑ n ∈ Icc l u, ‖project X h a n‖^2 ≤ A * X :=
    (sum_le_sum (fun n _ => pow_le_pow_left₀ (norm_nonneg _) (proj_le X h a n) 2)).trans
      (hsecond X hx0.le (Icc l u) hi')
  have hrem : remaining q (support (Icc l u) h) (pool X) (shifted (tapered X l u (project X h a)) h)
      ⌊2*X⌋₊ C X R 1 := by
    refine ⟨?_,?_,?_⟩
    · intro p hp
      exact ⟨(pool_mem hp).1,Nat.cast_lt.mp (hw.trans_lt (pool_mem hp).2.1)⟩
    · have hnn : 0 ≤ harmonic ⌊2*X⌋₊ C := sum_nonneg fun _ _ => by positivity
      rw [off_eq]
      exact absorb_offdiag (show 0 < ceilingZ X from Real.exp_pos _) (by positivity) hwin
        (hoF h l u hh hhX hl hlu hup hpos)
    · have hzsum : (∑ t ∈ unmarked (support (Icc l u) h) (pool X),
          ‖shifted (tapered X l u (project X h a)) h t‖^2) = 0 := by
        refine sum_eq_zero fun t ht => ?_
        obtain ⟨ht,he⟩ := mem_filter.mp ht
        rw [proj_eq ht, ite_eq_left he,norm_zero,zero_pow (by decide : 2 ≠ 0)]
      rw [hzsum,zero_mul]
      exact sq_nonneg _
  have hc := tapered_cost hA hC hx1 hr hhX hj' ha' hrem
  have hs' := (shift_bound q hq b (tapered X l u (project X h a)) g
    (fun _ hp => (pool_mem hp).1) hC hhX hj' hmul hg).trans hc
  have herr := edge_error hx1 hC hr hA hz1 (hw.trans hz) hwidth hhX hup hpos ha' hg
    ((Icc l u).filter (fun n : ℕ => (n:ℤ) ≡ b [ZMOD (q:ℤ)])) (filter_subset _ _)
  refine (norm_le_norm_sub_add _ _).trans ((add_le_add herr hs').trans_eq ?_)
  unfold R
  ring
theorem marked {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    (H : OGP.Form N k χ a) : Marked (OGP.normalized k a) :=
  marked_of_edge (second H) (off_diagonal H)
end HolShift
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
def Harmonic (k : ℕ) (a : ℕ → ℂ) (α : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ H : ℕ in atTop,
    unionMass (absolute k a) (primes H) ≤ (α+δ)*center H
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
lemma pool_avoids (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ log X ^ R →
      ∀ p ∈ pool X, ¬ p ∣ q := by
  filter_upwards [eventually_gt_atTop (1:ℝ),center_grow.eventually_ge_atTop R,
    center_grow.eventually_ge_atTop 0] with X hx hy hy' q hq hr p hp
  have hw : log X ^ R ≤ floorW X := by
    rw [Real.rpow_def_of_pos (Real.log_pos hx),floorW,sq]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy hy')
  exact fun hf => (not_le_of_gt ((hr.trans hw).trans_lt (pool_mem hp).2.1))
    (Nat.cast_le.mpr (Nat.le_of_dvd hq hf))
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
lemma outside_under (S : Finset ℕ) (M : ℕ) : Under (outside S M) (poly M) := by
  constructor
  · intro p hp
    simp [outside,poly]
  · intro p hp j
    unfold outside
    split
    · exact zero_le_one
    · exact (poly_pos _ _ _).le
  · intro p hp j
    unfold outside
    split
    · exact poly_ge _ _ _
    · exact le_rfl
lemma outside_moment (S : Finset ℕ) (M L n : ℕ) :
    prodAt (outside S M) n ^ L = prodAt (outside S (M*L)) n := by
  unfold prodAt profile
  rw [← prod_pow]
  refine prod_congr rfl fun p hp => ?_
  by_cases hx : p ∈ S <;> simp [outside,hx,poly,pow_mul]
lemma outside_load (S : Finset ℕ) (M H : ℕ) :
    loadSum (outside S M) (poly 0) (primes H) ≤
    2^M * unionMass plain (primes H \ S) := by
  rw [loadSum,unionMass,mul_sum,show primes H \ S = (primes H).filter (fun p => p ∉ S) by
    ext; simp, sum_filter]
  refine sum_le_sum fun p hp => ?_
  by_cases hm : p ∈ S
  · simp [hm,loadAt,outside,poly,show (1:ℝ)+1-2=0 by norm_num]
  · rw [ite_eq_left hm,← mul_div_assoc,loadAt,outside,ite_eq_right hm]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    norm_num [poly,plain]
lemma slice_unit (H : ℕ) : slice 0 0 1 H = Icc 1 H := by
  ext n
  simp [slice,link,hop,Int.modEq_iff_dvd]
lemma ap_unit (A : ℕ → ℕ → ℝ) (H : ℕ) :
    apSum 0 0 1 H (prodAt A) (prodAt (poly 0)) = ∑ n ∈ Icc 1 H, prodAt A n := by
  rw [apSum,slice_unit]
  exact sum_congr rfl fun n _ => by simp [prodAt,profile,poly]
lemma moment_bound (M : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
      ∑ n ∈ Icc 1 (extent X), prodAt (outside (sievePrimes 1 X h) M) n ≤ rate (extent X) 2 := by
  filter_upwards [ext_top.eventually (sieve_log (poly_envelope M) 0 (δ:=1) one_pos 0),
    coverage (δ:=1/2^M) (by positivity)] with X hs hc h hh hx
  let S := sievePrimes 1 X h
  let H := extent X
  have hb : loadSum (outside S M) (poly 0) (primes H) ≤ 1 * center H := by
    refine (outside_load S M H).trans ((mul_le_mul_of_nonneg_left (hc h hh hx).2
      (by positivity : (0:ℝ) ≤ 2^M)).trans_eq ?_)
    rw [← mul_assoc,mul_one_div_cancel (by positivity : (2:ℝ)^M ≠ 0)]
  have hm : Flat (outside S M) 1 := fun p hp h => (hp.not_dvd_one h).elim
  have ht : ∀ q, Flat (poly 0) q := fun q p _ _ j => by simp [poly]
  have hl := hs 0 0 1 (by norm_num) (by simp) _ _ (outside_under S M)
    (poly_envelope 0).under hm (ht _) (ht _) 1 hb
  rwa [ap_unit,Nat.cast_one,div_one,one_add_one_eq_two] at hl
def rare (S : Finset ℕ) (M H : ℕ) (δ : ℝ) :=
  (Icc 1 H).filter fun n => log H ^ δ < prodAt (outside S M) n
lemma rare_bound (M : ℕ) (hd : 0 < δ) (E : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
      ((rare (sievePrimes 1 X h) M (extent X) δ).card : ℝ) ≤ rate (extent X) E := by
  obtain ⟨L,hL⟩ := exists_nat_gt ((2-E)/δ)
  rw [div_lt_iff₀ hd] at hL
  filter_upwards [moment_bound (M*L),ext_top.eventually (logs.eventually_ge_atTop 1)]
    with X hm hl h hh hx
  let S := sievePrimes 1 X h
  let H := extent X
  change 1 ≤ log H at hl
  have hl' : 0 < log H := zero_lt_one.trans_le hl
  have hd' : 0 < log H ^ (δ*(L:ℝ)) := by positivity
  apply le_of_mul_le_mul_right _ hd'
  rw [rate_mul hl',← nsmul_eq_mul,← sum_const]
  refine le_trans (b := ∑ n ∈ rare S M H δ, prodAt (outside S (M*L)) n) ?_ ?_
  · refine sum_le_sum fun n hn => ?_
    rw [Real.rpow_mul_natCast hl'.le,← outside_moment]
    exact pow_le_pow_left₀ (by positivity) (mem_filter.mp hn).2.le L
  · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun n _ _ => (outside_under S (M*L)).prod_nn n)).trans ((hm h hh hx).trans ?_)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl
      (by linarith only [hL] : (2:ℝ) ≤ E+δ*L)) (Nat.cast_nonneg _)
def bad (h : ℤ) (F : Finset ℕ) (H : ℕ) :=
  F ∪ (link h H).filter fun n => hop h n ∈ F
lemma thin (M : ℕ) (hd : 0 < δ) (E : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ h : ℤ, 0 < |h| → |(h:ℝ)| ≤ X →
      ((bad h (rare (sievePrimes 1 X h) M (extent X) δ) (extent X)).card:ℝ) ≤ rate (extent X) E := by
  filter_upwards [rare_bound M hd (E-1),ext_top.eventually (rate_compare 2
    (show E-1 < E by linarith))] with X hc hr h hh hx
  have hs := hc h hh hx
  refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
  rw [Nat.cast_add]
  exact (add_le_add hs ((Nat.cast_le.mpr (link_count _ _ _)).trans hs)).trans
    ((two_mul _).symm.le.trans hr)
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
def Tempered (k : ℕ) (a : ℕ → ℂ) (b : ℤ) (q : ℕ) : Prop :=
  ∀ p : ℕ, p.Prime → p ∣ q → (p:ℤ) ∣ b → ∀ j : ℕ, absolute k a (p^j) ≤ j+1
lemma absolute_nn (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : 0 ≤ absolute k a n := norm_nonneg _
lemma abs_one (f : Form N k χ a) : absolute k a 1 = 1 := by
  simp [absolute,OGP.normalized,f.one]
lemma abs_product (f : Form N k χ a) (hn : 0 < n) :
    absolute k a n = prodAt (fun p j => absolute k a (p^j)) n := by
  have hx : absolute k a n ^ 2 = (prodAt (fun p j => absolute k a (p^j)) n)^2 := by
    rw [prodAt,profile,← prod_pow]
    exact weight_eq_profile f.weights (factors_prime n) ⟨hn,Subset.rfl⟩
  have hy : 0 ≤ prodAt (fun p j => absolute k a (p^j)) n :=
    by unfold prodAt profile; exact prod_nonneg fun _ _ => absolute_nn _ _ _
  exact (sq_eq_sq₀ (absolute_nn _ _ _) hy).mp hx
lemma tau_prod (hC : 1 ≤ C) (hm : C ≤ M + (1:ℝ)) (hn : 0 < n) :
    tau C n ≤ prodAt (poly M) n := by
  refine (MaassMode.weight_le hC hm hn).trans_eq ?_
  rw [Conjectures.Goldbach.Ogp12DiagonalWeighted_aux.tau,Nat.card_divisors hn.ne',
    Nat.cast_prod,← prod_pow]
  simp [prodAt,profile,poly]
namespace Sieve
def localA (k : ℕ) (a : ℕ → ℂ) (q p j : ℕ) : ℝ :=
  if p ∣ q then 1 else absolute k a (p^j)
def localB (S : Finset ℕ) (p j : ℕ) : ℝ :=
  if p ∈ S ∧ j ≠ 0 then 0 else 1
lemma abs_local (f : Form N k χ a) (hp : p.Prime) (j : ℕ) :
    absolute k a (p^j) ≤ major (wt k a) 0 p j := by
  have h₁ := (major_tame f 0).ge hp j
  have h₂ := major_ge f.weights 0 p j
  rw [poly,pow_zero,one_mul] at h₂
  change absolute k a (p^j) ^ 2 ≤ _ at h₂
  nlinarith [sq_nonneg (absolute k a (p^j)-1)]
lemma under_a (f : Form N k χ a) (q : ℕ) : Under (localA k a q) (major (wt k a) 0) := by
  constructor
  · intro p _
    simp [localA,abs_one f]
  · intro p _ j
    unfold localA
    split
    · exact zero_le_one
    · exact absolute_nn _ _ _
  · intro p hp j
    unfold localA
    split
    · exact (major_tame f 0).ge hp j
    · exact abs_local f hp j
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
lemma flat_a (k : ℕ) (a : ℕ → ℂ) (q : ℕ) : Flat (localA k a q) q := by
  intro p hp hd j
  simp [localA,hd]
lemma flat_b (hs : ∀ p ∈ S, ¬p ∣ q) : Flat (localB S) q := by
  intro p hp hd j
  simp [localB,show p ∉ S from fun hm => hs p hm hd]
lemma abs_bound (f : Form N k χ a) (hn : 0 < n) :
    absolute k a n ≤ prodAt (major (wt k a) 0) n := by
  rw [abs_product f hn]
  exact prod_le_prod₀ (fun _ _ => absolute_nn _ _ _) fun p hp => abs_local f (factors_prime n p hp) _
lemma abs_strip (f : Form N k χ a) (ht : Tempered k a b q)
    (hs : ∀ p ∈ S, ¬p ∣ q) (hm : 1 ≤ M) (hn : 0 < n) (hb : (n:ℤ) ≡ b [ZMOD (q:ℤ)]) :
    absolute k a n ≤ prodAt (localA k a q) n * prodAt (outside S M) n := by
  rw [abs_product f hn,prodAt,prodAt,prodAt,profile,profile,profile,← prod_mul_distrib]
  refine prod_le_prod₀ (fun _ _ => absolute_nn _ _ _) fun p hp => ?_
  obtain ⟨hp',hd,_⟩ := Nat.mem_primeFactors.mp hp
  by_cases hc : p ∣ q
  · have hv : (p:ℤ) ∣ b := by
      have hb' := (Int.modEq_iff_dvd.mp hb)
      exact (dvd_sub_left (Int.natCast_dvd_natCast.mpr hd)).mp
        ((Int.natCast_dvd_natCast.mpr hc).trans hb')
    rw [localA,ite_eq_left hc,one_mul,outside,ite_eq_right (fun h => hs p h hc)]
    exact (ht p hp' hc hv _).trans ((pow_one _).symm.le.trans
      (pow_le_pow_right₀ (by simp) hm))
  · rw [localA,ite_eq_right hc]
    apply le_mul_of_one_le_right (absolute_nn _ _ _)
    unfold outside
    split
    · exact le_rfl
    · exact poly_ge _ _ _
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
lemma first_cost (k : ℕ) (a : ℕ → ℂ) (hs : ∀ p ∈ S, ¬p ∣ q) (H : ℕ) :
    loadSum (localA k a q) (localB S) (primes H) ≤
      unionMass (absolute k a) (primes H) - 2*unionMass plain (primes H) +
      2*unionMass plain (primes H \ S) := by
  rw [loadSum,unionMass,unionMass,unionMass,mul_sum,mul_sum,
    show primes H \ S = (primes H).filter (fun p => p ∉ S) by ext;simp,
    sum_filter,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun p hp => ?_
  unfold loadAt localA localB plain
  rw [pow_one]
  by_cases hm : p ∈ S
  · simp [hm,hs p hm,sub_mul,div_eq_mul_inv]
  · rw [ite_eq_left hm,← mul_div_assoc,← sub_div,← add_div,
      ite_eq_right (show ¬(p ∈ S ∧ (1:ℕ) ≠ 0) from fun h => hm h.1)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg p)
    split <;> linarith [absolute_nn k a p]
lemma plain_lower (hd : 0 < δ) :
    ∀ᶠ H : ℕ in atTop, (1-δ)*center H ≤ unionMass plain (primes H) := by
  obtain ⟨C,_,hc⟩ := plain_mertens
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hc,OGP.Model.center_top hd C]
    with H h₁ h₂
  linarith only [h₂,(abs_le.mp h₁).1]
lemma cost (ha : Harmonic k a α) (hd : 0 < δ) (R : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (h : ℤ) (q : ℕ), 0 < |h| → |(h:ℝ)| ≤ X → 0 < q →
    (q:ℝ) ≤ log X ^ R →
    loadSum (localA k a q) (localB (sievePrimes 1 X h)) (primes (extent X)) ≤
      (α-2+5*δ)*center (extent X) := by
  filter_upwards [ext_top.eventually (ha δ hd),ext_top.eventually (plain_lower hd),
    coverage hd,pool_avoids R] with X h₁ h₂ h₃ h₄ h q hh hx hq hr
  have hs := fun p (hp : p ∈ sievePrimes 1 X h) => h₄ q hq hr p (mem_filter.mp hp).1
  refine (first_cost k a hs _).trans ?_
  linarith only [h₁,h₂,(h₃ h hh hx).2]
lemma basic_sum (f : Form N k χ a) (ha : Harmonic k a α) (hd : 0 < δ) (hr : 0 ≤ R) :
    ∀ᶠ X : ℝ in atTop, ∀ (h b : ℤ) (q : ℕ), 0 < |h| → |(h:ℝ)| ≤ X → 0 < q →
    (q:ℝ) ≤ log X ^ R →
    apSum h b q (extent X) (prodAt (localA k a q)) (prodAt (localB (sievePrimes 1 X h))) ≤
      rate (extent X) (α-2+6*δ) / q := by
  filter_upwards [ext_top.eventually (sieve_log (major_tame f 0) 0 hd R),cost ha hd R,
    pool_avoids R,eventually_ge_atTop (2:ℝ)] with X hs hc hp hx h b q hh hhX hq hqX
  have hqr := hqX.trans (Real.rpow_le_rpow (Real.log_pos (by linarith : 1 < X)).le
    (ext_logs hx).1 hr)
  have hm : ∀ p ∈ sievePrimes 1 X h, ¬ p ∣ q := fun p hv => hp q hq hqX p (mem_filter.mp hv).1
  have hn : ∀ p ∈ sievePrimes 1 X h, ¬ p ∣ h.natAbs :=
    fun p hv hv' => (mem_filter.mp hv).2.2 ((cast_dvd_shift _ _).mpr hv')
  rw [show α-2+6*δ = α-2+5*δ+δ by ring]
  exact hs h b q hq hqr _ _ (under_a f q) (under_b _) (flat_a k a q)
    (flat_b hm) (flat_b hn) _ (hc h q hh hhX hq hqX)
end HolShift.Sieve
end
end
-- Engine.Unmarked
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift.Sieve
variable {k N H M q n : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {h b : ℤ} {S : Finset ℕ} {X δ R C α : ℝ}
def rest (k : ℕ) (a : ℕ → ℂ) (X C : ℝ) (h : ℤ) (n : ℕ) : ℝ :=
  if tags (pool X) (hop h n) = 0 then absolute k a n * tau C (hop h n) else 0
lemma rest_nn (k : ℕ) (a : ℕ → ℂ) (X : ℝ) (hC : 1 ≤ C) (h : ℤ) (n : ℕ) :
    0 ≤ rest k a X C h n := by
  unfold rest
  split
  · exact mul_nonneg (absolute_nn _ _ _) (tau_nonneg hC _)
  exact le_rfl
lemma regular (f : Form N k χ a) (ht : Tempered k a b q) (hl : 0 < log H)
    (hs : S ⊆ pool X) (hq : ∀ p ∈ S, ¬p ∣ q)
    (hC : 1 ≤ C) (hm : 1 ≤ M) (hM : C ≤ M + (1:ℝ))
    (hn : n ∈ slice h b q H) (he : n ∉ bad h (rare S M H δ) H) :
    rest k a X C h n ≤
      (prodAt (localA k a q) n * prodAt (localB S) (hop h n)) * log H ^ (2*δ) := by
  have hv := (mem_filter.mp hn).1
  obtain ⟨h₁,h₂⟩ := link_mem.mp hv
  have hh := (under_a f q).prod_nn n
  have hc := (under_b S).prod_nn (hop h n)
  unfold rest
  split
  next hz =>
    have hx : prodAt (outside S M) n ≤ log H ^ δ :=
      le_of_not_gt fun h => he (mem_union_left _ (mem_filter.mpr ⟨mem_Icc.mpr h₁,h⟩))
    have hy : prodAt (outside S M) (hop h n) ≤ log H ^ δ :=
      le_of_not_gt fun h => he (mem_union_right _ (mem_filter.mpr ⟨hv,
        mem_filter.mpr ⟨mem_Icc.mpr h₂,h⟩⟩))
    obtain ⟨hg,hi⟩ := unmarked_outside hs hz M
    have hleft := (abs_strip f ht hq hm h₁.1 (mem_filter.mp hn).2).trans
      (mul_le_mul_of_nonneg_left hx hh)
    have hright := (tau_prod hC hM h₂.1).trans (hg.le.trans hy)
    refine (mul_le_mul hleft hright (tau_nonneg hC _) (by positivity)).trans_eq ?_
    rw [hi,mul_one,two_mul,Real.rpow_add hl,mul_assoc]
  exact mul_nonneg (mul_nonneg hh hc) (by positivity)
lemma crude (f : Form N k χ a) (hC : 1 ≤ C) (hM : C ≤ M + (1:ℝ))
    (hn : n ∈ link h H) (X : ℝ) :
    rest k a X C h n ≤ prodAt (major (wt k a) 0) n * prodAt (poly M) (hop h n) := by
  obtain ⟨h₁,h₂⟩ := link_mem.mp hn
  have ha := (major_tame f 0).under.prod_nn n
  unfold rest
  split
  · exact mul_le_mul (abs_bound f h₁.1) (tau_prod hC hM h₂.1) (tau_nonneg hC _) ha
  exact mul_nonneg ha ((poly_envelope M).under.prod_nn _)
lemma rest_est (f : Form N k χ a) (hC : 1 ≤ C) (hd : 0 < δ) (R E : ℝ) :
    ∀ᶠ X : ℝ in atTop, ∀ (h b : ℤ) (q : ℕ), 0 < |h| → |(h:ℝ)| ≤ X → 0 < q →
    (q:ℝ) ≤ log X ^ R → Tempered k a b q →
    (∑ n ∈ slice h b q (extent X), rest k a X C h n) ≤
      apSum h b q (extent X) (prodAt (localA k a q)) (prodAt (localB (sievePrimes 1 X h))) *
      log (extent X) ^ (2*δ) + rate (extent X) E := by
  let M := ⌈C⌉₊ + 1
  have hm : 1 ≤ M := by unfold M;omega
  have hM : C ≤ M + (1:ℝ) := by
    unfold M
    push_cast
    linarith [Nat.le_ceil C]
  obtain ⟨D,hw⟩ := (major_tame f 0).light M E
  filter_upwards [ext_top.eventually hw,thin M hd D,pool_avoids R,
    ext_top.eventually (logs.eventually_gt_atTop 0)] with X hw he hp hl h b q hh hx hq hr ht
  let H := extent X
  let S := sievePrimes 1 X h
  let F := bad h (rare S M H δ) H
  have hq' : ∀ p ∈ S, ¬p ∣ q := fun p hv => hp q hq hr p (mem_filter.mp hv).1
  have hg := hw h (slice h b q H ∩ F) (Subset.trans inter_subset_left (slice_le h b q H))
    ((Nat.cast_le.mpr (card_le_card inter_subset_right)).trans (he h hh hx))
  refine le_trans ?_ (add_le_add le_rfl hg)
  rw [apSum,sum_mul]
  refine except_on (fun n hn hv => regular f ht hl (filter_subset _ _) hq' hC hm hM hn hv) ?_
  intro n hn
  have hpos := mul_nonneg ((under_a f q).prod_nn n) ((under_b S).prod_nn (hop h n))
  exact (sub_le_self _ (mul_nonneg hpos (by positivity))).trans
    (crude f hC hM (slice_le h b q H hn) X)
theorem unmarked (f : Form N k χ a) (ha : Harmonic k a α) (hC : 1 ≤ C) (hd : 0 < δ)
    (hr : 0 ≤ R) :
    ∀ᶠ X : ℝ in atTop, ∀ (h b : ℤ) (q : ℕ), 0 < |h| → |(h:ℝ)| ≤ X → 0 < q →
    (q:ℝ) ≤ log X ^ R → Tempered k a b q →
    (∑ n ∈ slice h b q (extent X), rest k a X C h n) ≤
      2 * (rate (extent X) (α-2+8*δ) / q) := by
  let E := α-2+8*δ
  filter_upwards [basic_sum f ha hd hr,rest_est f hC hd R (E-R),
    ext_top.eventually (logs.eventually_gt_atTop 0),eventually_ge_atTop (2:ℝ)]
    with X hs he hl hx h b q hh hhX hq hr' ht
  have hqr := hr'.trans (Real.rpow_le_rpow (Real.log_pos (by linarith : 1 < X)).le
    (ext_logs hx).1 hr)
  have hsc := scale hl hq hqr E
  rw [← log_power hl,div_mul_eq_mul_div] at hsc
  rw [two_mul]
  refine (he h b q hh hhX hq hr' ht).trans (add_le_add ?_ hsc)
  refine (mul_le_mul_of_nonneg_right (hs h b q hh hhX hq hr') (by positivity)).trans_eq ?_
  rw [div_mul_eq_mul_div,rate_mul hl,show α-2+6*δ+2*δ = α-2+8*δ by ring]
end HolShift.Sieve
end
end
-- Engine.Assembly
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift
open Sieve
variable {k N D d q n : ℕ} {χ : DirichletCharacter ℂ N} {a g : ℕ → ℂ}
  {h b : ℤ} {I : Finset ℕ} {X K B C α E : ℝ}
lemma domain_subset (hx : 1 ≤ X) (hh : |(h:ℝ)| ≤ X) (hd : d ∣ q)
    (hi : ∀ n ∈ I, 1 ≤ n ∧ (n:ℝ) ≤ X) :
    domain I h b q ⊆ slice h b d (extent X) := by
  intro n hn
  obtain ⟨hm,hb,hp⟩ := mem_filter.mp hn
  have hn' := hi n hm
  have hu : (hop h n:ℝ) = (n:ℝ) + h := by
    have he : (hop h n:ℤ) = (n:ℤ)+h := Int.toNat_of_nonneg hp.le
    exact_mod_cast he
  refine mem_filter.mpr ⟨link_mem.mpr ⟨⟨hn'.1,Nat.le_floor (by linarith [hn'.2])⟩,
    by unfold hop;omega,Nat.le_floor ?_⟩,hb.of_dvd (Int.natCast_dvd_natCast.mpr hd)⟩
  linarith only [hu,hn'.2,(abs_le.mp hh).2]
lemma rejoin (hx : 1 ≤ X) (hh : |(h:ℝ)| ≤ X) (hd : d ∣ q)
    (hi : ∀ n ∈ I, 1 ≤ n ∧ (n:ℝ) ≤ X) (hC : 1 ≤ C) (hg : tests C g) (k : ℕ) (a : ℕ → ℂ) :
    ‖∑ n ∈ domain I h b q, OGP.normalized k a n * g (hop h n)‖ ≤
    ‖∑ n ∈ domain I h b q, project X h (OGP.normalized k a) n * g (hop h n)‖ +
    ∑ n ∈ slice h b d (extent X), rest k a X C h n := by
  rw [add_comm]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add ?_ le_rfl)
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans
    (sum_le_sum_of_subset_of_nonneg (domain_subset hx hh hd hi)
      (fun n _ _ => rest_nn k a X hC h n)))
  intro n hn
  have hv := (link_mem.mp (slice_le _ _ _ _ (domain_subset hx hh hd hi hn))).2.1
  by_cases ht : tags (pool X) (hop h n) = 0
  · change tags (pool X) ((n:ℤ)+h).toNat = 0 at ht
    simp [hop,rest,project,ht]
    exact mul_le_mul_of_nonneg_left (hg.2 _ hv) (norm_nonneg (OGP.normalized k a n))
  change tags (pool X) ((n:ℤ)+h).toNat ≠ 0 at ht
  simp [hop,rest,project,ht]
lemma log_compare (hx : 2 ≤ X) (E : ℝ) :
    log (extent X) ^ E ≤ 2^|E| * log X ^ E := by
  have hl := Real.log_pos (by linarith : 1 < X)
  obtain ⟨h₁,h₂,_⟩ := ext_logs hx
  rw [← div_le_iff₀ (Real.rpow_pos_of_pos hl E),
    ← Real.div_rpow (hl.trans_le h₁).le hl.le]
  exact (Real.rpow_le_rpow_of_exponent_le ((one_le_div hl).mpr h₁) (le_abs_self E)).trans
    (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ hl).mpr h₂) (abs_nonneg _))
lemma final_rate (hx : 2 ≤ X) (d : ℕ) (E : ℝ) :
    2 * (rate (extent X) E / d) ≤ 4 * 2^|E| * (X/d) * log X ^ E := by
  have hx₀ : 0 < X := by linarith
  have hl : 0 < log (extent X) := (Real.log_pos (by linarith : 1 < X)).trans_le (ext_logs hx).1
  have hm := mul_le_mul (ext_bounds (by linarith : 1 ≤ X)).2 (log_compare hx E)
    (by positivity) (by positivity)
  refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hm (Nat.cast_nonneg d))
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  ring
lemma marked_rate (hx : 1 ≤ log X) (hk : 0 < K) (hx₀ : 0 < X) (hd : 0 < d)
    (hr : (d:ℝ) ≤ log X ^ B) (hD : B-E ≤ D) :
    K*X*(log X ^ D)⁻¹ ≤ K*(X/d)*log X ^ E := by
  have hl := zero_lt_one.trans_le hx
  have hg : (log X ^ D)⁻¹ ≤ log X ^ (E-B) := by
    rw [← Real.rpow_natCast,← Real.rpow_neg hl.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  rw [Real.rpow_sub hl] at hg
  have ht := hg.trans (div_le_div_of_nonneg_left (by positivity) (by positivity) hr)
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ K*X)).trans_eq ?_
  ring
theorem shifted (f : Form N k χ a) (ha : Harmonic k a α) :
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → |(h:ℝ)| ≤ X →
    1 ≤ q → (q : ℝ) ≤ log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    tests C g → ∀ d : ℕ, 0 < d → d ∣ q → Tempered k a b d →
    ‖∑ n ∈ domain I h b q, OGP.normalized k a n * g ((n : ℤ)+h).toNat‖ ≤
      K*(X/d)*log X ^ (α-2+ε) := by
  intro B C ε hB hC he
  let E := α-2+ε
  let D := ⌈B-E⌉₊
  obtain ⟨K,X₀,hK,hp⟩ := marked f D B C hC
  have hd : 0 < ε/8 := by positivity
  obtain ⟨Y,hy⟩ := eventually_atTop.mp ((eventually_ge_atTop X₀).and
    ((eventually_ge_atTop (2:ℝ)).and ((Real.tendsto_log_atTop.eventually_ge_atTop 1).and
      (Sieve.unmarked f ha hC hd hB))))
  refine ⟨K+4*2^|E|,Y,by positivity,?_⟩
  intro X h b q I g hx hh hhX hq hr hi ho hg d hd₀ hdq ht
  obtain ⟨hx₀,hx₂,hl,hu⟩ := hy X hx
  have hdr := (Nat.cast_le.mpr (Nat.le_of_dvd hq hdq)).trans hr
  have hm := (hp X h b q I g hx₀ hh hhX hq hr hi ho hg).trans
    (marked_rate hl hK (by linarith) hd₀ hdr (Nat.le_ceil (B-E)))
  have hs := hu h b d hh hhX hd₀ hdr ht
  rw [show α-2+8*(ε/8) = E by unfold E; ring] at hs
  rw [add_mul,add_mul]
  exact (rejoin (b:=b) (by linarith) hhX hdq hi hC hg k a).trans
    (add_le_add hm (hs.trans (final_rate hx₂ d E)))
end HolShift
end
end
-- Engine.Reduction
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical
open Real (log)
namespace HolShift
def HasCM (a : ℕ → ℂ) : Prop :=
  ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
    ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
def meanAbs (a : ℕ → ℂ) : ℝ := if HasCM a then 2/Real.pi else 8/(3*Real.pi)
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {α : ℝ}
def LocalHyp : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a →
    ∀ p : ℕ, p.Prime → ∀ j : ℕ, absolute k a (p^j) ≤ j+1
def PrimeHyp : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a →
    Harmonic k a (meanAbs a)
theorem reduction (hl : LocalHyp) (hp : PrimeHyp) : (
by
  classical
  exact
    let cusp := fun (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) =>
      let t := fun (z : ℂ) (n : ℕ) => a n * Complex.exp (2*Real.pi*Complex.I*n*z)
      let F := fun z => ∑' n, t z n
      a 0 = 0 ∧ a 1 = 1 ∧ (∀ z : ℂ, 0 < z.im → Summable (t z)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im^((k : ℝ)/2) ≤ C) ∧
      (∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
        F ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * F z) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
        ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2)))
    let cm := fun (a : ℕ → ℂ) => ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
    let coef := fun (k : ℕ) (a : ℕ → ℂ) (n : ℕ) => a n / Complex.ofReal (Real.rpow n (((k : ℝ)-1)/2))
    ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < N → 2 ≤ k → cusp N k χ a →
    let τ := fun (C : ℝ) (n : ℕ) => ∏ p ∈ n.primeFactors, ∏ j ∈ Finset.range (n.factorization p), (C+j)/(j+1 : ℝ)
    let mult := fun g : ℕ → ℂ => ∀ m n : ℕ, 0 < m → 0 < n → Nat.Coprime m n → g (m*n) = g m*g n
    let α := if cm a then 2/Real.pi else 8/(3*Real.pi)
    ∀ B C ε : ℝ, 0 ≤ B → 1 ≤ C → 0 < ε → ∃ K X₀ : ℝ, 0 < K ∧
    ∀ (X : ℝ) (h b : ℤ) (q : ℕ) (I : Finset ℕ) (g : ℕ → ℂ), X₀ ≤ X → 0 < |h| → (|h| : ℝ) ≤ X →
    1 ≤ q → (q : ℝ) ≤ Real.log X ^ B → (∀ n ∈ I, 1 ≤ n ∧ (n : ℝ) ≤ X) → Set.OrdConnected (I : Set ℕ) →
    mult g → (∀ n : ℕ, 0 < n → ‖g n‖ ≤ τ C n) →
    ‖∑ n ∈ I.filter (fun n : ℕ => (n : ℤ) ≡ b [ZMOD (q : ℤ)] ∧ 0 < (n : ℤ)+h),
      coef k a n * g ((n : ℤ)+h).toNat‖ ≤ K*(X/q)*Real.log X ^ (α-2+ε)
) := by
  classical
  dsimp only
  intro N k χ a hN hk hf
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := hf
  have f : Form N k χ a := ⟨hN,hk,h₀,h₁,h₂,h₃,h₄,h₅⟩
  intro B C ε hB hC he
  obtain ⟨K,X₀,hK,h⟩ := shifted f (hp N k χ a f) B C ε hB hC he
  refine ⟨K,X₀,hK,?_⟩
  intro X t b q I g hx ht htX hq hr hi ho hm hg
  exact h X t b q I g hx ht htX hq hr hi ho ⟨hm,hg⟩ q hq (dvd_refl _)
    (fun p hpr _ _ => hl N k χ a f p hpr)
end HolShift
end
end
-- Engine.Abel
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model
open scoped Real Classical
open Real (exp log)
namespace HolShift.Prime
variable {Q H n : ℕ} {F : ℕ → ℝ} {G : ℕ → ℂ} {α δ : ℝ}
def mark (p : ℕ) : ℝ := if p.Prime then log p else 0
def total (F : ℕ → ℝ) (H : ℕ) : ℝ := ∑ p ∈ range (H+1), mark p * F p
def theta (H : ℕ) := total plain H
lemma mark_nn (p : ℕ) : 0 ≤ mark p := by
  unfold mark
  split
  next hp => exact Real.log_nonneg (by exact_mod_cast hp.one_le)
  exact le_rfl
lemma real_pl (p : ℕ) : (mark p : ℂ) = pl p := by
  by_cases hp : p.Prime <;> simp only [mark,Pairs.pl,hp,ite_true,ite_false,Complex.ofReal_zero]
lemma total_eq (F : ℕ → ℝ) (H : ℕ) :
    total F H = ∑ p ∈ primes H, log p * F p := by
  have he : (range (H+1)).filter Nat.Prime = primes H := by
    ext p
    rw [mem_filter,mem_range,mem_primes (Nat.cast_nonneg H),Nat.cast_le]
    exact ⟨fun h => ⟨h.2,Nat.lt_succ_iff.mp h.1⟩, fun h => ⟨Nat.lt_succ_iff.mpr h.2,h.1⟩⟩
  rw [← he,sum_filter,total]
  exact sum_congr rfl fun p _ => by simp [mark,ite_mul]
lemma theta_eq (H : ℕ) : (theta H : ℂ) = ∑ p ∈ range (H+1), pl p := by
  simp only [theta,total,plain,mul_one,Complex.ofReal_sum,real_pl]
lemma powlog (D : ℝ) : ∀ᶠ X : ℝ in atTop, log X ^ D ≤ X := by
  have ht := (isLittleO_log_rpow_atTop (r:=1) one_pos).bound
    (by positivity : 0 < 1/(|D|+1))
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually ht,Real.tendsto_log_atTop.eventually_gt_atTop 1]
    with X hx h hh
  have hl := zero_lt_one.trans hh
  rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.rpow_one,abs_of_pos hl] at h
  rw [Real.rpow_def_of_pos hl]
  refine (Real.exp_le_exp.mpr ?_).trans_eq (Real.exp_log hx)
  have h' := (le_div_iff₀ (by positivity : 0 < |D|+1)).mp
    ((show log (log X) ≤ |log (log X)| from le_abs_self _).trans
      (h.trans_eq (by ring : 1 / (|D| + 1) * log X = log X / (|D|+1))))
  exact (mul_le_mul_of_nonneg_left ((le_abs_self D).trans (le_add_of_nonneg_right zero_le_one))
    (Real.log_pos hh).le).trans h'
lemma pnt (hd : 0 < δ) : ∀ᶠ H : ℕ in atTop, |theta H-H| ≤ δ*H := by
  filter_upwards [save_eventually (D:=1) le_rfl,
    tendsto_natCast_atTop_atTop.eventually (powlog (Pairs.price 1)),
    logs.eventually_ge_atTop (1/δ)] with H hs hx hl
  have ht := hs.plain H le_rfl hx
  rw [← theta_eq,← Complex.ofReal_natCast H,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs,Real.rpow_one] at ht
  have hl' := (by positivity : 0 < 1/δ).trans_le hl
  rw [div_le_iff₀ hd] at hl
  exact ht.trans ((div_le_iff₀ hl').mpr (by
    nlinarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) H)]))
def price (n : ℕ) := (log n * n)⁻¹
lemma price_pos (hn : 2 ≤ n) : 0 < price n := by
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  unfold price
  positivity
lemma price_desc (hn : 2 ≤ n) : price (n+1) ≤ price n := by
  have hl : 0 < log n := Real.log_pos (by exact_mod_cast hn)
  have hx : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  unfold price
  rw [← one_div,← one_div]
  refine one_div_le_one_div_of_le (mul_pos hl hx) ?_
  gcongr <;> omega
lemma mass_eq (F : ℕ → ℝ) (H : ℕ) :
    unionMass F (primes H) = ∑ n ∈ range (H+1), price n * (mark n * F n) := by
  rw [show (∑ n ∈ range (H+1), price n * (mark n * F n)) =
    total (fun p => price p * F p) H from sum_congr rfl (fun p _ => mul_left_comm _ _ _),
    total_eq,unionMass]
  refine sum_congr rfl fun p hp => ?_
  have h := (mem_primes (Nat.cast_nonneg _)).mp hp
  have h₀ : 0 < (p:ℝ) := by exact_mod_cast h.1.pos
  have hl := Real.log_pos (show 1 < (p:ℝ) by exact_mod_cast h.1.one_lt)
  unfold price
  field_simp
lemma abel (h : ∀ᶠ H : ℕ in atTop, total F H ≤ 0) :
    ∃ C : ℝ, ∀ᶠ H : ℕ in atTop, unionMass F (primes H) ≤ C := by
  obtain ⟨M,hm⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop 2))
  let b (n : ℕ) := unionMass F (primes n) - price n * total F n
  have hs (n : ℕ) (hn : M ≤ n) : b (n+1) ≤ b n := by
    have ht := mul_le_mul_of_nonpos_right (price_desc (hm n hn).2) (hm n hn).1
    unfold b
    rw [mass_eq,mass_eq,total,total,sum_range_succ _ (n+1),sum_range_succ (fun i => mark i * F i) (n+1)]
    unfold total at ht
    linarith only [ht]
  refine ⟨b M,?_⟩
  filter_upwards [eventually_ge_atTop M] with H hH
  have h₁ : b H ≤ b M := by
    induction H, hH using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih => exact (hs n hn).trans ih
  have hi := mul_nonpos_of_nonneg_of_nonpos (price_pos (hm H hH).2).le (hm H hH).1
  unfold b at h₁ ⊢
  linarith only [h₁,hi]
end HolShift.Prime
end
end
-- Angles.Basic
section
noncomputable section
open Finset Filter MeasureTheory
open scoped Real Classical
open Real (exp log)
namespace GLPrime
variable {p N k M : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {X : ℝ} {J : Set ℝ}
def good (N : ℕ) (X : ℝ) := (Icc 2 ⌊X⌋₊).filter (fun p => Nat.Prime p ∧ ¬ p ∣ N)
lemma mem_good (hx : 0 ≤ X) :
    p ∈ good N X ↔ p.Prime ∧ ¬p ∣ N ∧ (p:ℝ) ≤ X := by
  rw [good,mem_filter,mem_Icc,Nat.le_floor_iff hx]
  exact ⟨fun h => ⟨h.2.1,h.2.2,h.1.2⟩,fun h => ⟨⟨h.1.two_le,h.2.2⟩,h.1,h.2.1⟩⟩
def U (m : ℕ) (t : ℝ) : ℂ :=
  ∑ i ∈ range (m+1), Complex.exp (Complex.I * t * ((m:ℝ)-2*i))
@[simp] theorem U_zero (t : ℝ) : U 0 t = 1 := by simp [U]
lemma U_norm (m : ℕ) (t : ℝ) : ‖U m t‖ ≤ (m:ℝ)+1 := by
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans_eq ?_)
  · intro i _
    rw [Complex.norm_exp]
    simp [Complex.mul_re]
  simp
lemma U_real (m : ℕ) (t : ℝ) : (U m t).re = Vaaler.U m t := by
  have hr : range (m+1) = Icc 0 m := by ext; simp
  rw [U,Vaaler.U,hr,Complex.re_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  push_cast
  rw [Complex.exp_re,Complex.exp_re]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.sub_re,Complex.sub_im,
    Complex.natCast_re,Complex.natCast_im,Complex.re_ofNat,Complex.im_ofNat]
  simp
  rw [show t * (m-2*(i:ℝ)) = -((2*(i:ℝ)-m)*t) by ring,Real.cos_neg]
end GLPrime
end
end
-- Angles.Means
section
noncomputable section
open Finset Filter MeasureTheory OGP OGP.Model
open scoped Real Classical
open Real (log)
namespace GLPrime
open HolShift
variable {p N k H M L : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {ε δ : ℝ}
def logwt (p : ℕ) := log p
lemma tot_eq (H : ℕ) : Prime.theta H = ∑ p ∈ primes H, logwt p := by
  simp only [Prime.theta,Prime.total_eq,plain,mul_one,logwt]
lemma tot_nn (H : ℕ) : 0 ≤ Prime.theta H := by
  rw [tot_eq]
  exact sum_nonneg fun p hp => Real.log_nonneg (by exact_mod_cast (primeSet_primes _ p hp).one_le)
end GLPrime
end
end
-- Angles.Existence
section
noncomputable section
open Finset Filter OGP OGP.Model
open scoped Real ComplexConjugate Classical
namespace GLPrime
open HolShift
variable {p N k H : ℕ} {χ : DirichletCharacter ℂ N} {a a' : ℕ → ℂ}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
def CMPrime : Prop := ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ),
  Form N k χ a → HasCM a → Harmonic k a (2/π)
end GLPrime
end
end
-- Local.Scalar
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open HolShift UpperHalfPlane
lemma char_zero (hp : p.Prime) (hd : p ∣ N) (χ : DirichletCharacter ℂ N) :
    χ p = 0 := by
  apply MulChar.map_nonunit
  rw [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd]
  exact not_not.mpr hd
lemma thin_eq (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (m : ℕ) :
    thin p a m = a p * a m := by
  rw [at_all f hp,char_zero hp hd,zero_mul,zero_mul,add_zero]
lemma ramified_pow (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (j : ℕ) :
    a (p^j) = a p ^ j := by
  induction j with
  | zero => simp [f.one]
  | succ j ih =>
    rw [pow_succ',pow_succ',← ih]
    exact thin_eq f hp hd _
lemma ramified_normalized (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (j : ℕ) :
    OGP.normalized k a (p^j) = OGP.normalized k a p ^ j := by
  rw [OGP.normalized,OGP.normalized,ramified_pow f hp hd,Nat.cast_pow,div_pow,
    ← Complex.ofReal_pow,← Real.rpow_mul_natCast (by positivity),
    mul_comm,Real.rpow_natCast_mul (by positivity)]
lemma ramified_local (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N)
    (ha : absolute k a p ≤ 1) (j : ℕ) : absolute k a (p^j) ≤ j+1 := by
  rw [absolute,ramified_normalized f hp hd,norm_pow]
  exact (pow_le_one₀ (norm_nonneg _) ha).trans (by simp)
def diagonal (n k : ℕ) (a : ℕ → ℂ) := dot n k (series a) (series a)
variable [NeZero n]
lemma diagonal_ne (f : Form N k χ a) (h : N ∣ n) : diagonal n k a ≠ 0 := by
  obtain ⟨C,hC⟩ := form_bound f
  have g := form_regular f hC h
  rw [diagonal,dot_main g g]
  exact mul_ne_zero (by exact_mod_cast NeZero.ne n) (main_nonzero f)
lemma diagonal_real (f : Form N k χ a) (h : N ∣ n) :
    conj (diagonal n k a) = diagonal n k a := by
  obtain ⟨C,hC⟩ := form_bound f
  have g := form_regular f hC h
  have e := main_real (ψ:=(1:DirichletCharacter ℂ 1)) (by simp) g
    (by rw [twist_one]; exact g)
  rw [twist_one] at e
  rw [diagonal,dot_main g g,map_mul,map_natCast,e]
lemma high_dot (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (h : p*N ∣ n) :
    (p:ℂ)^k * dot n k (raise p (series a)) (series a) = conj (a p) * diagonal n k a := by
  obtain ⟨C,hC⟩ := form_bound f
  have hN := dvd_trans (dvd_mul_left N p) h
  have g := form_regular f hC hN
  have e := dot_reflect f hp h (ψ:=(1:DirichletCharacter ℂ 1)) (C:=C)
    (by simp) (by rw [twist_one]; exact g)
  have y := dot_hecke f hp h g g
  rw [char_zero hp hd,zero_mul,zero_mul,add_zero] at y
  rw [twist_one,DirichletCharacter.modOne_eq_one',one_mul,← y,map_mul,
    ← diagonal,diagonal_real f hN] at e
  exact e
lemma criterion (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (h : p*N ∣ n)
    (hu : p*a p*dot n k (raise p (series a)) (series a) = diagonal n k a) :
    absolute k a p = 1 := by
  have hc := congrArg (fun x => (p:ℂ)^k*x) hu
  rw [mul_left_comm,high_dot f hp hd h,← mul_assoc] at hc
  have h₁ := mul_right_cancel₀ (diagonal_ne f (dvd_trans (dvd_mul_left N p) h)) hc
  rw [mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq,← Complex.ofReal_natCast,
    ← Complex.ofReal_mul,← Complex.ofReal_pow] at h₁
  have ht := Complex.ofReal_injective h₁
  have hy : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
  have h₂ : ‖a p‖^2 = (p:ℝ)^(k-1) := by
    apply mul_left_cancel₀ hy.ne'
    rw [ht,← pow_succ',Nat.sub_add_cancel (by have := f.weight;omega)]
  have he : absolute k a p ^ 2 = 1 := by
    change wt k a p = 1
    rw [wt_eq f.weight,h₂,div_self (by positivity)]
  nlinarith [absolute_nn k a p]
end GLPrime.Local
end
end
-- Local.Translations
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open UpperHalfPlane
def translate (a : ℕ → ℂ) (x : ZMod p) (z : ℂ) := series a (freq p 1 x.val + z)
lemma translate_zero (p : ℕ) (a : ℕ → ℂ) :
    translate a (0:ZMod p) = series a := by
  funext z
  simp [translate,freq]
lemma dot_linear {ι : Type} [Fintype ι] [NeZero n] {U : ι → ℂ → ℂ}
    (hu : ∀ i, Nice n k (U i)) (hf : Nice n k F) (hg : Nice n k G)
    (c : ℂ) (he : ∀ z : ℂ, 0 < z.im → ∑ i, U i z = c*F z) :
    ∑ i, dot n k (U i) G = c * dot n k F G := by
  refine tendsto_nhds_unique (tendsto_finsetSum _ (fun i _ => dot_limit (hu i) hg)) ?_
  refine ((dot_limit hf hg).const_mul c).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  change 0 < y at hy
  let u (i : ι) (x : ℝ) := sweep n (dotView k (U i) G) (atY y x)
  have hi (i) : IntervalIntegrable (u i) MeasureTheory.volume 0 1 := by
    obtain ⟨_,_,hh,_⟩ := common (hu i) hg hf hg
    exact hh.axis_int hy
  change c * axis n (dotView k F G) y = ∑ i, ∫ x in (0:ℝ)..1, u i x
  rw [axis,← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_finsetSum (f:=u) (fun i _ => hi i)]
  refine intervalIntegral.integral_congr fun x _ => ?_
  unfold u sweep
  rw [mul_sum,sum_comm (s:=univ)]
  refine sum_congr rfl fun j _ => ?_
  simp only [dot_def,← sum_mul,← mul_sum]
  rw [he _ (im_pos _)]
  ring
lemma trace_eq [NeZero p] (f : Form N k χ a) (hp : p.Prime) (hd : p ∣ N) (hz : 0 < z.im) :
    ∑ x : ZMod p, translate a x z = p*a p*raise p (series a) z := by
  have hp' : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hg := dil_pos p hz
  have he (x : ZMod p) : translate a x z = lower p (series a) (x.val+p*z) := by
    rw [translate,lower,freq,Nat.cast_one,one_mul,Complex.ofReal_div,Complex.ofReal_natCast,
      Complex.ofReal_natCast,add_div,mul_div_cancel_left₀ _ hp']
  simp_rw [he]
  rw [trace_thin f.summ p hg,mul_assoc,raise]
  refine congrArg ((p:ℂ) * ·) ?_
  rw [series,series,← tsum_mul_left]
  exact tsum_congr fun m => by rw [term,term,thin_eq f hp hd,mul_assoc]
lemma label_one {g : SL} {i : Fin 2} (h : label n g = 1) : (g i i:ZMod n) = 1 := by
  have he : reduce n g = 1 := congrArg Subtype.val h
  rw [← reduce_apply,he]
  simp
lemma translate_nice [NeZero p] (f : Form N k χ a) (x : ZMod p) :
    Nice (N*p^2) k (translate a x) := by
  obtain ⟨C,hC⟩ := form_bound f
  refine ⟨⟨C,hC.pos,fun z hz => hC.shift hz _,fun z hz => ?_⟩,fun g hg z => ?_⟩
  · simpa [translate] using hC.growth (freq p 1 x.val+z) (by simpa using hz)
  have hp : p ∣ N*p^2 := dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _
  have h₀ (i) : (g i i:ZMod p) = 1 := by
    simpa using weaken (v:=1) hp (by simpa using label_one (i:=i) hg)
  have h₁ : (g 1 1:ZMod N) = 1 := by
    simpa using weaken (v:=1) (dvd_mul_right N (p^2)) (by simpa using label_one (i:=1) hg)
  obtain ⟨t,ht⟩ := (lower_zero g hg).1
  have hw : g 1 0 = (p:ℤ)^2*((N:ℤ)*t) := by rw [ht];push_cast;ring
  obtain ⟨r,hr⟩ := mult_residue (q:=p) (m:=1)
    (by simpa only [Matrix.det_fin_two] using g.property :
      g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1)
    (dvd_trans (by exact_mod_cast hp) (lower_zero g hg).1) (by rw [h₀];simp)
  have he := g.property
  rw [Matrix.det_fin_two] at he
  have hu := shifted_action f he hw (dvd_mul_right _ _) hr x.val z.im_pos
  rw [neb_one _ _ h₁,one_mul] at hu
  rw [translate,translate,image_eq,top,ModularGroup.denom_apply]
  exact hu
end GLPrime.Local
end
end
-- Local.Lower
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open UpperHalfPlane
lemma one_shift [NeZero p] (f : Form N k χ a) {D t x y : ℤ}
    (hD : (N:ℤ) ∣ p*D) (ht : x-y-x*D*y = p*t) (hz : 0 < z.im) :
    series a (x/(p:ℂ)+z/((p:ℂ)*D*z+1)) =
      χ ((1-D*y:ℤ):ZMod N) * ((p:ℂ)*D*z+1)^k * series a (y/(p:ℂ)+z) := by
  have hp : (p:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hm : (1+x*D)*(1-D*y)-t*((p:ℤ)*D) = 1 := by
    linear_combination D*ht
  have hi : 0 < ((y:ℂ)/p+z).im := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_intCast,← Complex.ofReal_div]
    simpa using hz
  have h := f.modular _ _ _ _ hm hD _ hi
  have hd : (p:ℂ)*D*z+1 ≠ 0 := by
    simpa using raw_ne (u:=1) (d:=1) (v:=0) (w:=(p:ℤ)*D) (by ring) hz
  have h₁ : ((p:ℤ)*D:ℤ)*(y/(p:ℂ)+z)+((1-D*y:ℤ):ℂ) = (p:ℂ)*D*z+1 := by
    push_cast
    field_simp
    ring
  rw [h₁] at h
  rw [← h]
  refine congrArg _ ?_
  have hr : (x:ℂ)-y-x*D*y = p*t := by exact_mod_cast ht
  rw [eq_div_iff hd,add_mul,div_mul_cancel₀ _ hd]
  push_cast
  field_simp
  linear_combination hr
def lowerMatrix (p : ℕ) (D : ℤ) : SL :=
  ⟨!![1,0;(p:ℤ)*D,1],by simp [Matrix.det_fin_two]⟩
lemma translate_move [NeZero p] (f : Form N k χ a) {D : ℤ} {x y : ZMod p}
    (hD : (N:ℤ) ∣ p*D) (ht : x-y-x*D*y = 0) (z : ℍ) :
    translate a x (lowerMatrix p D • z : ℍ) =
      χ ((1-D*y.val:ℤ):ZMod N) * (denom (lowerMatrix p D) z)^k * translate a y z := by
  have hm : (p:ℤ) ∣ (x.val:ℤ)-y.val-x.val*D*y.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simpa only [ZMod.natCast_zmod_val] using ht
  obtain ⟨t,ht'⟩ := hm
  have h := one_shift f hD ht' z.im_pos
  rw [translate,translate,image_eq,top,ModularGroup.denom_apply]
  change series a ((freq p 1 x.val:ℂ)+((↑(1:ℤ):ℂ)*z+↑(0:ℤ))/(↑((p:ℤ)*D)*z+↑(1:ℤ))) =
    _ * ((↑((p:ℤ)*D):ℂ)*z+↑(1:ℤ))^k * _
  simpa only [freq,Int.cast_one,Int.cast_zero,Int.cast_natCast,one_mul,add_zero,Int.cast_mul,
    Complex.ofReal_div,Nat.cast_one,Complex.ofReal_natCast] using h
lemma translate_dot [NeZero p] (f : Form N k χ a) {D : ℤ} {x y : ZMod p}
    (hD : (N:ℤ) ∣ p*D) (ht : x-y-x*D*y = 0) :
    dot (N*p^2) k (translate a x) (series a) =
      χ ((1-D*y.val:ℤ):ZMod N) * dot (N*p^2) k (translate a y) (series a) := by
  let _ : NeZero (N*p^2) := ⟨mul_ne_zero f.level.ne' (pow_ne_zero _ (NeZero.ne _))⟩
  obtain ⟨_,hC⟩ := form_bound f
  have hf := (form_regular f hC (dvd_mul_right N (p^2))).nice
  refine dot_move (translate_nice f _) hf (translate_nice f _) hf (lowerMatrix p D) _ ?_
  intro z
  have he := (form_rule f).apply (lowerMatrix p D) hD z
  have h := dot_symm _ _ (translate_move f hD ht z) he
  rw [show lowerMatrix p D 1 1 = 1 from rfl,neb_one _ _ (by simp),map_one,mul_one] at h
  exact h
end GLPrime.Local
end
end
-- Local.Primitive
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open HolShift
lemma witness [NeZero N] [Fact p.Prime] (he : N = p*M) (h : ¬χ.FactorsThrough M) :
    ∃ s : ℤ, ((1+M*s:ℤ):ZMod p) ≠ 0 ∧ χ ((1+M*s:ℤ):ZMod N) ≠ 1 := by
  have hd : M ∣ N := he.symm ▸ dvd_mul_left M p
  have hp : p ∣ N := he.symm ▸ dvd_mul_right p M
  by_contra! hh
  apply h
  rw [DirichletCharacter.factorsThrough_iff_ker_unitsMap hd]
  intro x hx
  rw [MonoidHom.mem_ker] at hx ⊢
  let d : ℤ := x.val.val
  have h₁ : (d:ZMod N) = x.val := by simp [d]
  have h₂ : (d:ZMod M) = 1 := by
    rw [← map_intCast (ZMod.castHom hd (ZMod M)),h₁]
    exact congrArg Units.val hx
  have h₃ : (d:ZMod p) ≠ 0 := by
    rw [← map_intCast (ZMod.castHom hp (ZMod p)),h₁]
    exact (ZMod.unitsMap hp x).ne_zero
  obtain ⟨s,hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (d-1) M).mp
    (by rw [Int.cast_sub,h₂,Int.cast_one,sub_self])
  have hv : 1+(M:ℤ)*s=d := by omega
  rw [Units.ext_iff,MulChar.coe_toUnitHom,Units.val_one,← h₁]
  exact hv ▸ hh s (hv.symm ▸ h₃)
variable [Fact p.Prime]
lemma substitution (he : N = p*M) (s : ℤ) {y : ZMod p} (hy : y ≠ 0) :
    ∃ D : ℤ, (N:ℤ) ∣ p*D ∧ (1-D*(y.val:ℤ):ℤ) ≡ 1+M*s [ZMOD N] ∧
      (1-D*y:ZMod p) = ↑(1+M*s:ℤ) := by
  let t : ℤ := ((-(s:ZMod p)/y).val:ℕ)
  have ht : (t:ZMod p)*y = -s := by simp [t,hy]
  have hd : (p:ℤ) ∣ s+t*y.val := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp [t,hy]
  refine ⟨M*t,?_,?_,?_⟩
  · rw [he,Nat.cast_mul,← mul_assoc]
    exact dvd_mul_right _ _
  · rw [Int.modEq_iff_dvd,he,Nat.cast_mul,show
      1+(M:ℤ)*s-(1-M*t*y.val) = (s+t*y.val)*M by ring]
    exact mul_dvd_mul hd dvd_rfl
  push_cast
  rw [mul_assoc,ht]
  ring
lemma phase_change (f : Form N k χ a) (he : N = p*M) (s : ℤ)
    (hr : ((1+M*s:ℤ):ZMod p) ≠ 0) (x : ZMod p) (hx : x ≠ 0) :
    dot (N*p^2) k (translate a x) (series a) =
      χ ((1+M*s:ℤ):ZMod N) * dot (N*p^2) k
        (translate a (((1+M*s:ℤ):ZMod p)*x)) (series a) := by
  obtain ⟨D,hd,hm,ht⟩ := substitution he s (mul_ne_zero hr hx)
  have hv := congrArg (fun y => x*y) ht
  have ht' : x - ((1+M*s:ℤ):ZMod p)*x -
      x*D*(((1+M*s:ℤ):ZMod p)*x) = 0 := by
    linear_combination hv
  rw [translate_dot f hd ht',(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mpr
    (Int.modEq_iff_dvd.mp hm)]
lemma cancel_orbit {r : ZMod p} (hr : r ≠ 0) {c : ℂ} (hc : c ≠ 1)
    (v : ZMod p → ℂ) (h : ∀ i, i ≠ 0 → v i = c*v (r*i)) :
    ∑ i, v i = v 0 := by
  have he : ∑ i, v i = ∑ i, v (r*i) := Equiv.sum_comp (Equiv.mulLeft₀ r hr) v |>.symm
  rw [← add_sum_erase _ v (mem_univ 0),← add_sum_erase _ (fun i => v (r*i)) (mem_univ 0),
    mul_zero] at he
  have hd := add_left_cancel he
  have hh : (∑ i ∈ univ.erase 0, v i) = c*∑ i ∈ univ.erase 0, v i := by
    conv_rhs => rw [hd,mul_sum]
    exact sum_congr rfl fun i hi => h i (mem_erase.mp hi).1
  have hz := (mul_eq_zero.mp (show (1-c)*(∑ i ∈ univ.erase 0, v i) = 0 by
    rw [sub_mul,one_mul,← hh,sub_self])).resolve_left (sub_ne_zero.mpr hc.symm)
  rw [← add_sum_erase _ v (mem_univ 0),hz,add_zero]
theorem primitive (f : Form N k χ a) (he : N = p*M) (h : ¬χ.FactorsThrough M) :
    absolute k a p = 1 := by
  have hp := Fact.out (p:=p.Prime)
  let _ : NeZero N := ⟨f.level.ne'⟩
  let _ : NeZero (N*p^2) := ⟨mul_ne_zero f.level.ne' (pow_ne_zero _ hp.ne_zero)⟩
  have hd : p ∣ N := he.symm ▸ dvd_mul_right p M
  have hu : p*N ∣ N*p^2 := by
    rw [mul_comm p N,sq]
    exact Nat.mul_dvd_mul_left _ (dvd_mul_right _ _)
  obtain ⟨s,hr,hc⟩ := witness he h
  obtain ⟨_,hC⟩ := form_bound f
  have ha := (form_regular f hC (dvd_mul_right N (p^2))).nice
  refine criterion f hp hd hu ?_
  have h₁ := cancel_orbit hr hc _ (phase_change f he s hr)
  rw [dot_linear (translate_nice f) (nice_raise f hu) ha _ (fun _ hz => trace_eq f hp hd hz),
    translate_zero] at h₁
  exact h₁
end GLPrime.Local
end
end
-- Local.Satake
section
noncomputable section
open Finset Filter OGP DM
open scoped Real Classical Topology ComplexConjugate UpperHalfPlane
namespace GLPrime.Local
variable {N M p n m k j q : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ M}
  {a b : ℕ → ℂ} {z w : ℂ} {F G : ℂ → ℂ} {C : ℝ}
open HolShift
variable {x y c : ℂ} {R : ℝ}
def GoodPrime : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a →
    ∀ p : ℕ, p.Prime → ¬ p ∣ N → absolute k a p ≤ 2
def root (k p : ℕ) : ℝ := Real.sqrt ((p:ℝ)^(k-1))
lemma root_pos (k : ℕ) (hp : p.Prime) : 0 < root k p := by
  have := hp.pos
  unfold root
  positivity
lemma root_sq (k p : ℕ) : root k p ^ 2 = (p:ℝ)^(k-1) :=
  Real.sq_sqrt (by positivity)
lemma root_cast (k p : ℕ) : (root k p:ℂ) ^ 2 = (p:ℂ)^(k-1) := by
  rw [← Complex.ofReal_pow,root_sq,Complex.ofReal_pow,Complex.ofReal_natCast]
lemma unit_root (hc : ‖c‖ = 1) (hr : 0 < R) (he : x+y = c*conj (x+y))
    (hv : x*y = c*(R:ℂ)^2) (ht : ‖x+y‖ ≤ 2*R) : ‖x‖ = R := by
  have hc' := DM.conj_norm hc
  have hu : c*conj x + c*conj y = x+y := by rw [← mul_add,← map_add,← he]
  have hd : c*conj x * (c*conj y) = x*y := by
    rw [mul_mul_mul_comm,← map_mul,hv,map_mul,map_pow,Complex.conj_ofReal]
    linear_combination c*(R:ℂ)^2*hc'
  have hw : (c*conj x-x)*(c*conj x-y) = 0 := by
    linear_combination (c*conj x)*hu-hd
  rcases mul_eq_zero.mp hw with h|h
  · have ha : (x+y)*x = c*((‖x‖:ℂ)^2+(R:ℂ)^2) := by
      rw [add_mul,mul_comm y x,hv,mul_add]
      have hx : x*x = c*((‖x‖:ℂ)^2) := by
        rw [← Complex.ofReal_pow,← Complex.normSq_eq_norm_sq,← Complex.mul_conj,
          mul_comm x (conj x),← mul_assoc,sub_eq_zero.mp h]
      rw [hx]
    have hz := congrArg norm ha
    rw [norm_mul,norm_mul,hc,one_mul,← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Complex.ofReal_add,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hz
    nlinarith [mul_le_mul_of_nonneg_right ht (norm_nonneg x)]
  have h' : ‖x‖=‖y‖ := by rw [← sub_eq_zero.mp h,norm_mul,hc,one_mul,Complex.norm_conj]
  have hh := congrArg norm hv
  rw [norm_mul,norm_mul,norm_pow,hc,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hr,
    ← h'] at hh
  exact (sq_eq_sq₀ (norm_nonneg x) hr.le).mp (by rw [sq];exact hh)
lemma abs_mul_root (hk : 2 ≤ k) (hp : p.Prime) (a : ℕ → ℂ) :
    absolute k a p * root k p = ‖a p‖ := by
  have hv : 0 ≤ absolute k a p := absolute_nn _ _ _
  have hr := root_pos k hp
  refine (sq_eq_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow,root_sq]
  change wt k a p * _ = _
  have := hp.pos
  rw [wt_eq hk,div_mul_cancel₀ _ (by positivity)]
lemma GoodPrime.roots (h : GoodPrime) (f : Form N k χ a) (hp : p.Prime) (hc : p.Coprime N)
    (he : x+y = a p) (hv : x*y = χ p*(p:ℂ)^(k-1)) : ‖x‖ = root k p := by
  refine unit_root (χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hc).unit)
    (root_pos k hp) ?_ (by rw [root_cast];exact hv) ?_
  · rw [he]
    exact OGP.Model.self_dual f hp hc
  rw [he,← abs_mul_root f.weight hp]
  exact mul_le_mul_of_nonneg_right (h _ _ _ _ f _ hp (hp.coprime_iff_not_dvd.mp hc))
    (root_pos k hp).le
lemma GoodPrime.powers (h : GoodPrime) (f : Form N k χ a) (hp : p.Prime)
    (hc : p.Coprime N) (j : ℕ) : absolute k a (p^j) ≤ j+1 := by
  obtain ⟨⟨x,y⟩,he,hv⟩ := RamanujanPeterssonGeneral.exists_roots (χ p) (a p) ((p:ℂ)^(k-1))
  have ht := f.good_power hp he hv (h.roots f hp hc he hv).le (h.roots f hp hc
    ((add_comm _ _).trans he) ((mul_comm _ _).trans hv)).le (root_sq k p) j
  exact le_of_sq_le_sq ht (by positivity)
end GLPrime.Local
end
end
