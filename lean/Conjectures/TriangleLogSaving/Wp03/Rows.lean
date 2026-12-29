import Conjectures.TriangleLogSaving.Wp03.Defs
import Conjectures.TriangleLogSaving.Wp03.Short
import Conjectures.TriangleLogSaving.Wp03.Central

/- The nonnegativity of Jc is from kamyururi's D02dV2. -/
noncomputable section
namespace WTot
open Finset Real

private lemma tail_card {X r : ℝ} (hx : 0 < X) (hr : 1 ≤ r) (s : Finset ℕ)
    (hs : ∀ i ∈ s, X * exp (-r) < (2:ℝ)^i ∧ (2:ℝ)^i ≤ X) :
    (s.card : ℝ) ≤ 3 * r := by
  by_cases he : s.Nonempty
  · let a := s.min' he
    let b := s.max' he
    have ha : a ∈ s := s.min'_mem he
    have hb : b ∈ s := s.max'_mem he
    have hsub : s ⊆ Finset.Icc a b := fun i hi =>
      Finset.mem_Icc.mpr ⟨s.min'_le i hi,s.le_max' i hi⟩
    have hab : a ≤ b := s.min'_le b hb
    have hc : (s.card : ℝ) ≤ (b:ℝ) + 1 - a := by
      have h := card_le_card hsub
      rw [Nat.card_Icc] at h
      have h' : (s.card : ℝ) ≤ ((b+1-a:ℕ):ℝ) := by exact_mod_cast h
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one] at h'
      exact h'
    have h1 := log_le_log (by positivity : 0 < X * exp (-r)) (hs a ha).1.le
    have h2 := log_le_log (by positivity : 0 < (2:ℝ)^b) (hs b hb).2
    rw [log_mul hx.ne' (by positivity),log_exp,log_pow] at h1
    rw [log_pow] at h2
    have h3 : (a:ℝ) ≤ b := by exact_mod_cast hab
    linarith [mul_nonneg (sub_nonneg.mpr h3)
      (show 0 ≤ log 2 - 1/2 by linarith [Real.log_two_gt_d9])]
  · rw [Finset.not_nonempty_iff_eq_empty.mp he, card_empty,Nat.cast_zero]
    linarith

private lemma bin_est {X H B C : ℝ} (hx : 2 ≤ X) (hh : 1 ≤ H) (hhx : H ≤ X)
    (hb : 1 ≤ B) (hc : 0 < C) (hl : log (2*X/H) ≤ 2*B)
    (h : ZUpper.Jc X H ≤ C * (H*X*log (2*X/H)^2 + log (2*X)^2)) :
    ZUpper.Jc X H / H ≤ 8*C*X*B^2 := by
  have hx0 : 0 < X := by linarith
  have hh0 : 0 < H := by linarith
  have hm : 0 ≤ log (2*X/H) :=
    log_nonneg ((one_le_div hh0).mpr (by linarith))
  have hl2 := pow_le_pow_left₀ hm hl 2
  have hl1 := log_nonneg (show 1 ≤ 2*X by linarith)
  have hrem := quadratic_le_exp_of_nonneg hl1
  rw [exp_log (by positivity)] at hrem
  have hrem' : log (2*X)^2 ≤ 4*X*(H*B^2) := by
    calc
      _ ≤ 4*X := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity)
        (one_le_mul_of_one_le_of_one_le hh (one_le_pow₀ hb))
  rw [div_le_iff₀ hh0]
  apply h.trans
  apply (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hl2 (show 0 ≤ H*X by positivity)) hrem') hc.le).trans_eq
  ring

private lemma tail_log {X H r : ℝ} (hx : 0 < X) (hh : 0 < H)
    (hr : 1 ≤ r) (h : X * exp (-r) < H) : log (2*X/H) ≤ 2*r := by
  have h1 := log_le_log (by positivity : 0 < X * exp (-r)) h.le
  rw [log_mul hx.ne' (by positivity),log_exp] at h1
  rw [log_div (by positivity) hh.ne',log_mul (by norm_num) hx.ne']
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

theorem rows (hrh : RiemannHypothesis) (h : B3) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 2 ≤ X → ∀ k : ℕ,
      (∑ i ∈ (Finset.range k).filter (fun i : ℕ => (2:ℝ)^i ≤ X),
        ZUpper.Jc X ((2:ℝ)^i)/(2:ℝ)^i) ≤ C * X * (Real.log (2*X))^2 := by
  obtain ⟨D,hd,hcentral⟩ := central h
  obtain ⟨C,hc,hshort⟩ := short hrh
  refine ⟨56*C+D,by positivity,?_⟩
  intro X hx k
  let L := log (2*X)
  let r := L^(2/3:ℝ)
  have hx0 : 0 < X := by linarith
  have hl : 1 ≤ L := by
    apply (Real.le_log_iff_exp_le (by positivity : 0 < 2*X)).mpr
    linarith [Real.exp_one_lt_d9]
  have hl0 : 0 ≤ L := by linarith
  have hr : 1 ≤ r := one_le_rpow hl (by norm_num)
  have hr3 : r^3 = L^2 := by
    unfold r
    rw [← Real.rpow_mul_natCast hl0,show (2/3:ℝ)*(↑(3:ℕ)) = ↑(2:ℕ) by norm_num,
      Real.rpow_natCast]
  let s := (Finset.range k).filter fun i : ℕ => (2:ℝ)^i ≤ X
  let f := fun i : ℕ => ZUpper.Jc X ((2:ℝ)^i)/(2:ℝ)^i
  have hpow (i : ℕ) : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hs (i : ℕ) (hi : i ∈ s) : (2:ℝ)^i ≤ X := (mem_filter.mp hi).2
  have hsmall : (∑ i ∈ s.filter (fun i => i < 4), f i) ≤ 32*C*X*L^2 := by
    have hcard : ((s.filter (fun i => i < 4)).card:ℝ) ≤ 4 := by
      have hsub : s.filter (fun i => i < 4) ⊆ Finset.range 4 :=
        fun i hi => mem_range.mpr (mem_filter.mp hi).2
      have h := card_le_card hsub
      rw [card_range] at h
      exact_mod_cast h
    calc
      _ ≤ ∑ _i ∈ s.filter (fun i => i < 4), 8*C*X*L^2 := by
        apply sum_le_sum
        intro i hi
        have hi' := hs i (mem_filter.mp hi).1
        apply bin_est hx (hpow i) hi' hl hc _ (hshort X _ hx (hpow i) hi')
        have hh : log (2*X/2^i) ≤ L :=
          log_le_log (by positivity) (div_le_self (by positivity) (hpow i))
        linarith
      _ ≤ 4 * (8*C*X*L^2) := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by ring
  let t := s.filter fun i => ¬ i < 4
  let P := fun i : ℕ => (2:ℝ)^i ≤ X * exp (-r)
  have ht (i : ℕ) (hi : i ∈ t) : 16 ≤ (2:ℝ)^i ∧ (2:ℝ)^i ≤ X := by
    have h4 : 4 ≤ i := not_lt.mp (mem_filter.mp hi).2
    refine ⟨?_,hs i (mem_filter.mp hi).1⟩
    exact le_trans (by norm_num : (16:ℝ) ≤ 2^4) (pow_le_pow_right₀ (by norm_num) h4)
  have hmid : (∑ i ∈ t.filter P, f i) ≤ D*X*L^2 := by
    by_cases hne : (t.filter P).Nonempty
    · obtain ⟨j,hj⟩ := hne
      have hX := ht j (mem_filter.mp hj).1
      apply le_trans _ (hcentral X (by linarith) k)
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hi,hp⟩ := mem_filter.mp hi
        have hk := (mem_filter.mp (mem_filter.mp hi).1).1
        exact mem_filter.mpr ⟨hk,by linarith [(ht i hi).1],hp⟩
      · intro i _ _
        exact div_nonneg (ZLayer.Jc_nonneg _ _) (by positivity)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne,sum_empty]
      positivity
  let u := t.filter fun i => ¬ P i
  have hu (i : ℕ) (hi : i ∈ u) : X * exp (-r) < (2:ℝ)^i ∧ (2:ℝ)^i ≤ X :=
    ⟨lt_of_not_ge (mem_filter.mp hi).2, (ht i (mem_filter.mp hi).1).2⟩
  have hbig : (∑ i ∈ u, f i) ≤ 24*C*X*L^2 := by
    calc
      _ ≤ ∑ _i ∈ u, 8*C*X*r^2 := by
        apply sum_le_sum
        intro i hi
        obtain ⟨h1,h2⟩ := hu i hi
        exact bin_est hx (hpow i) h2 hr hc (tail_log hx0 (by positivity) hr h1)
          (hshort X _ hx (hpow i) h2)
      _ ≤ (3*r) * (8*C*X*r^2) := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (tail_card hx0 hr u hu) (by positivity)
      _ = _ := by rw [← hr3]; ring
  change (∑ i ∈ s, f i) ≤ (56*C+D)*X*L^2
  rw [← sum_filter_add_sum_filter_not s (fun i => i < 4) f,
    ← sum_filter_add_sum_filter_not t P f]
  exact (add_le_add hsmall (add_le_add hmid hbig)).trans_eq (by ring)

end WTot
