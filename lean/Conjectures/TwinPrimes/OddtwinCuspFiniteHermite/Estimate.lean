import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Pair
import Conjectures.TwinPrimes.OddtwinCuspFiniteHermite.Schur

/- The scalar subtraction on the CGU cells of wuyichao71 uses quietsmile's
DSWBlock total and complete_loss estimates. -/
noncomputable section
open Polynomial Finset DSWBlock DSWBlock.Plane
open scoped Classical InnerProductSpace
namespace Herm

variable {K R : Type} [Field K] [Fintype K] [CommRing R] [Fintype R]

private lemma loss_sq (ho : Odd (Fintype.card K)) {ε : ℝ} (he : 0 < ε)
    (B : ℝ) (hB : 0 < B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : ℕ) (H : K[X]), H ≠ 0 → H.natDegree ≤ 2*d →
      (rate H * (B * ((H.natDegree:ℝ)+1)))^2 ≤
        C * (Fintype.card K : ℝ)^((H.natDegree:ℝ)+ε*d) := by
  obtain ⟨A,hA,ha⟩ := complete_loss ho (show 0 < ε/2 by positivity)
  let q := (Fintype.card K : ℝ)
  have hq : 0 < q := zero_lt_one.trans_le (q_ge_one K)
  let T := (1+2*q^3)*B
  have hT : 0 < T := by unfold T; positivity
  refine ⟨(T*(2*A))^2, by positivity, ?_⟩
  intro d H hn hd
  let u := ((OddEulerRemoval.divs H).card : ℝ)
  have hu : 0 ≤ u := by unfold u; positivity
  have hh : ((d:ℝ)+1) * u ≤ A * q^(ε/2*d) := by
    have ht := ha d d H le_rfl hn hd
    rw [Real.rpow_add hq, Real.rpow_natCast, Nat.cast_add, Nat.cast_one] at ht
    apply (mul_le_mul_iff_left₀ (pow_pos hq d)).mp
    apply le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ (q_ge_one K) (Nat.le_succ d)) (by positivity))
    exact ht.trans_eq (by dsimp [q]; ring)
  have hj : ((H.natDegree:ℝ)+1) ≤ 2*((d:ℝ)+1) := by
    have : (H.natDegree:ℝ) ≤ 2*(d:ℝ) := by exact_mod_cast hd
    linarith
  have hk : ((H.natDegree:ℝ)+1)*u ≤ 2*A*q^(ε/2*d) := by
    apply (mul_le_mul_of_nonneg_right hj hu).trans
    rw [mul_assoc, mul_assoc]
    exact mul_le_mul_of_nonneg_left hh (by norm_num)
  have hp := rootSize_pos H
  have hm : rate H * (B * ((H.natDegree:ℝ)+1)) ≤
      T*(2*A) * rootSize H * q^(ε/2*d) := by
    calc
      _ = T * rootSize H * (((H.natDegree:ℝ)+1)*u) := by unfold T q u rate; ring
      _ ≤ T * rootSize H * (2*A*q^(ε/2*d)) := mul_le_mul_of_nonneg_left hk (by positivity)
      _ = _ := by ring
  refine (pow_le_pow_left₀ (by unfold rate; positivity) hm 2).trans_eq ?_
  have hs : (q^(ε/2*d))^2 = q^(ε*d) := by
    rw [← Real.rpow_mul_natCast hq.le]
    congr 1
    push_cast
    ring
  rw [mul_pow, mul_pow, rootSize_sq, hs, Real.rpow_add hq, Real.rpow_natCast, mul_assoc]

private def amp (F : Key K → Vec R) (p : Key K) : ℝ :=
  Real.sqrt (siteWeight p) * ‖F p‖

omit [CommRing R] in
private lemma amp_sq (n : ℕ) (F : Key K → Vec R) :
    ∑ p ∈ cells K n, amp F p ^ 2 = sq n F := by
  refine sum_congr rfl fun p _ => ?_
  rw [amp, mul_pow, Real.sq_sqrt (show 0 ≤ siteWeight p from (volume_pos K p.1).le)]

omit [CommRing R] in
private lemma sq_nonneg' (n : ℕ) (F : Key K → Vec R) : 0 ≤ sq n F := by
  rw [← amp_sq]
  exact sum_nonneg fun _ _ => sq_nonneg _

private lemma center (π : K[X] →+* R) (H : K[X]) {b : K[X]} {n : ℕ}
    (F G : Key K → Vec R) (hg : Nice b n G) (c : ℂ) :
    cross π H n F G =
    ∑ p ∈ cells K n, ∑ q ∈ cells K n, (siteWeight p : ℂ) * (siteWeight q : ℂ) *
      (kernel π H p q (F p) (G q) - c * starRingEnd ℂ (total (F p)) * total (G q)) := by
  refine sum_congr rfl fun p _ => ?_
  simp only [mul_sub, sum_sub_distrib]
  have h : ∑ q ∈ cells K n, (siteWeight p : ℂ) * (siteWeight q : ℂ) *
      (c * starRingEnd ℂ (total (F p)) * total (G q)) = 0 := by
    calc
      _ = (siteWeight p : ℂ) * (c * starRingEnd ℂ (total (F p))) *
          ∑ q ∈ cells K n, (siteWeight q : ℂ) * total (G q) := by
        rw [mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = 0 := by rw [hg.2.2, mul_zero]
  rw [h, sub_zero]

private lemma cross_norm (π : K[X] →+* R) {H b : K[X]} {n : ℕ}
    {F G : Key K → Vec R} (hf : Nice (H*b) n F) (hg : Nice b n G)
    (c : ℂ) (hc : ∀ (p q : Key K), FitsAt (H*b) p → FitsAt b q →
      ∀ (F G : Vec R), Regular F → Regular G →
        Real.sqrt (siteWeight p) * Real.sqrt (siteWeight q) *
          ‖kernel π H p q F G - c * starRingEnd ℂ (total F) * total G‖ ≤
        rate H * decay K H.natDegree p q * ‖F‖ * ‖G‖) :
    ‖cross π H n F G‖ ≤ rate H *
      ∑ p ∈ cells K n, ∑ q ∈ cells K n, decay K H.natDegree p q * amp F p * amp G q := by
  rw [center π H F G hg c, mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun p _ => ?_
  rw [mul_sum]
  apply (norm_sum_le _ _).trans
  refine sum_le_sum fun q _ => ?_
  by_cases h₁ : FitsAt (H*b) p
  · by_cases h₂ : FitsAt b q
    · have hp : 0 ≤ siteWeight p := (volume_pos K p.1).le
      have hq : 0 ≤ siteWeight q := (volume_pos K q.1).le
      have h := hc p q h₁ h₂ (F p) (G q) (hf.1 p) (hg.1 q)
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hp, Real.norm_of_nonneg hq]
      have ht := mul_le_mul_of_nonneg_left h
        (show 0 ≤ Real.sqrt (siteWeight p) * Real.sqrt (siteWeight q) by positivity)
      rw [← mul_assoc, ← pow_two, mul_pow, Real.sq_sqrt hp, Real.sq_sqrt hq] at ht
      exact ht.trans_eq (by unfold amp; ring)
    simp [hg.2.1 q h₂, kernel, amp]
  simp [hf.2.1 p h₁, kernel, amp]

theorem estimate {K : Type} [Field K] [Fintype K] (ho : Odd (Fintype.card K)) {ε : ℝ} (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Q H b : K[X]} [Fintype (AdjoinRoot Q)] (n d : ℕ),
    H ≠ 0 → H.natDegree ≤ 2*d →
    ∀ (F G : Key K → Vec (AdjoinRoot Q)), Nice (H*b) n F → Nice b n G →
    (∃ c : ℂ, ∀ (p q : Key K), FitsAt (H*b) p → FitsAt b q →
      ∀ (F G : Vec (AdjoinRoot Q)), Regular F → Regular G →
        Real.sqrt (siteWeight p) * Real.sqrt (siteWeight q) *
          ‖kernel (AdjoinRoot.mk Q) H p q F G - c * starRingEnd ℂ (total F) * total G‖ ≤
        rate H * decay K H.natDegree p q * ‖F‖ * ‖G‖) →
      ‖cross (AdjoinRoot.mk Q) H n F G‖ ^ 2 ≤
        C * (Fintype.card K : ℝ)^((H.natDegree:ℝ)+ε*d) * sq n F * sq n G := by
  obtain ⟨B,hB,hsch⟩ := schur (K := K)
  obtain ⟨C,hC,hc⟩ := loss_sq ho he B hB
  refine ⟨C,hC,?_⟩
  intro Q H b _ n d hn hd F G hf hg cap
  obtain ⟨c,hcap⟩ := cap
  have h := cross_norm (AdjoinRoot.mk Q) hf hg c hcap
  have hs := hsch H.natDegree n (amp F) (amp G)
    (fun _ => by unfold amp; positivity) (fun _ => by unfold amp; positivity)
  rw [amp_sq, amp_sq] at hs
  have hr : 0 ≤ rate H := by unfold rate rootSize; positivity
  have ht := h.trans (mul_le_mul_of_nonneg_left hs hr)
  rw [← mul_assoc, ← mul_assoc] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  rw [mul_pow, mul_pow, Real.sq_sqrt (sq_nonneg' n F), Real.sq_sqrt (sq_nonneg' n G)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hc d H hn hd) (sq_nonneg' n F)) (sq_nonneg' n G)

end Herm
end
