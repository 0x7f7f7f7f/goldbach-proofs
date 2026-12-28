import Mathlib

theorem Conjectures.EdgePublic.TothSparsePinBootstrap : (by
  classical
  exact (∀ d : ℕ, 3 ≤ d → ∀ C : ℝ, 1 ≤ C →
∃ B : ℝ, 1 ≤ B ∧ ∀ β : ℝ, B ≤ β →
∃ L₀ : ℝ, 1 < L₀ ∧ ∀ L : ℝ, L₀ ≤ L →
let α : ℝ := 1 / 100
let p := β ^ (-(9 : ℝ) / 10)
let I := Set.Icc (1 / L) (1 : ℝ)
∀ (ι : Type) [Fintype ι] (m : ι → ℕ) (P r : ι → ℝ → ℝ),
(∀ i, 0 < m i ∧ ContinuousOn (P i) I ∧ P i 1 = 0) →
(∀ q ∈ I, q < 1 → ∀ i, 0 ≤ r i q ∧ P i q ≤ (r i q) ^ (m i)) →
(∀ q ∈ I, q < 1 → (∀ i, P i q ≤ p ^ (m i)) →
  ∀ i, r i q ≤ C * (β ^ (-4 * (d : ℝ) / 5) +
    β ^ (-(d : ℝ) / 2 + α) + β ^ (-1 + α) + L ^ (1 - (d : ℝ) + α))) →
∀ q ∈ I, ∀ i, P i q ≤ (p / 2) ^ (m i))) := by
  classical
  intro d hd C hC
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hC' : 0 < C := by linarith
  have hlim (t : ℝ) (ht : t < 0) :
      Filter.Tendsto (fun x : ℝ => C * x ^ t) Filter.atTop (nhds 0) := by
    simpa only [neg_neg, mul_zero] using
      (tendsto_rpow_neg_atTop (neg_pos.mpr ht)).const_mul C
  obtain ⟨B,hB⟩ := ((Filter.eventually_ge_atTop (1:ℝ)).and
    ((hlim (-(9:ℝ)/100) (by norm_num)).eventually
      (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)))).exists_forall_of_atTop
  refine ⟨B, (hB B le_rfl).1, ?_⟩
  intro β hβ
  obtain ⟨hb,hb'⟩ := hB β hβ
  have hpos : 0 < β := by linarith
  have hp : 0 < β ^ (-(9:ℝ)/10) := by positivity
  obtain ⟨N,hN⟩ := ((Filter.eventually_gt_atTop (1:ℝ)).and
    ((hlim (1-(d:ℝ)+1/100) (by linarith)).eventually
      (ge_mem_nhds (div_pos hp (by norm_num : (0:ℝ)<8))))).exists_forall_of_atTop
  refine ⟨N, (hN N le_rfl).1, ?_⟩
  intro L hL α p I ι _ m P r hm hr H
  obtain ⟨hL1,hL2⟩ := hN L hL
  have h₀ (t : ℝ) (ht : t ≤ -9/100 + -9/10) : C * β ^ t ≤ p/8 := by
    calc
      C * β ^ t ≤ C * β ^ ((-9:ℝ)/100 + -9/10) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb ht) hC'.le
      _ = C * β ^ ((-9:ℝ)/100) * p := by rw [Real.rpow_add hpos, ← mul_assoc]
      _ ≤ (1/8)*p := mul_le_mul_of_nonneg_right hb' hp.le
      _ = p/8 := by ring
  have h1 := h₀ (-4 * (d:ℝ) / 5) (by linarith)
  have h2 := h₀ (-(d:ℝ) / 2 + α) (by unfold α; linarith)
  have h3 := h₀ (-1 + α) (by unfold α; norm_num)
  have hone : (1:ℝ) ∈ I := ⟨(div_le_iff₀ (by linarith : 0 < L)).mpr (by linarith),le_rfl⟩
  let S : Set I := {q | ∀ i, P i q.val ≤ p ^ m i}
  have hi (q : I) (hq : q ∈ S) (i : ι) : P i q.val ≤ (p/2) ^ m i := by
    rcases q.property.2.eq_or_lt with he|hlt
    · rw [he,(hm i).2.2]
      exact pow_nonneg (div_nonneg hp.le (by norm_num)) _
    obtain ⟨ha,he⟩ := hr q.val q.property hlt i
    apply he.trans
    apply pow_le_pow_left₀ ha
    apply (H q.val q.property hlt hq i).trans
    change C * L ^ (1 - (d : ℝ) + α) ≤ p / 8 at hL2
    linarith
  have hcont (i : ι) : Continuous (fun q : I => P i q.val) :=
    continuousOn_iff_continuous_restrict.mp (hm i).2.1
  have hclosed : IsClosed S := by
    unfold S
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (hcont i) continuous_const
  have hopen : IsOpen S := by
    have hset : S = {q : I | ∀ i, P i q.val < p ^ m i} := by
      ext q
      constructor
      · intro hq i
        exact (hi q hq i).trans_lt (pow_lt_pow_left₀ (half_lt_self hp) (half_pos hp).le (hm i).1.ne')
      · exact fun hq i => (hq i).le
    rw [hset,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (hcont i) continuous_const
  haveI : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hs : S = Set.univ := IsClopen.eq_univ ⟨hclosed,hopen⟩
    ⟨⟨1,hone⟩,fun i => by change P i 1 ≤ p ^ m i; rw [(hm i).2.2]; exact pow_nonneg hp.le _⟩
  intro q hq
  exact hi ⟨q,hq⟩ (by rw [hs]; exact Set.mem_univ _)