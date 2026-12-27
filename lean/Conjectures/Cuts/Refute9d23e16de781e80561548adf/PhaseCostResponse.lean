import Conjectures.Cuts.Refute9d23e16de781e80561548adf.PhaseCost
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.GroupBuild27

open Real

namespace P61.Base.PhaseCost
noncomputable section

open PhaseBudget Packet

def Products (P : Params) (B : Base) (v : ℝ → ℝ) (p : Bool → ℝ → ℝ)
    (δ κ T c₀ c₁ : ℝ) : Prop :=
  ∀ {H₀ : ℕ → ℝ → ℝ} {A : ℕ → ℝ}, SmallBlocks H₀ δ κ A →
    (∀ n, gevrey (largeWidth P.τ) (fun y => (H₀ n y : ℂ)) (A n)) →
    ∀ {g : ℕ × ℤ → ℝ → ℂ} {G : ℕ × ℤ → ℝ} {i t : ℕ × ℤ},
      gevrey (7 * π / P.τ ^ 2) (g i) (G i) →
      (∀ y, g i y ≠ 0 → |y| ≤ 1/2) →
      ProductEstimate (B.alternating v p H₀) P.τ g G i t
        (c₀ * B.α⁻¹) c₁ (4 * T * B.α⁻¹)

namespace Plan

variable {P : Params} {δ κ T c₀ c₁ : ℝ} {B : Base} {E : Finset (ℕ × ℤ)}
    {v : ℝ → ℝ} {p : Bool → ℝ → ℝ} {L : ℕ}
    {F : ℕ × ℤ → ShiftHat.Table} {a : ℕ × ℤ → ℂ} (Q : Plan P δ κ T c₀ c₁)

include Q in
theorem large_width : 24 ≤ largeWidth P.τ := by
  refine Q.width.trans ?_
  unfold largeWidth
  exact div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) (sq_nonneg _)

theorem small (hB : Q.threshold ≤ B.α)
    (hv : ∀ i ∈ E, B.Valid i) (hb : ∀ i ∈ E, barFreq i ∈ E)
    (hf : ∀ i ∈ E, ShiftHat.Row B E F i) (ha : InBall E (P.weight B) (P.radius B) a) :
    SmallBlocks (blocks B P.τ E a F) δ κ (majorant B P.τ E a) :=
  blocks_small Q.κpos (Q.thresholds hB).2.1 P.τpos Q.large_width (zero_le_one.trans Q.one_le)
    hv hb hf (fun i hi => Q.envelope B i (hv i hi)) (fun i _ => Q.last_phase hB i)
    (P.radius_pos B).le ha (Q.radius_cost B)

theorem tests (hB : Q.threshold ≤ B.α)
    (hp : Products P B v p δ κ T c₀ c₁)
    (hv : ∀ i ∈ E, B.Valid i) (hb : ∀ i ∈ E, barFreq i ∈ E)
    (hf : ∀ i ∈ E, ShiftHat.Row B E F i) (ha : InBall E (P.weight B) (P.radius B) a)
    (t : ℕ × ℤ) (ht : t ∈ E) :
    Tests (B.alternating v p (blocks B P.τ E a F)) E (interior B P.τ)
      (scaled B P.τ a (envelopes F)) t (a t) (P.weight B t)
      (multiplier B P.τ (P.radius B) Q.U * (c₀ * B.α⁻¹))
      (multiplier B P.τ (P.radius B) Q.U * c₁) (4 * T * B.α⁻¹) := by
  have hT := Q.Tnonneg
  have hr := B.r_pos
  have hs := Q.small hB hv hb hf ha
  have hg := blocks_gevrey P.τpos Q.large_width hf hb ha
  refine Tests.of_gevrey P.τpos (zero_le_one.trans Q.one_le) hv ha
    (fun i _ => Q.last_phase hB i) (mul_nonneg Q.zero_nonneg hr.le) Q.tail_nonneg
    (by positivity) (G := sizeBound B) (fun i hi => (hf i hi).gevreyG.nonneg)
    (fun i hi => Q.envelope B i (hv i hi)) ?_ ?_ ?_ ?_
  · exact fun i hi y hy => ((hf i hi).supportG y hy).trans_lt (by norm_num)
  · exact fun i hi => (hf i hi).gevreyG.smooth.continuous
  · intro i hi
    simpa only [eq_comm (a := i)] using modulated_eval B (hf i hi) ht
  · exact fun i hi => hp hs hg ((hf i hi).gevreyG.mono_parameter Q.width)
      (fun y hy => ((hf i hi).supportG y hy).trans (by norm_num))

theorem ball (hB : Q.threshold ≤ B.α) (h : B.Initial v p δ κ)
    (hp : Products P B v p δ κ T c₀ c₁)
    (hv : ∀ i ∈ E, B.Valid i) (hb : ∀ i ∈ E, barFreq i ∈ E)
    (hf : ∀ i ∈ E, ShiftHat.Row B E F i) (hL : ∀ i ∈ E, interior B P.τ i + 2 ≤ L) :
    P.BallAt B v p δ κ E L := by
  intro a ha
  have hs := Q.small hB hv hb hf ha
  have hm := multiplier_nonneg B P.τ (P.radius_pos B).le (zero_le_one.trans Q.one_le)
  have hT := Q.Tnonneg
  have hr := B.r_pos
  refine ⟨_, _, hs, fun t ht => ?_⟩
  exact (h.packet_error hs (blocks_sorted hf hb ha) hv ht (Q.tests hB hp hv hb hf ha t ht)
    (zero_le_one.trans (P.weight_ge B t)) (ha.2 _ ht) (hL _ ht) (Q.last_phase hB t)
    (mul_nonneg hm (mul_nonneg Q.zero_nonneg hr.le)) (mul_nonneg hm Q.tail_nonneg)
    (by positivity) (Q.upper_ratio hB)).trans (Q.remainder B)

theorem balls (hB : Q.threshold ≤ B.α) (h : B.Initial v p δ κ)
    (hp : Products P B v p δ κ T c₀ c₁)
    (hv : ∀ i ∈ E, B.Valid i) (hb : ∀ i ∈ E, barFreq i ∈ E) :
    ∃ L₁, ∀ L ≥ L₁, P.BallAt B v p δ κ E L := by
  obtain ⟨F, hf⟩ := ShiftHat.finite_interpolation B (fun i hi => (hv i hi).1) hb
  refine ⟨E.sup (interior B P.τ) + 2, fun _ hL => Q.ball hB h hp hv hb hf ?_⟩
  exact fun i hi => (Nat.add_le_add_right (Finset.le_sup hi) 2).trans hL

theorem responses (hB : Q.threshold ≤ B.α) (h : B.Initial v p δ κ)
    (hp : Products P B v p δ κ T c₀ c₁) : P.Responses B v p δ κ :=
  P.responses_of_balls (fun _ _ hv hb => Q.balls hB h hp hv hb)

end Plan
end
end P61.Base.PhaseCost
