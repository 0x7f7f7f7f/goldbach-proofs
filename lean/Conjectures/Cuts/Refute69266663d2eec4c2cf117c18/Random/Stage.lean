import Conjectures.Cuts.Refute69266663d2eec4c2cf117c18.Random.Inversion

/- Average first over the smooth cutoff on the denominator. This leaves
only the localization in the difference of the two prime logarithms. -/

open MeasureTheory
noncomputable section
namespace Annulus.Random

def loss (T : ℝ) (k : ℕ) (u : ℝ) := (1+|u|/Real.sqrt (Real.log T))^k
lemma loss_nonneg (T : ℝ) (k : ℕ) (u : ℝ) : 0 ≤ loss T k u := by
  unfold loss; positivity

def kernel (s t : ℝ) := 1 / (1+|s-t|)^2
lemma kernel_nn (s t : ℝ) : 0 ≤ kernel s t := by unfold kernel; positivity
lemma cost_nn (u v w r : ℝ) : 0 ≤ pairCost u v w r := by
  unfold pairCost; positivity

def RawBound (T A : ℝ) (k : ℕ) : Prop :=
  ∀ u v w r a b c d : ℝ,
    ‖∏ p ∈ primes T, four T p u v w r a b c d‖ ≤
      A * shiftCost T k u a * shiftCost T k v b * shiftCost T k w c *
        shiftCost T k r d * pairCost u v w r

def PairBound (T A : ℝ) (k : ℕ) (F : ℝ → Toss T → ℂ) : Prop :=
  ∀ u v w r : ℝ,
    ‖form (F u) (F v) (F w) (F r)‖ ≤
      A * loss T k u * loss T k v * loss T k w * loss T k r * pairCost u v w r

variable {T A D : ℝ} {k : ℕ} {f : ℝ → ℝ}

lemma stage_def (hf : Smooth f) (T u : ℝ) :
    Defined (ft f 2) (fun s => bandPoly T u (freq s)) := by
  let draw : Toss T := fun _ => ⟨0,order_pos T⟩
  exact (hf.stage_exp u draw).1

def Clear (k : ℕ) (f : ℝ → ℝ) (D : ℝ) : Prop :=
  ∀ s : ℝ, ‖ft f 2 s‖ * (1+|freq s|)^k ≤ D * bell s

lemma lift_stage (hf : Smooth f) (hd : Clear k f D)
    (u : ℝ) (Y Z R : Toss T → ℂ) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ a : ℝ, ‖form (bandPoly T u a) Y Z R‖ ≤ (1+|a|)^k * K) :
    ‖form (stage T f u) Y Z R‖ ≤ (D*Real.pi) * K := by
  have hi := (bell_int.const_mul D).mul_const K
  refine (mix_bound (stage_def hf T u) Y Z R hi ?_).trans_eq ?_
  · intro s
    exact (mul_le_mul_of_nonneg_left (hb (freq s)) (norm_nonneg _)).trans <|
      by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hd s) hk
  · rw [integral_mul_const,integral_const_mul,bell_val]

set_option maxHeartbeats 1000000 in
lemma stage_bound (hf : Smooth f) (hd : Clear k f D) (hD : 0 < D)
    (hA : 0 < A) (hb : RawBound T A k) :
    PairBound T ((D*Real.pi)^4*A) k (stage T f) := by
  intro u v w r
  let K := A * loss T k u * loss T k v * loss T k w * loss T k r * pairCost u v w r
  let J := D * Real.pi
  have hk : 0 ≤ K := by
    have := cost_nn u v w r
    unfold K loss; positivity
  have hj : 0 ≤ J := by unfold J; positivity
  have h1 (b c d : ℝ) :
      ‖form (stage T f u) (bandPoly T v b) (bandPoly T w c) (bandPoly T r d)‖ ≤
        J * ((1+|b|)^k * (1+|c|)^k * (1+|d|)^k * K) := by
    apply lift_stage hf hd u _ _ _ (by positivity)
    intro a
    rw [form_prod]
    exact (hb u v w r a b c d).trans_eq (by unfold K shiftCost loss; ring)
  have h2 (c d : ℝ) :
      ‖form (stage T f u) (stage T f v) (bandPoly T w c) (bandPoly T r d)‖ ≤
        J * (J * ((1+|c|)^k * (1+|d|)^k * K)) := by
    rw [form_comm]
    apply lift_stage hf hd v _ _ _ (by positivity)
    intro b
    rw [form_comm]
    exact (h1 b c d).trans_eq (by ring)
  have h3 (d : ℝ) :
      ‖form (stage T f u) (stage T f v) (stage T f w) (bandPoly T r d)‖ ≤
        J * (J * (J * ((1+|d|)^k * K))) := by
    rw [form_switch,norm_star]
    apply lift_stage hf hd w _ _ _ (by positivity)
    intro c
    rw [form_switch,norm_star]
    exact (h2 c d).trans_eq (by ring)
  rw [form_end,form_switch,norm_star]
  refine (lift_stage hf hd r _ _ _ (K := J * (J * (J * K))) (by positivity) ?_).trans_eq ?_
  · intro d
    rw [form_switch,norm_star,form_end]
    exact (h3 d).trans_eq (by ring)
  · unfold K J
    ring

theorem smooth_stage (hf : Smooth f) (k : ℕ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ T : ℝ, RawBound T A k →
      PairBound T B k (stage T f) := by
  obtain ⟨D,hd,hD⟩ := hf.decay k
  exact ⟨_,by positivity,fun _ hb => stage_bound hf (hD 2 (by constructor <;> norm_num)) hd hA hb⟩

end Annulus.Random
