import Conjectures.SampleCompression.QuadraticBound.GlobalPotential
import Conjectures.SampleCompression.QuadraticBound.Coupling
import Conjectures.SampleCompression.QuadraticBound.History

-- Qiaoshu Li, Entropy estimates for sample compression in binary concept classes, v1.0.0, DOI 10.5281/zenodo.25236907. Adapted for v4.36.

noncomputable section
namespace SampleCompression.PublicReset

open Real Finset Potential Coupling Cross Teaching.TraceEntropy
open Prefix RootEdges
open scoped Classical

variable {W U H Z X T : Type} [Fintype W] [Fintype U] [Fintype H]
    [DecidableEq Z] [DecidableEq X] [Fintype Z] [Fintype X] {n : ℕ}

def posterior (p : Law W) (s : W → U) (Q : W → Law H) (u : U) :=
  blend (given p s u) Q

omit [Fintype U] in
theorem positive (p : Law W) (s : W → U) {Q : W → Law H}
    (pos : ∀ w h, 0 < (Q w).prob h) (u : U) (h : H) :
    0 < (posterior p s Q u).prob h := by
  obtain ⟨w,hw⟩ := Prices.has_atom (given p s u)
  exact blend_support _ _ hw (pos w h)

omit [Fintype Z] [Fintype U] in
theorem marginal (p : Law W) (s : W → U) {Q : W → Law H} (z : H → Z)
    {v : Z → ℝ} (same : ∀ w, push (Q w).prob z = v) (u : U) :
    push (posterior p s Q u).prob z = v := by
  funext b
  have eq (w : W) : ∑ h, (if z h = b then (Q w).prob h else 0) = v b :=
    congrFun (same w) b
  simp only [posterior,blend,push,mass,cut,← sum_filter]
  simp only [← sum_filter] at eq
  rw [sum_comm]
  simp only [← mul_sum,eq,← sum_mul,Law.total,one_mul]

def score (f : T → H → ℝ) (q : Law H) (x : T) :=
  ∑ h, q.prob h * f x h

theorem linear (p : Law W) (Q : W → Law H) (f : T → H → ℝ) (x : T) :
    avg p (fun w => score f (Q w) x) = score f (blend p Q) x := by
  simp only [score,avg,blend,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

def increment (f : T → H → ℝ) (q : Law H) (Q : Law H) (x : T) :=
  score f Q x - score f q x

theorem projection (p : Law W) (s : W → U) (Q : W → Law H)
    (q : Law H) (f : T → H → ℝ) (v : U → ℝ) :
    History.Projection p.prob (fun w => increment f q (Q w)) (v ∘ s) s
      (observed p s).prob (fun u => increment f q (posterior p s Q u)) v := by
  refine ⟨fun g => (push_sum p.prob s g).symm, ?_,fun _ => rfl⟩
  intro g x
  let G := fun u w => g u * (increment f q (Q w) x - increment f q (posterior p s Q u) x)
  have eq (u : U) : avg (given p s u) (G u) = 0 := by
    unfold G increment
    simp only [sub_sub_sub_cancel_right]
    have he := linear (given p s u) Q f x
    simp only [avg,mul_left_comm _ (g u),← mul_sum,mul_sub,sum_sub_distrib,
      ← sum_mul,Law.total,one_mul,posterior] at he ⊢
    rw [he,sub_self]
  simp only [mul_assoc]
  change avg p (fun w => G (s w) w) = 0
  rw [← disintegrate p s G]
  simp only [eq,avg_const]

theorem reset (p : Law W) (s : W → U) (Q : W → Law H)
    (q r : Law H) (pos : ∀ w h, 0 < (Q w).prob h) (refpos : ∀ h, 0 < r.prob h)
    (z : H → Z) (x : H → X) (append : U → H → X) (Y : H → Mask n)
    (more : ∀ u, determines (append u) x)
    (same : ∀ w, push (Q w).prob z = push q.prob z)
    (μ : U → Law (Mask n)) (hm : ∀ u d, 0 < (μ u).prob d)
    (f : T → H → ℝ) (v : U → ℝ) (γ : ℝ)
    (mg : History.Bound p.prob (fun w => increment f q (Q w)) (v ∘ s) γ) :
    (∀ u, push (posterior p s Q u).prob z = push q.prob z) ∧
    History.Bound (observed p s).prob (fun u => increment f q (posterior p s Q u)) v γ ∧
    avg p (fun w => GlobalPotential.value (Q w) r (μ (s w)) z x Y) ≤
      avg (observed p s) (fun u =>
        GlobalPotential.value (posterior p s Q u) r (μ u) z (append u) Y) := by
  refine ⟨marginal p s z same, mg.project (projection p s Q q f v), ?_⟩
  rw [← disintegrate p s (fun u w => GlobalPotential.value (Q w) r (μ u) z x Y)]
  apply avg_mono
  intro u
  exact GlobalPotential.merge (positive p s pos u) refpos (hm u) z x (append u) Y
    (more u) (given p s u) Q (fun _ => rfl)
    (fun i _ => (same i).trans (marginal p s z same u).symm)

end SampleCompression.PublicReset
end
