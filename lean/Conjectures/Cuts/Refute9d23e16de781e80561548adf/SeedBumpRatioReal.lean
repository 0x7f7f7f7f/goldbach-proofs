import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpRatio
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartComplex
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedBumpDerivBox

open Finset MeasureTheory Filter
open scoped ContDiff Topology

namespace P61.Base.Seed
noncomputable section

abbrev realGevrey (H : ℝ) (f : ℝ → ℝ) (A : ℝ) : Prop :=
  gevrey H (fun x => (f x : ℂ)) A

variable {f g : ℝ → ℝ} {H J A C : ℝ}

namespace realGevrey

theorem smooth (hf : realGevrey H f A) : ContDiff ℝ ∞ f :=
  ofReal_smooth_iff.mp (gevrey.smooth hf)

theorem deriv_le (hf : realGevrey H f A) (i : ℕ) (x : ℝ) :
    |iteratedDeriv i f x| ≤ A * gevreyWeight H i := by
  rw [← ofReal_deriv_norm (smooth hf)]
  exact gevrey.deriv_le hf x i

theorem plus (hf : realGevrey H f A) (hg : realGevrey H g C) :
    realGevrey H (f+g) (A+C) := by
  simpa only [realGevrey, Pi.add_apply, Complex.ofReal_add] using gevrey.add hf hg

theorem times (hf : realGevrey H f A) (hg : realGevrey H g C) :
    realGevrey H (f*g) (A*C) := by
  simpa only [realGevrey, Pi.mul_apply, Complex.ofReal_mul] using gevrey.mul hf hg

theorem negative (hf : realGevrey H f A) : realGevrey H (-f) A := by
  have hm := gevrey.mul hf (gevrey.const hf.pos (-1))
  simpa [realGevrey] using hm

theorem minus (hf : realGevrey H f A) (hg : realGevrey H g C) :
    realGevrey H (f-g) (A+C) := by
  rw [sub_eq_add_neg]
  exact plus hf (negative hg)

theorem constant (hH : 0 < H) (a : ℝ) : realGevrey H (fun _ => a) |a| := by
  simpa [realGevrey] using gevrey.const hH (a:ℂ)

theorem rescale (hf : realGevrey H f A) {a b : ℝ} (ha : |a| ≤ 1) :
    realGevrey H (fun x => f (a*x+b)) A :=
  gevrey.affine hf a b hf.pos (mul_le_of_le_one_left hf.pos.le ha)

theorem advance (hf : realGevrey H f A) (B : Base) (a : Bool) :
    realGevrey H (fun x => f (B.advance a x)) A :=
  rescale hf (a := -B.q) (b := (1+B.q)*(bit a - 1/2))
    (by rw [abs_neg, abs_of_pos B.q_pos]; exact B.q_lt_one.le)

theorem finite (hH : 0 < H) (n : ℕ) {u : ℕ → ℝ → ℝ}
    (hu : ∀ i, realGevrey H (u i) A) :
    realGevrey H (fun x => ∑ i ∈ range n, u i x) (n*A) := by
  induction n with
  | zero => simpa using constant hH 0
  | succ n ih =>
    simpa only [sum_range_succ, Pi.add_def, Nat.cast_succ, add_mul, one_mul] using plus ih (hu n)

theorem central (hf : realGevrey H f A) (B : Base) :
    realGevrey H (centralFlow B f) (6*A) := by
  let a := fun (n : ℕ) (x : ℝ) => f (c B - B.q * x + n * d B)
  let b := fun (n : ℕ) (x : ℝ) => f (s B - x + n * s B)
  have ha (n : ℕ) : realGevrey H (a n) A := by
    have he : a n = fun x => f (-B.q * x + (c B + n * d B)) := by
      funext x
      unfold a
      ring_nf
    rw [he]
    exact rescale hf (by rw [abs_neg, abs_of_pos B.q_pos]; exact B.q_lt_one.le)
  have hb (n : ℕ) : realGevrey H (b n) A := by
    have he : b n = fun x => f (-1 * x + (s B + n * s B)) := by
      funext x
      unfold b
      ring_nf
    rw [he]
    exact rescale hf (by norm_num)
  have hu := finite hf.pos 3 ha
  have hv := finite hf.pos 3 hb
  have hq : realGevrey H (fun _ => B.q) 1 :=
    gevrey.mono (constant hf.pos B.q) (by rw [abs_of_pos B.q_pos]; exact B.q_lt_one.le)
  exact gevrey.mono (minus (times hq hu) hv) (by norm_num; linarith)

end realGevrey

theorem seed_gevrey (B : Base) : realGevrey 24 (seed B (bump 0.04)) (4 / ∫ t, raw 0.04 t) := by
  refine ⟨by norm_num, ofReal_smooth_iff.mpr (seed_smooth B), fun x N => ?_⟩
  unfold gevreyTerm gevreyWeight
  rw [ofReal_sum (seed_smooth B)]
  exact seed_sum_le B (by norm_num) x N

theorem cutoff_gevrey : realGevrey 24 cutoff (4 / ∫ t, raw 0.02 t) := by
  refine ⟨by norm_num, ofReal_smooth_iff.mpr cutoff_spec.1, fun x N => ?_⟩
  unfold gevreyTerm gevreyWeight
  rw [ofReal_sum cutoff_spec.1]
  exact cutoff_sum_le x N

theorem centralFlow_sub (B : Base) (v w : ℝ → ℝ) :
    centralFlow B (v-w) = centralFlow B v - centralFlow B w := by
  funext x
  simp only [centralFlow, Pi.sub_apply, sum_sub_distrib]
  ring

end
end P61.Base.Seed
