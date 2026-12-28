import Conjectures.TriangleLogSaving.Rv01.Scale
import Conjectures.TriangleLogSaving.Rv01.KernelBlend
import Conjectures.TriangleLogSaving.Rv01.KernelScale

/-! Transfer of the characteristic-function residual to one or two factors
    of the smooth logarithm. Interchanges involve bounded continuous integrands. -/
noncomputable section
namespace TriangleRv01.LogKernel
open MeasureTheory Filter Set
open PrimeRows (X μ)
open Many (Tune)
open scoped Classical

variable (c : Case) (r : Rule) (d : Tune) (z w : ℂ)

def avg (q : ℕ) (a : ℝ) (f g : ℂ → ℂ) :=
  ∫ x, f (c.wave q d a x z) * g (c.wave q d a x w) ∂μ c.K

def delta (a : ℝ) (f g : ℂ → ℂ) :=
  avg c d z w c.p a f g - avg c d z w (c.p-1) a f g

def probe (f g : ℂ → ℂ) :=
  r.residual c.actual (fun a => delta c d z w a f g)

def second (pair : Bool) (f : ℂ → ℂ) := if pair then f else test 0

lemma cube_prob (K : ℕ) : IsProbabilityMeasure (μ K) :=
  ⟨by simp [PrimeRows.μ,Real.volume_Icc_pi]⟩

lemma wave_cont (q : ℕ) (a : ℝ) : Continuous (fun x => c.wave q d a x z) := by
  have hp (n : ℕ) : Continuous (fun x => c.phase q d x n) := by
    by_cases h : PrimeRows.rough q n = 1 <;>
      simp only [Case.phase,Pi.add_apply,PrimeRows.angle,PrimeRows.coord,h,ite_false,ite_true] <;>
      fun_prop
  unfold Case.wave Osc.term
  refine continuous_const.add (continuous_finsetSum _ (fun n _ => ?_))
  have hh := hp n
  fun_prop

lemma blend_probe (T : ℝ) (g : ℂ → ℂ) (hg : Continuous g)
    {B : ℝ} (hb : ∀ x, ‖g x‖ ≤ B) : Blend T (fun f => probe c r d z w f g) := by
  letI := cube_prob c.K
  have ha (q : ℕ) (a : ℝ) : Blend T (fun f => avg c d z w q a f g) :=
    blend_integral (μ c.K) T (fun x => c.wave q d a x z)
      (fun x => g (c.wave q d a x w)) (wave_cont c d z q a)
        (hg.comp (wave_cont c d w q a)) (fun _ => hb _)
  have h (a : ℝ) : Blend T (fun f => delta c d z w a f g) :=
    (ha c.p a).sub (ha _ a)
  exact (h c.actual).sub (Blend.linear (Finset.range r.n) r.coeff
    (fun i f => delta c d z w (r.atNode i) f g) (fun i _ => h _))

lemma probe_comm (f g : ℂ → ℂ) : probe c r d z w f g = probe c r d w z g f := by
  unfold probe delta avg
  simp_rw [mul_comm (f _) (g _)]

lemma test_mul (u v Z W : ℂ) : test u Z * test v W =
    Complex.exp (Complex.I * ((u*Z+v*W).re:ℂ)) := by
  rw [test,test,←Complex.exp_add,Complex.add_re,Complex.ofReal_add,mul_add]

lemma probe_test (u v : ℂ) : probe c r d z w (test u) (test v) =
    r.residual c.actual (c.charGap d z w u v) := by
  unfold probe delta avg
  simp_rw [test_mul]
  rfl

lemma test_cont (u : ℂ) : Continuous (test u) := by
  unfold test
  fun_prop

lemma transfer (pair : Bool) (hH : 1000000 ≤ c.H)
    (hb : ∀ u v : ℂ, ‖u‖ ≤ c.H ^ 100000 → ‖v‖ ≤ c.H ^ 100000 →
      ‖r.residual c.actual (c.charGap d z w u v)‖ ≤ tiny c.H 10000) :
    ‖probe c r d z w (smooth (cut c.H)) (second pair (smooth (cut c.H)))‖ ≤
      tiny c.H 9996 := by
  let T := cut c.H
  have h1 : 1 ≤ c.H := by linarith
  have ht : 0 ≤ T := cut_nn h1
  have hm : 4*T ≤ c.H^2 := cut_budget hH
  have hf : Real.exp T ≤ c.H^100000 := cut_freq h1
  have h (u v : ℂ) (hu : ‖u‖ ≤ Real.exp T) (hv : ‖v‖ ≤ Real.exp T) :
      ‖probe c r d z w (test u) (test v)‖ ≤ tiny c.H 10000 := by
    rw [probe_test]
    exact hb u v (hu.trans hf) (hv.trans hf)
  have move (k : ℕ) : 4*T * tiny c.H (2+k) ≤ tiny c.H k :=
    (mul_le_mul_of_nonneg_right hm (tiny_nn h1 _)).trans (pay h1 le_rfl)
  have h0 (u : ℂ) (hu : ‖u‖ ≤ Real.exp T) :
      ‖probe c r d z w (test u) (second pair (smooth T))‖ ≤ tiny c.H 9998 := by
    cases pair
    · exact (h u 0 hu (by rw [norm_zero];positivity)).trans (tiny_le h1 (by decide))
    · change ‖probe c r d z w (test u) (smooth T)‖ ≤ tiny c.H 9998
      rw [probe_comm]
      refine le_trans ?_ (move 9998)
      refine (blend_probe c r d w z T (test u) (test_cont _) (fun x => (norm_test _ x).le)).bound ht ?_
      intro v hv
      rw [probe_comm]
      exact h u v hu hv
  refine le_trans ?_ (move 9996)
  cases pair
  · exact (blend_probe c r d z w T (test 0) (test_cont _) (fun x => (norm_test _ x).le)).bound ht h0
  · exact (blend_probe c r d z w T (smooth T) (continuous_smooth _) (smooth_le ht)).bound ht h0

end TriangleRv01.LogKernel
end
