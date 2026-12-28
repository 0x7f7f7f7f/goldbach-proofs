import Conjectures.TriangleLogSaving.Rv01.DiskRotate
import Conjectures.TriangleLogSaving.Rv01.DiskIntegral

noncomputable section
namespace TriangleRv01.Circle.Scene
open Complex Osc Low Finset MeasureTheory
open PrimeRows (X)
open scoped Classical
variable {c : Case} (s : Scene c) {q n : ℕ}

lemma series_zero (x : Point c) (y : X c.K) :
    s.a.series c.p (s.array c.p x) 0 y = s.a.series (c.p-1) (s.array (c.p-1) x) 0 y := by
  unfold Plan.series
  refine sum_congr rfl fun r _ => sum_congr rfl fun k _ => ?_
  by_cases he : k = 0
  · simp only [he,Plan.piece,array,carrier,Plan.wheel,Nat.cast_zero,zero_mul,mul_zero,
      ite_self,Plan.angleAt,pow_zero,mul_one]
  simp only [Plan.piece,zero_pow he,zero_mul]

lemma extension_zero : s.extension c.p 0 = s.extension (c.p-1) 0 := by
  rw [s.average (show c.adjacent c.p from Or.inl rfl),
    s.average (show c.adjacent (c.p-1) from Or.inr rfl)]
  simp only [s.series_zero]

def linearTerm (q n : ℕ) (x : X c.K) : ℂ :=
  s.integrand q 0 x * ((s.tone q n x:ℂ) * I)

lemma term_vanish (hq : c.adjacent q) (hn : n ∈ Icc 1 c.K) (hv : n.factorization c.p = 1) :
    (∫ x, s.linearTerm q n x ∂law c.K) = 0 := by
  obtain ⟨i,hi,ho,hs⟩ := s.switch_index hq hn hv
  have hc : Continuous (s.linearTerm q n) :=
    (s.int_ct_at q 0).mul ((continuous_ofReal.comp (s.tone_ct q n)).mul continuous_const)
  have ht (x : X c.K) : Anti (fun t => s.linearTerm q n (Function.update x i t)) := by
    intro t
    simp only [linearTerm,integrand,s.zero_phase hq hi hs,tone,
      s.change_phase hq hn hi,ho,Int.cast_one,one_mul,s.signal_rotate,mul_neg,ofReal_neg,neg_mul]
  rw [resample i hc]
  simp only [(ht _).zero,integral_zero]

def firstSet (c : Case) :=
  (Icc 1 c.K).filter (fun n => c.keep n ∧ n.factorization c.p = 1)

lemma change_zero (q : ℕ) (x : X c.K) :
    s.changeAt q 0 x = ∑ n ∈ firstSet c, s.linearTerm q n x := by
  rw [changeAt,slope,sum_mul,mul_sum,firstSet,sum_filter]
  refine sum_congr rfl ?_
  intro n _
  by_cases hk : c.keep n
  · by_cases he : n.factorization c.p = 1
    · simp [linearTerm,hk,he]
    by_cases hz : n.factorization c.p = 0
    · simp [hk,hz]
    have hh : n.factorization c.p - 1 ≠ 0 := by omega
    simp [hk,he,zero_pow hh]
  simp [hk]

lemma derivative_zero (hq : c.adjacent q) : HasDerivAt (s.extension q) 0 0 := by
  have hi : ∀ n ∈ firstSet c, Integrable (s.linearTerm q n) (law c.K) := fun n _ =>
    cube_int ((s.int_ct_at q 0).mul
      (show Continuous (fun x => (s.tone q n x:ℂ) * I) from
        (continuous_ofReal.comp (s.tone_ct q n)).mul continuous_const))
  have hh := s.extension_der q 0
  simp only [s.change_zero] at hh
  rw [integral_finsetSum _ hi] at hh
  have he : (∑ n ∈ firstSet c, ∫ x, s.linearTerm q n x ∂law c.K) = 0 :=
    sum_eq_zero fun _ hn => s.term_vanish hq (mem_filter.mp hn).1 (mem_filter.mp hn).2.2
  rwa [he] at hh

end TriangleRv01.Circle.Scene
end
