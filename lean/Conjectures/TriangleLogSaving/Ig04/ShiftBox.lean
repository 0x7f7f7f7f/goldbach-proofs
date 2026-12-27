import Conjectures.TriangleLogSaving.Ig04.ShiftLine

noncomputable section
namespace Ig04Core.Mell
open MeasureTheory Complex Set Filter GoldbachR581
open scoped Topology ComplexConjugate Classical

variable {T a c x R : ℝ} {z s : ℂ}

def baseF (T : ℝ) (s : ℂ) := 1 + seedM T s

lemma baseF_an (T : ℝ) (s : ℂ) : AnalyticAt ℂ (baseF T) s :=
  analyticAt_const.add (seed_an T s)

lemma baseF_slope (T : ℝ) (s : ℂ) : deriv (baseF T) s = deriv (seedM T) s :=
  ((seed_diff T s).hasDerivAt.const_add 1).deriv

lemma J_log (T : ℝ) : J T (-1) = fun s => -logDeriv (baseF T) s := by
  ext s : 1
  rw [J, neg_one_mul, sub_neg_eq_add, neg_div, logDeriv, Pi.div_apply, baseF_slope]
  rfl

lemma enclosed (hp : Spectrum T a c z) (hR : z.im < R)
    (hs : s ∈ ({z,conj z} : Finset ℂ)) : s ∈ Ioo c a ×ℂ Ioo (-R) R := by
  have hl : c < z.re := by linarith only [hp.hg,hp.ha]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rw [mem_reProdIm]
  rcases hs with rfl|rfl
  · exact ⟨⟨hl,hp.ha⟩,⟨by linarith only [hp.ht,hR],hR⟩⟩
  · rw [conj_re, conj_im]
    exact ⟨⟨hl,hp.ha⟩,⟨by linarith only [hR],by linarith only [hp.ht,hR]⟩⟩

lemma simple_order (hp : Spectrum T a c z) (hs : s ∈ ({z,conj z} : Finset ℂ)) :
    MeromorphicAt (baseF T) s ∧ meromorphicOrderAt (baseF T) s = ↑(1 : ℤ) := by
  have hl : c < z.re := by linarith only [hp.hg,hp.ha]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  have hsc : c ≤ s.re := by rcases hs with h|h <;> simpa [h] using hl.le
  have h0 : baseF T s = 0 := (hp.pair _ hsc).mpr hs
  have hD : deriv (baseF T) s ≠ 0 := by
    rw [baseF_slope]
    exact hp.simple _ hsc h0
  have hf := baseF_an T s
  refine ⟨hf.meromorphicAt, ?_⟩
  rw [hf.meromorphicOrderAt_eq, hf.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hD]
  simp

lemma box_eq (hp : Spectrum T a c z) (hR : z.im < R) (x : ℝ) :
    rectangleIntegral (fun s => J T (-1) s * edge x s) c a (-R) R =
      -(↑(2 * Real.pi) : ℂ) * I * (edge x z + edge x (conj z)) := by
  have hca : c < a := by linarith only [hp.ha,hp.hg]
  have hRR : -R < R := by linarith only [hp.ht,hR]
  have hz : z ≠ conj z := by
    intro he
    have h := congrArg Complex.im he
    rw [conj_im] at h
    linarith only [hp.ht,h]
  have he := rectangleIntegral_neg_logDeriv_mul (f := baseF T) (H := edge x) hca hRR
    {z,conj z} (fun _ => 1) (fun _ hs => enclosed hp hR hs)
    (fun s hs => by
      have hsr := (mem_reProdIm.mp hs).1.1
      have hs0 : s ≠ 0 := ne_of_re (by linarith only [hsr,hp.hc])
      exact (analyticAt_id.mul analyticAt_const).cexp.div analyticAt_id hs0)
    (fun s hs hn => by
      refine ⟨baseF_an T s, fun he => hn ?_⟩
      simpa only [Finset.mem_insert, Finset.mem_singleton] using
        (hp.pair s (mem_reProdIm.mp hs).1.1).mp he)
    (fun _ hs => simple_order hp hs)
  rw [J_log]
  refine he.trans ?_
  rw [Finset.sum_pair hz, Int.cast_one]
  ring

end Ig04Core.Mell
