import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.EClosed
import Conjectures.LanglandsBridges.AdjointBracketEulerGrowth.AnalysisConvolution
import Conjectures.LanglandsBridges.AdjointCyclicCartanGrowth.TraceLimit

/-!
The finite transfer matrix on the core is primitive also for a positive tilt.
The trace theorem of ACG, by @blhqqqqq (Apache-2.0, Goldbach Proofs commit
30cb9dbf11cc8538702d3a4ceb47b34fe27e4885), therefore applies in every degree.
-/
noncomputable section
open scoped Classical
open Filter Topology ACG
namespace ABEG.Passage
open Boost

private theorem compare {I : Type} [Fintype I] [Nonempty I]
    (A : Matrix I I ℝ) (hA : ∀ i j, 0 ≤ A i j)
    {r ρ : ℝ} {u w : I → ℝ} (hu : ∀ i, 0 < u i) (he : A.mulVec u = ρ • u)
    (hw : ∀ i, 0 < w i) (hs : ∀ i, r * w i ≤ A.mulVec w i) : r ≤ ρ := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ
    (fun j => w j / u j) Finset.univ_nonempty
  apply le_of_mul_le_mul_right _ (hw i)
  calc
    _ ≤ A.mulVec w i := hs i
    _ ≤ A.mulVec u i * (w i / u i) := by
      simp only [Matrix.mulVec,dotProduct,Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (hA i j)
      rw [mul_comm]
      exact (div_le_iff₀ (hu j)).mp (hi j (Finset.mem_univ j))
    _ = ρ * w i := by rw [he,Pi.smul_apply,smul_eq_mul,mul_assoc,mul_div_cancel₀ _ (hu i).ne']

theorem trace_rate (δ : Direction) (t : ℝ) (ht : 0 < t) :
    ∃ s ρ : ℝ, |s| = t ∧ R < ρ ∧
      Tendsto (fun n : ℕ => Matrix.trace (tilted δ s ^ n) / ρ^n) atTop (𝓝 1) := by
  let _ : Nonempty Node := ⟨toral 0⟩
  have hR : 40 ≤ R := (rate_positive_eigen growth_data).1
  obtain ⟨s,r,w,hs,hr,hw,h⟩ := subeigen δ t ht
  have hp : ∃ d : ℕ, 0 < d ∧ ∀ i j, 0 < (tilted δ s ^ d) i j := by
    obtain ⟨d,hd,hd'⟩ := mat_primitive growth_data
    exact ⟨d,hd,fun i j => tilted_support δ s d i j (hd' i j)⟩
  have hn := tilted_nn δ s
  obtain ⟨ρ,hρ,u,hu,he⟩ := perron40 (tilted δ s) hn hp
    ⟨w,fun i => (hw i).le, fun hz => (hw (toral 0)).ne' (congrFun hz _),
      fun i => (mul_le_mul_of_nonneg_right (hR.trans hr.le) (hw i).le).trans (h i)⟩
  exact ⟨s,ρ,hs,hr.trans_le (compare _ hn hu he hw h),
    trace_limit _ hn hp (by linarith) hu he⟩

theorem log_rate (δ : Direction) {s ρ : ℝ}
    (hp : R < ρ) (ht : ∀ j, tilt δ s (wtL j) ≤ 2)
    (htr : Tendsto (fun n : ℕ => Matrix.trace (tilted δ s ^ n) / ρ^n) atTop (𝓝 1))
    {w : ℕ → ℝ}
    (hc : ∀ n : ℕ, ∑ k ∈ Finset.range n, w k * mass δ s (n-1-k) = (n:ℝ) * mass δ s n) :
    Tendsto (fun n : ℕ => w n / ρ^(n+1)) atTop (𝓝 1) := by
  have hR : 40 ≤ R := (rate_positive_eigen growth_data).1
  have hp' : 0 < ρ := by linarith
  have hz : Tendsto (fun n : ℕ => Matrix.trace (compM δ s ^ n) / ρ^n) atTop (𝓝 0) := by
    have H := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 2 / ρ by positivity)
      ((div_lt_one hp').mpr (by linarith))).const_mul (248:ℝ)
    rw [mul_zero] at H
    refine squeeze_zero_norm (fun n => ?_) H
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (pow_pos hp' n),div_pow,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (comp_trace_bound δ s ht n) (by positivity)
  have h := (htr.sub hz).comp (tendsto_add_atTop_nat 1)
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  simp only [Function.comp_apply,matrix_witt δ s hc,core_trace,sub_div]

end ABEG.Passage
