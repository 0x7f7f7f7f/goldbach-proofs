import Conjectures.TriangleLogSaving.Wp01.Combine
import Conjectures.TriangleLogSaving.Wp01.Energy
import Conjectures.TriangleLogSaving.Wp01.Reg
import Conjectures.TriangleLogSaving.Wp01.Parse
import Conjectures.TriangleLogSaving.Wp01.Shift
import Conjectures.TriangleLogSaving.Wp01.Bridge

noncomputable section
open MeasureTheory Filter AnalyticNumberTheory.RiemannZeta
open Conjectures.TriangleLogSaving.Pc04.KernExplicit
open Conjectures.TriangleLogSaving.Pc04.ZeroBlocks
open Conjectures.TriangleLogSaving.Pc04.MontgomeryUpper
open scoped Real Topology ArithmeticFunction.vonMangoldt
namespace StepZ

open AM110Seed

private lemma main_bound (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ T L : ℝ, 2 ≤ T → 0 ≤ L →
      weighted (positiveOrdinates hrh T) L ≤ C * (T^2 * (∫ t : ℝ, G 2 L (1/T) t) +
        (Real.log (T+3))^2 * (1 + T * Real.exp (-2*L))) := by
  obtain ⟨Z, _⟩ := exists_centered_logDeriv_riemannZeta
  obtain ⟨A,hA,hpt⟩ := combine Z hrh
  obtain ⟨B,hB,hen⟩ := energy Z hrh A hA
  obtain ⟨C,hC,hsh⟩ := shift Z B hB
  refine ⟨C,hC,fun T L ht hl => ?_⟩
  rw [weighted_eq Z]
  refine hsh T L ht hl (reg _ _).1 (fun a _ => (reg a _).2.1) ?_
  intro a ha
  obtain ⟨_,hg,hf⟩ := reg a (1/T)
  obtain ⟨hi,hp⟩ := four_int a _ hg hf
  exact hen T a ht ha hg hi hp (hpt T a ht ha)

theorem out (hrh : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℝ, 1 ≤ X → ∀ j : ℕ,
      let T := (2:ℝ)^j
      let g := G 2 (Real.log X) (1/T)
      ∃ Γ : Finset ℝ, (∀ y : ℝ, y ∈ Γ ↔ 0 < y ∧ y ≤ T ∧ 0 < ord y) ∧
        Integrable g ∧ weighted Γ (Real.log X) / T ≤
          C * (T*(∫ t : ℝ, g t)+(1+(j:ℝ))^2/T+T/X^2) := by
  obtain ⟨C,hC,hbig⟩ := main_bound hrh
  obtain ⟨D,hD,hsmall⟩ := weighted_small hrh
  refine ⟨D + 16 * C, by positivity, ?_⟩
  intro X hx j T g
  refine ⟨positiveOrdinates hrh T, fun y => ?_, (reg _ _).1, ?_⟩
  · rw [positiveOrdinates_spec, Set.mem_Ioc, and_assoc]
  have ht : 0 < T := by unfold T; positivity
  have hx0 : 0 < X := by linarith
  let m := ∫ t : ℝ, g t
  have hm : 0 ≤ m := integral_nonneg fun _ => by unfold g G; positivity
  change _ ≤ _ * (T*m+(1+(j:ℝ))^2/T+T/X^2)
  by_cases h0 : j = 0
  · have hz : T = 1 := by simp [T,h0]
    rw [hz, div_one]
    apply (hsmall X).trans
    apply le_trans (show D ≤ D + 16*C by linarith)
    apply le_mul_of_one_le_right (by positivity)
    rw [h0]
    push_cast
    linarith [show 0 ≤ 1 / X^2 by positivity]
  have ht2 : 2 ≤ T := by
    simpa [T] using (pow_le_pow_right₀ (a := (2:ℝ)) (by norm_num) (show 1 ≤ j by omega))
  rw [div_le_iff₀ ht]
  apply (hbig T _ ht2 (Real.log_nonneg hx)).trans
  calc
    _ ≤ C * (T^2*m + 16*((1+(j:ℝ))^2 + T^2/X^2)) :=
      mul_le_mul_of_nonneg_left (by exact add_le_add le_rfl (cost j T X rfl hx0)) hC.le
    _ ≤ (16*C) * (T^2*m + (1+(j:ℝ))^2 + T^2/X^2) := by
      linarith [show 0 ≤ C*T^2*m by positivity]
    _ = (16*C) * (T*m+(1+(j:ℝ))^2/T+T/X^2) * T := by field_simp
    _ ≤ _ := by gcongr; linarith

end StepZ
