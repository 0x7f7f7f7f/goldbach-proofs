import Conjectures.TriangleLogSaving.Wp03.Budget
import Conjectures.TriangleLogSaving.Wp01
noncomputable section
namespace WTot
open Real MeasureTheory
open scoped Classical

/- Applies allezgavin's verified WP01 to the moving interval bound. -/
private def tailP (n : ℕ) := (2*(n:ℝ)^2+8*n+12)/Y n

private theorem residue_sum (n : ℕ) :
    (∑ j ∈ Finset.range n, (1+(j:ℝ))^2/Y j) + tailP n = 12 := by
  induction n with
  | zero => norm_num [tailP,Y]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc, ← ih]
    congr 1
    unfold tailP Y
    push_cast
    rw [pow_succ]
    field_simp
    ring

private theorem errors {X : ℝ} (hx : 16 ≤ X) :
    (∑ j ∈ J X, (1+(j:ℝ))^2/Y j) ≤ 12 ∧ (∑ j ∈ J X, Y j/X^2) ≤ 2 := by
  constructor
  · refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (cut X) (Finset.range (⌊logb 2 X⌋₊+1)))
      (by intros; unfold Y; positivity)) ?_
    exact (le_add_of_nonneg_right (show 0 ≤ tailP _ by unfold tailP Y; positivity)).trans
      (residue_sum _).le
  · have h0 : 0 < X := by linarith
    rw [← Finset.sum_div, div_le_iff₀ (by positivity)]
    exact (sumY hx).trans (by nlinarith)

private theorem from_step {D : ℝ} (hd : 0 < D)
    (step : ∀ X : ℝ, 1 ≤ X → ∀ j : ℕ,
      ∃ Γ : Finset ℝ, complete Γ (Y j) ∧ Integrable (G X j) ∧
        F Γ (log X) / Y j ≤ D * (Y j*(∫ t, G X j t)+(1+(j:ℝ))^2/Y j+Y j/X^2))
    (h : B2) : B1 := by
  obtain ⟨C,hC,hb⟩ := budget h
  refine ⟨D*(C+14),by positivity,?_⟩
  intro X hx
  have h1 : 1 ≤ X := by linarith
  have h0 : 0 < X := by linarith
  obtain ⟨j₀,hj₀⟩ := pow_unbounded_of_one_lt X (by norm_num : (1:ℝ) < 2)
  obtain ⟨Γ₀,H,-⟩ := step X h1 j₀
  let Γ := Γ₀.filter fun y => y ≤ X
  have hg : complete Γ X := by
    intro y
    simp only [Γ, Finset.mem_filter, H y]
    exact ⟨fun ⟨⟨a,_,b⟩,c⟩ => ⟨a,c,b⟩,fun ⟨a,c,b⟩ => ⟨⟨a,c.trans hj₀.le,b⟩,c⟩⟩
  refine ⟨Γ,hg,?_⟩
  have hi : ∀ j ∈ J X, Integrable (G X j) := by
    intro j _
    obtain ⟨_,_,p,-⟩ := step X h1 j
    exact p
  obtain ⟨e1,e2⟩ := errors hx
  calc
    _ ≤ ∑ j ∈ J X, D * (Y j*(∫ t, G X j t)+(1+(j:ℝ))^2/Y j+Y j/X^2) := by
      refine Finset.sum_le_sum ?_
      intro j hj
      have hy : Y j ≤ X := by
        apply ((log_le_log_iff (ypos j) h0).mp)
        rw [Y, log_pow]
        exact ((Finset.mem_filter.mp hj).2.2).le
      obtain ⟨Γj,hj',_,hest⟩ := step X h1 j
      have he : (Γ.filter fun y => y ≤ (2:ℝ)^j) = Γj := by
        ext y
        simp only [Finset.mem_filter, hg y, hj' y]
        exact ⟨fun ⟨⟨a,_,b⟩,c⟩ => ⟨a,c,b⟩,fun ⟨a,c,b⟩ => ⟨⟨a,c.trans hy,b⟩,c⟩⟩
      rw [he]
      exact hest
    _ ≤ D*(C+14)*(log X)^2 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hd.le
      linarith [hb X hx hi, lg1 hx]

theorem one (hrh : RiemannHypothesis) (h : B2) : B1 := by
  obtain ⟨D,hd,step⟩ := Conjectures.TriangleLogSaving.Wp01 hrh
  exact from_step hd step h

end WTot
