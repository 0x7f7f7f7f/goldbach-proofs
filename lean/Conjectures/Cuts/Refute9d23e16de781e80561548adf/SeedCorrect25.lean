import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedAverage
import Conjectures.Cuts.Refute9d23e16de781e80561548adf.SeedStartComplex

open scoped ContDiff

namespace P61.Base.Seed.First
noncomputable section

open Average

def input (B : Base) (j : ℕ) : ℝ → ℝ :=
  combined (d B) (s B) PellGrid.P PellGrid.Q j (gStar B)

def corrected (B : Base) (j : ℕ) : ℝ → ℝ :=
  seed B (bump 0.04) - lift B (input B j)

abbrev Valid (B : Base) (j : ℕ) :=
  PairBounds B.α (d B) (s B) PellGrid.P PellGrid.Q j

theorem exists_valid (B : Base) (hB : 289 ≤ B.α) :
    ∃ j, 2 ≤ j ∧ Valid B j := simultaneous B hB

theorem input_spec (B : Base) (j : ℕ) :
    ContDiff ℝ ∞ (input B j) ∧ Function.Periodic (input B j) 1 := by
  obtain ⟨hp, _, hz, hs⟩ := gStar_spec B
  have h := (jet_of_smooth hs hp hz).paired (d B) (s B) PellGrid.P PellGrid.Q j
  simpa only [input, iteratedDeriv_zero] using And.intro h.smooth (h.periodic 0)

variable {B : Base} {j : ℕ} {A C D : ℝ}

theorem prepared (small : Bound (input B j) (tolerance (bump 0.04)/4)) :
    Prepared B (corrected B j) :=
  prepared_corrected B (input_spec B j).1 small

theorem input_bound (H : Valid B j)
    (h₁ : Bound (iteratedDeriv 1 (pair B (seed B (bump 0.04)) false true)) A)
    (h₃ : Bound (iteratedDeriv 3 (pair B (seed B (bump 0.04)) false true)) A)
    (h₅ : Bound (iteratedDeriv 5 (pair B (seed B (bump 0.04)) false true)) A) :
    Bound (input B j) (535824*A*B.α⁻¹) := by
  obtain ⟨hp, _, hz, hs⟩ := gStar_spec B
  have hu := H.size hs hp hz 0 (gStar_deriv_le B h₁) (gStar_deriv_le B h₃) (gStar_deriv_le B h₅)
  rw [iteratedDeriv_zero] at hu
  intro x
  exact (hu x).trans (le_of_eq (by ring))

theorem commute (a b : ℝ) (f : ℝ → ℝ) :
    diff a (diff b f) = diff b (diff a f) := by
  funext x
  simp only [diff]
  rw [show x-a/2-b/2 = x-b/2-a/2 by ring, show x-a/2+b/2 = x+b/2-a/2 by ring,
    show x+a/2-b/2 = x-b/2+a/2 by ring, show x+a/2+b/2 = x+b/2+a/2 by ring]
  ring

def linearError (B : Base) (j : ℕ) :=
  gStar B - symmPart (diff (s B) (diff (d B) (input B j)))

theorem split (B : Base) (j : ℕ) :
    twoError B (corrected B j) = linearError B j +
      (defect B (corrected B j) - defect B (seed B (bump 0.04))) := by
  unfold corrected linearError
  rw [corrected_error B (input_spec B j).2, commute (d B) (s B)]

theorem linear_bound (H : Valid B j) (l : ℕ)
    (h : Bound (iteratedDeriv (l+3) (pair B (seed B (bump 0.04)) false true)) C) :
    Bound (iteratedDeriv l (linearError B j)) (839808*C*(B.α⁻¹)^2) := by
  obtain ⟨hp, he, hz, hs⟩ := gStar_spec B
  have hr := H.even_error hs hp hz he l (gStar_deriv_le B h)
  intro x
  exact (hr x).trans (le_of_eq (by ring))

theorem quadratic (H : Valid B j) (p : Prepared B (corrected B j)) (l : ℕ)
    (h : Bound (iteratedDeriv (l+3) (pair B (seed B (bump 0.04)) false true)) C)
    (hd : Bound (iteratedDeriv (l+1) (pair B (corrected B j) false true -
      pair B (seed B (bump 0.04)) false true)) (D*B.α⁻¹)) :
    Bound (iteratedDeriv l (twoError B (corrected B j))) ((839808*C+16*D)*(B.α⁻¹)^2) := by
  have hc : ContDiff ℝ ∞ (defect B (corrected B j) - defect B (seed B (bump 0.04))) :=
    p.defect_smooth.sub (prepared_seed B).defect_smooth
  have hl : ContDiff ℝ ∞ (linearError B j) := by
    rw [eq_sub_of_add_eq (split B j).symm]
    exact p.twoError_spec.2.2.2.sub hc
  intro x
  rw [split, Pi.add_def, iteratedDeriv_fun_add (hl.contDiffAt.of_le (by simp))
    (hc.contDiffAt.of_le (by simp))]
  refine (abs_add_le _ _).trans ((add_le_add (linear_bound H l h x)
    (p.defect_deriv_le (prepared_seed B) hd x)).trans ?_)
  exact le_of_eq (by ring)

theorem first_correction (B : Base) (hB : 289 ≤ B.α)
    (h₁ : Bound (iteratedDeriv 1 (pair B (seed B (bump 0.04)) false true)) A)
    (h₃ : Bound (iteratedDeriv 3 (pair B (seed B (bump 0.04)) false true)) A)
    (h₅ : Bound (iteratedDeriv 5 (pair B (seed B (bump 0.04)) false true)) A)
    (small : 535824*A*B.α⁻¹ ≤ tolerance (bump 0.04)/4) :
    ∃ j, 2 ≤ j ∧ Prepared B (corrected B j) ∧ ∀ (l : ℕ) {C D : ℝ},
      Bound (iteratedDeriv (l+3) (pair B (seed B (bump 0.04)) false true)) C →
      Bound (iteratedDeriv (l+1) (pair B (corrected B j) false true -
        pair B (seed B (bump 0.04)) false true)) (D*B.α⁻¹) →
      Bound (iteratedDeriv l (twoError B (corrected B j))) ((839808*C+16*D)*(B.α⁻¹)^2) := by
  obtain ⟨j, hj, H⟩ := exists_valid B hB
  have p : Prepared B (corrected B j) :=
    prepared fun x => (input_bound H h₁ h₃ h₅ x).trans small
  exact ⟨j, hj, p, fun l _ _ hc hd => quadratic H p l hc hd⟩

end
end P61.Base.Seed.First
