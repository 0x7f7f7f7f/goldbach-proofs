import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.HighSlotsBase
import Conjectures.LanglandsBridges.E6TwoArmReducedStrata.Regular

noncomputable section
open scoped Classical
namespace ETS

variable {k : Type} [Field k]

private def jetUniversal (k : Type) [Field k] (len : D → ℕ) (r : D) :
    Polynomial (MvPolynomial J k) :=
  ∑ j ∈ Finset.range (len r),
    Polynomial.C (MvPolynomial.X (r, j)) * Polynomial.X ^ j

private theorem eval_jetUniversal (len : D → ℕ) (r : D) (x : Coord k) :
    Polynomial.map (MvPolynomial.eval x) (jetUniversal k len r) = jet len x r := by
  simp only [jetUniversal, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X, MvPolynomial.eval_X, jet, pack]

private def corrUniversal (k : Type) [Field k] (a b : ℕ) (τ : Fin 6 → ℕ) (r : D) :
    Polynomial (MvPolynomial J k) :=
  ∑ p ∈ xs.toFinset, ∑ q ∈ zs.toFinset,
    if r ∈ ws ∧ p + q = r then
      (jetUniversal k (full a b τ) p - jetUniversal k (short a b) p) *
        jetUniversal k (short a b) q else 0

private theorem eval_corrUniversal (a b : ℕ) (τ : Fin 6 → ℕ) (r : D) (x : Coord k) :
    Polynomial.map (MvPolynomial.eval x) (corrUniversal k a b τ r) = corr a b τ x r := by
  simp only [corrUniversal, corr, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  split
  · rw [Polynomial.map_mul, Polynomial.map_sub, eval_jetUniversal,
      eval_jetUniversal, eval_jetUniversal]
  · exact Polynomial.map_zero _

private theorem coeff_corr_eval (a b : ℕ) (τ : Fin 6 → ℕ) (r : D) (j : ℕ) (x : Coord k) :
    (corr a b τ x r).coeff j =
      MvPolynomial.eval x ((corrUniversal k a b τ r).coeff j) := by
  rw [← eval_corrUniversal, Polynomial.coeff_map]

theorem poly_proj (a b : ℕ) (τ : Fin 6 → ℕ) :
    polynomial (locus (full a b τ)) (proj (k := k) a b τ) := by
  intro i
  by_cases hi : i.2 < short a b i.1
  · refine ⟨MvPolynomial.X i + (corrUniversal k a b τ i.1).coeff i.2, fun x _ => ?_⟩
    rw [proj, ite_eq_left hi, coeff_corr_eval, map_add, MvPolynomial.eval_X]
  · refine ⟨0, fun x _ => ?_⟩
    rw [proj, ite_eq_right hi, map_zero]

private theorem regular_fillHigh (a b : ℕ) (τ : Fin 6 → ℕ) {M : Type} {T : Set (M → k)}
    {F : (M → k) → Coord k} {G : (M → k) → High a b τ → k}
    (hf : regular T F) (hg : regular T G) :
    regular T (fun y => fillHigh a b τ (F y) (G y)) := by
  intro i
  by_cases hi : i.2 < short a b i.1
  · simp only [fillHigh, hi, ↓reduceIte]
    exact hf i
  · by_cases h : ⟨i.1, i.2⟩ ∈ highSlots a b τ
    · simp only [fillHigh, hi, h, ↓reduceIte]
      exact hg ⟨_, h⟩
    · simp only [fillHigh, hi, h, ↓reduceIte]
      exact reg.const T 0

theorem regular_recover (a b : ℕ) (τ : Fin 6 → ℕ) {M : Type} {T : Set (M → k)}
    {F : (M → k) → Coord k} {G : (M → k) → High a b τ → k}
    (hf : regular T F) (hg : regular T G) :
    regular T (fun y => recover a b τ (F y) (G y)) := by
  have hi := regular_fillHigh a b τ hf hg
  intro i
  by_cases h : i.2 < short a b i.1
  · simp only [recover, h, ↓reduceIte, coeff_corr_eval]
    exact (hf i).sub (reg.eval_comp hi ((corrUniversal k a b τ i.1).coeff i.2))
  · simp only [recover, h, ↓reduceIte]
    exact hi i

end ETS
