import Conjectures.Cuts.Refute9d23e16de781e80561548adf.OrbitStationaryWord

open MeasureTheory Finset

namespace P61

abbrev WordDensity := (n : ℕ) → Word n → ℝ → ℝ

namespace Base
noncomputable section

structure Consistent (B : Base) (ρ : WordDensity) (Q : ℕ) : Prop where
  nonneg : ∀ n ≤ Q, ∀ w z, 0 ≤ ρ n w z
  integrable : ∀ n ≤ Q, ∀ w, Integrable (ρ n w)
  bounded : ∀ z, ρ 0 default z ≠ 0 → |z| ≤ 7
  mass : (∫ z, ρ 0 default z) = 1
  right : ∀ n < Q, ∀ (w : Word n) z, (∑ a : Bool, ρ (n+1) (w.snoc a) z) = ρ n w z
  left : ∀ n < Q, ∀ (w : Word n) y,
    (∑ a : Bool, ρ (n+1) (Word.cons a w) (B.prestate a y)) = B.q * ρ n w y

variable {B : Base} {ρ : WordDensity} {Q n l : ℕ}

namespace Consistent

theorem marginal (h : B.Consistent ρ Q) (hn : n ≤ Q) (z : ℝ) :
    (∑ w, ρ n w z) = ρ 0 default z := by
  induction n with
  | zero =>
    rw [Fintype.sum_unique]
    exact congrArg (fun w : Word 0 => ρ 0 w z) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [Word.sum_snoc]
    simp only [h.right n hn, ih (by omega)]

theorem support (h : B.Consistent ρ Q) (hn : n ≤ Q) (w : Word n) (z : ℝ)
    (hz : ρ n w z ≠ 0) : |z| ≤ 7 := by
  apply h.bounded
  rw [← h.marginal hn z]
  exact (sum_pos' (fun v _ => h.nonneg n hn v z)
    ⟨w, mem_univ w, (h.nonneg n hn w z).lt_of_ne (Ne.symm hz)⟩).ne'

theorem total (h : B.Consistent ρ Q) (hn : n ≤ Q) :
    (∑ w, ∫ z, ρ n w z) = 1 := by
  rw [← integral_finsetSum _ (fun w _ => h.integrable n hn w)]
  simp only [h.marginal hn, h.mass]

theorem avg_snoc (h : B.Consistent ρ Q) (hn : n < Q) (hl : l ≤ n) (x y : ℝ) :
    B.avg Word.read (ρ (n+1)) 0 l x y = B.avg Word.read (ρ n) 0 l x y := by
  unfold avg
  rw [Word.sum_snoc]
  refine sum_congr rfl fun w _ => ?_
  simp only [B.phase_snoc _ _ _ hl]
  rw [← integral_finsetSum _ (fun a _ =>
    B.integrable_phase (Word.read w) 0 l x y (h.integrable _ hn (w.snoc a)))]
  simp only [← sum_smul, h.right n hn]

theorem avg_cons (h : B.Consistent ρ Q) (hn : n < Q) (t l : ℕ) (x y : ℝ) :
    B.avg Word.read (ρ (n+1)) (t+1) l x y = B.avg Word.read (ρ n) t l x y := by
  unfold avg
  rw [Word.sum_cons]
  refine sum_congr rfl fun w _ => ?_
  let g := fun z => B.phase (Word.read w) z t l x y
  have he (a : Bool) :
      (∫ z, ρ (n + 1) (Word.cons a w) z • B.phase (Word.read (Word.cons a w)) z (t+1) l x y) =
        B.q⁻¹ • ∫ z, ρ (n+1) (Word.cons a w) (B.prestate a z) • g z := by
    simp only [B.phase_cons]
    exact B.integral_step a _ g
  simp only [he]
  rw [← Finset.smul_sum, ← integral_finsetSum _ (fun a _ =>
    B.integrable_phase (Word.read w) t l x y
      (B.integrable_prestate a (h.integrable _ hn (Word.cons a w))))]
  simp only [← sum_smul, h.left n hn, mul_smul, integral_smul, inv_smul_smul₀ B.q_pos.ne']

theorem stationary (h : B.Consistent ρ Q) (hn : n ≤ Q) :
    B.Stationary Word.read (ρ n) n := by
  intro t l ht x y
  induction t generalizing n with
  | zero => rfl
  | succ t ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [h.avg_cons hn, ih (by omega) (by omega), h.avg_snoc hn (by omega)]

theorem restrict_avg (h : B.Consistent ρ Q) (hn : n ≤ Q) (hl : l ≤ n) (x y : ℝ) :
    B.avg Word.read (ρ n) 0 l x y = B.avg Word.read (ρ l) 0 l x y := by
  induction hl with
  | refl => rfl
  | step hi ih =>
    rw [h.avg_snoc hn hi, ih (by omega)]

end Consistent

def DensityLaws (B : Base) : Prop :=
  ∀ N : ℕ, 0 < N → ∀ η : ℝ, 0 < η → ∀ L₀ : ℕ,
    ∃ L ≥ L₀, ∀ Q ≥ L + N, ∃ ρ : WordDensity, B.Consistent ρ Q ∧
      ∀ i ∈ B.freqSet N, ‖B.avg Word.read (ρ L) 0 L (B.lam i) (B.mu i)‖ ≤ η

theorem DensityLaws.reducedLaws (h : B.DensityLaws) : B.ReducedLaws := by
  intro N hN η hη
  obtain ⟨L₀, hL₀⟩ := exists_pow_lt_of_lt_one hη B.r_lt_one
  obtain ⟨L, hL, hw⟩ := h N hN η hη L₀
  refine ⟨L, (pow_le_pow_of_le_one B.r_pos.le B.r_lt_one.le hL).trans hL₀.le, ?_⟩
  intro Q hQ
  obtain ⟨ρ, hc, hs⟩ := hw Q hQ
  refine ⟨Word Q, inferInstance, Word.read, ρ Q, hc.nonneg Q le_rfl, hc.support le_rfl,
    hc.integrable Q le_rfl, hc.total le_rfl, hc.stationary le_rfl, ?_⟩
  intro i hi
  rw [hc.restrict_avg le_rfl (by omega : L ≤ Q)]
  exact hs i hi

theorem DensityLaws.finiteLaws (h : B.DensityLaws) : B.FiniteLaws :=
  h.reducedLaws.finiteLaws

end
end Base
end P61
