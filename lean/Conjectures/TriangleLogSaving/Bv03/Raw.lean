import Conjectures.TriangleLogSaving.Bv03.Kernel
import Conjectures.TriangleLogSaving.Bv03.Characters
import Conjectures.TriangleLogSaving.Bv03.Corr

noncomputable section
namespace BG3

private theorem osc_diff (u v : ℝ) (n : ℕ) :
    osc u n * osc (-v) n = osc (u-v) n := by
  unfold osc
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem raw_zero (n : ℕ) : osc 0 n = 1 := by
  simp [osc]

theorem raw {d : ℕ} (hd : 0 < d) [Group (Fin d)] :
    ∃ K : ℝ, 0 < K ∧ ∀ {r : ℕ} (l : Fin r → ℕ) (χ : Fin r → Fin d → ℂ),
    Function.Injective χ → chars l χ → ∀ {M : ℕ}, 1 ≤ M →
    ∀ (π : Fin r) (v δ : ℝ), 0 < δ → (v ≠ 0 → δ ≤ |v|) →
    ((v = 0 → ¬ ∀ g, χ π g = 1) →
      ‖avg d M (probe hd χ π v)‖ ≤ K * rate M v δ) ∧
    ∀ (i : Fin r) (u : ℝ), (u ≠ v → δ ≤ |u-v|) →
      ‖avg d M (fun n => atom hd χ i u n * probe hd χ π v n) -
        (if i = π then if u = v then (1:ℂ) else 0 else 0)‖ ≤ K * rate M v δ * loss v u := by
  obtain ⟨K,hK,hker⟩ := kernel hd
  refine ⟨K,hK,?_⟩
  intro r l χ hi hc M hM π v δ hδ hv
  have hpos := mul_pos hK (rate_pos hM v hδ)
  constructor
  · intro hn
    change ‖avg d M (fun n => osc (-v) n * χ π (cls hd n))‖ ≤ _
    by_cases h : v = 0
    · subst v
      simp only [neg_zero, raw_zero, one_mul]
      rw [periodic hd hM (χ π), mean_zero hd l χ hc π (hn rfl), zero_div, norm_zero]
      exact hpos.le
    · have hb : ∀ g, ‖χ π g‖ ≤ (d:ℝ)^2 := by
        intro g
        have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
        exact (chi_le hd hc π g).trans (by rw [sq]; exact le_mul_of_one_le_right (by positivity) hd1)
      simpa [loss] using hker hM v δ 0 hδ (by simpa using hv h) (χ π) hb
  · intro i u hu
    have eq (n : ℕ) : atom hd χ i u n * probe hd χ π v n =
        osc (u-v) n * (star (χ i (cls hd n)) * χ π (cls hd n)) := by
      rw [atom, probe, mul_mul_mul_comm, osc_diff]
    simp only [eq]
    by_cases h : u = v
    · have hd' : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      simp only [h, sub_self, raw_zero, one_mul, ite_true]
      rw [periodic hd hM (fun g => star (χ i g) * χ π g), orth hd l χ hi hc i π]
      have hp := mul_nonneg hpos.le (zero_le_one.trans (one_loss v v))
      split <;> simpa [hd'] using hp
    · simp only [ite_eq_right h, ite_self, sub_zero]
      apply hker hM v δ u hδ (hu h) (fun g => star (χ i g) * χ π g)
      intro g
      rw [norm_mul, norm_star, sq]
      exact mul_le_mul (chi_le hd hc i g) (chi_le hd hc π g) (norm_nonneg _) (by positivity)

end BG3
