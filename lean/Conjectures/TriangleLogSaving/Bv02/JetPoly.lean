import Conjectures.TriangleLogSaving.Bv02.Phase
import Conjectures.TriangleLogSaving.Bv02.Jet

open Finset Filter Topology
noncomputable section
namespace BV

private theorem coeff_zero (d : ℕ) (t : ℕ → ℝ)
    (hz : ∀ v : ℝ, 0 < v → v < 1 → (∑ k ∈ range d, t k * limFreq v ^ k) = 0) :
    ∀ k ∈ range d, t k = 0 := by
  let p : Polynomial ℝ := ∑ k ∈ range d, Polynomial.C (t k) * Polynomial.X^k
  have hi : Set.InjOn limFreq (Set.Ioo 0 1) := by
    apply StrictMonoOn.injOn
    intro x hx y hy hxy
    unfold limFreq
    exact mul_lt_mul_of_pos_left (by nlinarith [hx.1, hy.1]) (by positivity)
  have he : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.Infinite.image hi (Set.Ioo_infinite (by norm_num))).mono
    rintro _ ⟨v,hv,rfl⟩
    change p.eval _ = Polynomial.eval _ 0
    simpa [p, Polynomial.eval_finsetSum] using hz v hv.1 hv.2
  intro k hk
  have hk' := congrArg (fun f : Polynomial ℝ => f.coeff k) he
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, hk] using hk'

private def amp (W : ℂ → ℂ) (m : ℕ → ℝ) (k : ℕ) : ℝ :=
  (W 1).re / k.factorial * m k

theorem jet_separates (d : ℕ) (W : ℂ → ℂ) (h1 : 0 < (W 1).re)
    (m : ℕ → ℝ) (h0 : m 0 = 0)
    (ht : ∀ v : ℝ, 0 < v → v < 1 →
        ∃ q : ℕ → ℝ × ℝ, goodPhase q ∧ ∀ j,
          (∑ k ∈ range d, jet W k 0 (limFreq v) (q j).1 (q j).2 0 /
              (k.factorial : ℝ) * m k) = 0) :
    ∀ k ∈ range d, m k = 0 := by
  let u := fun k => amp W m k * (Complex.I^k).re
  let w := fun k => amp W m k * (Complex.I^k).im
  have hz (v : ℝ) (hv : 0 < v) (hv' : v < 1) :
      (∑ k ∈ range d, u k * limFreq v ^ k) = 0 ∧
      (∑ k ∈ range d, w k * limFreq v ^ k) = 0 := by
    obtain ⟨q,hq,h⟩ := ht v hv hv'
    apply hq
    intro j
    rw [mul_sum, mul_sum, ← sum_sub_distrib, ← h j]
    refine sum_congr rfl ?_
    intro k _
    dsimp only [u,w,amp]
    by_cases hk : k = 0
    · simp [hk,h0]
    rw [jet_zero W k (by omega)]
    ring
  have hu := coeff_zero d u (fun v hv hv' => (hz v hv hv').1)
  have hw := coeff_zero d w (fun v hv hv' => (hz v hv hv').2)
  intro k hk
  by_contra hn
  have ha : amp W m k ≠ 0 :=
    mul_ne_zero (div_ne_zero h1.ne' (by positivity)) hn
  exact (pow_ne_zero k Complex.I_ne_zero) (Complex.ext
    ((mul_eq_zero.mp (hu k hk)).resolve_left ha)
    ((mul_eq_zero.mp (hw k hk)).resolve_left ha))

end BV
