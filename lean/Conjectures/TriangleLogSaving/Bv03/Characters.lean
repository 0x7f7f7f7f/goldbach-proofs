import Conjectures.TriangleLogSaving.Bv03.Base

open Finset
noncomputable section
namespace BG3

private def matrixRep {d n : ℕ} [Group (Fin d)]
    (ρ : Fin d →* Matrix (Fin n) (Fin n) ℂ) :
    Representation ℂ (Fin d) (Fin n → ℂ) where
  toFun g := (ρ g).toLin'
  map_one' := by simp; rfl
  map_mul' g h := by simp [Matrix.toLin'_mul]; rfl

private theorem avg_nat {d : ℕ} (hd : 0 < d) [Group (Fin d)]
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ (Fin d) V) :
    ∃ n : ℕ, ∑ g, ρ.character g = (d : ℂ) * n := by
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  let _ : Invertible (Nat.card (Fin d) : ℂ) := invertibleOfNonzero (by
    rw [Nat.card_fin]
    exact hd')
  have h := ρ.card_inv_mul_sum_char_eq_finrank
  rw [Nat.card_fin] at h
  exact ⟨_, by rw [← h, mul_inv_cancel_left₀ hd']⟩

private theorem coeff_nat {d n m : ℕ} (hd : 0 < d) [Group (Fin d)]
    (ρ : Fin d →* Matrix (Fin n) (Fin n) ℂ)
    (σ : Fin d →* Matrix (Fin m) (Fin m) ℂ) :
    ∃ k : ℕ, ∑ g, star (ρ g).trace * (σ g).trace = (d : ℂ) * k := by
  let τ := ((starRingEnd ℂ).mapMatrix (m := Fin n)).toMonoidHom.comp ρ
  have ht (g : Fin d) : (matrixRep τ).character g = star (ρ g).trace := by
    change LinearMap.trace ℂ _ (Matrix.toLin' (((starRingEnd ℂ).mapMatrix) (ρ g))) = _
    rw [Matrix.trace_toLin'_eq]
    simp [Matrix.trace, Matrix.diag_apply]
  have hs (g : Fin d) : (matrixRep σ).character g = (σ g).trace :=
    Matrix.trace_toLin'_eq _
  obtain ⟨k, hk⟩ := avg_nat hd ((matrixRep τ).tprod (matrixRep σ))
  exact ⟨k, by simpa only [Representation.char_tensor, Pi.mul_apply, ht, hs] using hk⟩

private theorem self_sum {d : ℕ} (f : Fin d → ℂ) (hf : ∑ g, ‖f g‖ ^ 2 = (d : ℝ)) :
    ∑ g, star (f g) * f g = (d : ℂ) := by
  simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_natCast,
    ← Complex.conj_mul', ← Complex.star_def] using congrArg Complex.ofReal hf

private theorem distinct_zero {d : ℕ}
    (f g : Fin d → ℂ) (hf : ∑ x, ‖f x‖ ^ 2 = (d : ℝ)) (hg : ∑ x, ‖g x‖ ^ 2 = (d : ℝ))
    (hne : f ≠ g)
    (hm : ∃ k : ℕ, ∑ x, star (f x) * g x = (d : ℂ) * k) :
    ∑ x, star (f x) * g x = 0 := by
  obtain ⟨k,hk⟩ := hm
  by_cases h0 : k = 0
  · rw [hk, h0, Nat.cast_zero, mul_zero]
  have hk' : ∑ x, star (g x) * f x = (d : ℂ) * k := by
    simpa only [star_sum, star_mul, star_star, star_natCast, mul_comm] using congrArg star hk
  have eq : ((∑ x, ‖f x - g x‖ ^ 2 : ℝ) : ℂ) =
      (d : ℂ) - d * k - d * k + d := by
    simp only [Complex.ofReal_sum, Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def,
      star_sub, sub_mul, mul_sub, sum_sub_distrib, self_sum f hf, self_sum g hg, hk, hk']
    ring
  have eq' : ∑ x, ‖f x - g x‖ ^ 2 = (d : ℝ) - d * k - d * k + d := by
    exact_mod_cast eq
  obtain ⟨x,hx⟩ := Function.ne_iff.mp hne
  have hp : 0 < ∑ x, ‖f x - g x‖ ^ 2 :=
    sum_pos' (fun _ _ => sq_nonneg _) ⟨x, mem_univ _, pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)) _⟩
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0
  have h2 : (d : ℝ) ≤ d * k := le_mul_of_one_le_right (by positivity) h1
  linarith

theorem orth {d r : ℕ} (hd : 0 < d) [Group (Fin d)]
    (l : Fin r → ℕ) (χ : Fin r → Fin d → ℂ)
    (hi : Function.Injective χ) (hc : chars l χ) (i j : Fin r) :
    (∑ h, star (χ i h) * χ j h) = if i = j then (d:ℂ) else 0 := by
  by_cases hij : i = j
  · rw [ite_eq_left hij, hij]
    exact self_sum _ (hc j).2.2
  rw [ite_eq_right hij]
  refine distinct_zero _ _ (hc i).2.2 (hc j).2.2 (hi.ne hij) ?_
  obtain ⟨ρ,hρ⟩ := (hc i).2.1
  obtain ⟨σ,hσ⟩ := (hc j).2.1
  simp_rw [hρ, hσ]
  exact coeff_nat hd ρ σ

theorem mean_zero {d r : ℕ} (hd : 0 < d) [Group (Fin d)]
    (l : Fin r → ℕ) (χ : Fin r → Fin d → ℂ)
    (hc : chars l χ) (i : Fin r) (h : ¬ ∀ g, χ i g = 1) :
    (∑ g, χ i g) = 0 := by
  have hm : ∃ k : ℕ, ∑ g, χ i g = (d : ℂ) * k := by
    obtain ⟨ρ,hρ⟩ := (hc i).2.1
    have he (g : Fin d) : (matrixRep ρ).character g = χ i g :=
      (Matrix.trace_toLin'_eq _).trans (hρ g).symm
    simpa only [he] using avg_nat hd (matrixRep ρ)
  simpa using distinct_zero (fun _ => 1) (χ i) (by simp) (hc i).2.2
    (fun e => h fun g => congrFun e.symm g) (by simpa using hm)

end BG3
