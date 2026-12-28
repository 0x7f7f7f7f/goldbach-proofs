import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace UnitDisc
open Filter Topology

theorem value {K:Type} [NontriviallyNormedField K] (p:ℕ) (t l:K) (j:ℕ)
    (ht:0<‖t‖) (ht':‖t‖<1) (hl:l≠0) (v:Fin p → K)
    (he:∀ i, ‖v i / t^j‖ = ‖l‖) :
    let val := fun x : K => Real.log ‖x‖ / Real.log ‖t‖
    let δ := (p:ℝ)*val l
    let d := ∏ i, v i
    d ≠ 0 ∧ val d=p*(j:ℝ)+δ ∧
    ∀ b : ℝ, (∃ n : ℤ, val d+b=n) → ∃ m : ℤ, δ+b=m := by
  intro val δ d
  have hv (i : Fin p) : ‖v i‖ = ‖l‖ * ‖t‖ ^ j := by
    apply (div_eq_iff (pow_ne_zero j ht.ne')).mp
    simpa only [norm_div, norm_pow] using he i
  have hd : ‖d‖ = (‖l‖ * ‖t‖ ^ j) ^ p := by
    simp only [d, norm_prod, hv, prod_const, card_univ, Fintype.card_fin]
  have hlog : Real.log ‖t‖ ≠ 0 := (Real.log_neg ht ht').ne
  have hval : val d = p * (j : ℝ) + δ := by
    dsimp only [δ, val]
    rw [hd, Real.log_pow, Real.log_mul (norm_ne_zero_iff.mpr hl) (pow_ne_zero j ht.ne'),
      Real.log_pow]
    field_simp
    ring
  refine ⟨norm_ne_zero_iff.mp ?_, hval, ?_⟩
  · rw [hd]
    exact pow_ne_zero _ (mul_ne_zero (norm_ne_zero_iff.mpr hl) (pow_ne_zero _ ht.ne'))
  · rintro b ⟨n, hn⟩
    refine ⟨n - (p : ℤ) * j, ?_⟩
    push_cast
    rw [← hn, hval]
    ring

end UnitDisc
