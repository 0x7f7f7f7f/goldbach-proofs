import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

namespace SpinValue

theorem square_ratio {k : Type} [Field k] (D E T : Matrix (Fin 2) (Fin 2) k)
    (he : E.det ≠ 0)
    (hd : D * !![0,1;0,0] = T * D)
    (hk : E * !![0,1;0,0] = T * E) :
    ∃ a : k, D.det = E.det * (a*a) := by
  let C := E⁻¹ * D
  have recover : E * C = D := Matrix.mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)
  have comm : C * !![0,1;0,0] = !![0,1;0,0] * C := by
    have cancel : Function.Injective (fun X => E * X) := by
      intro X Y h
      have hh := congrArg (fun Z => E⁻¹ * Z) h
      change E⁻¹ * (E * X) = E⁻¹ * (E * Y) at hh
      rwa [Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr he),
           Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr he)] at hh
    apply cancel
    change E * (C * !![0,1;0,0]) = E * (!![0,1;0,0] * C)
    rw [← Matrix.mul_assoc,recover,hd,← Matrix.mul_assoc E,hk,Matrix.mul_assoc,recover]
  have a := congrArg (fun M => M 0 0) comm
  have b := congrArg (fun M => M 0 1) comm
  simp [Matrix.mul_apply,Fin.sum_univ_two] at a b
  refine ⟨C 0 0,?_⟩
  rw [← recover, Matrix.det_mul,Matrix.det_fin_two C,← a,← b,mul_zero,sub_zero]

theorem prod_ord {k : Type} [NontriviallyNormedField k] {q : ℕ} {ord : k → ℤ}
    (hq : 2 ≤ q) (norm : ∀ x : k, x ≠ 0 → ‖x‖ = (q : ℝ) ^ (-ord x))
    (x y : k) (hx : x ≠ 0) (hy : y ≠ 0) : ord (x*y) = ord x + ord y := by
  have hi : (1:ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have nz : (q:ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hi)
  apply neg_injective
  apply (zpow_right_strictMono₀ hi).injective
  change (q:ℝ)^(-ord (x*y)) = (q:ℝ)^(-(ord x+ord y))
  rw [← norm _ (mul_ne_zero hx hy), norm_mul, norm x hx, norm y hy,neg_add,zpow_add₀ nz]

end SpinValue

set_option maxHeartbeats 600000 in
theorem Conjectures.LanglandsBridges.V26Part2SpinValueUnique : (∀ (k G : Type) [NontriviallyNormedField k] [Group G]
      (n q : ℕ) (hn : 2 ≤ n) (ord : k → ℤ) (d : k),
      2 ≤ q → d ≠ 0 →
      (∀ x : k, x ≠ 0 → ‖x‖ = (q : ℝ) ^ (-ord x)) →
      ∀ (g : G →* Matrix (Fin (2 * n) ⊕ (Fin (2 * n) ⊕ Unit))
          (Fin (2 * n) ⊕ (Fin (2 * n) ⊕ Unit)) k) (a : G) (s c₁ c₂ : ℂ),
        (s = 1 ∨ s = -1) →
        (∃ D : Matrix (Fin 2) (Fin 2) k, D.det ≠ 0 ∧ c₁ = s ^ ord D.det ∧
          ∀ x : Fin (2 * n) ⊕ (Fin (2 * n) ⊕ Unit) → k,
            (∀ i, i ≠ Sum.inl ⟨2 * n - 1, by omega⟩ →
              i ≠ Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩) →
              i ≠ Sum.inr (Sum.inr ()) → x i = 0) →
            D * !![x (Sum.inr (Sum.inr ())),
              x (Sum.inl ⟨2 * n - 1, by omega⟩) / d;
              x (Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩)),
              -x (Sum.inr (Sum.inr ()))] =
            !![((g a).mulVec x) (Sum.inr (Sum.inr ())),
              ((g a).mulVec x) (Sum.inl ⟨2 * n - 1, by omega⟩) / d;
              ((g a).mulVec x) (Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩)),
              -((g a).mulVec x) (Sum.inr (Sum.inr ()))] * D) →
        (∃ D : Matrix (Fin 2) (Fin 2) k, D.det ≠ 0 ∧ c₂ = s ^ ord D.det ∧
          ∀ x : Fin (2 * n) ⊕ (Fin (2 * n) ⊕ Unit) → k,
            (∀ i, i ≠ Sum.inl ⟨2 * n - 1, by omega⟩ →
              i ≠ Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩) →
              i ≠ Sum.inr (Sum.inr ()) → x i = 0) →
            D * !![x (Sum.inr (Sum.inr ())),
              x (Sum.inl ⟨2 * n - 1, by omega⟩) / d;
              x (Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩)),
              -x (Sum.inr (Sum.inr ()))] =
            !![((g a).mulVec x) (Sum.inr (Sum.inr ())),
              ((g a).mulVec x) (Sum.inl ⟨2 * n - 1, by omega⟩) / d;
              ((g a).mulVec x) (Sum.inr (Sum.inl ⟨2 * n - 1, by omega⟩)),
              -((g a).mulVec x) (Sum.inr (Sum.inr ()))] * D) →
        c₁ = c₂) := by
  classical
  intro k G _ _ n q hn ord d hq hd norm g a s c₁ c₂ hs h₁ h₂
  obtain ⟨D,hD,rfl,hX⟩ := h₁
  obtain ⟨E,hE,rfl,hY⟩ := h₂
  let last : Fin (2*n) := ⟨2*n-1,by omega⟩
  let x : Fin (2*n) ⊕ (Fin (2*n) ⊕ Unit) → k := fun i => if i = Sum.inl last then d else 0
  have support (i) (hi : i ≠ Sum.inl last) (_ : i ≠ Sum.inr (Sum.inl last))
      (_ : i ≠ Sum.inr (Sum.inr ())) : x i = 0 := if_neg hi
  have dx := hX x support
  have ey := hY x support
  have zero : x (Sum.inr (Sum.inr ())) = 0 := by simp [x]
  have low : x (Sum.inr (Sum.inl last)) = 0 := by simp [x]
  have up : x (Sum.inl last) / d = 1 := by simp [x,hd]
  rw [zero,low,up,neg_zero] at dx ey
  obtain ⟨t,det⟩ := SpinValue.square_ratio D E _ hE dx ey
  have ht : t ≠ 0 := by intro h; apply hD; rw [det,h,zero_mul,mul_zero]
  have prod := SpinValue.prod_ord hq norm
  have sn : s ≠ 0 := by rcases hs with h|h <;> simp [h]
  have ss : s ^ (2:ℤ) = 1 := by rcases hs with h|h <;> simp [h]
  rw [det,prod _ _ hE (mul_ne_zero ht ht),prod _ _ ht ht,← two_mul,zpow_add₀ sn,
    zpow_mul,ss,one_zpow,mul_one]
