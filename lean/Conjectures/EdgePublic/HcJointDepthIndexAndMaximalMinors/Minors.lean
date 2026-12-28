import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace JumpMax

private theorem minor_reorder {p r : ℕ} [Fact p.Prime] {ι : Type}
    [Fintype ι] [DecidableEq ι] (M : Matrix (Fin r) (Fin r) ℚ_[p])
    (a b : ι ≃ Fin r) : ‖(M.submatrix a b).det‖ = ‖M.det‖ := by
  let σ := a.symm.trans b
  have he : M.submatrix a b = (M.submatrix id σ).submatrix a a := by
    ext i j
    simp [σ]
  rw [he, Matrix.det_submatrix_equiv_self, Matrix.det_permute', norm_mul]
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with e | e <;> simp [e]

private theorem minor_block {p r t : ℕ} [Fact p.Prime] {κ : Type}
    [Fintype κ] [DecidableEq κ] (M : Matrix (Fin r) (Fin r) ℚ_[p])
    (a b : Fin t ⊕ κ ≃ Fin r) (V : Fin t → Fin r → ℚ_[p])
    (ha : ∀ i, M (a (.inl i)) = V i)
    (hb : ∀ i, M (a (.inr i)) = Pi.single (b (.inr i)) 1) :
    ‖M.det‖ = ‖(Matrix.of fun i j => V i (b (.inl j))).det‖ := by
  have he : M.submatrix a b = Matrix.fromBlocks
      (Matrix.of fun i j => V i (b (.inl j))) (Matrix.of fun i j => V i (b (.inr j)))
      0 (1 : Matrix κ κ ℚ_[p]) := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [ha, hb, Pi.single_apply, Matrix.one_apply, eq_comm]
  rw [← minor_reorder M a b, he, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one]

private def minor_extend {ι : Type} {r : ℕ} (J : ι ↪ Fin r) :
    ι ⊕ {x // x ∉ Set.range J} ≃ Fin r :=
  (Equiv.sumCongr (Equiv.ofInjective J J.injective) (Equiv.refl _)).trans
    (Equiv.sumCompl (fun x => x ∈ Set.range J))

private theorem minor_extend_left {ι : Type} {r : ℕ} (J : ι ↪ Fin r) (i : ι) :
    minor_extend J (.inl i) = J i := by
  simp [minor_extend]

private theorem minor_right {r h : ℕ} (f : Fin r → Fin h ⊕ Fin r)
    (hf : Function.Injective f) :
    ∃ (t : ℕ) (I : Fin t ↪ Fin h) (κ : Type) (_ : Fintype κ)
      (a b : Fin t ⊕ κ ≃ Fin r),
      (∀ i, f (a (.inl i)) = .inl (I i)) ∧
      (∀ i, f (a (.inr i)) = .inr (b (.inr i))) := by
  let P := fun x => ∃ i, f x = Sum.inl i
  let α := {x // P x}
  let κ := {x // ¬ P x}
  let t := Fintype.card α
  let e : Fin t ≃ α := (Fintype.equivFin α).symm
  let a : Fin t ⊕ κ ≃ Fin r :=
    (Equiv.sumCongr e (Equiv.refl κ)).trans (Equiv.sumCompl P)
  have hl : ∀ i, ∃ j, f (a (.inl i)) = .inl j := fun i => (e i).property
  have hr : ∀ i, ∃ j, f (a (.inr i)) = .inr j := by
    intro i
    change ∃ j, f i.val = .inr j
    cases he : f i.val with
    | inl j => exact (i.property ⟨j, he⟩).elim
    | inr j => exact ⟨_, rfl⟩
  choose l hL using hl
  choose k hK using hr
  let I : Fin t ↪ Fin h := ⟨l, fun i j hij =>
    Sum.inl.inj (a.injective (hf (by rw [hL, hL, hij])))⟩
  let K : κ ↪ Fin r := ⟨k, fun i j hij =>
    Sum.inr.inj (a.injective (hf (by rw [hK, hK, hij])))⟩
  let β := {x // x ∉ Set.range K}
  have hc : Fintype.card β = t := by
    have h₁ := Fintype.card_congr a
    have h₂ := Fintype.card_congr (minor_extend K)
    rw [Fintype.card_sum, Fintype.card_fin] at h₁
    change Fintype.card (κ ⊕ β) = _ at h₂
    rw [Fintype.card_sum] at h₂
    omega
  let j : Fin t ≃ β := (Fintype.equivFinOfCardEq hc).symm
  let b : Fin t ⊕ κ ≃ Fin r := ((Equiv.sumCongr j (Equiv.refl κ)).trans
    (Equiv.sumComm β κ)).trans (minor_extend K)
  refine ⟨t, I, κ, inferInstance, a, b, hL, ?_⟩
  intro i
  change f (a (.inr i)) = .inr (minor_extend K (.inl i))
  rw [minor_extend_left]
  exact hK i

theorem minors (p r h : ℕ) [Fact p.Prime] (B : Fin h → Fin r → ℚ_[p]) :
    let w : Fin h ⊕ Fin r → Fin r → ℚ_[p] := Sum.elim B (fun i => Pi.single i 1)
    let mat := fun f : Fin r → Fin h ⊕ Fin r => Matrix.of (w ∘ f)
    (∀ (t : ℕ) (I : Fin t ↪ Fin h) (J : Fin t ↪ Fin r), ∃ f,
      ‖(mat f).det‖ = ‖(Matrix.of fun i j => B (I i) (J j)).det‖) ∧
    ∀ f, (mat f).det ≠ 0 → ∃ (t : ℕ) (I : Fin t ↪ Fin h) (J : Fin t ↪ Fin r),
      ‖(mat f).det‖ = ‖(Matrix.of fun i j => B (I i) (J j)).det‖ := by
  intro w mat
  constructor
  · intro t I J
    let b := minor_extend J
    let g : Fin t ⊕ {x // x ∉ Set.range J} → Fin h ⊕ Fin r :=
      Sum.elim (fun i => .inl (I i)) (fun i => .inr (b (.inr i)))
    let f := g ∘ b.symm
    refine ⟨f, ?_⟩
    have hL : ∀ i, mat f (b (.inl i)) = B (I i) := by
      intro i
      change w (g (b.symm (b (.inl i)))) = _
      rw [b.symm_apply_apply]
      rfl
    have hR : ∀ i, mat f (b (.inr i)) = Pi.single (b (.inr i)) 1 := by
      intro i
      change w (g (b.symm (b (.inr i)))) = _
      rw [b.symm_apply_apply]
      rfl
    simpa only [b, minor_extend_left, Function.comp_apply] using minor_block (mat f) b b (B ∘ I) hL hR
  · intro f hd
    have hf : Function.Injective f := by
      intro i j hij
      by_contra hne
      apply hd
      apply Matrix.det_zero_of_row_eq hne
      exact congrArg w hij
    obtain ⟨t, I, κ, inst, a, b, hl, hr⟩ := minor_right f hf
    let J : Fin t ↪ Fin r := ⟨fun j => b (.inl j),
      fun _ _ e => Sum.inl.inj (b.injective e)⟩
    refine ⟨t, I, J, minor_block (mat f) a b (B ∘ I) ?_ ?_⟩
    · intro i
      change w (f (a (.inl i))) = _
      rw [hl]
      rfl
    · intro i
      change w (f (a (.inr i))) = _
      rw [hr]
      rfl

end JumpMax
