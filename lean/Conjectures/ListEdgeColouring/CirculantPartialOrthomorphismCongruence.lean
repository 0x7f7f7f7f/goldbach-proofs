import Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence.Solve

theorem Conjectures.ListEdgeColouring.CirculantPartialOrthomorphismCongruence : (by
  classical
  exact ∀ (p : ℕ) (hp : Nat.Prime p), Odd p →
    let domIdx (i : Fin (p - 2)) : Fin p := ⟨i.val + 2, by have := i.isLt; omega⟩
    let codIdx (b : ℕ) (hb : b < p) (j : Fin (p - 2)) : Fin p :=
      if h : j.val + 1 < b then ⟨j.val + 1, by omega⟩ else ⟨j.val + 2, by have := j.isLt; omega⟩
    let W (b : ℕ) (hb : b < p) : ℤ :=
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p - 2)))).filter
          (fun σ => Function.Injective (fun i : Fin (p - 2) =>
            ((codIdx b hb (σ i)).val : ZMod p) - ((domIdx i).val : ZMod p))),
        (Equiv.Perm.sign σ : ℤ)
    let Ω : ℤ :=
      ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin (p - 2)))).filter
          (fun σ => Function.Injective (fun i : Fin (p - 2) =>
            ((domIdx (σ i)).val : ZMod p) - ((domIdx i).val : ZMod p))),
        (Equiv.Perm.sign σ : ℤ)
    (∀ b : ℕ, 2 ≤ b → (hb : b ≤ p - 2) → W b (by have := hp.two_le; omega) = 0) ∧
    W (p - 1) (by have := hp.pos; omega) = Ω ∧
    (-2 * Ω) ≡ (1 : ℤ) [ZMOD (p : ℤ)]) := by
  classical
  intro p hp ho domIdx codIdx W Ω
  let : Fact p.Prime := ⟨hp⟩
  have hw (b : ℕ) (h : b < p) : W b h = OrthoP.lifts p (OrthoP.cod b) := by
    have hcod (j : Fin (p-2)) :
        ((codIdx b h j).val : ZMod p) = OrthoP.cod b j := by
      dsimp [codIdx, OrthoP.cod]
      split <;> rfl
    dsimp [W, OrthoP.lifts]
    simp_rw [hcod]
    rfl
  obtain ⟨w, e, z⟩ := OrthoP.solve ho
  have hp2 := hp.two_le
  exact ⟨fun b hb h => (hw b (by omega)).trans (w b hb h),
    (hw (p-1) (by omega)).trans e, z⟩
