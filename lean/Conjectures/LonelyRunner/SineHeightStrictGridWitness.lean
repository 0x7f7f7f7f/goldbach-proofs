import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Phase
import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Concentration
import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Angle
import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Average
import Conjectures.LonelyRunner.SineHeightStrictGridWitness.Window

theorem Conjectures.LonelyRunner.SineHeightStrictGridWitness : (by
  classical
  let ρ : ℝ → ℝ := fun x => min (Int.fract x) (1 - Int.fract x)
  let PrimIntLRC : ℕ → Prop := fun M =>
    ∀ w : Fin (M - 1) → ℕ, StrictMono w → (∀ k : Fin (M - 1), 0 < w k) →
      Finset.univ.gcd w = 1 →
      ∃ t : ℝ, 0 < t ∧ ∀ k : Fin (M - 1), 1 / (M : ℝ) ≤ ρ ((w k : ℝ) * t)
  exact
    ∀ n : ℕ, 2 ≤ n →
    let N : ℕ := n + 1
    let δ : ℝ := 1 / ((n : ℝ) * (N : ℝ))
    let B : ℕ := ⌊Real.pi * Real.sqrt (n : ℝ) / (2 * Real.sin (Real.pi * δ))⌋₊
    (∀ M : ℕ, 2 ≤ M → M ≤ n → PrimIntLRC M) →
    ∀ v : Fin n → ℕ, StrictMono v → (∀ i : Fin n, 0 < v i) →
      Finset.univ.gcd v = 1 →
      let Q : ℕ := 1 + B * ∑ i : Fin n, v i
      let V : Submodule ℚ (Fin n → ℚ) :=
        Submodule.span ℚ {y : Fin n → ℚ | ∃ a : Fin n → ℤ,
          (∀ i : Fin n, (a i).natAbs ≤ B) ∧
          (∑ i : Fin n, a i * (v i : ℤ)) = 0 ∧
          ∀ i : Fin n, y i = (a i : ℚ)}
      Module.finrank ℚ V < n - 1 →
      ∃ j : ℕ, 0 < j ∧ j < Q ∧ ∀ i : Fin n,
        1 / (N : ℝ) < ρ ((v i : ℝ) * ((j : ℝ) / (Q : ℝ)))) := by
  classical
  intro ρ PrimIntLRC n hn N δ B base v _ hv _ Q V hV
  have eqV : V = FiniteSpeed.space v B := by simp only [V, FiniteSpeed.space, FiniteSpeed.rel, and_assoc]
  rw [eqV] at hV
  obtain ⟨x, hx, hsep⟩ := SGrid.phase_aux (H := B) hn base v hv hV
  obtain ⟨hB, hc, lift⟩ := SGrid.angle hn (δ := δ) rfl (B := B) rfl
  obtain ⟨f, r, hr, hf, hs, ht⟩ := SGrid.window hB
  have av := SGrid.average v x hx Q rfl
  obtain ⟨j, hj, hj'⟩ := SGrid.concentrate v x Q (by unfold Q; omega) av _ _ hc f r hr hf hs ht
  have hit : ∀ i, 1 / (N : ℝ) < FiniteSpeed.gap ((v i : ℝ) * ((j : ℝ) / (Q : ℝ))) :=
    fun i => lift _ _ (hsep i) (hj' i)
  refine ⟨j, ?_, Finset.mem_range.mp hj, hit⟩
  by_contra! h
  have z : j = 0 := by omega
  have bad := hit ⟨0, by omega⟩
  rw [z] at bad
  have hn' : 0 < N := by unfold N; omega
  have hp : 0 < 1 / (N : ℝ) := by positivity
  simp [FiniteSpeed.gap] at bad
  linarith
