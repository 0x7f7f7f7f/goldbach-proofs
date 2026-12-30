import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.CharZero.Defs
import Mathlib.Data.Fintype.BigOperators

theorem Conjectures.LanglandsBridges.DanusNormalizationCompactSurvival : (by
  classical
  exact
    ∀ (k I V H : Type) [Field k] [CharZero k] [Fintype I] [Nonempty I]
      [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup H] [Module k H] [FiniteDimensional k H]
      (e m : I → ℕ) (a : V →ₗ[k] H) (r : I → H →ₗ[k] V),
      (∀ i, 0 < e i ∧ 0 < m i) →
      (∀ x, ∑ i, r i (a x) = ∑ i, ((e i * m i : ℕ) : k) • x) →
      ∃ t : k, t ≠ 0 ∧ (t • ∑ i, r i).comp a = LinearMap.id ∧
        Module.finrank k H = Module.finrank k V + Module.finrank k (LinearMap.ker (∑ i, r i))) := by
  classical
  intro k I V H _ _ _ _ _ _ _ _ _ _ e m a r hpos hsum
  let N : ℕ := ∑ i : I, e i * m i
  have hNpos : 0 < N := by
    obtain ⟨i0⟩ := ‹Nonempty I›
    have h1 : 0 < e i0 * m i0 := Nat.mul_pos (hpos i0).1 (hpos i0).2
    have h2 : e i0 * m i0 ≤ N :=
      Finset.single_le_sum (f := fun i : I => e i * m i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i0)
    omega
  have hNk : (N : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hNpos)
  let t : k := (N : k)⁻¹
  have ht : t ≠ 0 := inv_ne_zero hNk
  have hsum_apply : ∀ (s : Finset I) (y : H), (∑ i ∈ s, r i) y = ∑ i ∈ s, r i y := by
    intro s y
    induction s using Finset.induction with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, LinearMap.add_apply, ih]
  have hRa : ∀ x : V, (∑ i : I, r i) (a x) = (N : k) • x := by
    intro x
    rw [hsum_apply, hsum x, ← Finset.sum_smul]
    congr 1
    dsimp only [N]
    push_cast
    rfl
  have hcomp : (t • ∑ i : I, r i).comp a = LinearMap.id := by
    ext x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, hRa x, smul_smul,
      t, inv_mul_cancel₀ hNk, one_smul]
  have hsurj : Function.Surjective (⇑(∑ i : I, r i)) := by
    intro v
    refine ⟨a (t • v), ?_⟩
    rw [hRa, smul_smul, mul_inv_cancel₀ hNk, one_smul]
  have hrange : LinearMap.range (∑ i : I, r i) = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank := LinearMap.finrank_range_add_finrank_ker (∑ i : I, r i)
  rw [hrange, finrank_top] at hrank
  exact ⟨t, ht, hcomp, hrank.symm⟩
