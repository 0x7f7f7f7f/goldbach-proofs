import Mathlib

theorem Conjectures.LanglandsBridges.V2ClosedPointHeckeTrace : (by
  classical
  exact
    ∀ (k Z V H C : Type) [Field k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
      [AddCommGroup H] [Module k H] [AddCommGroup C] [Module k C]
      (d : ℕ) (F : ℕ → Module.End k H) (U : ℕ → Z → Module.End k V)
      (A : ℕ → Submodule k (Z → Module.Dual k (Module.End k V)))
      (Q : ∀ i, A i →ₗ[k] Module.Dual k H)
      (B : Submodule k (Z → k)) (P : B →ₗ[k] Module.Dual k C)
      (cr : C →ₗ[k] H) (an : H →ₗ[k] C) (a₀ : B) (δ : Module.End k V),
      let R := fun i => Nat.rec (motive := fun _ => Module.End k H) (1 : Module.End k H) (fun j a => F j * a) i
      let D := fun z i => Nat.rec (motive := fun _ => Module.End k V) (1 : Module.End k V) (fun j a => U j z * a) i
      (∀ i, i < d → ∀ b : A (i+1), ∃ a : A i,
        (∀ z M, a.val z M = b.val z (U i z * M)) ∧ ∀ h, Q (i+1) b (F i h) = Q i a h) →
      (∀ a : A 0, ∃ b : B, (∀ z, b.val z = a.val z 1) ∧ ∀ h, Q 0 a (cr h) = P b h) →
      (∃ a : A d, (∀ z M, a.val z M = a₀.val z * LinearMap.trace k V M) ∧
        ∀ h, P a₀ (an h) = Q d a h) →
      (∀ z, a₀.val z ≠ 0 → ∃ u : V ≃ₗ[k] V, ∀ v, D z d (u v) = u (δ v)) →
      ∀ h, P a₀ (an (R d (cr h))) = LinearMap.trace k V δ * P a₀ h) := by
  classical
  intro k Z V H C _ _ _ _ _ _ _ _ d F U A Q B P cr an a₀ δ R D step base last simi
  have transfer : ∀ i, i ≤ d → ∀ a : A i, ∃ b : B,
      (∀ z, b.val z = a.val z (D z i)) ∧ ∀ h, Q i a (R i (cr h)) = P b h := by
    intro i
    induction i with
    | zero =>
      intro _ a
      exact base a
    | succ i ih =>
      intro hi a
      obtain ⟨c, hc, hc'⟩ := step i hi a
      obtain ⟨b, hb, hb'⟩ := ih (Nat.le_of_succ_le hi) c
      refine ⟨b, fun z => (hb z).trans (hc z (D z i)), fun h => ?_⟩
      exact (hc' (R i (cr h))).trans (hb' h)
  obtain ⟨a, ha, ha'⟩ := last
  obtain ⟨b, hb, hb'⟩ := transfer d le_rfl a
  have he : b = LinearMap.trace k V δ • a₀ := by
    apply Subtype.ext
    funext z
    change b.val z = LinearMap.trace k V δ * a₀.val z
    rw [hb, ha, mul_comm]
    by_cases hz : a₀.val z = 0
    · simp [hz]
    obtain ⟨u, hu⟩ := simi z hz
    have heq : D z d = u.conj δ := by
      apply LinearMap.ext
      intro v
      obtain ⟨x, rfl⟩ := u.surjective v
      rw [LinearEquiv.conj_apply_apply, u.symm_apply_apply, hu]
    rw [heq, LinearMap.trace_conj']
  intro h
  rw [ha', hb', he, map_smul]
  rfl
