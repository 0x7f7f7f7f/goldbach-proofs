import Mathlib

theorem Conjectures.LanglandsBridges.DanusCentralGluingMultiplicity : (by
  classical
  exact
    ∀ (Z E V B : Type) [AddCommGroup Z] [Fintype Z] [Fintype E] [Fintype V] [Fintype B]
      (δ : (V → Z) →+ (E → Z)) (ℓ : B → (E → Z) ⧸ δ.range),
      (∀ x : E → Z, ∃ p : Equiv.Perm B, ∀ b, ℓ (p b) = ℓ b + QuotientAddGroup.mk x) →
      ∀ c, Fintype.card {b // ℓ b = c} * (Fintype.card Z ^ Fintype.card E) *
        Fintype.card δ.ker = Fintype.card B * (Fintype.card Z ^ Fintype.card V)) := by
  classical
  intro Z E V B instZ instFZ instFE instFV instFB δ ℓ htrans c
  have hfiber : ∀ y : (E → Z) ⧸ δ.range,
      Fintype.card {b // ℓ b = y} = Fintype.card {b // ℓ b = c} := by
    intro y
    obtain ⟨x, hx⟩ := QuotientAddGroup.mk'_surjective δ.range (y - c)
    have hx' : QuotientAddGroup.mk x = y - c := hx
    obtain ⟨p, hp⟩ := htrans x
    apply Fintype.card_congr
    apply Equiv.symm
    refine Equiv.subtypeEquiv p (fun b => ?_)
    constructor
    · intro hb
      rw [hp b, hb, hx']
      abel
    · intro hb
      have hh := hp b
      rw [hx', hb] at hh
      calc ℓ b = (ℓ b + (y - c)) - (y - c) := by abel
        _ = y - (y - c) := by rw [← hh]
        _ = c := by abel
  have hB : Fintype.card B =
      Fintype.card ((E → Z) ⧸ δ.range) * Fintype.card {b // ℓ b = c} := by
    calc Fintype.card B =
          Fintype.card (Σ y : (E → Z) ⧸ δ.range, {b // ℓ b = y}) :=
          Fintype.card_congr (Equiv.sigmaFiberEquiv ℓ).symm
      _ = ∑ y : (E → Z) ⧸ δ.range, Fintype.card {b // ℓ b = y} :=
          Fintype.card_sigma
      _ = ∑ _y : (E → Z) ⧸ δ.range, Fintype.card {b // ℓ b = c} :=
          Finset.sum_congr rfl (fun y _ => hfiber y)
      _ = Fintype.card ((E → Z) ⧸ δ.range) * Fintype.card {b // ℓ b = c} := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          simp
  have hQ : Fintype.card (E → Z) =
      Fintype.card ((E → Z) ⧸ δ.range) * Fintype.card δ.range := by
    have hh := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup δ.range
    simpa [Nat.card_eq_fintype_card] using hh
  have hV : Fintype.card (V → Z) =
      Fintype.card ((V → Z) ⧸ δ.ker) * Fintype.card δ.ker := by
    have hh := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup δ.ker
    simpa [Nat.card_eq_fintype_card] using hh
  have hker : Fintype.card ((V → Z) ⧸ δ.ker) = Fintype.card δ.range :=
    Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange δ).toEquiv
  have hEcard : Fintype.card (E → Z) =
      Fintype.card Z ^ Fintype.card E := Fintype.card_fun
  have hVcard : Fintype.card (V → Z) =
      Fintype.card Z ^ Fintype.card V := Fintype.card_fun
  rw [hB, ← hEcard, ← hVcard, hQ, hV, hker]
  ring
