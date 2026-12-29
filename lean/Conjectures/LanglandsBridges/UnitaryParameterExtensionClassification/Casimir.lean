import Conjectures.LanglandsBridges.UnitaryParameterExtensionClassification.Common

noncomputable section
open scoped Classical
namespace UPEC

open Module

section

variable {k E : Type} [Field k] [AddCommGroup E] [Module k E]

private theorem casimir_commute {ι : Type} [Fintype ι] (e d : ι → End k E)
    (G J : End k E) (hJG : J * G = 1) (hGJ : G * J = 1)
    (he : ∀ i, ∑ j, LinearMap.trace k E (G * e i * J * d j) • e j = G * e i * J)
    (hd : ∀ j, ∑ i, LinearMap.trace k E (J * d j * G * e i) • d i = J * d j * G) :
    (∑ i, e i * d i) * G = G * (∑ i, e i * d i) := by
  have h (i j) : LinearMap.trace k E (J * d j * G * e i) =
      LinearMap.trace k E (G * e i * J * d j) := by
    rw [mul_assoc (J * d j), mul_assoc (G * e i), LinearMap.trace_mul_comm]
  symm
  calc
    G * (∑ i, e i * d i) = ∑ i, (G * e i * J) * (G * d i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_assoc (G * e i), ← mul_assoc J, hJG, one_mul, mul_assoc]
    _ = ∑ i, ∑ j, LinearMap.trace k E (G * e i * J * d j) • (e j * (G * d i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      conv_lhs => rw [← he i, Finset.sum_mul]
      simp only [smul_mul_assoc]
    _ = ∑ j, e j * (G * (J * d j * G)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hd j]
      simp only [Finset.mul_sum, mul_smul_comm, h]
    _ = (∑ i, e i * d i) * G := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc G, ← mul_assoc G, hGJ, one_mul, mul_assoc]

private theorem trace_dual_expansion [FiniteDimensional k E] {ι : Type} [Fintype ι] [DecidableEq ι]
    (L : Submodule k (End k E)) (b : LinearMap.BilinForm k L) (hb : b.Nondegenerate)
    (htr : ∀ X Y : L, b X Y = LinearMap.trace k E (X.val * Y.val)) (e : Basis ι k L)
    (A : End k E) (hA : A ∈ L) :
    ∑ i, LinearMap.trace k E (A * (e i).val) • (b.dualBasis hb e i).val = A := by
  have h := congrArg L.subtype ((b.dualBasis hb e).sum_repr ⟨A, hA⟩)
  simpa only [LinearMap.BilinForm.dualBasis_repr_apply, htr, map_sum, map_smul,
    Submodule.subtype_apply] using h

end

/-- The trace-dual Casimir of a conjugation-stable space of endomorphisms
commutes with the action and has trace equal to the dimension of the space. -/
theorem exists_casimir {k H E : Type} [Field k] [CharZero k] [Group H]
    [AddCommGroup E] [Module k E] [FiniteDimensional k E]
    (σ : Representation k H E) (L : Submodule k (End k E)) (hL : L ≠ ⊥)
    (hc : ∀ g : H, ∀ A ∈ L, σ g * A * σ g⁻¹ ∈ L)
    (hn : ∀ A ∈ L, (∀ B ∈ L, LinearMap.trace k E (A * B) = 0) → A = 0) :
    ∃ T : End k E, (∀ g, T * σ g = σ g * T) ∧ LinearMap.trace k E T ≠ 0 ∧
      ∀ P : Submodule k E, (∀ A ∈ L, ∀ v, A v ∈ P) → ∀ v, T v ∈ P := by
  let b : LinearMap.BilinForm k L :=
    ((LinearMap.mul k (End k E)).compl₁₂ L.subtype L.subtype).compr₂ (LinearMap.trace k E)
  have htr (X Y : L) : b X Y = LinearMap.trace k E (X.val * Y.val) := rfl
  have hb : b.Nondegenerate := by
    apply LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft
    intro X hX
    exact Subtype.ext (hn X X.property fun Y hY => hX ⟨Y, hY⟩)
  have hs : b.IsSymm := ⟨fun X Y => LinearMap.trace_mul_comm k X.val Y.val⟩
  let e := finBasis k L
  let d := b.dualBasis hb e
  refine ⟨∑ i, (e i).val * (d i).val, ?_, ?_, ?_⟩
  · intro g
    have h₁ : σ g⁻¹ * σ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    have h₂ : σ g * σ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
    apply casimir_commute (fun i => (e i).val) (fun i => (d i).val) _ _ h₁ h₂
    · intro i
      have h := trace_dual_expansion L b hb htr d _ (hc g _ (e i).property)
      rw [show b.dualBasis hb d = e from b.dualBasis_dualBasis hb hs e] at h
      exact h
    · intro j
      have h := hc g⁻¹ _ (d j).property
      rw [inv_inv] at h
      exact trace_dual_expansion L b hb htr e _ h
  · have ht (i) : LinearMap.trace k E ((e i).val * (d i).val) = 1 := by
      rw [← htr]
      exact (b.apply_dualBasis_right hb hs e i i).trans (ite_eq_left rfl)
    have : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hL
    simpa only [map_sum, ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one] using (Nat.cast_ne_zero.mpr (finrank_pos (R := k) (M := L)).ne' :
        (finrank k L : k) ≠ 0)
  · intro P hP v
    rw [LinearMap.sum_apply]
    exact P.sum_mem fun i _ => hP _ (e i).property ((d i).val v)

end UPEC
