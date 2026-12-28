import Mathlib

noncomputable section
open Finset
open scoped Classical
namespace JumpMax

private theorem chooseCols {K : Type} [Field K] {t r : ℕ}
    (X : Matrix (Fin t) (Fin r) K) (hx : LinearIndependent K X.row) :
    ∃ J : Fin t ↪ Fin r, (X.submatrix id J).det ≠ 0 := by
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' K X.col
  let _ := Fintype.ofInjective a ha
  have hc : Fintype.card (Fin t) = Fintype.card ι := by
    rw [← hx.rank_matrix, Matrix.rank_eq_finrank_span_cols, ← hs]
    exact finrank_span_eq_card hi
  let e := Fintype.equivOfCardEq hc
  let J : Fin t ↪ Fin r := ⟨a ∘ e, ha.comp e.injective⟩
  refine ⟨J, isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.linearIndependent_col_iff_isUnit.mp ?_))⟩
  exact hi.comp e e.injective

theorem boundedD (p : ℕ) [Fact p.Prime] (h r : ℕ) (a : Fin h → Fin r → ℤ) :
    let v := fun i j => (a i j : ℚ_[p])
    let E := Fin r → ℚ_[p]
    let Z : Submodule ℤ_[p] E := Submodule.span ℤ_[p]
      (Set.range fun i : Fin r => (Pi.single i (1 : ℚ_[p]) : E))
    let _mul := fun (u : ℕ) (S : Submodule ℤ_[p] E) =>
      S.map ((u : ℤ_[p]) • (LinearMap.id : E →ₗ[ℤ_[p]] E))
    let Q := fun (S T : Submodule ℤ_[p] E) => ↥S ⧸ (T.comap S.subtype)
    let L := fun k : Fin h → ℕ =>
      Z ⊔ Submodule.span ℤ_[p] (Set.range fun i => ((p : ℚ_[p]) ^ k i)⁻¹ • v i)
    let _M := fun k => Nat.log p (Nat.card (Q (L k) Z))
    let integral := fun x : ℚ_[p] => ∃ u : ℤ_[p], (u : ℚ_[p]) = x
    let dot := fun x y : E => ∑ j, x j * y j
    let good := fun (k : Fin h → ℕ) (x : E) => x ∈ Z ∧
      ∀ i, integral (((p : ℚ_[p]) ^ k i)⁻¹ * dot (v i) x)
    let _dual := fun k => Submodule.span ℤ_[p] {x : E | good k x}
    let det := fun (t : ℕ) (I : Fin t ↪ Fin h) (J : Fin t ↪ Fin r) =>
      (Matrix.of fun x y => a (I x) (J y)).det
    let bounded := fun D : ℕ => ∀ t : ℕ, ∀ I : Fin t ↪ Fin h,
      LinearIndependent ℚ_[p] (v ∘ I) →
      ∃ J : Fin t ↪ Fin r, det t I J ≠ 0 ∧ padicValInt p (det t I J) ≤ D
    (∃ D, bounded D ∧ ∀ d, bounded d → D ≤ d) := by
  intro v E Z _mul Q L _M integral dot good _dual det bounded
  have hex : ∃ D, bounded D := by
    let bound (t : ℕ) := univ.sup fun I : Fin t ↪ Fin h =>
      univ.sup fun J : Fin t ↪ Fin r => padicValInt p (det t I J)
    refine ⟨(range (h+1)).sup bound, ?_⟩
    intro t I hi
    let X : Matrix (Fin t) (Fin r) ℚ_[p] := Matrix.of (v ∘ I)
    obtain ⟨J, hn⟩ := chooseCols X hi
    refine ⟨J, ?_, ?_⟩
    · intro hz
      apply hn
      have hz' : (det t I J : ℚ_[p]) = 0 := by rw [hz, Int.cast_zero]
      unfold det at hz'
      rw [Int.cast_det] at hz'
      exact hz'
    · have ht : t ≤ h := by simpa using Fintype.card_le_of_embedding I
      have hmem : t ∈ range (h+1) := mem_range.mpr (Nat.lt_succ_of_le ht)
      exact le_trans (le_trans (le_sup (f := fun J => padicValInt p (det t I J)) (mem_univ J))
        (le_sup (f := fun I => univ.sup fun J => padicValInt p (det t I J)) (mem_univ I)))
        (le_sup (f := bound) hmem)
  exact ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩

end JumpMax
