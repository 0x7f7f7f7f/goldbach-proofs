import Conjectures.CenterManuscripts.HqqFixedQuartic.Circuit

namespace HqqFixedReduction

open MvPolynomial

variable {A : Type} {m n : ℕ}

/-- Leave position zero free and number the old witnesses and the new wires together. -/
def number (e : (Fin m ⊕ A) ≃ Fin n) : Fin (m+1) ⊕ A → Fin (n+1) :=
  Sum.elim (Fin.cases 0 (fun i => (e (Sum.inl i)).succ)) (fun a => (e (Sum.inr a)).succ)

theorem eval_number (e : (Fin m ⊕ A) ≃ Fin n) (F : MvPolynomial (Fin (m+1) ⊕ A) ℤ)
    (q : ℚ) (u : Fin n → ℚ) :
    aeval (Fin.cons q u : Fin (n+1) → ℚ) (rename (number e) F) =
      aeval (Sum.elim (Fin.cons q (fun i => u (e (Sum.inl i))) : Fin (m+1) → ℚ)
        (fun a => u (e (Sum.inr a)))) F := by
  rw [aeval_rename]
  congr 2
  funext j
  cases j with
  | inl i => cases i using Fin.cases <;> simp [number]
  | inr a => simp [number]

theorem project (P : MvPolynomial (Fin (m+1)) ℤ) :
    ∃ k : ℕ, ∃ Q : MvPolynomial (Fin (k+1)) ℤ, Q.totalDegree ≤ 4 ∧
      ∀ q : ℚ, (∃ u : Fin k → ℚ, aeval (Fin.cons q u : Fin (k+1) → ℚ) Q = 0) ↔
        ∃ w : Fin m → ℚ, aeval (Fin.cons q w : Fin (m+1) → ℚ) P = 0 := by
  obtain ⟨A, hA, F, hdeg, hf⟩ := reduce P
  let _ := Fintype.ofFinite A
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin m ⊕ A)
  refine ⟨k, rename (number e) F, (totalDegree_rename_le _ _).trans hdeg, fun q => ?_⟩
  constructor
  · rintro ⟨u, hu⟩
    rw [eval_number] at hu
    exact ⟨fun i => u (e (Sum.inl i)), (hf _).mp ⟨fun a => u (e (Sum.inr a)), hu⟩⟩
  · rintro ⟨w, hw⟩
    obtain ⟨v, hv⟩ := (hf _).mpr hw
    refine ⟨Sum.elim w v ∘ e.symm, ?_⟩
    rw [eval_number]
    simpa only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr] using hv

end HqqFixedReduction
