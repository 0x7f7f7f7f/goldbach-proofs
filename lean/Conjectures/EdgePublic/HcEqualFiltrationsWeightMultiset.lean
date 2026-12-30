import Mathlib
open Finset

theorem Conjectures.EdgePublic.HcEqualFiltrationsWeightMultiset : (∀ (F : Type*) [NontriviallyNormedField F] (n : ℕ)
    (A B : (Matrix (Fin n) (Fin n) F)ˣ) (w z : Fin n → ℤ),
    (∀ k : ℤ,
      Module.finrank F
        (Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧
          y = fun j => (A : Matrix (Fin n) (Fin n) F) j i}) =
      (Finset.univ.filter (fun i => k ≤ w i)).card) ∧
    ((∀ k : ℤ,
        Submodule.span F {y : Fin n → F | ∃ i, k ≤ w i ∧
            y = fun j => (A : Matrix (Fin n) (Fin n) F) j i} =
        Submodule.span F {y : Fin n → F | ∃ i, k ≤ z i ∧
            y = fun j => (B : Matrix (Fin n) (Fin n) F) j i}) →
      (∀ k : ℤ,
        (Finset.univ.filter (fun i => k ≤ w i)).card =
        (Finset.univ.filter (fun i => k ≤ z i)).card) ∧
      Multiset.map w Finset.univ.val = Multiset.map z Finset.univ.val)) := by
  intro F _ n A B w z
  have dim (C : (Matrix (Fin n) (Fin n) F)ˣ) (v : Fin n → ℤ) (k : ℤ) :
      Module.finrank F (Submodule.span F {y : Fin n → F | ∃ i, k ≤ v i ∧
          y = fun j => (C : Matrix (Fin n) (Fin n) F) j i}) =
      (univ.filter (fun i => k ≤ v i)).card := by
    let s := univ.filter (fun i => k ≤ v i)
    have h := (Matrix.linearIndependent_cols_of_isUnit C.isUnit).comp (fun x : s => x.val) Subtype.val_injective
    have e : {y : Fin n → F | ∃ i, k ≤ v i ∧ y = fun j => (C : Matrix (Fin n) (Fin n) F) j i} =
        Set.range ((C : Matrix (Fin n) (Fin n) F).col ∘ fun x : s => x.val) := by
      ext x
      exact ⟨fun ⟨i,hi,hx⟩ => ⟨⟨i,by simpa [s]⟩,hx.symm⟩, fun ⟨i,hi⟩ => ⟨i.val,(mem_filter.mp i.property).2,hi.symm⟩⟩
    rw [e,finrank_span_eq_card h,Fintype.card_coe]
  refine ⟨dim A w, fun he => ?_⟩
  have eq (k : ℤ) : (univ.filter (fun i => k ≤ w i)).card =
      (univ.filter (fun i => k ≤ z i)).card := by rw [← dim A w, ← dim B z,he]
  refine ⟨eq,Multiset.ext.mpr fun k => ?_⟩
  rw [Multiset.count_map,Multiset.count_map]
  have count (v : Fin n → ℤ) :
      (univ.filter (fun i => k = v i)).card + (univ.filter (fun i => k + 1 ≤ v i)).card =
      (univ.filter (fun i => k ≤ v i)).card := by
    convert card_filter_add_card_filter_not (s:=univ.filter (fun i => k ≤ v i)) (fun i => k = v i) using 2 <;> congr 1 <;> ext i <;> simp <;> omega
  change (univ.filter (fun i => k = w i)).card = (univ.filter (fun i => k = z i)).card
  exact Nat.add_right_cancel ((count w).trans ((eq k).trans ((count z).symm.trans (by rw [eq (k+1)]))))
