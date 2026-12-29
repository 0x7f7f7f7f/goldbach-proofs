import Mathlib

open MvPolynomial in
theorem hsCount {l b : ℕ} (u : Fin l →₀ ℕ) (hu : (∑ i, u i) = b) :
    (hsymm (Fin l) ℤ b).coeff u = 1 := by
  classical
  have hp (s : Multiset (Fin l)) :
      (s.map (X : Fin l → MvPolynomial (Fin l) ℤ)).prod = monomial s.toFinsupp (1 : ℤ) := by
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, ih, ← Multiset.singleton_add,
        Multiset.toFinsupp_add, Multiset.toFinsupp_singleton, X, monomial_mul_monomial, one_mul]
  let q : Sym (Fin l) b := ⟨u.toMultiset, by
    rw [Finsupp.card_toMultiset, Finsupp.sum_fintype _ _ (by intros; rfl)]
    exact hu⟩
  rw [hsymm, coeff_sum, Finset.sum_eq_single q]
  · rw [hp, coeff_monomial]
    exact if_pos u.toMultiset_toFinsupp
  · intro a _ hn
    rw [hp, coeff_monomial]
    exact if_neg (fun h => hn (Subtype.ext (Multiset.toFinsupp_eq_iff.mp h)))
  · simp

open MvPolynomial in
theorem hsAlt {l b : ℕ} (α β : Fin l → ℕ) (hb : (∑ i, β i) = (∑ i, α i) + b) :
    (((Matrix.of (fun i j : Fin l => (X i : MvPolynomial (Fin l) ℤ) ^ α j)).det) *
      hsymm (Fin l) ℤ b).coeff (Finsupp.equivFunOnFinite.symm β) =
    (Matrix.of (fun i j : Fin l => if α j ≤ β i then (1 : ℤ) else 0)).det := by
  classical
  rw [← Matrix.det_transpose, Matrix.det_apply, Finset.sum_mul, coeff_sum]
  rw [← Matrix.det_transpose, Matrix.det_apply]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [Matrix.transpose_apply, Matrix.of_apply, smul_mul_assoc, coeff_smul]
  congr 1
  let a := Finsupp.equivFunOnFinite.symm (fun i => α (σ i))
  let c := Finsupp.equivFunOnFinite.symm β
  have hp : (∏ i, (X i : MvPolynomial (Fin l) ℤ) ^ α (σ i)) = monomial a (1 : ℤ) := by
    rw [prod_X_pow (fun i => α (σ i)) Finset.univ]
    have hh : Finsupp.indicator Finset.univ (fun i _ => α (σ i)) = a := by
      ext i
      simp [Finsupp.indicator, a]
    rw [hh]
  rw [hp, coeff_monomial_mul', Fintype.prod_ite_zero, Finset.prod_const_one]
  by_cases h : ∀ i, α (σ i) ≤ β i
  · have hac : a ≤ c := fun i => h i
    rw [if_pos hac, if_pos h, one_mul]
    apply hsCount
    have hab : (∑ i, a i) = ∑ i, α i := Equiv.sum_comp σ α
    have hn : (∑ i, (c - a) i) + ∑ i, a i = ∑ i, β i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => Nat.sub_add_cancel (hac i)
    change (∑ i, (c - a) i) = b
    omega
  · have hac : ¬ a ≤ c := fun h' => h (fun i => h' i)
    rw [if_neg hac, if_neg h]

theorem Conjectures.LanglandsBridges.HorizontalStripCoefficient : (by
  classical
  exact
    ∀ (l b : ℕ) (α β : Fin l → ℕ),
      let alternant := fun γ : Fin l → ℕ =>
        (Matrix.of (fun i j : Fin l => (MvPolynomial.X i : MvPolynomial (Fin l) ℤ) ^ γ j)).det
      StrictAnti α → StrictAnti β →
      (∑ i, β i) = (∑ i, α i) + b →
      let A : Matrix (Fin l) (Fin l) ℤ :=
        Matrix.of (fun i j => if α j ≤ β i then 1 else 0)
      (alternant α * MvPolynomial.hsymm (Fin l) ℤ b).coeff
        (Finsupp.equivFunOnFinite.symm β) = A.det ∧
      A.det = (if (∀ i, α i ≤ β i) ∧ (∀ i j, i < j → β j < α i) then 1 else 0)) := by
  classical
  intro l b α β alt ha hb hs A
  refine ⟨hsAlt α β hs, ?_⟩
  split
  · next h =>
      have hu : A.IsUpperTriangular := by
        intro i j hj
        exact if_neg (not_le.mpr (h.2 j i hj))
      rw [Matrix.det_of_isUpperTriangular hu]
      exact Finset.prod_eq_one (fun i _ => if_pos (h.1 i))
  · next h =>
      by_contra hne
      have hw (j : Fin l) : ∃ i, α j ≤ β i ∧ ∀ k, k < j → β i < α k := by
        by_contra hn
        by_cases h0 : j.val = 0
        · apply hne
          apply Matrix.det_eq_zero_of_column_eq_zero j
          intro i
          exact if_neg (fun hij => hn ⟨i, hij, fun k hk => by omega⟩)
        · let p : Fin l := ⟨j.val - 1, by omega⟩
          have hj : p < j := by change j.val - 1 < j.val; omega
          apply hne
          apply Matrix.det_zero_of_column_eq hj.ne
          intro i
          have hiff : α p ≤ β i ↔ α j ≤ β i := by
            refine ⟨fun hi => (ha hj).le.trans hi, fun hi => ?_⟩
            by_contra hl
            apply hn
            refine ⟨i, hi, fun k hk => lt_of_lt_of_le (lt_of_not_ge hl) (ha.antitone ?_)⟩
            change j.val - 1 ≥ k.val
            omega
          simp [A, hiff]
      choose f hf hg using hw
      have hmono : StrictMono f := by
        intro i j hij
        by_contra! hji
        exact (hg j i hij).not_ge ((hf i).trans (hb.antitone hji))
      rw [hmono.eq_id] at hf hg
      exact h ⟨hf, fun i j hij => hg j i hij⟩