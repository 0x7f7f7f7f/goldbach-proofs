import Mathlib

open Polynomial

theorem Conjectures.LanglandsBridges.IsolatedJacobianPerturbation : (
by
  classical
  exact
    ∀ (k R : Type*) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
      (d : ℕ) (r v : Fin d → R) (D : Fin d → Derivation k R R),
      let I : Ideal R := Ideal.span (Set.range r)
      IsLocalRing R → 0 < d → I ≠ ⊤ → (∀ j, v j ∈ I.radical) →
      (∀ i j, D i (v j) = if i = j then 1 else 0) →
      ∀ b : ℕ, ∃ N : ℕ, b < N ∧ (N : R) ≠ 0 ∧ (∀ j, v j ^ N ∈ I ^ 2) ∧
        ∃ bad : Finset k, bad.card ≤ d ∧
          ∀ c : k,
            let s : Fin d → R := fun j => r j + algebraMap k R c * v j ^ N
            Ideal.span (Set.range s) = I ∧
              (c ∈ bad ↔ (Matrix.of (fun i j : Fin d => D i (s j))).det = 0)
) := by
  classical
  intro k R _ _ _ _ d r v D I localR hd hI hv hD b
  have hr (j) : ∃ n : ℕ, v j ^ n ∈ I^2 := by
    have : v j ∈ (I^2).radical := by rw [Ideal.radical_pow _ (by decide)]; exact hv j
    exact this
  choose m hm using hr
  let M := b + Finset.univ.sup m + 1
  have hh : ∃ N, M ≤ N ∧ (N:R) ≠ 0 := by
    by_cases h : (M:R) = 0
    · exact ⟨M+1,Nat.le_succ _,by simp [h]⟩
    exact ⟨M,le_rfl,h⟩
  obtain ⟨N,hN,hN'⟩ := hh
  have hn : b < N := by unfold M at hN; omega
  have hp (j) : v j ^ N ∈ I^2 := by
    have hl := Finset.le_sup (f:=m) (Finset.mem_univ j)
    have hle : m j ≤ N := by unfold M at hN; omega
    exact (I^2 : Ideal R).mem_of_dvd (pow_dvd_pow _ hle) (hm j)
  let A : Matrix (Fin d) (Fin d) R := Matrix.diagonal fun j => (N:R)*v j^(N-1)
  let B := Matrix.of (fun i j : Fin d => D i (r j))
  have hv0 (j) : v j ≠ 0 := by
    intro h
    have := hD j j
    simp [h] at this
  have hA : A.det ≠ 0 := by
    unfold A
    rw [Matrix.det_diagonal]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => mul_ne_zero hN' (pow_ne_zero _ (hv0 j))
  let P : R[X] := Matrix.det ((X : R[X]) • A.map C + B.map C)
  have hP : P ≠ 0 := by
    intro h
    apply hA
    rw [← coeff_det_X_add_C_card A B]
    change P.coeff _ = _
    simp [h]
  let E := algebraMap k R
  have he : Function.Injective E := E.injective
  let bad := P.roots.toFinset.preimage E he.injOn
  refine ⟨N,hn,hN',hp,bad,?_,?_⟩
  · apply le_trans (b := P.roots.toFinset.card)
    · apply Finset.card_le_card_of_injOn E _ he.injOn
      intro x hx
      exact Finset.mem_preimage.mp hx
    apply le_trans (Multiset.toFinset_card_le _)
    apply le_trans (card_roots' P)
    simpa using natDegree_det_X_add_C_le A B
  intro c s
  constructor
  · apply le_antisymm
    · apply Ideal.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact I.add_mem (Ideal.subset_span (Set.mem_range_self j))
        (I.mul_mem_left _ (Ideal.pow_le_self (by decide : (2:ℕ) ≠ 0) (hp j)))
    have hj : I ≤ Ring.jacobson R := by
      rw [← Ideal.jacobson_bot]
      rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
      exact IsLocalRing.le_maximalIdeal hI
    apply Submodule.le_of_le_smul_of_le_jacobson (Submodule.fg_span (Set.finite_range r)) hj
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    apply Submodule.mem_sup.mpr
    refine ⟨s j, Ideal.subset_span (Set.mem_range_self j),-(E c * v j^N),?_,?_⟩
    · change _ ∈ I * I
      rw [← sq]
      exact (I^2 : Ideal R).neg_mem ((I^2 : Ideal R).mul_mem_left _ (hp j))
    · simp [s,E]
  · have eq : P.eval (E c) = (Matrix.of (fun i j : Fin d => D i (s j))).det := by
      change (evalRingHom (E c)) (Matrix.det _) = _
      rw [RingHom.map_det]
      congr 1
      ext i j
      change eval (E c) (X * C (A i j) + C (B i j)) = D i (s j)
      simp only [eval_add,eval_mul,eval_X,eval_C,s,map_add,Derivation.leibniz,
        Derivation.leibniz_pow,Derivation.map_algebraMap,smul_eq_mul,hD,
        nsmul_eq_mul,A,B,Matrix.of_apply,E]
      by_cases h : i = j
      · subst j; simp; ring
      · simp [h]
    simp [bad,Finset.mem_preimage,Polynomial.mem_roots hP,IsRoot,eq,E]

