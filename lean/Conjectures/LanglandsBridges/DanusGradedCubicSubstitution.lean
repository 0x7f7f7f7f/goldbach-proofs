import Mathlib

theorem Conjectures.LanglandsBridges.DanusGradedCubicSubstitution : (by
  classical
  exact
    ∀ (R : Type) [CommRing R] (n : ℕ) (a : Fin n → Rˣ)
      (p : Fin n → MvPolynomial (Fin n) R),
      (∀ i j, j ∈ (p i).vars → j < i) →
      let t := fun (x : Fin n → R) i => (a i : R) * x i + MvPolynomial.eval x (p i)
      ∃ q : Fin n → MvPolynomial (Fin n) R, (∀ i j, j ∈ (q i).vars → j < i) ∧
        let s := fun (y : Fin n → R) i => ((a i)⁻¹ : Rˣ).val * y i + MvPolynomial.eval y (q i)
        Function.LeftInverse s t ∧ Function.RightInverse s t) := by
  classical
  intro R _ n a p hp t
  rcases subsingleton_or_nontrivial R with h | h
  · refine ⟨fun _ => 0, by simp, ?_⟩
    intro s
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _⟩
  let S := fun (q : Fin n → MvPolynomial (Fin n) R) (y : Fin n → R) (i : Fin n) =>
    ((a i)⁻¹ : Rˣ).val * y i + MvPolynomial.eval y (q i)
  have agree (u v : Fin n → R) (P : MvPolynomial (Fin n) R)
      (e : ∀ j, j ∈ P.vars → u j = v j) :
      MvPolynomial.eval u P = MvPolynomial.eval v P :=
    MvPolynomial.eval₂Hom_congr' (f₁ := RingHom.id R) (g₁ := u) (g₂ := v)
      (p₁ := P) rfl (fun j hj _ => e j hj) rfl
  have build (m : ℕ) : ∃ q : Fin n → MvPolynomial (Fin n) R,
      (∀ i j, j ∈ (q i).vars → j < i) ∧
      ∀ x i, i.val < m → S q (t x) i = x i := by
    induction m with
    | zero => exact ⟨fun _ => 0, by simp, by simp⟩
    | succ m ih =>
      obtain ⟨q, hq, he⟩ := ih
      let F := fun j => MvPolynomial.C ((a j)⁻¹ : Rˣ).val * MvPolynomial.X j + q j
      refine ⟨fun i => -(MvPolynomial.C ((a i)⁻¹ : Rˣ).val *
        MvPolynomial.bind₁ F (p i)), ?_, ?_⟩
      · intro i k hk
        rw [MvPolynomial.vars_neg] at hk
        have strip (c : R) (P : MvPolynomial (Fin n) R)
            (hk' : k ∈ (MvPolynomial.C c * P).vars) : k ∈ P.vars := by
          simpa only [MvPolynomial.vars_C, Finset.empty_union] using
            MvPolynomial.vars_mul _ _ hk'
        obtain ⟨j, hj, hkj⟩ := MvPolynomial.mem_vars_bind₁ F (p i) (strip _ _ hk)
        rcases Finset.mem_union.mp (MvPolynomial.vars_add_subset _ _ hkj) with hx | hqj
        · have ek : k = j := by simpa using strip _ _ hx
          exact ek.symm ▸ hp i j hj
        · exact lt_trans (hq j k hqj) (hp i j hj)
      · intro x i hi
        have sub : MvPolynomial.eval (t x) (MvPolynomial.bind₁ F (p i)) =
            MvPolynomial.eval (S q (t x)) (p i) := by
          have hb : MvPolynomial.eval (t x) (MvPolynomial.bind₁ F (p i)) =
              MvPolynomial.eval (fun j => MvPolynomial.eval (t x) (F j)) (p i) :=
            MvPolynomial.eval₂Hom_bind₁ (RingHom.id R) (t x) F (p i)
          simpa only [F, map_add, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, S] using hb
        have eq := agree (S q (t x)) x (p i) (fun j hj =>
          he x j (lt_of_lt_of_le (hp i j hj : j.val < i.val) (Nat.le_of_lt_succ hi)))
        dsimp only [S]
        rw [map_neg, map_mul, MvPolynomial.eval_C, sub, eq]
        dsimp only [t]
        rw [mul_add, ← mul_assoc, Units.inv_mul, one_mul, add_neg_cancel_right]
  obtain ⟨q, hq, hl⟩ := build n
  refine ⟨q, hq, ?_⟩
  intro s
  have left : Function.LeftInverse s t := fun x => funext fun i => hl x i i.isLt
  refine ⟨left, ?_⟩
  intro y
  have aux (m : ℕ) : ∀ i : Fin n, i.val < m → t (s y) i = y i := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro i hi
      have eq := agree (t (s y)) y (q i) (fun j hj =>
        ih j (lt_of_lt_of_le (hq i j hj : j.val < i.val) (Nat.le_of_lt_succ hi)))
      have e := congrFun (left (s y)) i
      change ((a i)⁻¹ : Rˣ).val * t (s y) i + MvPolynomial.eval (t (s y)) (q i) =
        ((a i)⁻¹ : Rˣ).val * y i + MvPolynomial.eval y (q i) at e
      rw [eq] at e
      have u := congrArg (fun z : R => (a i : R) * z) (add_right_cancel e)
      simpa only [← mul_assoc, Units.mul_inv, one_mul] using u
  exact funext fun i => aux n i i.isLt
