import Mathlib
-- Danus Langlands_function_fields_fact_graph, facts/f547cfc207c9530a.md L163, Reciprocal top exterior coefficient. Source digest 80dcdb4316e6ed9c8cd5091a905d9b46f67e0271e7465605dbc502c1158ca668. Related manuscript https://jihaoliu.org/abs/2612.0205v1/

theorem Conjectures.LanglandsBridges.DanusReciprocalKummerTopWedge : (by
  classical
  exact
    ∀ (k V : Type) [Field k] [AddCommGroup V] [Module k V] (n : ℕ)
      (e : Fin n → V) (a : Fin n → Fin n → k),
      (∀ i j, i ≤ j → a i j = 0) →
      let ι := ExteriorAlgebra.ι k (M := V)
      let x := fun i => -e i + ∑ j, a i j • e j
      ((List.ofFn fun i => ι (x i)).prod =
        (-1 : k)^n • (List.ofFn fun i => ι (e i)).prod) ∧
      (LinearIndependent k e → (List.ofFn fun i => ι (x i)).prod ≠ 0)) := by
  classical
  intro k V _ _ _ n e a ha ι x
  let A := ExteriorAlgebra.ιMulti k n (M := V)
  let w (m : ℕ) (i : Fin n) := if i.val < m then e i else x i
  have step (m : ℕ) (hm : m < n) : A (w m) = - A (w (m+1)) := by
    let i : Fin n := ⟨m,hm⟩
    have hi : (w m) i = x i := ite_eq_right (Nat.lt_irrefl _)
    have hw : Function.update (w m) i (e i) = w (m+1) := by
      funext j
      by_cases hij : j = i
      · subst j
        rw [Function.update_self]
        exact (ite_eq_left (Nat.lt_succ_self m)).symm
      · rw [Function.update_of_ne hij]
        have hj : j.val ≠ m := fun h => hij (Fin.ext h)
        have : j.val < m ↔ j.val < m + 1 := by omega
        simp only [w,this]
    have hz : A (Function.update (w m) i (∑ j, a i j • e j)) = 0 := by
      rw [A.map_update_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [A.map_update_smul]
      rcases lt_or_ge j i with hj | hj
      · have he : w m j = e j := ite_eq_left hj
        rw [← he, A.map_update_self _ hj.ne', smul_zero]
      · rw [ha i j hj, zero_smul]
    calc
      _ = A (Function.update (w m) i (x i)) := by rw [← hi, Function.update_eq_self]
      _ = _ := by
        change A (Function.update (w m) i (-e i + ∑ j, a i j • e j)) = _
        rw [A.map_update_add, hz, add_zero, A.map_update_neg, hw]
  have hh (m : ℕ) (hm : m ≤ n) : A x = (-1:k)^m • A (w m) := by
    induction m with
    | zero =>
      have hz : w 0 = x := by funext i; simp [w]
      rw [hz,pow_zero,one_smul]
    | succ m ih =>
      rw [ih (by omega), step m hm, pow_succ, mul_smul, neg_one_smul]
  have hw : w n = e := by funext i; exact ite_eq_left i.isLt
  have heq := hh n le_rfl
  rw [hw] at heq
  refine ⟨heq, ?_⟩
  intro he
  change A x ≠ 0
  rw [heq]
  apply smul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  have hlin := exteriorPower.ιMulti_family_linearIndependent_field (n := n) he
  have hne := hlin.ne_zero (Set.powersetCard.ofFinEmbEquiv (OrderIso.refl (Fin n)).toOrderEmbedding)
  rw [exteriorPower.ιMulti_family, Equiv.symm_apply_apply] at hne
  intro h
  apply hne
  apply Subtype.ext
  rw [exteriorPower.ιMulti_apply_coe]
  exact h
