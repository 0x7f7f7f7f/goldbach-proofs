import Mathlib

open Polynomial in
private theorem pc45 {m : ℕ} (x : Matrix (Fin m) (Fin m) ℂ) (h : IsNilpotent (x - 1)) :
    ∀ i j, ∃ p : ℂ[X], ∀ n : ℕ, p.eval (n : ℂ) = (x ^ n) i j := by
  obtain ⟨k,hk⟩ := h
  intro i j
  refine ⟨∑ b ∈ Finset.range k, C (((x-1)^b) i j) * (descPochhammer ℂ b * C (b.factorial : ℂ)⁻¹), ?_⟩
  intro n
  have hx := (Commute.one_right (x-1)).add_pow n
  rw [sub_add_cancel] at hx
  rw [hx, Matrix.sum_apply, eval_finsetSum]
  simp only [eval_mul, eval_C, one_pow, mul_one, ← nsmul_eq_mul', Matrix.smul_apply]
  let f := fun b : ℕ => ((x-1)^b) i j * (n.choose b : ℂ)
  have aux : ∑ b ∈ Finset.range k, f b = ∑ b ∈ Finset.range (n+1), f b := by
    apply Finset.sum_congr_of_eq_on_inter
    · intro b hb h
      simp [f,Nat.choose_eq_zero_of_lt (show n < b by simp at h; omega)]
    · intro b hb h
      simp [f,pow_eq_zero_of_le (show k ≤ b by simpa using h) hk]
    · intros; rfl
  simpa [f,Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv, nsmul_eq_mul,mul_comm] using aux

open Polynomial in
theorem Conjectures.GeneralizedRamanujan.UnipotentIrreducible : (by
  classical
  exact ∀ (m : ℕ) (H : Subgroup (Matrix.GeneralLinearGroup (Fin m) ℂ)),
    (∀ x ∈ H, IsNilpotent (x.val - 1)) →
    let ev := fun (x : Matrix.GeneralLinearGroup (Fin m) ℂ) =>
      MvPolynomial.eval (R := ℂ) (fun i : Bool × Fin m × Fin m =>
        if i.1 then x.val i.2.1 i.2.2 else (x⁻¹).val i.2.1 i.2.2)
    ∀ p q : MvPolynomial (Bool × Fin m × Fin m) ℂ,
      (∃ x ∈ H, ev x p ≠ 0) → (∃ y ∈ H, ev y q ≠ 0) →
      ∃ z ∈ H, ev z p ≠ 0 ∧ ev z q ≠ 0) := by
  classical
  intro m H h ev p q hp hq
  obtain ⟨x,hx,hp⟩ := hp
  obtain ⟨y,hy,hq⟩ := hq
  let g := x⁻¹ * y
  have hg : g ∈ H := H.mul_mem (H.inv_mem hx) hy
  choose A hA using pc45 g.val (h g hg)
  choose B hB using pc45 (g⁻¹).val (h _ (H.inv_mem hg))
  let z := fun n : ℕ => x * g^n
  let f := fun i : Bool × Fin m × Fin m =>
    if i.1 then ∑ j, C (x.val i.2.1 j) * A j i.2.2
    else ∑ j, B i.2.1 j * C ((x⁻¹).val j i.2.2)
  let F := MvPolynomial.eval₂Hom (C (R := ℂ)) f
  have he (r : MvPolynomial (Bool × Fin m × Fin m) ℂ) (n : ℕ) :
      (F r).eval (n : ℂ) = ev (z n) r := by
    induction r using MvPolynomial.induction_on with
    | C c => simp [F,ev]
    | add r s hr hs => rw [map_add, eval_add,hr,hs,map_add]
    | mul_X r i hr =>
      rw [map_mul,eval_mul,hr,map_mul]
      apply congrArg (fun a : ℂ => ev (z n) r * a)
      have hX : F (MvPolynomial.X i) = f i := by simp [F]
      rw [hX]
      simp only [ev,MvPolynomial.eval_X,f,z]
      by_cases hi : i.1 = true <;> simp only [hi,Bool.false_eq_true,ite_true,ite_false,eval_finsetSum,eval_mul,eval_C,hA,hB,mul_inv_rev,← inv_pow,Units.val_mul,Units.val_pow_eq_pow_val,Matrix.mul_apply]
  by_contra! hc
  have hh : F p * F q = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_ofPred_eq,eval_mul,he,eval_zero]
    by_cases hn : ev (z n) p = 0
    · rw [hn,zero_mul]
    rw [hc (z n) (H.mul_mem hx (H.pow_mem hg n)) hn,mul_zero]
  rcases mul_eq_zero.mp hh with h0|h0
  · apply hp
    simpa [z,h0] using (he p 0).symm
  · apply hq
    simpa [z,g,h0] using (he q 1).symm
