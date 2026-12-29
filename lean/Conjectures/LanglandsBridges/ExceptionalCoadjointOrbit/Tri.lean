import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Flow

noncomputable section
open scoped Classical
namespace ECO

section Triangular

variable {I S : Type} [AddCommGroup S] {w : I → ℕ} {f : (I → S) → I → S}

private def correction (f : (I → S) → I → S) (y x : I → S) := y - (f x - x)

private theorem correction_agree (hf : Fill w f) (y x z : I → S) (n : ℕ) :
    ∀ i, w i < n → (correction f y)^[n] x i = (correction f y)^[n] z i := by
  induction n with
  | zero => exact fun i h => False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    simp only [correction, Pi.sub_apply]
    exact congrArg (fun a => y i - a) (hf _ _ i fun j hj =>
      ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hi)))

variable [Fintype I]

private def solveFill (w : I → ℕ) (f : (I → S) → I → S) (y : I → S) :=
  (correction f y)^[Finset.univ.sup w + 1] 0

private theorem solveFill_right (hf : Fill w f) (y : I → S) : f (solveFill w f y) = y := by
  have hfix : correction f y (solveFill w f y) = solveFill w f y := by
    unfold solveFill
    rw [← Function.iterate_succ_apply' (correction f y), Function.iterate_succ_apply]
    funext i
    exact correction_agree hf _ _ _ _ i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))
  unfold correction at hfix
  exact ((sub_eq_iff_eq_add'.1 hfix).trans (sub_add_cancel _ _)).symm

private theorem solveFill_left (hf : Fill w f) (x : I → S) : solveFill w f (f x) = x := by
  have hfix : correction f (f x) x = x := sub_sub_cancel _ _
  let n := Finset.univ.sup w + 1
  refine Eq.trans ?_ (Function.iterate_fixed hfix n)
  funext i
  exact correction_agree hf _ _ _ _ i (Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ i)))

end Triangular

theorem fill_bijective {I S : Type} [Fintype I] [AddCommGroup S] {w : I → ℕ}
    {f : (I → S) → I → S} (hf : Fill w f) : Function.Bijective f :=
  ⟨Function.LeftInverse.injective (solveFill_left hf),
   Function.RightInverse.surjective (solveFill_right hf)⟩

theorem fill_inverse {I k : Type} [Fintype I] [Field k] {w : I → ℕ}
    (C : I → MvPolynomial I k)
    (hf : Fill w (fun x : I → k => fun i => MvPolynomial.eval x (C i))) :
    ∃ D : I → MvPolynomial I k, ∀ x : I → k,
      (fun i => MvPolynomial.eval (fun j => MvPolynomial.eval x (D j)) (C i)) = x ∧
      (fun i => MvPolynomial.eval (fun j => MvPolynomial.eval x (C j)) (D i)) = x := by
  let f := fun x : I → k => fun i => MvPolynomial.eval x (C i)
  let step := fun P : I → MvPolynomial I k => fun i =>
    MvPolynomial.X i - (MvPolynomial.bind₁ P (C i) - P i)
  let D := step^[Finset.univ.sup w + 1] 0
  have he (x : I → k) : (fun i => MvPolynomial.eval x (D i)) = solveFill w f x := by
    let ev := fun P : I → MvPolynomial I k => fun i => MvPolynomial.eval x (P i)
    have h : Function.Semiconj ev step (correction f x) := by
      intro P
      funext i
      simp only [ev, step, correction, f, Pi.sub_apply, map_sub, MvPolynomial.eval_X]
      rw [show MvPolynomial.eval x (MvPolynomial.bind₁ P (C i)) =
          MvPolynomial.eval (fun j => MvPolynomial.eval x (P j)) (C i) from
        MvPolynomial.eval₂Hom_bind₁ (RingHom.id k) x P (C i)]
    have hz : ev 0 = 0 := by funext i; simp [ev]
    exact (h.iterate_right (Finset.univ.sup w + 1) 0).trans (congrArg _ hz)
  refine ⟨D, fun x => ⟨?_, ?_⟩⟩
  · exact (congrArg f (he x)).trans (solveFill_right hf x)
  · exact (he (f x)).trans (solveFill_left hf x)

end ECO
