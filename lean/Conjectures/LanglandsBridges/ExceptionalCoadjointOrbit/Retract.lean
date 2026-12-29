import Conjectures.LanglandsBridges.ExceptionalCoadjointOrbit.Factor

noncomputable section
open scoped Classical
open MvPolynomial
namespace ECO

variable {r n p : ℕ} {k : Type} [Field k]

private theorem retract_subst {I J : Type} (Z : I → MvPolynomial J k)
    (y : J → k) (f : MvPolynomial I k) :
    eval y (aeval Z f) = eval (ev Z y) f := by
  have h : (aeval y).comp (aeval Z) = aeval (ev Z y) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X, aeval_X]
    exact congrFun (aeval_eq_eval y) (Z i)
  simpa only [AlgHom.comp_apply, aeval_eq_eval] using AlgHom.congr_fun h f

theorem retract_emb {a : Fin n → Vec r} {P : Fin n → Slot r n → k} {q : Fin n}
    {F : Slot r n → MvPolynomial (Fin n) k}
    (hw : ∀ i, wt a i < p * (p+1)) (hP : Project a p q P)
    (hf : ∀ (x : Fin n → k) i, i ≠ q → ∑ j, P i j * ev F x j = x i)
    (hn : ∃ j, Exc a p q F j ≠ 0) :
    ∃ R : Fin n → MvPolynomial (Slot r n) k, ∀ x : Fin n → k, ev R (ev (emb a p q F) x) = x := by
  let Z : Fin n → MvPolynomial (Slot r n) k := fun i =>
    if i = q then 0 else ∑ j, C (P i j) * X j
  have hZ (x : Fin n → k) : ev Z (ev (emb a p q F) x) = zap q x := by
    funext i
    by_cases hi : i = q
    · simp only [ev, Z, zap, ite_eq_left hi, map_zero]
    · change eval _ (Z i) = zap q x i
      simp only [Z, ite_eq_right hi, map_sum, map_mul, eval_C, eval_X]
      refine Eq.trans ?_ (hf (zap q x) i hi)
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [ev_emb]
      by_cases h : ow a j = p * (p+1)
      · have hp : P i j = 0 := hP.1 i j (fun he => (hw i).ne (he.trans h))
        rw [hp, zero_mul, zero_mul]
      · rw [Exc, ite_eq_right h, zero_mul, add_zero]
  obtain ⟨j, hj⟩ := hn
  refine ⟨fun i => if i = q then C ((Exc a p q F j)⁻¹) * (X j - aeval Z (F j)) else Z i, ?_⟩
  intro x
  funext i
  by_cases hi : i = q
  · subst i
    rw [ev, ite_eq_left rfl, map_mul, eval_C, map_sub, eval_X, retract_subst, hZ, ev_emb]
    change (Exc a p q F j)⁻¹ * (ev F (zap q x) j + Exc a p q F j * x q - ev F (zap q x) j) = _
    rw [add_sub_cancel_left, inv_mul_cancel_left₀ hj]
  · rw [ev, ite_eq_right hi]
    simpa only [ev, zap, ite_eq_right hi] using congrFun (hZ x) i

end ECO
