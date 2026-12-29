import Conjectures.TriangleLogSaving.Zn01.Defs

noncomputable section
open MeasureTheory Filter ZE QuartZ Finset
open scoped Real
namespace LogGrid

/- We use four translates of the right-hand window of allezgavin in ZK03. -/
private lemma weights (v : Fin 4 → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1000)
    (hs : ∀ i j, i ≠ j → 1 ≤ ‖v i - v j‖) :
    ∃ w : Fin 4 → ℂ, (∀ i, ‖w i‖ ≤ 10^12) ∧
      ∀ j : ℕ, j < 4 → (∑ i, w i * (v i)^j) = if j=0 then 1 else 0 := by
  have hinj : Function.Injective v := by
    intro i j e
    by_contra hne
    have h := hs i j hne
    rw [e,sub_self,norm_zero] at h
    norm_num at h
  refine ⟨fun i => (Lagrange.basis univ v i).eval 0, ?_, ?_⟩
  · intro i
    change ‖(Lagrange.basis univ v i).eval 0‖ ≤ (10:ℝ)^12
    rw [Lagrange.basis, Polynomial.eval_prod, norm_prod]
    calc
      _ ≤ ∏ _j ∈ univ.erase i, (1000:ℝ) := by
        refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j hj => ?_
        rw [Lagrange.basisDivisor, Polynomial.eval_mul, Polynomial.eval_sub,
          Polynomial.eval_C, Polynomial.eval_C, Polynomial.eval_X, zero_sub,
          norm_mul, norm_inv, norm_neg]
        exact (mul_le_of_le_one_left (norm_nonneg _)
          (inv_le_one_of_one_le₀ (hs i j (mem_erase.mp hj).1.symm))).trans (hv j)
      _ ≤ 10^12 := by
        rw [prod_const,card_erase_of_mem (mem_univ _)]
        norm_num
  · intro j hj
    have hd : (Polynomial.X ^ j : Polynomial ℂ).degree <
        ((univ : Finset (Fin 4)).card : WithBot ℕ) := by
      rw [Polynomial.degree_X_pow,card_univ,Fintype.card_fin]
      exact_mod_cast hj
    have h := congrArg (Polynomial.eval (0 : ℂ)) (Lagrange.eq_interpolate hinj.injOn hd)
    rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X] at h
    rw [← show (0:ℂ)^j = if j=0 then 1 else 0 by
      split
      · subst j; simp
      · exact zero_pow (by assumption)]
    exact (sum_congr rfl fun i _ => mul_comm _ _).trans h.symm

theorem zeros (T t : ℝ) (hT : 100 ≤ T) (hl : 100 ≤ Real.log T) (ht : T ≤ t) :
    ∃ s w : Fin 4 → ℂ, (∀ i, zero (s i) ∧ T < (s i).im ∧
      ‖(s i-1/2)-Complex.I*t‖ ≤ 1000 ∧ ‖w i‖ ≤ 10^12) ∧
    ∀ j : ℕ, j < 4 → (∑ i, w i * ((s i-1/2)-Complex.I*t)^j) = if j=0 then 1 else 0 := by
  have hwin (i : Fin 4) := QuartZ.window (t + 200*(i.val:ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) i.val])
    (hl.trans (Real.log_le_log (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) i.val])))
  choose s hzero hlo hhi using hwin
  let v (i : Fin 4) := (s i-1/2)-Complex.I*t
  have him (i : Fin 4) : (v i).im = (s i).im - t := by simp [v]
  have hre (i : Fin 4) : (v i).re = (s i).re - 1/2 := by simp [v]
  have hv (i : Fin 4) : ‖v i‖ ≤ 1000 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    rw [hre,him]
    have h1 : |(s i).re - 1/2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hzero i).1,(hzero i).2.1]
    have h2 : |(s i).im - t| ≤ 700 := by
      have hu : (i.val:ℝ) ≤ 3 := by exact_mod_cast (show i.val ≤ 3 by omega)
      rw [abs_le]
      constructor <;> linarith [hlo i,hhi i,Nat.cast_nonneg (α := ℝ) i.val]
    linarith
  have hd (i j : Fin 4) (h : i < j) : 1 ≤ ‖v i - v j‖ := by
    have hstep : (i.val:ℝ)+1 ≤ j.val := by
      exact_mod_cast (show i.val+1 ≤ j.val from h)
    apply le_trans _ (Complex.abs_im_le_norm _)
    rw [Complex.sub_im,him,him]
    apply le_trans _ (neg_le_abs _)
    linarith [hlo j,hhi i]
  have hs (i j : Fin 4) (hne : i ≠ j) : 1 ≤ ‖v i - v j‖ := by
    rcases lt_or_gt_of_ne hne with h|h
    · exact hd i j h
    · rw [norm_sub_rev]; exact hd j i h
  obtain ⟨w,hw,he⟩ := weights v hv hs
  refine ⟨s,w,fun i => ⟨hzero i,?_,hv i,hw i⟩,he⟩
  linarith [hlo i,Nat.cast_nonneg (α := ℝ) i.val]

end LogGrid
