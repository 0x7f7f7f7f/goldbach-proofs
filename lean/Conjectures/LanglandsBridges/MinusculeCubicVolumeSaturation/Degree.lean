import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Assembly

noncomputable section
open scoped Classical
namespace MCV

open MvPolynomial

private theorem deg_prod {m d : ℕ} (f : Fin m → P) (h : ∀ i, (f i).totalDegree ≤ d) :
    (∏ i, f i).totalDegree ≤ d * m := by
  refine (totalDegree_finsetProd _ f).trans ?_
  calc
    _ ≤ ∑ _i : Fin m, d := Finset.sum_le_sum fun i _ => h i
    _ = d * m := by simp [mul_comm]

private theorem deg_det {m : ℕ} (M : Matrix (Fin m) (Fin m) P)
    (h : ∀ i j, (M i j).totalDegree ≤ 1) : M.det.totalDegree ≤ m := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  have hprod := deg_prod (fun i => M (σ i) i) (fun i => h _ _)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
    simpa [hs] using hprod

private theorem deg_gen (i j : I) : (gen i j).totalDegree ≤ 1 :=
  (totalDegree_X (i,j)).le

private theorem deg_adj (i j : I) : (gen.adjugate.transpose i j).totalDegree ≤ 26 := by
  rw [Matrix.transpose_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
  refine (totalDegree_mul _ _).trans ?_
  have hsign : ((-1 : P) ^ (i.val + j.val)).totalDegree ≤ 0 :=
    (totalDegree_pow _ _).trans (by simp)
  exact (Nat.add_le_add hsign (deg_det _ (fun _ _ => deg_gen _ _))).trans (by simp)

private theorem deg_cov {a b : ℕ} (F : Ten ℚ a b) (x : Word a) (y : Word b) :
    (cov F x y).totalDegree ≤ a + 26 * b := by
  unfold cov act
  apply totalDegree_finsetSum_le
  intro r _
  apply totalDegree_finsetSum_le
  intro s _
  have hc : (qTen P F r s).totalDegree = 0 := totalDegree_C _
  have ha : (liftMat gen x r).totalDegree ≤ a := by
    simpa only [one_mul, liftMat] using deg_prod (fun i => gen (x i) (r i)) (fun _ => deg_gen _ _)
  have hb : (liftMat gen.adjugate.transpose y s).totalDegree ≤ 26 * b :=
    deg_prod _ (fun _ => deg_adj _ _)
  refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ hb)
  exact (totalDegree_mul _ _).trans (by rw [hc, zero_add]; exact ha)

theorem cov_degree {a b : ℕ} (F : Ten ℚ a b) (x : Word a) (y : Word b) (r : ℕ) :
    (gen.det ^ r * cov F x y).totalDegree ≤ a + 26 * b + 27 * r := by
  have hd := (totalDegree_pow gen.det r).trans (Nat.mul_le_mul_left r (deg_det gen deg_gen))
  rw [mul_comm r] at hd
  rw [add_comm _ (27 * r)]
  exact (totalDegree_mul _ _).trans (Nat.add_le_add hd (deg_cov F x y))

end MCV
