import Conjectures.LanglandsBridges.HighestRootCommonFibres.SmallBlock

noncomputable section
open scoped Classical
namespace HRC.Fund
open EIC
open ERL (F O inc)

variable {n : ℕ} {k : Type} [Field k] {r : L} {a b : Fin n}

def shear (a b : Fin n) (z : O k) : Op (F k) :=
  x (Aroot a b) (coeff (F k) a b * inc k z)

theorem shear_inc (hn : n = 2 ∨ n = 3) (hab : a ≠ b) (z : O k) :
    x (incRow (a,b,z)).1 (incRow (a,b,z)).2 = shear a b z := by
  simp only [incRow,shear,coeff_eq hn hab,ite_mul,one_mul,neg_one_mul]

private theorem coord_off {u c : L} (hc : Rt c) (hu : c ≠ u)
    (z : F k) (v : Space (F k)) :
    coord (x u z v) c = coord v c + z * (sign (F k) u (c-u) * coord v (c-u)) := by
  simp only [x_apply,coord_add,coord_smul,coord_rootOp _ _ hc,coord_rv _ _ hc,
    ite_eq_right hu,zero_add,mul_zero,add_zero]

private theorem coord_fixed {u c : L} (hu : Rt u) (hc : Rt c) (hip : ip c u ≤ 0)
    (z : F k) (v : Space (F k)) : coord (x u z v) c = coord v c := by
  have h : c ≠ u := by
    intro he
    rw [he,ip_self hu] at hip
    omega
  have hm : ¬ Rt (c-u) := by rw [rt_sub_iff hc hu]; omega
  rw [coord_off hc h,coord_not _ hm,mul_zero,mul_zero,add_zero]

theorem quiet_shear (hn : n = 2 ∨ n = 3) (hab : a ≠ b) {c : L} (hc : Rt c)
    (hq : Quiet n c) (z : O k) (v : Space (F k)) : coord (shear a b z v) c = coord v c :=
  coord_fixed (Aroot_rt hn hab) hc (hq a b).le _ v

theorem proj_shear (hn : n = 2 ∨ n = 3) (hr : Block n r) (hab : a ≠ b)
    (z : O k) (v : Space (F k)) :
    proj n k r (shear a b z v) = row (proj n k r v) (a,b,z) := by
  funext j
  rw [row_point,proj_apply,shear]
  by_cases hj : j = a
  · subst j
    have h : wt r a - Aroot a b = wt r b := by rw [← wt_sub r a b,sub_sub_cancel]
    rw [ite_eq_left rfl,coord_off (hr a) (wt_not_ar hn hr hab a),h,proj_apply,proj_apply]
    have hs : sign (F k) (xi a) r *
        (coeff (F k) a b * sign (F k) (Aroot a b) (wt r b)) = sign (F k) (xi b) r := by
      rw [coeff_sign,← mul_assoc,sign_sq,one_mul]
    linear_combination inc k z * coord v (wt r b) * hs
  · have h : ip (wt r j) (Aroot a b) ≤ 0 := by
      rw [wt_ar hn hr,ite_eq_right hj]
      split <;> decide
    rw [ite_eq_right hj,add_zero,coord_fixed (Aroot_rt hn hab) (hr j) h,proj_apply]

theorem dual_shear (hn : n = 2 ∨ n = 3) (hr : Block n r) (hab : a ≠ b)
    (z : O k) (v : Space (F k)) :
    dual n k r (shear a b z v) =
      fun j => dual n k r v j - if j = b then inc k z * dual n k r v a else 0 := by
  funext j
  simp only [dual_apply,shear]
  by_cases hj : j = b
  · subst j
    have h : -wt r b - Aroot a b = -wt r a := by rw [← wt_sub r a b]; abel
    have hne : -wt r b ≠ Aroot a b := by
      rw [Ne, neg_eq_iff_eq_neg,ar_reverse]
      exact wt_not_ar hn hr (Ne.symm hab) b
    rw [ite_eq_left rfl,coord_off (rt_neg (hr b)) hne,h]
    have hs : sign (F k) (xi b) r *
        (coeff (F k) a b * sign (F k) (Aroot a b) (-wt r a)) = -sign (F k) (xi a) r := by
      rw [coeff_sign_neg hn _ _ hab,mul_neg,mul_left_comm,sign_sq,mul_one]
    linear_combination inc k z * coord v (-wt r a) * hs
  · have h : ip (-wt r j) (Aroot a b) ≤ 0 := by
      rw [ip_neg_left,wt_ar hn hr,ite_eq_right hj]
      split <;> decide
    rw [ite_eq_right hj,sub_zero,coord_fixed (Aroot_rt hn hab) (rt_neg (hr j)) h]

private theorem embed_neg (hn : n = 2 ∨ n = 3) (hr : Block n r) (hab : a ≠ b)
    (w : X n k) : coord (embed n k r w) (-Aroot a b) = 0 := by
  rw [embed_apply,coord_sum,ar_reverse]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [coord_smul,coord_rv _ _ (Aroot_rt hn (Ne.symm hab)),
    ite_eq_right (Ne.symm (wt_not_ar hn hr (Ne.symm hab) j)),mul_zero]

private theorem embed_rootOp (hn : n = 2 ∨ n = 3) (hr : Block n r) (hab : a ≠ b)
    (w : X n k) :
    rootOp (F k) (Aroot a b) (embed n k r w) =
      (sign (F k) (xi b) r * w b * sign (F k) (Aroot a b) (wt r b)) • rv (F k) (wt r a) := by
  have hne (j : Fin n) : wt r j ≠ -Aroot a b := by
    rw [ar_reverse]
    exact wt_not_ar hn hr (Ne.symm hab) j
  rw [embed_apply,map_sum,Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · have hz : Rt (Aroot a b + wt r b) := by rw [wt_plus]; exact hr a
    rw [map_smul,rootOp_rv _ (Aroot_rt hn hab) (hr b),ite_eq_right (hne _),ite_eq_left hz,
      wt_plus,smul_smul]
  intro j _ hj
  have hz : ¬ Rt (Aroot a b + wt r j) := by
    rw [rt_add_iff (Aroot_rt hn hab) (hr j),ip_comm,wt_ar hn hr,ite_eq_right hj]
    split <;> decide
  rw [map_smul,rootOp_rv _ (Aroot_rt hn hab) (hr j),ite_eq_right (hne _),ite_eq_right hz,
    smul_zero]

theorem embed_shear (hn : n = 2 ∨ n = 3) (hr : Block n r) (hab : a ≠ b)
    (z : O k) (w : X n k) :
    shear a b z (embed n k r w) = embed n k r (row w (a,b,z)) := by
  have he : row w (a,b,z) = w + (inc k z * w b) • unitV k a := by
    funext j
    rw [row_point]
    by_cases h : j = a <;> simp [unitV,h,Ne.symm]
  have hs : sign (F k) (xi b) r *
      (coeff (F k) a b * sign (F k) (Aroot a b) (wt r b)) = sign (F k) (xi a) r := by
    rw [coeff_sign,mul_left_comm,sign_sq,mul_one]
  rw [he,map_add,map_smul,embed_unit,shear,x_apply,embed_neg hn hr hab,zero_smul,smul_zero, add_zero,embed_rootOp hn hr hab,smul_smul,smul_smul]
  congr 2
  linear_combination inc k z * w b * hs

end HRC.Fund
