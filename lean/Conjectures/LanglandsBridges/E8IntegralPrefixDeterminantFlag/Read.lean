import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Levi

noncomputable section
namespace Flag8.Lab
open EIC Matrix
variable {K : Type} [Field K] (l : Lab)

theorem read_onto : Function.Surjective (l.read (K:=K)) := by
  intro v
  refine ⟨∑ i, v i • l.gen K i,?_⟩
  rw [map_sum]
  funext j
  simp [l.read_gen,Finset.sum_apply,Pi.single_apply]

theorem read_one (v : Space K) {a : L} (ha : Rt a) : l.read v (l.j a) = coord v a := by
  change coord v (l.a (l.idx a)) = _
  rw [l.idx_val ha]

theorem change_row {u a : L} (t : K) (v : J → K) (hu : Rt u) (ha : Rt a) (hne : a ≠ u) :
    (l.X u t *ᵥ v) (l.j a) =
      v (l.j a) + t * (sign K u (a-u) * if Rt (a-u) then v (l.j (a-u)) else 0) := by
  obtain ⟨w,rfl⟩ := l.read_onto v
  rw [l.X_apply hu,l.read_one _ ha,l.read_one _ ha,x_apply,coord_add,coord_add,
    coord_smul,coord_smul,coord_smul,coord_rv K _ ha,ite_eq_right hne,mul_zero,mul_zero,add_zero,
    coord_rootOp _ _ ha,ite_eq_right hne,zero_add]
  by_cases hr : Rt (a-u)
  · rw [ite_eq_left hr,l.read_one _ hr]
  · rw [ite_eq_right hr,coord_not _ hr]

theorem no_row (u a : L) (t : K) (v : J → K)
    (h : Rt u ∧ Rt a ∧ a ≠ u ∧ ¬ Rt (a-u)) :
    (l.X u t *ᵥ v) (l.j a) = v (l.j a) := by
  rw [l.change_row t v h.1 h.2.1 h.2.2.1,ite_eq_right h.2.2.2,mul_zero,mul_zero,add_zero]

theorem plus_row (u a b : L) (t : K) (v : J → K)
    (h : Rt u ∧ Rt a ∧ a ≠ u ∧ a-u = b ∧ Rt b ∧ D u b % 2 = 0) :
    (l.X u t *ᵥ v) (l.j a) = v (l.j a) + t * v (l.j b) := by
  rcases h with ⟨hu,ha,hn,hb,hr,hp⟩
  rw [l.change_row t v hu ha hn,hb,ite_eq_left hr,sign,ite_eq_left hp,one_mul]

theorem minus_row (u a b : L) (t : K) (v : J → K)
    (h : Rt u ∧ Rt a ∧ a ≠ u ∧ a-u = b ∧ Rt b ∧ D u b % 2 ≠ 0) :
    (l.X u t *ᵥ v) (l.j a) = v (l.j a) - t * v (l.j b) := by
  rcases h with ⟨hu,ha,hn,hb,hr,hp⟩
  rw [l.change_row t v hu ha hn,hb,ite_eq_left hr,sign,ite_eq_right hp,neg_one_mul,mul_neg,
    sub_eq_add_neg]

end Flag8.Lab
