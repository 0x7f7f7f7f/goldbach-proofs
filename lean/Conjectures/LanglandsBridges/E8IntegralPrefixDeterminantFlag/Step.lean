import Conjectures.LanglandsBridges.E8IntegralPrefixDeterminantFlag.Root

noncomputable section
open scoped Classical
namespace Flag8.Lab
open EIC Matrix
variable {K : Type} [Field K] (l : Lab) {a b : L}

def X (u : L) (t : K) : Mat K :=
  Matrix.of fun i j : J =>
    let v := l.root j
    (if i = j then (1 : K) else 0) +
    match j with
    | Sum.inl q => if l.root i = u then -(ip u (e q) : K) * t else 0
    | Sum.inr _ =>
        if v = -u then
          (match i with
          | Sum.inl q => -(u q : K) * t
          | Sum.inr _ => if l.root i = u then t ^ 2 else 0)
        else if l.root i = u + v then (if D u v % 2 = 0 then t else -t)
        else 0

theorem X_right (a : L) (t : K) (i : J) (r : Fin 240) :
    l.X a t i (.inr r) = (if i = .inr r then 1 else 0) +
      if l.a r = -a then
        (match i with
        | Sum.inl q => -(a q : K) * t
        | Sum.inr _ => if l.root i = a then t ^ 2 else 0)
      else if l.root i = a + l.a r then (if D a (l.a r) % 2 = 0 then t else -t)
      else 0 := rfl

def read : Space K →ₗ[K] (J → K) where
  toFun v := Sum.elim v.1 (fun i => coord v (l.a i))
  map_add' v w := by funext i; cases i <;> simp
  map_smul' t v := by funext i; cases i <;> simp

def gen (K : Type) [Field K] : J → Space K :=
  Sum.elim (fun i => cor K (e i)) (fun i => rv K (l.a i))

theorem read_rv (ha : Rt a) (i : J) :
    l.read (rv K a) i = if l.root i = a then 1 else 0 := by
  cases i with
  | inl q => exact (ite_eq_right (Ne.symm (rt_ne_zero ha))).symm
  | inr j => exact coord_rv K _ (l.rt j)

theorem read_gen (K : Type) [Field K] (j : J) :
    l.read (l.gen K j) = Pi.single j 1 := by
  funext i
  rw [Pi.single_apply]
  cases j with
  | inl q =>
    cases i with
    | inl r =>
      change ((e q r : ℤ) : K) = _
      simp [e,eq_comm]
    | inr r =>
      change coord (cor K (e q)) _ = _
      simp [cor]
  | inr r =>
    change l.read (rv K (l.a r)) i = _
    simp only [l.read_rv (l.rt r),← l.eq_j_iff (l.rt r),l.j_a]

theorem read_inj : Function.Injective (l.read (K := K)) := by
  intro v w h
  refine space_ext (fun i => congrFun h (.inl i)) ?_
  intro u hu
  obtain ⟨i,rfl⟩ := (l.full u).mpr hu
  exact congrFun h (.inr i)

theorem expand (v : Space K) : v = ∑ i, l.read v i • l.gen K i := by
  apply l.read_inj
  rw [map_sum]
  funext j
  simp [l.read_gen,Finset.sum_apply,Pi.single_apply]

theorem X_col (ha : Rt a) (t : K) (j : J) :
    (l.X a t).col j = l.read (x a t (l.gen K j)) := by
  rw [x_apply,map_add,map_add,map_smul,map_smul,l.read_gen]
  funext i
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.single_apply,col_apply]
  cases j with
  | inl q =>
    change _ = _ + t * l.read (rootOp K a (cor K (e q))) i +
      t ^ 2 * l.read (coord (cor K (e q)) (-a) • rv K a) i
    rw [rootOp_cor,map_smul,Pi.smul_apply,smul_eq_mul,l.read_rv ha]
    simp only [X,of_apply,cor,coord_cart,zero_smul,map_zero,Pi.zero_apply,mul_zero,add_zero]
    by_cases hh : l.root i = a <;> simp only [hh,ite_true,ite_false] <;> ring
  | inr r =>
    change _ = _ + t * l.read (rootOp K a (rv K (l.a r))) i +
      t ^ 2 * l.read (coord (rv K (l.a r)) (-a) • rv K a) i
    rw [rootOp_rv K ha (l.rt r),coord_rv K _ (rt_neg ha)]
    rw [l.X_right]
    by_cases he : l.a r = -a
    · simp only [ite_eq_left he,ite_eq_left he.symm,one_smul,l.read_rv ha,map_neg,Pi.neg_apply]
      cases i with
      | inl q =>
        have hz : (0 : L) ≠ a := Ne.symm (rt_ne_zero ha)
        change _ = _ + t * -(a q : K) + t ^ 2 * (if (0 : L) = a then 1 else 0)
        simp only [ite_eq_right hz]
        ring
      | inr q =>
        change _ = _ + t * -coord (cor K a) (l.a q) + _
        simp [cor]
    simp only [ite_eq_right he,ite_eq_right (Ne.symm he),zero_smul,map_zero,Pi.zero_apply,mul_zero,add_zero]
    by_cases hr : Rt (a + l.a r)
    · rw [ite_eq_left hr,map_smul,Pi.smul_apply,smul_eq_mul,l.read_rv hr]
      simp only [sign]
      by_cases hh : l.root i = a + l.a r <;> by_cases hp : D a (l.a r) % 2 = 0 <;>
        simp only [hh,hp,ite_true,ite_false] <;> ring
    · have hn : l.root i ≠ a + l.a r := by
        intro h
        rcases l.cases_root i with h' | h'
        · exact he (eq_neg_of_add_eq_zero_right (h.symm.trans h'))
        · exact hr (h ▸ h')
      rw [ite_eq_right hn,ite_eq_right hr,map_zero,Pi.zero_apply,mul_zero]

theorem X_apply (ha : Rt a) (t : K) (v : Space K) :
    (l.X a t) *ᵥ (l.read v) = l.read (x a t v) := by
  change (l.X a t).mulVecLin (l.read v) = _
  rw [l.expand v]
  simp only [map_sum,map_smul,l.read_gen,mulVecLin_apply,mulVec_single_one,l.X_col ha]

theorem ext_read {M N : Mat K} (h : ∀ v : Space K, M *ᵥ l.read v = N *ᵥ l.read v) : M = N := by
  ext i j
  have he := h (l.gen K j)
  rw [l.read_gen,mulVec_single_one,mulVec_single_one] at he
  exact congrFun he i

theorem X_add (ha : Rt a) (t u : K) : l.X a t * l.X a u = l.X a (t+u) := by
  apply l.ext_read
  intro v
  rw [← mulVec_mulVec,l.X_apply ha,l.X_apply ha,l.X_apply ha,← mul_apply_eq_comp,x_add a ha]

theorem X_zero (a : L) : l.X a (0 : K) = 1 := by
  ext i j
  cases j <;> cases i <;> simp [X,Matrix.one_apply]

theorem X_swap [CharP K 3] (ha : Rt a) (hb : Rt b) (hn : b ≠ -a) (t u : K) :
    l.X a t * l.X b u = l.X b u * l.X a t ∨
      (Rt (a+b) ∧ ∃ v, l.X a t * l.X b u = l.X b u * l.X (a+b) v * l.X a t) := by
  by_cases he : b = a
  · subst b
    left
    rw [l.X_add ha,l.X_add ha,add_comm]
  rcases x_comm a b ha hb he hn t u with h | ⟨hs,v,h⟩
  · left
    apply l.ext_read
    intro z
    simp only [← mulVec_mulVec,l.X_apply ha,l.X_apply hb]
    exact congrArg l.read (LinearMap.congr_fun h z)
  · refine .inr ⟨hs,v,?_⟩
    apply l.ext_read
    intro z
    simp only [← mulVec_mulVec,l.X_apply ha,l.X_apply hb,l.X_apply hs]
    exact congrArg l.read (LinearMap.congr_fun h z)

end Flag8.Lab
