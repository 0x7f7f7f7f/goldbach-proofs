import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Pivot
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Hyperbolic

noncomputable section
open scoped Classical
namespace MCV.Geo

variable {K : Type} [Field K] {c : Cub K} {g h : AutV K}

theorem stab_comp (hg : Stab c g) (hh : Stab c h) : Stab c (g * h) := by
  intro x y z
  exact (hg (h x) (h y) (h z)).trans (hh x y z)

theorem basis_nonzero (K : Type) [Field K] (i : I) : e K i ≠ 0 := by
  intro he
  have h := congrFun he i
  simp [e] at h

theorem on_line {v : V K} {i : I} (h : ∀ j, j ≠ i → v j = 0) :
    v = v i • e K i := by
  funext j
  by_cases hj : j = i
  · subst j
    simp [e]
  · simp [e, hj, h j hj]

theorem form_extract (hc : Cubic c) {i j k : I} (ht : tri i j k) (v : V K) :
    form c (e K i) (e K j) v = c ![i,j,k] * v k := by
  rw [form_two, Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
  intro r _ hr
  by_contra h
  exact hr (tri_right_unique ((hc.1 _ _ _).mp (left_ne_zero_of_mul h)) ht)

theorem preserve_zero (hc : Cubic c) (hg : Stab c g) {i j : I} (hn : ∀ p, ¬tri i j p)
    (v : V K) : form c (g (e K i)) (g (e K j)) v = 0 := by
  have h := hg (e K i) (e K j) (g.symm v)
  rw [g.apply_symm_apply, form_two] at h
  rw [h]
  refine Finset.sum_eq_zero ?_
  intro p _
  by_contra hne
  exact hn p ((hc.1 _ _ _).mp (left_ne_zero_of_mul hne))

private theorem tri_pair (j : Y) : tri (y (bar j)) 0 (y j) := by
  have h := (tri_zero _ _).mpr ⟨bar j, rfl, congrArg y (bar_bar j).symm⟩
  intro s
  rw [add_comm (wt (y (bar j)) s)]
  exact h s

private theorem tri_outside (j : Y) (a b : I) (ha : ¬ X a) (hb : ¬ X b)
    (ht : tri (y (bar j)) a b) :
    (a = 0 ∧ b = y j) ∨ (a = y j ∧ b = 0) := by
  revert j a b
  decide +kernel

private theorem pair_test (hc : Cubic c) (j : Y) (v : V K) (hv : ∀ r, X r → v r = 0) :
    form c (e K (y (bar j))) v v = 2 * (c ![y (bar j),0,y j] * v 0 * v (y j)) := by
  let u := y (bar j)
  have ht : tri u 0 (y j) := tri_pair j
  have ht' : tri u (y j) 0 := by
    intro s
    rw [add_right_comm]
    exact ht s
  have he : c ![u,y j,0] = c ![u,0,y j] := by
    rw [← form_basis c u (y j) 0, ← form_basis c u 0 (y j), hc.2.2]
  have hcut : (∑ a ∈ ({0,y j} : Finset I), ∑ b, c ![u,a,b] * v a * v b) =
      ∑ a, ∑ b, c ![u,a,b] * v a * v b := by
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro a _ ha
    refine Finset.sum_eq_zero ?_
    intro b _
    by_contra hne
    have htr := (hc.1 _ _ _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul hne))
    have hx := tri_outside j a b (fun h => right_ne_zero_of_mul (left_ne_zero_of_mul hne) (hv a h))
      (fun h => right_ne_zero_of_mul hne (hv b h)) htr
    exact ha (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hx.imp And.left And.left)
  have hrow (a b : I) (hr : tri u a b) :
      (∑ r, c ![u,a,r] * v a * v r) = c ![u,a,b] * v a * v b := by
    refine Finset.sum_eq_single_of_mem b (Finset.mem_univ _) ?_
    intro r _ hne
    by_contra h
    exact hne (tri_right_unique
      ((hc.1 _ _ _).mp (left_ne_zero_of_mul (left_ne_zero_of_mul h))) hr)
  rw [form_first, ← hcut, Finset.sum_pair (y_ne_zero j).symm, hrow _ _ ht, hrow _ _ ht', he]
  change _ = 2 * (c ![u,0,y j] * v 0 * v (y j))
  ring

theorem pair_vanish [CharZero K] (hc : Cubic c) (hg : Stab c g) (i : I)
    (hx : ∀ r, X r → g (e K i) r = 0) (j : Y) :
    g (e K i) 0 = 0 ∨ g (e K i) (y j) = 0 := by
  have h := preserve_zero hc hg (tri_repeat i) (e K (y (bar j)))
  rw [hc.2.2, hc.2.1, pair_test hc j _ hx] at h
  have hne := (hc.1 _ _ _).mpr (tri_pair j)
  rw [← mul_assoc, ← mul_assoc, mul_assoc (2 * _)] at h
  exact mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (mul_ne_zero (by norm_num) hne))

theorem fix_pivot [CharZero K] (hc : Cubic c) (hg : Stab c g)
    (h₀ : g (e K 0) 0 ≠ 0) (hx : ∀ i, X i → g (e K 0) i = 0) :
    g (e K 0) = g (e K 0) 0 • e K 0 := by
  apply on_line
  intro i hi
  rcases index_cases i with h | h | ⟨j, rfl⟩
  · exact (hi h).elim
  · exact hx i h
  · exact (pair_vanish hc hg 0 hx j).resolve_left h₀

theorem tangent (hc : Cubic c) (hg : Stab c g) {a : K} (ha : a ≠ 0)
    (h₀ : g (e K 0) = a • e K 0) (i : I) (hi : X i) (j : Y) :
    g (e K i) (y j) = 0 := by
  have he := preserve_zero hc hg (adj_X hi).2.2 (e K (y (bar j)))
  have ht : tri 0 (y (bar j)) (y j) :=
    (tri_zero _ _).mpr ⟨bar j, rfl, congrArg y (bar_bar j).symm⟩
  rw [h₀, form_smul₁, hc.2.2, form_extract hc ht] at he
  exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha)).resolve_left ((hc.1 _ _ _).mpr ht)

end MCV.Geo
