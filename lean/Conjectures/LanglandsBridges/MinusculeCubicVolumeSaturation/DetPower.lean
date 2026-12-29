import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Assembly
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Form
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Tensor
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Power
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.Evaluate
import Conjectures.LanglandsBridges.MinusculeCubicVolumeSaturation.HessPush

noncomputable section
open scoped Classical Matrix
namespace MCV
namespace DetExtraction

private def diagonal (c : Cub ℚ) (x : V ℚ) : P :=
  ∑ i, ∑ j, ∑ k, (x i * x j * x k) • push gen (qCub P c) ![i,j,k]

private def contraction (c : Cub ℚ) (x : V ℚ) : Mat P :=
  Matrix.of fun i j => ∑ k, x k • push gen (qCub P c) ![i,j,k]

private theorem diagonal_mem (c : Cub ℚ) (x : V ℚ) : diagonal c x ∈ R c := by
  change diagonal c x ∈ (R c).toSubmodule
  refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ ?_
  exact Algebra.subset_adjoin ⟨![i,j,k], rfl⟩

private theorem diagonal_eval (A : Mat ℚ) (c : Cub ℚ) (x : V ℚ) :
    ev A (diagonal c x) = form (push A c) x x x := by
  simp only [diagonal, form, map_sum, map_smul, ev_push_gen, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ring

private theorem contraction_eval (A : Mat ℚ) (c : Cub ℚ) (x : V ℚ) :
    ev A (contraction c x).det = (hess (push A c) x).det := by
  rw [AlgHom.map_det]
  apply congrArg Matrix.det
  ext i j
  change ev A (∑ k, x k • push gen (qCub P c) ![i,j,k]) = ∑ k, push A c ![i,j,k] * x k
  simp only [map_sum, map_smul, ev_push_gen, smul_eq_mul, mul_comm]

-- Equality on rational matrices lifts the Hessian identity to the polynomial ring.
private theorem contracted_identity {c : Cub ℚ} {α : ℚ} (hα : α ≠ 0)
    (hh : ∀ y : V ℚ, (hess c y).det = α * (form c y y y)^9) (x : V ℚ) :
    gen.det ^ 2 * diagonal c x ^ 9 = α⁻¹ • (contraction c x).det := by
  apply ev_ext
  intro A
  rw [map_mul, map_pow, ev_det, map_pow, diagonal_eval, map_smul, contraction_eval,
    hess_push, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hh, form_push,
    smul_eq_mul]
  field_simp

private theorem polar {c : Cub ℚ} (hs : Sym c) (x y z : V ℚ) :
    (6 : ℚ) * form c x y z =
      form c (x+y+z) (x+y+z) (x+y+z) - form c (x+y) (x+y) (x+y) -
      form c (x+z) (x+z) (x+z) - form c (y+z) (y+z) (y+z) +
      form c x x x + form c y y y + form c z z z := by
  simp only [form_add₁, form_add₂, form_add₃]
  rw [form_symm₁₂ hs z y x, form_symm₂₃ hs y z x, form_symm₁₂ hs y x z,
    form_symm₁₂ hs z x y, form_symm₂₃ hs x z y]
  ring

-- Sums of at most three basis vectors include all seven polarization terms.
private abbrev Idx := Option I × Option I × Option I

private def atom (a : Option I) : V ℚ := a.elim 0 (e ℚ)

private def vec (z : Idx) : V ℚ := atom z.1 + atom z.2.1 + atom z.2.2

private def family (c : Cub ℚ) (z : Idx) : P := diagonal c (vec z)

private def lines (c : Cub ℚ) : Submodule ℚ P := Submodule.span ℚ (Set.range (family c))

private theorem family_polar {c : Cub ℚ} (hs : Sym c) (i j k : I) :
    (6 : ℚ) • push gen (qCub P c) ![i,j,k] =
      family c (some i, some j, some k) - family c (some i, some j, none) -
      family c (some i, some k, none) - family c (some j, some k, none) +
      family c (some i, none, none) + family c (some j, none, none) +
      family c (some k, none, none) := by
  apply ev_ext
  intro A
  have hb (l : I) : A.transpose.mulVec (e ℚ l) = A l := by
    rw [Matrix.mulVec_transpose]
    simp [e]
    rfl
  rw [map_smul, smul_eq_mul, ev_push_gen, push_apply]
  simp only [map_add, map_sub, family,
    vec, atom, Option.elim_some, Option.elim_none, add_zero, diagonal_eval,
    form_push, Matrix.mulVec_add, hb]
  exact polar hs (A i) (A j) (A k)

private theorem component_mem {c : Cub ℚ} (hs : Sym c) (i j k : I) :
    push gen (qCub P c) ![i,j,k] ∈ lines c := by
  apply ((lines c).smul_mem_iff (by norm_num : (6 : ℚ) ≠ 0)).mp
  rw [family_polar hs]
  have h (z : Idx) : family c z ∈ lines c := Submodule.subset_span ⟨z, rfl⟩
  iterate 3 refine (lines c).add_mem ?_ (h _)
  iterate 3 refine (lines c).sub_mem ?_ (h _)
  exact h _

private theorem family_nonzero {c : Cub ℚ} (hc : Canon c) : ∃ z, family c z ≠ 0 := by
  by_contra! hz
  have hbot : lines c = ⊥ := by
    apply Submodule.span_eq_bot.mpr
    rintro _ ⟨z, rfl⟩
    exact hz z
  apply hc.2.2
  funext u
  have hu : ![u 0,u 1,u 2] = u := by funext t; fin_cases t <;> rfl
  have h := component_mem hc.1 (u 0) (u 1) (u 2)
  rw [hu, hbot, Submodule.mem_bot] at h
  have hev := congrArg (ev 1) h
  rw [ev_push_gen, push_one, map_zero] at hev
  exact hev

set_option maxRecDepth 2000 in
private theorem det_mem {c : Cub ℚ} (hs : Sym c) (x : V ℚ) :
    (contraction c x).det ∈ lines c ^ 27 := by
  have hm (i j : I) : contraction c x i j ∈ lines c := by
    rw [contraction, Matrix.of_apply]
    exact Submodule.sum_mem _ fun k _ => (lines c).smul_mem (x k) (component_mem hs i j k)
  rw [Matrix.det_apply]
  apply Submodule.sum_mem
  intro σ _
  apply Submodule.smul_of_tower_mem
  have hprod := prod_mem_power (lines c) Finset.univ (fun i => contraction c x (σ i) i)
    (fun i _ => hm (σ i) i)
  rw [Finset.card_univ, Fintype.card_fin] at hprod
  exact hprod

private theorem multiple_mem {c : Cub ℚ} (hs : Sym c) (hh : detHess c) (z : Idx) :
    gen.det ^ 2 * family c z ^ 9 ∈ lines c ^ 27 := by
  obtain ⟨α, hα, h⟩ := hh
  rw [family, contracted_identity hα h]
  exact Submodule.smul_mem _ _ (det_mem hs _)

end DetExtraction

open DetExtraction

set_option maxRecDepth 2000 in
theorem det_power {c : Cub ℚ} (hc : Canon c) (hh : detHess c) : DetPower c := by
  obtain ⟨m, hm, hp⟩ := power_mem (family c) (family_nonzero hc) (gen.det ^ 2)
    (multiple_mem hc.1 hh)
  have hsub : Algebra.adjoin ℚ (Set.range (family c)) ≤ R c := by
    apply Algebra.adjoin_le
    rintro _ ⟨z, rfl⟩
    exact diagonal_mem c (vec z)
  refine ⟨2 * m, by omega, ?_⟩
  have he : (fun A => ev A ((gen.det ^ 2)^m)) = detF ^ (2 * m) := by
    funext A
    simp only [map_pow, ev_det, Pi.pow_apply, detF, pow_mul]
  rw [← he]
  exact eval_mem (hsub hp)

end MCV
