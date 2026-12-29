import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Common
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Positive
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.Elementary
import Conjectures.LanglandsBridges.E8IntegralCartanObstruction.BruhatDefs

noncomputable section
open scoped Classical
namespace EIC

variable {K : Type} [CommRing K]

private theorem cut_step (κ : I → ℕ) (d : ℤ) (hd : 0 ≤ d) {a : L}
    (ha : Rt a) (hn : ht a < 0) (t : K) {v : Space K} (hv : cut κ d v) :
    cut κ d (x a t v) := by
  intro y hy hw
  have hwa : wt κ a ≤ 0 :=
    Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (rt_neg_coord ha hn i) (Int.natCast_nonneg _)
  have hne : y ≠ a := by
    intro he
    rw [he] at hw
    omega
  have hs : coord v (y - a) = 0 := by
    by_cases hr : Rt (y - a)
    · apply hv _ hr
      rw [sub_eq_add_neg, wt_add, wt_neg]
      omega
    · exact coord_not _ hr
  simp [x_apply, coord_rootOp a v hy, coord_rv K a hy, hne, hs, hv y hy hw]

theorem lower_cut (κ : I → ℕ) (d : ℤ) (hd : 0 ≤ d)
    (b : Op K) (hb : b ∈ lower (x (K := K))) (v : Space K) :
    cut κ d (b v) ↔ cut κ d v := by
  unfold lower at hb
  induction hb using Submonoid.closure_induction generalizing v with
  | mem g hg =>
    obtain ⟨a, ha, hn, t, rfl⟩ := hg
    refine ⟨fun h => ?_, cut_step κ d hd ha hn t⟩
    have h' := cut_step κ d hd ha hn (-t) h
    rwa [← mul_apply_eq_comp, x_add a ha, neg_add_cancel, x_zero, one_apply_eq_self] at h'
  | one => rfl
  | mul g h _ _ hg hh =>
    rw [mul_apply_eq_comp]
    exact (hg _).trans (hh _)

private def simpleSupport (v : Space K) : Prop :=
  v.1 = 0 ∧ (∀ a : L, 0 ≤ ht a → coord v a = 0) ∧ ∀ i, coord v (-e i) = 1

private theorem xi_support (K : Type) [CommRing K] : simpleSupport (xi K) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [xi, Prod.fst_sum, rv]
  · intro a ha
    rw [xi, coord_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hr : Rt a
    · have hne : a ≠ -e i := by
        intro he
        rw [he, ht_neg, ht_e] at ha
        omega
      rw [coord_rv K _ hr, ite_eq_right hne]
    · exact coord_not _ hr
  · intro i
    rw [xi, coord_sum, Finset.sum_eq_single i]
    · rw [coord_rv K _ (rt_neg (rt_e i)), ite_eq_left rfl]
    · intro j _ hji
      have hne : -e i ≠ -e j := by
        intro he
        have hj := congrFun (neg_inj.mp he) j
        simp [e, Ne.symm hji] at hj
      rw [coord_rv K _ (rt_neg (rt_e i)), ite_eq_right hne]
    · simp

private theorem step_support {a : L} (hn : ht a < 0) (t : K)
    {v : Space K} (hv : simpleSupport v) : simpleSupport (x a t v) := by
  have ho : coord v (-a) = 0 := hv.2.1 _ (by rw [ht_neg]; omega)
  have hc (y : L) (hy : -1 ≤ ht y) : coord (x a t v) y = coord v y := by
    by_cases hr : Rt y
    · have hs : coord v (y - a) = 0 := by
        apply hv.2.1
        rw [sub_eq_add_neg, ht_add, ht_neg]
        omega
      simp [x_apply, coord_rootOp a v hr, hv.1, ho, hs]
    · rw [coord_not _ hr, coord_not _ hr]
  refine ⟨?_, ?_, ?_⟩
  · funext i
    rw [x_apply, ho, zero_smul, smul_zero, add_zero]
    change v.1 i + t * -(coord v (-a) * (a i : K)) = 0
    simp [hv.1, ho]
  · intro y hy
    exact (hc y (by omega)).trans (hv.2.1 y hy)
  · intro i
    exact (hc (-e i) (by rw [ht_neg, ht_e])).trans (hv.2.2 i)

theorem lower_simple (b : Op K) (hb : b ∈ lower (x (K := K))) (i : I) :
    coord (b (xi K)) (-e i) = 1 := by
  suffices simpleSupport (b (xi K)) from this.2.2 i
  unfold lower at hb
  induction hb using Submonoid.closure_induction_left with
  | one => exact xi_support K
  | mul_left g hg h _ ih =>
    obtain ⟨a, _, hn, t, rfl⟩ := hg
    exact step_support hn t ih

end EIC
