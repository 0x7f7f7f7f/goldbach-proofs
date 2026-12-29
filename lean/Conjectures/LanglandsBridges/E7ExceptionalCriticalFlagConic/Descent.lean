import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Positive
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Conjugate
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Bounds

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] {S : Finset L} {a b : L} {g : Op K}

private def leading (v : Space K) : Prop :=
  v.1 = 0 ∧ (∀ a : L, 0 ≤ level a → coord v a = 0) ∧
    ∀ i : Fin 6, coord v (-e i.castSucc) = 1

private theorem levi_zero (i : Fin 6) : (-e i.castSucc) 6 = 0 := by
  have h : i.castSucc ≠ (6 : I) := Fin.castSucc_ne_last i
  simp [e, h]

private theorem levi_level (i : Fin 6) : level (-e i.castSucc) = -1 := by
  rw [level, ht_neg, ht_e, levi_zero]
  norm_num

private theorem coord_other (K : Type) [Field K] (h : b ≠ a) : coord (rv K a) b = 0 := by
  by_cases hb : Rt b
  · rw [coord_rv K a hb, ite_eq_right h]
  · exact coord_not _ hb

private theorem leading_A (hS : table S) (l : L → K) : leading (A S l) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [A, f, rad, Prod.fst_sum, rv]
  · intro y hy
    rw [A, coord_add, f, rad, coord_sum, coord_sum]
    suffices h : ∑ i : Fin 6, coord (rv K (-e i.castSucc)) y = 0 by
      rw [h, zero_add]
      refine Finset.sum_eq_zero fun a ha => ?_
      have ho := (hS a).mp ha
      have hn := (level_neg_iff ho.1).mpr (Or.inl ho)
      have hne : y ≠ a := fun he => hn.not_ge (he ▸ hy)
      rw [coord_smul, coord_other K hne, mul_zero]
    refine Finset.sum_eq_zero fun i _ => coord_other K ?_
    intro he
    rw [he, levi_level] at hy
    omega
  · intro i
    have hr : coord (rad S l) (-e i.castSucc) = 0 := by
      rw [rad, coord_sum]
      refine Finset.sum_eq_zero fun a ha => ?_
      have hne : -e i.castSucc ≠ a := by
        intro he
        have hz := ((hS a).mp ha).2
        rw [← he, levi_zero] at hz
        omega
      rw [coord_smul, coord_other K hne, mul_zero]
    rw [A, coord_add, hr, add_zero, f, coord_sum, Finset.sum_eq_single i]
    · rw [coord_rv K _ (rt_neg (rt_e i.castSucc)), ite_eq_left rfl]
    · intro j _ hji
      apply coord_other
      intro he
      have hi := congrFun (neg_inj.mp he) j.castSucc
      simp [e, Ne.symm hji] at hi
    · simp

private theorem leading_step (hn : level a < 0) (t : K) {v : Space K} (hv : leading v) :
    leading (x a t v) := by
  have ho : coord v (-a) = 0 := by
    apply hv.2.1
    unfold level at hn ⊢
    rw [ht_neg, Pi.neg_apply]
    omega
  have hc (y : L) (hy : -1 ≤ level y) : coord (x a t v) y = coord v y := by
    by_cases hr : Rt y
    · have hs : coord v (y - a) = 0 := by
        apply hv.2.1
        unfold level at hn hy ⊢
        rw [Pi.sub_apply, sub_eq_add_neg y a, ht_add, ht_neg]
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
    exact (hc _ (levi_level i).ge).trans (hv.2.2 i)

private theorem leading_lowest (hb : Rt b) {v : Space K} (hv : leading v)
    (hc : ad v (rv K b) = 0) (i : Fin 6) : ip (e i.castSucc) b ≤ 0 := by
  rw [ad_rv_right _ hb, neg_eq_zero] at hc
  by_contra! hp
  have hne : b ≠ e i.castSucc := by
    intro he
    have hi := congrArg (fun w : Space K => w.1 i.castSucc) hc
    change -(coord v (-b) * (b i.castSucc : K)) = 0 at hi
    rw [he, hv.2.2 i] at hi
    simp [e] at hi
  have hop : b ≠ -e i.castSucc := by
    intro he
    rw [he, ip_neg_right, ip_self (rt_e _)] at hp
    omega
  have hbound := (ip_bound (rt_e i.castSucc) hb hne hop).2
  have hr : Rt (b - e i.castSucc) := by
    rw [rt_sub_iff hb (rt_e _), ip_comm]
    omega
  have hz : coord (rootOp K b v) (b - e i.castSucc) = 0 := by rw [hc, coord_zero]
  have hs : (b - e i.castSucc) - b = -e i.castSucc := by abel
  rw [coord_rootOp b v hr, hv.1, charge_zero, neg_zero, ite_self, zero_add, hs,
    hv.2.2 i, mul_one] at hz
  exact sign_ne_zero K b _ hz

variable [CharP K 3]

private theorem lower_lowest (hb : Rt b) (hg : g ∈ lower (x (K := K)))
    (v : Space K) (hv : leading v) (hc : ad v (g (rv K b)) = 0) :
    ∀ i : Fin 6, ip (e i.castSucc) b ≤ 0 := by
  unfold lower at hg
  induction hg using Submonoid.closure_induction_left generalizing v with
  | one => exact leading_lowest hb hv hc
  | mul_left z hz q _ ih =>
    obtain ⟨a, ha, hn, t, rfl⟩ := hz
    apply ih (x a (-t) v) (leading_step hn (-t) hv)
    change ad v (x a t (q (rv K b))) = 0 at hc
    have hm := congrArg (x a (-t)) hc
    rwa [map_zero, ← mul_apply_eq_comp, x_ad ha, mul_apply_eq_comp,
      ← mul_apply_eq_comp (x a (-t)) (x a t), x_add a ha, neg_add_cancel, x_zero,
      one_apply_eq_self] at hm

theorem cell_lowest (hS : table S) (l : L → K) (hb : Rt b)
    (hg : g ∈ lower (x (K := K))) (hc : ad (A S l) (g (rv K b)) = 0) :
    ∀ i : Fin 6, ip (e i.castSucc) b ≤ 0 :=
  lower_lowest hb hg _ (leading_A hS l) hc

end EFC
