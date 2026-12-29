import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Common
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Jacobi
import Conjectures.LanglandsBridges.E7ExceptionalCriticalFlagConic.Radical

noncomputable section
open scoped Classical
namespace EFC

variable {K : Type} [Field K] {S : Finset L} {m n : Space K}

private theorem center_reg_iff {a : L} (ha : out a) :
    reg a ↔ a = theta ∨ Rt (a - theta) := by
  rw [reg, and_iff_right ha, rt_sub_iff ha.1 rt_theta, ip_comm, theta_ip]
  by_cases h : a = theta
  · subst a
    simp [theta]
  have hn : a ≠ -theta := by
    intro he
    have h6 := ha.2
    rw [he, Pi.neg_apply, show theta 6 = 1 by rfl] at h6
    omega
  have hi := (ip_bound rt_theta ha.1 h hn).2
  rw [theta_ip] at hi
  rw [or_iff_right h]
  omega

theorem ad_start_iff (hn : top n) :
    ad n (start K) = 0 ↔ ∀ a : L, reg a → coord n a = 0 := by
  rw [start, ad_rv_right n (rt_neg rt_theta), neg_eq_zero]
  constructor
  · intro h a ha
    rcases (center_reg_iff ha.1).mp ha with rfl | hr
    · have hc := congrArg (fun v : Space K => v.1 6) h
      change -(coord n (- -theta) * (((-theta) 6 : ℤ) : K)) = 0 at hc
      simpa only [neg_neg, Pi.neg_apply, show theta 6 = 1 by rfl, Int.cast_neg, Int.cast_one,
        mul_neg_one] using hc
    · have hc := congrArg (fun v : Space K => coord v (a - theta)) h
      change coord (rootOp K (-theta) n) (a - theta) = coord (0 : Space K) (a - theta) at hc
      rw [coord_rootOp _ _ hr, hn.1, charge_zero, neg_zero, ite_self, zero_add,
        sub_neg_eq_add, sub_add_cancel, coord_zero] at hc
      exact eq_zero_of_ne_zero_of_mul_left_eq_zero (sign_ne_zero K _ _) hc
  · intro h
    apply space_ext
    · intro i
      change -(coord n (- -theta) * (((-theta) i : ℤ) : K)) = 0
      have ht : reg theta := ⟨⟨rt_theta, rfl⟩, by decide⟩
      rw [neg_neg, h theta ht, zero_mul, neg_zero]
    · intro b hb
      have hc : coord n (b + theta) = 0 := by
        by_cases ho : out (b + theta)
        · apply h
          apply (center_reg_iff ho).mpr
          right
          rwa [add_sub_cancel_right]
        · exact hn.2 _ ho
      rw [coord_rootOp _ _ hb, hn.1, charge_zero, neg_zero, ite_self, sub_neg_eq_add, hc,
        mul_zero, zero_add, coord_zero]

private theorem center_e_six (i : Fin 6) : e i.castSucc 6 = 0 := by
  exact ite_eq_right (Fin.castSucc_ne_last i)

theorem top_ad_f (hn : top n) : top (ad (f K) n) := by
  rw [f, ad_sum, LinearMap.sum_apply]
  apply top_sum
  intro i _
  rw [ad_rv K (rt_neg (rt_e i.castSucc))]
  exact top_levi (rt_neg (rt_e _)) (by rw [Pi.neg_apply, center_e_six, neg_zero]) hn

theorem ad_f_start (K : Type) [Field K] : ad (f K) (start K) = 0 := by
  rw [f, ad_sum, LinearMap.sum_apply, start]
  apply Finset.sum_eq_zero
  intro i _
  have he : -e i.castSucc ≠ - -theta := by
    intro h
    have hc := congrFun h 6
    rw [neg_neg, Pi.neg_apply, center_e_six, show theta 6 = 1 by rfl] at hc
    omega
  have hr : ¬Rt (-theta + -e i.castSucc) := by
    rw [rt_add_iff (rt_neg rt_theta) (rt_neg (rt_e _)), ip_neg_left, ip_neg_right,
      neg_neg, theta_ip]
    unfold e
    split <;> omega
  rw [ad_rv_right _ (rt_neg rt_theta), rootOp_rv K (rt_neg rt_theta) (rt_neg (rt_e _)),
    ite_eq_right he, ite_eq_right hr, neg_zero]

theorem point_eq (hm : top m) (hn : top n)
    (he : ∀ a, reg a → coord m a = coord n a) : point m = point n := by
  have hs : ad m (start K) = ad n (start K) := by
    rw [← sub_eq_zero, ← LinearMap.sub_apply, ← ad_sub, ad_start_iff (top_sub hm hn)]
    intro a ha
    rw [coord_sub, he a ha, sub_self]
  have hc : ad m * ad n = ad n * ad m := by
    rw [← sub_eq_zero, ← ad_bracket_ring, ad_top hm hn, ad_zero]
  have hv : ad m (ad n (start K)) = ad n (ad m (start K)) :=
    LinearMap.congr_fun hc (start K)
  rw [point, point, expAct, expAct, hs, hv, hs]

private theorem center_move (hS : table S) (l : L → K) (hn : top n) :
    expAct (-n) (A S l) = f K + (rad S l + ad (f K) n) := by
  have h : ad (-n) (A S l) = ad (f K) n := by
    rw [A, map_add, ad_top (top_neg hn) (top_rad hS l), add_zero,
      ad_neg, LinearMap.neg_apply, ad_skew n (f K), neg_neg]
  rw [expAct, h, ad_top (top_neg hn) (top_ad_f hn), smul_zero, add_zero, A, add_assoc]

variable [CharP K 3]

theorem point_center (hS : table S) (l : L → K) (hn : top n) :
    ad (A S l) (point n) = 0 ↔
      ∀ a : L, reg a → l a + coord (ad (f K) n) a = 0 := by
  rw [← expAct_eq_zero_iff (top_neg hn), expAct_ad hS (top_neg hn), point, expAct_cancel hn,
    center_move hS l hn, ad_add, LinearMap.add_apply, ad_f_start, zero_add,
    ad_start_iff (top_add (top_rad hS l) (top_ad_f hn))]
  refine forall_congr' fun a => forall_congr' fun ha => ?_
  rw [coord_add, coord_rad hS l ha.1]

end EFC
