import Mathlib
import Conjectures.LanglandsBridges.PureStepCriticalFlags.Coordinates

/- The reverse implication of the linear critical equations. -/

namespace CriticalE6

open PureCalc

variable {k : Type} [Field k] (l s b r u a p t q : k)

private lemma lin_shape_flip (d : D) (hd : root d) :
    cf (flip d) (shape l s b r u a p t q) = cf d (shape l s b r u a p t q) := by
  have fe (w : D) : cf (flip d) (E w : M k) = cf d (E (flip w)) := by
    have h : flip d = w ↔ d = flip w := by
      constructor <;> intro h
      · rw [← h, inv_flip]
      · rw [h, inv_flip]
    rw [cf_E _ _ (flip_root d hd), cf_E _ _ hd]
    simp only [h]
  simp only [shape,map_add,map_smul,cf_H,fe]
  rw [show flip (-θ) = -θ by decide, show flip θ = θ by decide, show flip (e 1) = e 1 by decide,
    show flip (-(![3,1,2,1,2,1] : D)) = -(![3,1,2,1,2,1] : D) by decide,
    show flip (-(![2,1,2,1,1,0] : D)) = -(![2,1,1,0,2,1] : D) by decide,
    show flip (-(![2,1,1,0,2,1] : D)) = -(![2,1,2,1,1,0] : D) by decide,
    show flip (-(![2,1,1,1,1,1] : D)) = -(![2,1,1,1,1,1] : D) by decide,
    show flip (-(![1,0,1,1,1,1] : D)) = -(![1,0,1,1,1,1] : D) by decide,
    show flip (-(![1,0,1,0,1,0] : D)) = -(![1,0,1,0,1,0] : D) by decide,
    show flip (-(![1,0,1,1,0,0] : D)) = -(![1,0,0,0,1,1] : D) by decide,
    show flip (-(![1,0,0,0,1,1] : D)) = -(![1,0,1,1,0,0] : D) by decide,
    show flip (![1,1,1,0,1,0] : D) = (![1,1,1,0,1,0] : D) by decide,
    show flip (![1,1,1,1,0,0] : D) = (![1,1,0,0,1,1] : D) by decide,
    show flip (![1,1,0,0,1,1] : D) = (![1,1,1,1,0,0] : D) by decide]
  simp only [smul_add]
  abel


private noncomputable def trip (d : D) : M k →ₗ[k] k := cf (e 0 - d) + cf (e 2 - d) + cf (e 3 - d)
private def hit (d z : D) : k := if d = z then 1 else 0

private lemma trip_vanish (d : D) (hd : root d) (i : Fin 6) (z : D)
    (hn : PureCalc.norm (e i - z) ≠ 1) : cf (e i-d) (E z : M k) = 0 := by
  have hne : e i - d ≠ z := by
    intro h
    have he : e i - z = d := by rw [← h, sub_sub_cancel]
    exact hn ((norm_root _).mpr (he ▸ hd))
  by_cases h : root (e i - d)
  · rw [cf_E _ _ h, ite_eq_right hne]
  exact cf_nonroot _ h _

private lemma trip_hit (d : D) (i : Fin 6) (z : D) (hz : root z) (w : D)
    (hw : e i - z = w) : cf (e i-d) (E z : M k) = hit d w := by
  unfold hit
  subst w
  by_cases h : e i - d = z
  · have he : d = e i - z := by rw [← h,sub_sub_cancel]
    rw [ite_eq_left he, h, cf_E _ _ hz, ite_eq_left rfl]
  rw [ite_eq_right (show d ≠ e i - z from fun he => h (by rw [he, sub_sub_cancel]))]
  by_cases hm : root (e i-d)
  · rw [cf_E _ _ hm,ite_eq_right h]
  exact cf_nonroot _ hm _

private lemma trip_none (d : D) (hd : root d) (z : D)
    (hn : PureCalc.norm (e 0-z) ≠ 1 ∧ PureCalc.norm (e 2-z) ≠ 1 ∧ PureCalc.norm (e 3-z) ≠ 1) :
    trip d (E z : M k) = 0 := by
  simp only [trip, LinearMap.add_apply, trip_vanish d hd 0 z hn.1,
    trip_vanish d hd 2 z hn.2.1, trip_vanish d hd 3 z hn.2.2, add_zero]

private lemma trip_two (d : D) (hd : root d) (z w : D) (hz : PureCalc.norm z = 1)
    (hn : PureCalc.norm (e 0-z) ≠ 1 ∧ e 2-z = w ∧ PureCalc.norm (e 3-z) ≠ 1) :
    trip d (E z : M k) = hit d w := by
  have hr := (norm_root _).mp hz
  simp only [trip, LinearMap.add_apply, trip_vanish d hd 0 z hn.1,
    trip_hit d 2 z hr w hn.2.1, trip_vanish d hd 3 z hn.2.2, add_zero, zero_add]

private lemma trip_three (d : D) (hd : root d) (z w : D) (hz : PureCalc.norm z = 1)
    (hn : PureCalc.norm (e 0-z) ≠ 1 ∧ PureCalc.norm (e 2-z) ≠ 1 ∧ e 3-z = w) :
    trip d (E z : M k) = hit d w := by
  have hr := (norm_root _).mp hz
  simp only [trip, LinearMap.add_apply, trip_vanish d hd 0 z hn.1,
    trip_vanish d hd 2 z hn.2.1, trip_hit d 3 z hr w hn.2.2, zero_add]


private def hits (d z : D) : k := hit d z + hit d (flip z)

private lemma hits_flip (d z : D) : (hits (flip d) z : k) = hits d z := by
  have he (x : D) : flip d = x ↔ d = flip x := by
    constructor <;> intro h
    · rw [← h,inv_flip]
    · rw [h,inv_flip]
  simp only [hits,hit,he,inv_flip]
  rw [add_comm]

private lemma hits_fix (d z : D) (hd : flip d = d) (hz : flip z ≠ z) : (hits d z : k) = 0 := by
  have h₁ : d ≠ z := by rintro rfl; exact hz hd
  have h₂ : d ≠ flip z := by
    intro h
    apply hz
    rw [h,inv_flip] at hd
    exact hd.symm
  simp [hits,hit,h₁,h₂]

set_option maxHeartbeats 600000 in
private lemma trip_eval (d : D) (hd : root d) :
    psi (br (E d) (shape l s b r u a p t q)) =
      b * hits d (pureR 211121) + u * hits d (pureR 101110) + p * hits d (-pureR 110010) := by
  let Y := shape l s b r u a p t q
  have hpair (i : Fin 6) (hi : i ≠ 1) : (if e i = d then pair d Y else 0) = 0 := by
    split
    · rename_i he
      subst d
      simp only [Y, shape, map_add,map_smul,pair_E,pair_H,smul_zero,zero_add]
      rw [b_symm, b_theta, e, ite_eq_right (Ne.symm hi), Int.cast_zero,smul_zero]
    · rfl
  have h0 : psi (br (E d) Y) = trip d Y := by
    rw [psi,cf_br_E _ _ (root_e 0) hd,cf_br_E _ _ (root_e 2) hd,cf_br_E _ _ (root_e 3) hd,
      hpair 0 (by decide),hpair 2 (by decide),hpair 3 (by decide),add_zero,add_zero,add_zero]
    rfl
  change psi (br (E d) Y) = _
  rw [h0]
  have ht : trip d (H θ : M k) = 0 := by simp [trip,cf_H]
  have hf₁ : pureR 212111 = flip (pureR 211121) := by decide
  have hf₂ : pureR 101011 = flip (pureR 101110) := by decide
  have hf₃ : -pureR 111000 = flip (-pureR 110010) := by decide
  simp only [Y,shape,map_add,map_smul,smul_eq_mul,ht,
    trip_none d hd (-θ) (by decide),
    trip_none d hd (-(![3,1,2,1,2,1] : D)) (by decide),
    trip_none d hd (-(![2,1,2,1,1,0] : D)) (by decide),
    trip_three d hd (-(![2,1,1,0,2,1] : D)) (pureR 211121) (by decide) (by decide),
    trip_two d hd (-(![2,1,1,1,1,1] : D)) (pureR 212111) (by decide) (by decide),
    trip_none d hd (-(![1,0,1,1,1,1] : D)) (by decide),
    trip_three d hd (-(![1,0,1,0,1,0] : D)) (pureR 101110) (by decide) (by decide),
    trip_none d hd (-(![1,0,1,1,0,0] : D)) (by decide),
    trip_two d hd (-(![1,0,0,0,1,1] : D)) (pureR 101011) (by decide) (by decide),
    trip_none d hd (e 1) (by decide),
    trip_two d hd (![1,1,1,0,1,0] : D) (-pureR 110010) (by decide) (by decide),
    trip_three d hd (![1,1,1,1,0,0] : D) (-pureR 111000) (by decide) (by decide),
    trip_none d hd (![1,1,0,0,1,1] : D) (by decide),
    trip_none d hd θ (by decide),
    hf₁,hf₂,hf₃,hits,mul_zero,zero_add,add_zero]

variable [CharP k 2]

private lemma lin_shape_rows (d : D) (hd : root d) :
    psi (if flip d = d then br (E d) (shape l s b r u a p t q)
      else br (E d) (shape l s b r u a p t q) + br (E (flip d)) (shape l s b r u a p t q)) = 0 := by
  by_cases he : flip d = d
  · rw [ite_eq_left he,trip_eval _ _ _ _ _ _ _ _ _ d hd,
      hits_fix d (pureR 211121) he (by decide),hits_fix d (pureR 101110) he (by decide),
      hits_fix d (-pureR 110010) he (by decide)]
    simp
  have hadd (x y : M k) : psi (x+y) = psi x+psi y := by simp only [psi,map_add]; abel
  rw [ite_eq_right he,hadd,trip_eval _ _ _ _ _ _ _ _ _ d hd,
    trip_eval _ _ _ _ _ _ _ _ _ _ (flip_root _ hd)]
  simp only [hits_flip, CharTwo.add_self_eq_zero]


theorem lin_of_shape : lin (shape l s b r u a p t q) := by
  let Y := shape l s b r u a p t q
  have h0 : cf (e 0) Y = 0 := by
    unfold Y
    rw [cf_shape _ _ _ _ _ _ _ _ _ _ (root_e 0), show pack (e 0) = 100000 by rfl, fs_p100000]
  have h2 : cf (e 2) Y = 0 := by
    unfold Y
    rw [cf_shape _ _ _ _ _ _ _ _ _ _ (root_e 2), show pack (e 2) = 1000 by rfl, fs_p1000]
  have h3 : cf (e 3) Y = 0 := by
    unfold Y
    rw [cf_shape _ _ _ _ _ _ _ _ _ _ (root_e 3), show pack (e 3) = 100 by rfl, fs_p100]
  change lin Y
  refine ⟨?_,lin_shape_flip l s b r u a p t q,?_,?_,?_⟩
  · simp [Y,shape,E,H,θ]
  · simp [psi,h0,h2,h3]
  · intro d hd
    exact lin_shape_rows l s b r u a p t q d hd
  · intro h _ _
    simp only [psi,pure_tor_cf,h0,h2,h3,mul_zero,add_zero]

end CriticalE6
