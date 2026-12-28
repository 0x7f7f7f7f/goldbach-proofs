import Conjectures.GaussianBeal.KleinFull.Symbols

namespace GKlein.Ed

noncomputable section


section
open scoped ComplexConjugate

private def form (u v : ℂ) : ℂ := u^10 + 11 * u^5 * v^5 - v^10

private def hess (u v : ℂ) : ℂ :=
  u^20 - 228*u^15*v^5 + 494*u^10*v^10 + 228*u^5*v^15 + v^20

set_option maxHeartbeats 1500000 in
private theorem normZ_eq (P : Point) :
    ‖Z P‖ = 1728 * (‖P.u‖ * ‖P.v‖) * ‖form P.u P.v‖ := by
  have h : Z P = -(1728 * (P.u * P.v) * form P.u P.v) := by unfold Z form; ring
  rw [h, norm_neg]
  simp only [norm_mul, Complex.norm_ofNat]

set_option maxHeartbeats 1500000 in
private theorem normY_eq (P : Point) :
    ‖Y P‖ = 20736 * ‖hess P.u P.v‖ := by
  change ‖(-20736 : ℂ) * hess P.u P.v‖ = _
  simp only [norm_mul, norm_neg, Complex.norm_ofNat]

set_option maxHeartbeats 1500000 in
private theorem form_sq (a b : ℂ) :
    ‖a^2 + 11*a*b - b^2‖^2 =
    (‖a‖^2 + ‖b‖^2)^2 + 121 * (‖a‖ * ‖b‖)^2 -
      4 * (a * conj b).re^2 + 22 * (‖a‖^2 - ‖b‖^2) * (a * conj b).re := by
  rw [mul_pow]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]
  ring

set_option maxHeartbeats 1500000 in
private theorem form_sq' (u v : ℂ) :
    ‖form u v‖^2 = (‖u‖^10 + ‖v‖^10)^2 + 121 * (‖u‖ * ‖v‖)^10 -
      4 * (u^5 * conj (v^5)).re^2 +
        22 * (‖u‖^10 - ‖v‖^10) * (u^5 * conj (v^5)).re := by
  have h := form_sq (u^5) (v^5)
  rw [norm_pow, norm_pow] at h
  unfold form
  convert h using 1 <;> ring_nf

set_option maxHeartbeats 1500000 in
private theorem aligned (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    1728 * (a*b) * (a^10 - b^10 + 11*(a*b)^5) ≤ 320 * (a^2 + b^2)^6 := by
  have hp : 0 ≤ 5*a^4 + 3*a^3*b + 13*a^2*b^2 - 3*a*b^3 + 5*b^4 := by
    linarith only [show 0 ≤ 5*a^4 + 3*a^3*b + 10*a^2*b^2 + 2*b^4 by positivity,
      sq_nonneg (a*b - b^2), sq_nonneg (a*b), sq_nonneg (b^2)]
  have h := mul_nonneg (sq_nonneg (a^4 - 3*a^3*b - a^2*b^2 + 3*a*b^3 + b^4)) hp
  linear_combination 64*h

set_option maxHeartbeats 1500000 in
private theorem boundZord (u v : ℂ) (h : ‖v‖ ≤ ‖u‖) :
    1728 * (‖u‖ * ‖v‖) * ‖form u v‖ ≤ 320 * (‖u‖^2 + ‖v‖^2)^6 := by
  let a := ‖u‖
  let b := ‖v‖
  let r := (a*b)^5
  let w := (u^5 * conj (v^5)).re
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : 0 ≤ a^10 - b^10 := sub_nonneg.mpr (pow_le_pow_left₀ hb h 10)
  have hw : w ≤ r := by
    refine (Complex.re_le_norm _).trans_eq ?_
    rw [norm_mul, Complex.norm_conj, norm_pow, norm_pow, ← mul_pow]
  have hf : ‖form u v‖^2 = (a^10 - b^10)^2 + 125*r^2 -
      4*w^2 + 22*(a^10 - b^10)*w := by
    rw [form_sq']
    unfold w r a b
    ring
  by_cases e : 4*r ≤ 11*(a^10-b^10)
  · have hF : ‖form u v‖ ≤ a^10 - b^10 + 11*r := by
      apply le_of_sq_le_sq _ (by positivity)
      nlinarith only [hf, mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr hw), sq_nonneg (r-w)]
    exact (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1728*(a*b))).trans
      (aligned a b ha hb)
  · have hF : ‖form u v‖ ≤ (125/11:ℝ)*r := by
      apply le_of_sq_le_sq _ (by positivity)
      have he : (11 * (a^10 - b^10))^2 ≤ (4*r)^2 := by
        exact pow_le_pow_left₀ (by positivity) (le_of_not_ge e) 2
      linarith only [hf, he, sq_nonneg (4*w-11*(a^10-b^10))]
    have hl := pow_le_pow_left₀ (by positivity : 0 ≤ 2*(a*b))
      (show 2*(a*b) ≤ a^2+b^2 by linarith [sq_nonneg (a-b)]) 6
    refine (mul_le_mul_of_nonneg_left hF (by positivity : 0 ≤ 1728*(a*b))).trans ?_
    change 1728 * (a*b) * (125/11 * (a*b)^5) ≤ 320 * (a^2+b^2)^6
    linarith only [hl, show 0 ≤ (a*b)^6 by positivity]

set_option maxHeartbeats 1500000 in
theorem angleZ (P : Point) : ‖Z P‖ ≤ 321 * (len P)^6 := by
  rw [normZ_eq]
  unfold len
  refine le_trans (b := 320 * (‖P.u‖^2 + ‖P.v‖^2)^6) ?_
    (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
  rcases le_total ‖P.v‖ ‖P.u‖ with h | h
  · exact boundZord P.u P.v h
  · have t := boundZord P.v (-P.u) (by rwa [norm_neg])
    have e : form P.v (-P.u) = -form P.u P.v := by unfold form; ring
    rwa [norm_neg, e, norm_neg, mul_comm ‖P.v‖, add_comm] at t

set_option maxHeartbeats 1500000 in
private theorem ypoly (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    20736 * (a^20 + 228*a^15*b^5 + 494*a^10*b^10 + 228*a^5*b^15 + b^20) ≤
      24000 * (a^2 + b^2)^10 := by
  let t := (a-b)^2
  let d := a*b
  have ht : 0 ≤ t := sq_nonneg _
  have hd : 0 ≤ d := mul_nonneg ha hb
  have h : 0 ≤ 17*t^10 + 340*t^9*d + 4140*t^8*d^2 + 33600*t^7*d^3 +
      174300*t^6*d^4 + 550944*t^5*d^5 + 970440*t^4*d^6 + 773040*t^3*d^7 +
      119700*t^2*d^8 + 13600*t*d^9 + 25184*d^10 := by positivity
  unfold t d at h
  linear_combination 192*h

set_option maxHeartbeats 1500000 in
theorem angleY (P : Point) : ‖Y P‖ ≤ 24000 * (len P)^10 := by
  rw [normY_eq]
  refine le_trans ?_ (ypoly ‖P.u‖ ‖P.v‖ (norm_nonneg _) (norm_nonneg _))
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold hess
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add_left (norm_add_le _ _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _).trans ?_
  refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _) _).trans ?_
  simp only [norm_mul, Complex.norm_ofNat, norm_pow, le_refl]

set_option maxHeartbeats 1500000 in
private theorem lower_far (u v : ℂ) (h : 4*‖v‖ ≤ ‖u‖) :
    1000 * (‖u‖^2 + ‖v‖^2)^10 ≤ 20736 * ‖hess u v‖ := by
  let a := ‖u‖
  let b := ‖v‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have ht : b ≤ a/4 := by change 4*b ≤ a at h; linarith
  have e : a^20 ≤ ‖hess u v‖ + 228*a^15*b^5 + 494*a^10*b^10 + 228*a^5*b^15 + b^20 := by
    have e0 : u^20 = hess u v + 228*u^15*v^5 - 494*u^10*v^10 - 228*u^5*v^15 - v^20 := by
      unfold hess; ring
    change ‖u‖^20 ≤ _
    rw [← norm_pow, e0]
    refine (norm_sub_le _ _).trans ?_
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (norm_sub_le _ _) _) _).trans ?_
    refine (add_le_add_left (add_le_add_left (add_le_add_left (norm_add_le _ _) _) _) _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat, norm_pow, a, b, le_refl]
  have t : a^20 ≤ ‖hess u v‖ + 228*a^15*(a/4)^5 + 494*a^10*(a/4)^10 +
      228*a^5*(a/4)^15 + (a/4)^20 := by
    refine e.trans ?_
    gcongr
  have l : (a^2+b^2)^10 ≤ (a^2+(a/4)^2)^10 := by gcongr
  change 1000*(a^2+b^2)^10 ≤ _
  linarith only [l, t, show 0 ≤ a^20 by positivity]

set_option maxHeartbeats 1500000 in
private theorem lower_mid (u v : ℂ) (h : 2*‖v‖ ≤ ‖u‖) (h' : ‖u‖ ≤ 4*‖v‖) :
    64 * (‖u‖^2 + ‖v‖^2)^6 ≤ 1728 * (‖u‖*‖v‖) * ‖form u v‖ := by
  let a := ‖u‖
  let b := ‖v‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have ht : b ≤ a/2 := by change 2*b ≤ a at h; linarith
  have e : a^10 ≤ ‖form u v‖ + 11*a^5*b^5 + b^10 := by
    have e0 : u^10 = form u v - 11*u^5*v^5 + v^10 := by unfold form; ring
    change ‖u‖^10 ≤ _
    rw [← norm_pow, e0]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add_left (norm_sub_le _ _) _).trans ?_
    simp only [norm_mul, Complex.norm_ofNat, norm_pow, a, b, le_refl]
  have t : a^10 ≤ ‖form u v‖ + 11*a^5*(a/2)^5 + (a/2)^10 := by
    refine e.trans ?_; gcongr
  have l : (a^2+b^2)^6 ≤ (a^2+(a/2)^2)^6 := by gcongr
  have d : a/4 ≤ b := by change a ≤ 4*b at h'; linarith
  have f : 1728 * (a*(a/4)) * ‖form u v‖ ≤ 1728 * (a*b) * ‖form u v‖ := by gcongr
  refine le_trans ?_ f
  change 64*(a^2+b^2)^6 ≤ _
  linarith only [l, mul_le_mul_of_nonneg_left t (sq_nonneg a), show 0 ≤ a^12 by positivity]

set_option maxHeartbeats 1500000 in
private theorem lower_near (u v : ℂ) (h : ‖u‖ ≤ 2*‖v‖) (h' : ‖v‖ ≤ ‖u‖)
    (hf : 1728 * (‖u‖*‖v‖) * ‖form u v‖ < 64 * (‖u‖^2 + ‖v‖^2)^6) :
    1000 * (‖u‖^2 + ‖v‖^2)^10 ≤ 20736 * ‖hess u v‖ := by
  let d := ‖u‖*‖v‖
  let L := ‖u‖^2 + ‖v‖^2
  have hd : 0 ≤ d := by unfold d; positivity
  have hL : 0 ≤ L := by unfold L; positivity
  have hl : L ≤ 5/2*d := by
    unfold L d
    linarith only [mul_nonneg (sub_nonneg.mpr h)
      (show 0 ≤ 2*‖u‖-‖v‖ by linarith [norm_nonneg u])]
  change 1728 * d * ‖form u v‖ < 64 * L^6 at hf
  have hpos : 0 < d := by
    by_contra! h0
    have e : d = 0 := le_antisymm h0 hd
    have e' : L = 0 := by linarith
    rw [e, e'] at hf
    norm_num at hf
  have hF : ‖form u v‖ ≤ 46/5*d^5 := by
    apply le_of_mul_le_mul_left _ hpos
    linarith only [hf, pow_le_pow_left₀ hL hl 6, show 0 ≤ d^6 by positivity]
  have eq : 3125 * d^10 ≤ ‖hess u v‖ + ‖form u v‖^2 + 250*d^5*‖form u v‖ := by
    have ee : 3125 * (u*v)^10 = hess u v - (form u v)^2 + 250 * (u*v)^5 * form u v := by
      unfold hess form; ring
    have ee' := (norm_add_le (hess u v - (form u v)^2) (250 * (u*v)^5 * form u v)).trans
      (add_le_add_left (norm_sub_le _ _) _)
    rw [← ee] at ee'
    simpa only [norm_mul, Complex.norm_ofNat, norm_pow, d] using ee'
  have t : 3125*d^10 ≤ ‖hess u v‖ + (46/5*d^5)^2 + 250*d^5*(46/5*d^5) := by
    refine eq.trans ?_; gcongr
  change 1000 * L^10 ≤ _
  linarith only [t, pow_le_pow_left₀ hL hl 10, show 0 ≤ d^10 by positivity]

set_option maxHeartbeats 1500000 in
private theorem lower_ord (u v : ℂ) (h : ‖v‖ ≤ ‖u‖) :
    10^9 * (‖u‖^2 + ‖v‖^2)^30 ≤
      max ((1728 * (‖u‖*‖v‖) * ‖form u v‖)^5) ((20736 * ‖hess u v‖)^3) := by
  by_cases f : 64 * (‖u‖^2 + ‖v‖^2)^6 ≤ 1728 * (‖u‖*‖v‖) * ‖form u v‖
  · apply le_max_of_le_left
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) f 5)
    rw [mul_pow, ← pow_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  apply le_max_of_le_right
  have hh : 1000 * (‖u‖^2 + ‖v‖^2)^10 ≤ 20736 * ‖hess u v‖ := by
    rcases le_total (4*‖v‖) ‖u‖ with h₁ | h₁
    · exact lower_far u v h₁
    rcases le_total (2*‖v‖) ‖u‖ with h₂ | h₂
    · exact (f (lower_mid u v h₂ h₁)).elim
    · exact lower_near u v h₂ h (lt_of_not_ge f)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hh 3)
  rw [mul_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

set_option maxHeartbeats 1500000 in
theorem angleLow (P : Point) :
    10^9 * (len P)^30 ≤ max (‖Z P‖^5) (‖Y P‖^3) := by
  rw [normZ_eq, normY_eq]
  unfold len
  rcases le_total ‖P.v‖ ‖P.u‖ with h | h
  · exact lower_ord P.u P.v h
  · have t := lower_ord P.v (-P.u) (by rwa [norm_neg])
    have ef : form P.v (-P.u) = -form P.u P.v := by unfold form; ring
    have eh : hess P.v (-P.u) = hess P.u P.v := by unfold hess; ring
    rwa [norm_neg, ef, norm_neg, eh, mul_comm ‖P.v‖, add_comm] at t

end
end
end GKlein.Ed
