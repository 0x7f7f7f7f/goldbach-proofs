import Conjectures.GaussianBeal.QuarticSevenHigh.Forms

namespace GQ7H

def Shortest (j k l n : ℂ) : Prop :=
  ∀ r s : G, IsCoprime r s →
    ‖j‖^2 + ‖k‖^2 ≤ ‖j*(r:ℂ)+l*(s:ℂ)‖^2 + ‖k*(r:ℂ)+n*(s:ℂ)‖^2

set_option maxHeartbeats 1600000 in
theorem uAt_square (f : Form) (r s : G) :
    UAt f r s ^ 2 = 4*H f r s^3 + Disc f * V f r s^2 := by
  unfold UAt J H Disc V
  ring

namespace Least

private theorem castN (z : G) : (N z : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
  have hz : (z.norm : ℝ) = ‖(z : ℂ)‖ ^ 2 := by
    rw [GaussianInt.intCast_real_norm, Complex.normSq_eq_norm_sq]
  calc
    (N z : ℝ) = |(z.norm : ℝ)| := by
      unfold N
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    _ = ‖(z : ℂ)‖ ^ 2 := by rw [hz, abs_of_nonneg (sq_nonneg _)]

private theorem length_id (c : G) (f : Form) (hD : Disc f = 4*c) (δ : ℂ)
    (hd : δ^2 = (c:ℂ)) (r s : G) (x y : ℂ)
    (hh : (H f r s : ℂ) = x*y) (hv : 2*δ*(V f r s:ℂ) = x^3-y^3) :
    2*(‖x‖^2+‖y‖^2)^3 =
      (N (UAt f r s) : ℝ) + 4*‖δ‖^2*(N (V f r s) : ℝ) +
        6*(‖x‖^2+‖y‖^2)*(N (H f r s) : ℝ) := by
  have hsq : (UAt f r s:ℂ)^2 = (x^3+y^3)^2 := by
    calc
      _ = ((4*H f r s^3 + Disc f * V f r s^2 : G) : ℂ) := by
        rw [← uAt_square, map_pow]
      _ = 4*(x*y)^3 + (2*δ*(V f r s:ℂ))^2 := by
        rw [hD]
        simp only [map_add, map_mul, map_pow, map_ofNat, hh, ← hd]
        ring
      _ = _ := by rw [hv]; ring
  have hu : ‖(UAt f r s:ℂ)‖ = ‖x^3+y^3‖ := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
    · rw [h]
    · rw [h, norm_neg]
  have hn : ‖x^3-y^3‖^2 = 4*‖δ‖^2*‖(V f r s:ℂ)‖^2 := by
    rw [← hv, norm_mul, norm_mul, show ‖(2:ℂ)‖ = 2 by norm_num]
    ring
  rw [castN, castN, castN, hu, ← hn, parallelogram_law_with_norm ℝ,
      hh, norm_mul, norm_pow, norm_pow]
  ring

private theorem compare (x y z B A : ℝ) (hp : 0 ≤ x) (hl : x ≤ y)
    (hz : 0 ≤ z) (hm : 4*z ≤ y^2) (he : 2*y^3 = B + A + 6*y*z) :
    2*x^3 ≤ B + A + 6*x*z := by
  have hu : 0 ≤ y^2 + y*x + x^2 - 3*z := by
    linarith only [mul_nonneg (hp.trans hl) hp, sq_nonneg x, hz, hm]
  nlinarith only [he, mul_nonneg (sub_nonneg.mpr hl) hu]

theorem make (c : G) (f : Form) (hD : Disc f = 4*c) (δ j k l n : ℂ)
    (hd : δ^2 = (c:ℂ))
    (hlen : (‖j‖^2+‖k‖^2)^2 ≤ 2*‖-2*δ‖^2)
    (hmin : Shortest j k l n)
    (ev : ∀ r s : G,
      (H f r s : ℂ) = (j*(r:ℂ)+l*(s:ℂ))*(k*(r:ℂ)+n*(s:ℂ)) ∧
      2*δ*(V f r s:ℂ) = (j*(r:ℂ)+l*(s:ℂ))^3 - (k*(r:ℂ)+n*(s:ℂ))^3) :
    Minimal c f := by
  have hp : 0 ≤ ‖j‖^2 + ‖k‖^2 := by positivity
  refine ⟨‖δ‖^2, ‖j‖^2+‖k‖^2, sq_nonneg _, ?_, hp, ?_, ?_, ?_⟩
  · rw [castN, ← hd, norm_pow]
  · refine hlen.trans (le_of_eq ?_)
    rw [norm_mul, norm_neg, show ‖(2:ℂ)‖ = 2 by norm_num]
    ring
  · have hh : H f 1 0 = M f := by simp [H, M]
    have hv : V f 1 0 = f.a := by simp [V]
    have hu : UAt f 1 0 = U2 f := by simp [UAt, J, V, U2]; ring
    obtain ⟨he,ve⟩ := ev 1 0
    have h := length_id c f hD δ hd 1 0 _ _ he ve
    rw [hu, hv, hh] at h
    simpa only [map_one, map_zero, mul_one, mul_zero, add_zero] using h
  · intro r s hcop
    obtain ⟨he,ve⟩ := ev r s
    have h := length_id c f hD δ hd r s _ _ he ve
    refine compare _ _ _ _ _ hp (hmin r s hcop) (by positivity) ?_ h
    rw [castN, he, norm_mul]
    exact (by
      nlinarith only [sq_nonneg (‖j*(r:ℂ)+l*(s:ℂ)‖^2 - ‖k*(r:ℂ)+n*(s:ℂ)‖^2)])

theorem transfer {c : G} {f g : Form} (h : Minimal c f)
    (hd : Disc g = Disc f) (hu : N (U2 g) = N (U2 f))
    (ha : N g.a = N f.a) (hm : N (M g) = N (M f))
    (ht : ∀ r s : G, IsCoprime r s → ∃ p q : G, IsCoprime p q ∧
      V g r s = V f p q ∧ H g r s = H f p q) : Minimal c g := by
  obtain ⟨C,L,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨C,L,h₁,h₂,h₃,h₄,by rw [hu,ha,hm]; exact h₅,?_⟩
  intro r s hcop
  obtain ⟨p,q,hpq,hv,hh⟩ := ht r s hcop
  have usq : UAt g r s ^ 2 = UAt f p q ^ 2 := by
    rw [uAt_square, uAt_square, hv, hh, hd]
  have uh : N (UAt g r s) = N (UAt f p q) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp usq with e | e
    · rw [e]
    · simp only [e, N, Zsqrtd.norm_neg]
  rw [uh, hv, hh]
  exact h₆ p q hpq

end Least

end GQ7H
