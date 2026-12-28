import Conjectures.GaussianBeal.KleinFull.Metric

namespace GKlein.Cub.Tiny

def test (c : G) (f : Form) (r : G) (k : ℕ) : Bool :=
  let S := 64
  let Cl := Nat.sqrt (N c * S^2)
  let Cu := Cl + 1
  let t := if k = 0 then Nat.sqrt (8*Cu*S) + 1 else k
  decide (0 < N c ∧ 0 < N f.a ∧
    2*t^3 < S^3*N (U2 f) + 4*Cl*S^2*N f.a + 6*t*S^2*N (M f) ∧
    (8*Cu*S ≤ t^2 ∨
      S^3*N (UAt f r 1) + 4*Cu*S^2*N (V f r 1) + 6*t*S^2*N (H f r 1) < 2*t^3))

private theorem compare (A B x y : ℝ) (ha : 0 ≤ A) (hx : 0 ≤ x) (hxy : x ≤ y) :
    (2*x^3 - (A + B*x))*y ≤ (2*y^3 - (A + B*y))*x := by
  have hy := hx.trans hxy
  have h : 0 ≤ (y-x)*(2*x*y*(x+y)+A) :=
    mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
  linarith only [h]

private theorem scaled (S C L l u t a b m d e g : ℝ)
    (hs : 0 < S) (hc : 0 < C) (hl : 0 ≤ L) (ht : 0 ≤ t)
    (hb : 0 < b) (ha : 0 ≤ a) (hm : 0 ≤ m)
    (hd : 0 ≤ d) (he : 0 ≤ e)
    (hlo : l ≤ C*S) (hhi : C*S ≤ u)
    (hlen : L^2 ≤ 8*C)
    (heq : 2*L^3 = a + 4*C*b + 6*L*m)
    (hmin : 2*L^3 ≤ d + 4*C*e + 6*L*g)
    (htest : 2*t^3 < S^3*a + 4*l*S^2*b + 6*t*S^2*m)
    (hstop : 8*u*S ≤ t^2 ∨ S^3*d + 4*u*S^2*e + 6*t*S^2*g < 2*t^3) : False := by
  have hLp : 0 < L := by
    by_contra! hx
    have hx0 := le_antisymm hx hl
    rw [hx0] at heq
    linarith only [heq, ha, mul_pos hc hb]
  have hpos := mul_pos hs hLp
  have hlow : t < S*L := by
    let A := S^3*a + 4*(C*S)*S^2*b
    let B := 6*S^2*m
    have hroot : 2*(S*L)^3 - (A+B*(S*L)) = 0 := by
      dsimp only [A,B]
      linear_combination S^3 * heq
    have htneg : 2*t^3 - (A+B*t) < 0 := by
      dsimp only [A,B]
      linarith only [htest, mul_nonneg (sub_nonneg.mpr hlo) (show 0 ≤ S^2*b by positivity)]
    by_contra! hle
    have H := compare A B (S*L) t (by unfold A; positivity) hpos.le hle
    rw [hroot, zero_mul] at H
    exact (mul_neg_of_neg_of_pos htneg hpos).not_ge H
  rcases hstop with hstop | hstop
  · have htlt : t^2 < (S*L)^2 := by
      nlinarith only [mul_pos (sub_pos.mpr hlow) (add_pos_of_pos_of_nonneg hpos ht)]
    linarith only [htlt,hstop,mul_le_mul_of_nonneg_left hlen (sq_nonneg S),
      mul_le_mul_of_nonneg_right hhi hs.le]
  · let A := S^3*d + 4*u*S^2*e
    let B := 6*S^2*g
    have hu := (mul_pos hc hs).le.trans hhi
    have hroot : 2*(S*L)^3 - (A+B*(S*L)) ≤ 0 := by
      dsimp only [A,B]
      linarith only [mul_le_mul_of_nonneg_left hmin (show 0 ≤ S^3 by positivity),
        mul_nonneg (sub_nonneg.mpr hhi) (show 0 ≤ S^2*e by positivity)]
    have hpos' : 0 < 2*t^3 - (A+B*t) := by
      dsimp only [A,B]
      linarith only [hstop]
    have H := compare A B t (S*L) (by unfold A; positivity) ht hlow.le
    exact (mul_pos hpos' hpos).not_ge (H.trans (mul_nonpos_of_nonpos_of_nonneg hroot ht))

private theorem limits (n : ℕ) (C : ℝ) (hc : 0 ≤ C) (he : C^2 = (n:ℝ)) :
    (Nat.sqrt (n * 64^2) : ℝ) ≤ C*64 ∧ C*64 ≤ ((Nat.sqrt (n * 64^2) + 1 : ℕ):ℝ) := by
  have hlo : (Nat.sqrt (n * 64^2) : ℝ)^2 ≤ (C*64)^2 := by
    rw [mul_pow,he]
    exact_mod_cast Nat.sqrt_le' (n * 64^2)
  have hhi : (C*64)^2 ≤ ((Nat.sqrt (n * 64^2) + 1 : ℕ):ℝ)^2 := by
    rw [mul_pow,he]
    exact_mod_cast (Nat.lt_succ_sqrt' (n * 64^2)).le
  constructor
  · exact le_of_sq_le_sq hlo (by positivity)
  · exact le_of_sq_le_sq hhi (by positivity)

set_option maxHeartbeats 600000 in
theorem sound (c x : G) (f : Form) (p q : G) (h : Hit c x f p q)
    (r : G) (k : ℕ) (ht : test c f r k = true) : False := by
  let l := Nat.sqrt (N c * 64^2)
  let u := l + 1
  let t := if k = 0 then Nat.sqrt (8*u*64) + 1 else k
  obtain ⟨C,L,hc,hc2,hl,hlen,heq,hmin⟩ := h.minimal
  have hh : 0 < N c ∧ 0 < N f.a ∧
      2*t^3 < 64^3*N (U2 f) + 4*l*64^2*N f.a + 6*t*64^2*N (M f) ∧
      (8*u*64 ≤ t^2 ∨
        64^3*N (UAt f r 1) + 4*u*64^2*N (V f r 1) + 6*t*64^2*N (H f r 1) < 2*t^3) :=
    of_decide_eq_true ht
  obtain ⟨hn,ha,htest,hstop⟩ := hh
  have hp : 0 < C := by
    have hn' : (0:ℝ) < N c := by exact_mod_cast hn
    by_contra! hz
    rw [le_antisymm hz hc, zero_pow (by decide : 2 ≠ 0)] at hc2
    exact hn'.ne hc2
  obtain ⟨hlo,hhi⟩ := limits _ _ hc hc2
  apply scaled 64 C L (l:ℝ) (u:ℝ) (t:ℝ) (N (U2 f)) (N f.a) (N (M f))
    (N (UAt f r 1)) (N (V f r 1)) (N (H f r 1)) (by norm_num) hp hl (by positivity)
    (by exact_mod_cast ha) (by positivity) (by positivity) (by positivity) (by positivity)
    hlo hhi hlen heq (hmin r 1 isCoprime_one_right)
  · exact_mod_cast htest
  · rcases hstop with hstop | hstop
    · left; exact_mod_cast hstop
    · right; exact_mod_cast hstop

end GKlein.Cub.Tiny
