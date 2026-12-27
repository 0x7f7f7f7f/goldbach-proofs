import Conjectures.GaussianBeal.QuarticSevenLow.Fourth
import Conjectures.GaussianBeal.QuarticSevenLow.BoxBound

namespace GQ7L.Grid

structure Cert where
  a : G
  b : G
  d : G
  e : G
  k : G
  l : G
  g : ℕ
  i : ℕ
  j : ℕ

def det (z : Cert) : G := z.a*z.e - z.b*z.d

private def quotient (m x : G) : G :=
  ⟨(x * star m).re / m.norm, (x * star m).im / m.norm⟩

private def multiple (m x : G) : Bool :=
  decide (x = m * quotient m x)

private def compatible (m g a b k : G) (r : Ray) : Bool :=
  multiple m (g*a-k*r.r) && multiple m (g*b-k*r.s)

private def limit (u : Box) (a b D : G) (n : ℕ) : Bool :=
  decide (2 * (N ((u.t : G)*a-u.r*b) * u.y^2 * u.d^2 + N b * (u.s*u.t)^2)
    < u.t^2 * (N D * (n+1)) * u.d^2)

private def test (c : G) (f : Form) (z : Cert) : Bool :=
  decide (z.j = 0 ∧ N (V f z.a z.b) ≠ N (c^3)) ||
  (circle z.i).all fun i => (circle z.j).all fun j =>
    decide (V f (z.a*i+z.d*j) (z.b*i+z.e*j) ≠ -(c^3) ∨
      Fourth.test ((H f (z.a*i+z.d*j) (z.b*i+z.e*j))^3+c^7) = false)

def check (c : G) (f : Form) (r : Ray) (u : Box) (z : Cert) : Bool :=
  decide ((z.g : G) ≠ 0) &&
  (decide (det z ≠ 0) &&
  (decide ((z.g : G) * det z = c^3) &&
  (compatible (c^3) z.g z.a z.b z.k r &&
  (compatible (c^3) z.g z.d z.e z.l r &&
  (limit u z.a z.b (det z) z.j &&
  ((decide (z.j = 0 ∧ z.i = 1) || limit u z.d z.e (det z) z.i) &&
  test c f z))))))

private theorem row (c p q g D a b k : G) (r : Ray)
    (hr : OnRay c p q r) (hg : g ≠ 0) (hd : g*D = c^3)
    (hk : compatible (c^3) g a b k r = true) :
    ∃ j : G, a*q-b*p = D*j := by
  obtain ⟨w,hw⟩ := hr
  simp only [compatible, multiple, Bool.and_eq_true, decide_eq_true_eq] at hk
  let x := quotient (c^3) (g*a-k*r.r)
  let y := quotient (c^3) (g*b-k*r.s)
  have hx : g*a-k*r.r = c^3*x := hk.1
  have hy : g*b-k*r.s = c^3*y := hk.2
  refine ⟨x*q-y*p-k*w, mul_left_cancel₀ hg ?_⟩
  rw [← mul_assoc g D,hd]
  linear_combination q*hx - p*hy - k*hw

private theorem length_bound (p q : G) (u : Box) (hu : InBox p q u) (a b D x : G)
    (n : ℕ) (e : a*q-b*p = D*x) (h : limit u a b D n = true) : N x ≤ n := by
  have w := boxBound p q u hu a b
  rw [e, show N (D*x) = N D * N x by unfold N; rw [Zsqrtd.norm_mul,Int.natAbs_mul]] at w
  unfold limit at h
  have hw := lt_of_le_of_lt w (of_decide_eq_true h)
  by_contra! hnx
  exact (not_le_of_gt hw) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hnx)))

theorem sound (c : G) (f : Form) (p q : G) (h : Hit c f p q)
    (r : Ray) (hr : OnRay c p q r) (u : Box) (hu : InBox p q u)
    (z : Cert) (hz : check c f r u z = true) : False := by
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hz
  obtain ⟨hg,hd,hk,h1,h2,hy,hx,ht⟩ := hz
  obtain ⟨j,hj⟩ := row c p q z.g (det z) z.a z.b z.k r hr hg hk h1
  obtain ⟨w,hw⟩ := row c p q z.g (det z) z.d z.e z.l r hr hg hk h2
  let i := -w
  have hp : p = z.a*i + z.d*j := by
    apply mul_left_cancel₀ hd
    dsimp only [i]
    calc
      det z * p = -z.a*(z.d*q-z.e*p)+z.d*(z.a*q-z.b*p) := by unfold det; ring
      _ = det z * (z.a * -w + z.d*j) := by rw [hw,hj]; ring
  have hq : q = z.b*i + z.e*j := by
    apply mul_left_cancel₀ hd
    dsimp only [i]
    calc
      det z * q = -z.b*(z.d*q-z.e*p)+z.e*(z.a*q-z.b*p) := by unfold det; ring
      _ = det z * (z.b * -w + z.e*j) := by rw [hw,hj]; ring
  have y := length_bound p q u hu z.a z.b (det z) j z.j hj hy
  have x : N i ≤ z.i := by
    rcases hx with ⟨hj0,hi⟩|hx
    · have j0 : j = 0 := by
        have t : N j = 0 := by omega
        simpa [N] using t
      rw [j0,mul_zero,add_zero] at hp hq
      have ui : IsUnit i := h.prim.isUnit_of_dvd'
        ⟨z.a,hp.trans (mul_comm _ _)⟩ ⟨z.b,hq.trans (mul_comm _ _)⟩
      rw [hi]
      exact (show N i = 1 from Zsqrtd.norm_eq_one_iff.mpr ui).le
    · have xh := length_bound p q u hu z.d z.e (det z) w z.i hw hx
      simpa only [i,N,Zsqrtd.norm_neg] using xh
  have hv := h.value
  rw [hp,hq] at hv
  unfold test at ht
  rcases Bool.or_eq_true_iff.mp ht with he|ht
  · obtain ⟨hj0,hn⟩ := of_decide_eq_true he
    have j0 : j = 0 := by
      have t : N j = 0 := by omega
      simpa [N] using t
    simp only [j0,mul_zero,add_zero] at hp hq hv
    have ui : IsUnit i := h.prim.isUnit_of_dvd'
      ⟨z.a,hp.trans (mul_comm _ _)⟩ ⟨z.b,hq.trans (mul_comm _ _)⟩
    have hi : N (i^3) = 1 := Zsqrtd.norm_eq_one_iff.mpr (ui.pow 3)
    rw [show V f (z.a*i) (z.b*i) = V f z.a z.b * i^3 by unfold V; ring] at hv
    apply hn
    have hn' := congrArg N hv
    rw [show N (V f z.a z.b * i^3) = N (V f z.a z.b) * N (i^3) by
      unfold N; rw [Zsqrtd.norm_mul,Int.natAbs_mul],hi,mul_one] at hn'
    simpa only [N,Zsqrtd.norm_neg] using hn'
  have ht' := List.all_eq_true.mp (List.all_eq_true.mp ht i (inCircle i z.i x))
    j (inCircle j z.j y)
  have hh := Fourth.sound _ h.congruent
  rw [hp,hq] at hh
  exact Bool.false_ne_true (((of_decide_eq_true ht').resolve_left (not_not.mpr hv)).symm.trans hh)

end GQ7L.Grid
