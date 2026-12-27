import Conjectures.GaussianBeal.QuarticThirteen.CQDirections
import Conjectures.GaussianBeal.QuarticThirteen.CQBoxBound
import Conjectures.GaussianBeal.QuarticThirteen.CQWndDefs
namespace QuarticOdd

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Lane (m : G) (f : Form) (p q : G) (r : Ray) : Prop where
  nz : m≠0
  co : IsCoprime m (H f r.r r.s)
  line : m ∣ p*r.s-q*r.r

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem Lane.transfer {m p q : G} {f : Form} {r : Ray} (h : Lane m f p q r)
    (a b : G) (hit : divides m (a*r.s-b*r.r) = true) : m ∣ a*q-b*p := by
  have e := divides_ok hit
  have hu : m ∣ r.r*(a*q-b*p) := by
    rw [show r.r*(a*q-b*p)=p*(a*r.s-b*r.r)-a*(p*r.s-q*r.r) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right h.line _)
  have hv : m ∣ r.s*(a*q-b*p) := by
    rw [show r.s*(a*q-b*p)=q*(a*r.s-b*r.r)-b*(p*r.s-q*r.r) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right e _) (dvd_mul_of_dvd_right h.line _)
  apply h.co.dvd_of_dvd_mul_left
  rw [show H f r.r r.s * (a*q-b*p) =
        (M f * r.r + (f.b*f.d-f.a*f.e)*r.s)*(r.r*(a*q-b*p))
        + (f.d^2-f.b*f.e)*r.s*(r.s*(a*q-b*p)) by unfold H M;ring]
  exact dvd_add (dvd_mul_of_dvd_right hu _) (dvd_mul_of_dvd_right hv _)

namespace Grid

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Cert where
  a : G
  b : G
  d : G
  e : G
  i : ℕ
  j : ℕ

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def det (z : Cert) : G := z.a*z.e-z.b*z.d

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def limit (u : Box) (a b D : G) (n : ℕ) : Bool :=
  decide (2 * (N ((u.t : G)*a-u.r*b) * u.y^2 * u.d^2 + N b * (u.s*u.t)^2)
    < u.t^2 * (N D * (n+1)) * u.d^2)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private def test (c : G) (f : Form) (z : Cert) : Bool :=
  decide (z.j = 0 ∧ N (V f z.a z.b) ≠ N (c^6)) ||
  (circle z.i).all fun i => (circle z.j).all fun j =>
    decide (V f (z.a*i+z.d*j) (z.b*i+z.e*j) ≠ -(c^6) ∨
      1 < N ((H f (z.a*i+z.d*j) (z.b*i+z.e*j))^3+(c^6)^2*c) % 5)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def check (c m : G) (f : Form) (r : Ray) (u : Box) (z : Cert) : Bool :=
  decide (det z = m) &&
  (divides m (z.a*r.s-z.b*r.r) &&
  (divides m (z.d*r.s-z.e*r.r) &&
  (limit u z.a z.b m z.j &&
  ((decide (z.j = 0 ∧ z.i = 1) || limit u z.d z.e m z.i) &&
  test c f z))))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem length_bound (p q : G) (u : Box) (hu : InBox p q u) (a b D x : G)
    (n : ℕ) (e : a*q-b*p = D*x) (h : limit u a b D n = true) : N x ≤ n := by
  have w := boxBound p q u hu a b
  rw [e, show N (D*x) = N D * N x by unfold N; rw [Zsqrtd.norm_mul,Int.natAbs_mul]] at w
  unfold limit at h
  have hw := lt_of_le_of_lt w (of_decide_eq_true h)
  by_contra! hnx
  exact (not_le_of_gt hw) (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ hnx)))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem sound (c m : G) (f : Form) (p q : G) (h : Tight 6 c f p q)
    (r : Ray) (hr : Lane m f p q r) (u : Box) (hu : InBox p q u)
    (z : Cert) (hz : check c m f r u z = true) : False := by
  unfold check at hz
  obtain ⟨he,hz⟩ := Bool.and_eq_true_iff.mp hz
  have hm := of_decide_eq_true he
  subst m
  have hd := hr.nz
  obtain ⟨h1,hh⟩ := Bool.and_eq_true_iff.mp hz
  obtain ⟨h2,hh⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hy,hh⟩ := Bool.and_eq_true_iff.mp hh
  obtain ⟨hx,ht⟩ := Bool.and_eq_true_iff.mp hh
  simp only [Bool.or_eq_true,decide_eq_true_eq] at hx
  obtain ⟨j,hj⟩ := hr.transfer _ _ h1
  obtain ⟨w,hw⟩ := hr.transfer _ _ h2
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
  have a := (of_decide_eq_true ht').resolve_left (not_not.mpr hv)
  obtain ⟨B,hB⟩ := h.fourth
  rw [hp,hq] at hB
  rw [hB] at a
  exact a.not_ge (Root.fourth_test _)
end Grid
end QuarticOdd
