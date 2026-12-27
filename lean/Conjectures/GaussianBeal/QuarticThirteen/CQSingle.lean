import Conjectures.GaussianBeal.QuarticThirteen.CQDet
namespace QuarticOdd

variable {k : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
structure Ray where
  r : G
  s : G

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def OnRay (k : ℕ) (c p q : G) (w : Ray) : Prop :=
  c^k ∣ p*w.s - q*w.r

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def tripleRay (w : Ray) : Ray := ⟨3*w.r,3*w.s⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def divides (d x : G) : Bool :=
  let y := x * star d
  let u : G := ⟨y.re / d.norm, y.im / d.norm⟩
  decide (x = d * u)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem divides_ok {d x : G} (h : divides d x = true) : d ∣ x := by
  refine ⟨⟨(x * star d).re / d.norm, (x * star d).im / d.norm⟩, ?_⟩
  exact of_decide_eq_true h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem cop {c x i : G} (h : divides c (1 - i*x) = true) :
    IsCoprime x c := by
  obtain ⟨k,hk⟩ := divides_ok h
  exact ⟨i, k, by rw [mul_comm k, ← hk]; ring⟩

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem liftDiv {c p q r s : G} {f : Form} (h : Hit k c f p q)
    (hV : c^k ∣ V f r s) :
    c^k ∣ (p*s-q*r)*(4*c*(p*s-q*r)^2 + 3*H f p q*H f r s) := by
  rw [← h.dc, cross, h.value]
  exact dvd_sub (dvd_mul_of_dvd_right hV _) (dvd_mul_of_dvd_right (dvd_neg.mpr dvd_rfl) _)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem single_ok {c p q : G} {f : Form} {w : Ray} {i : G}
    (h : Hit k c f p q) (hv : divides (c^k) (V f w.r w.s) = true)
    (hi : divides c (1 - i*(3*H f w.r w.s)) = true) : OnRay k c p q w := by
  have hkk := ((cop hi).mul_left h.cop).mul_add_left_left (4*(p*w.s-q*w.r)^2)
  have hk : IsCoprime (c^k)
      (4*c*(p*w.s-q*w.r)^2 + 3*H f p q*H f w.r w.s) := by
    rw [show 4*c*(p*w.s-q*w.r)^2 + 3*H f p q*H f w.r w.s =
        c*(4*(p*w.s-q*w.r)^2) + 3*H f w.r w.s*H f p q by ring]
    exact hkk.symm.pow_left
  exact hk.dvd_of_dvd_mul_right (liftDiv h (divides_ok hv))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem triple_ok {c p q : G} {f : Form} {w : Ray} {i : G}
    (h : Hit k c f p q) (hv : divides (c^k) (V f w.r w.s) = true)
    (hi : divides c (1 - i*H f w.r w.s) = true)
    (hd : (3:G) ∣ p*w.s - q*w.r) : OnRay k c p q (tripleRay w) := by
  obtain ⟨d,he⟩ := hd
  have hkk := (h.cop.mul_left (cop hi)).mul_add_left_left (12*d^2)
  have hdiv := liftDiv h (divides_ok hv)
  rw [he, show 3*d*(4*c*(3*d)^2 + 3*H f p q*H f w.r w.s) =
        (3*(3*d))*(c*(12*d^2) + H f p q*H f w.r w.s) by ring] at hdiv
  change c^k ∣ p*(3*w.s)-q*(3*w.r)
  rw [show p*(3*w.s)-q*(3*w.r) = 3*(p*w.s-q*w.r) by ring, he]
  exact (show IsCoprime (c^k) _ from hkk.symm.pow_left).dvd_of_dvd_mul_right hdiv

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def noCube (v n t : ℕ) : Bool := decide (t^3*n<v ∧ v<(t+1)^3*n)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem noCube_ok {v n t : ℕ} (h : noCube v n t = true) (a : ℕ) :
    v ≠ a^3*n := by
  unfold noCube at h
  obtain ⟨l,u⟩ := of_decide_eq_true h
  rintro rfl
  rcases Nat.lt_or_ge t a with he|he
  · exact u.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 3))
  · exact l.not_ge (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he 3))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def shut (k : ℕ) (c : G) (f : Form) (w : Ray) (y t : ℕ) : Bool :=
  decide (CostA k c f w.r w.s + CostB f w.r w.s*y < 64*N c*y^3) &&
    noCube (N (V f w.r w.s)) (N c^k) t

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem shut_ok {c p q g : G} {f : Form} {w : Ray} {y t : ℕ}
    (h : Tight k c f p q) (hc : N c^(k*2+1)<2^194)
    (hg : g≠0) (hl : c^k ∣ g*(p*w.s-q*w.r)) (hy : N g*y ≤ N c^k)
    (hh : shut k c f w y t = true) : False := by
  unfold shut at hh
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp hh
  have zd := of_decide_eq_true h1
  obtain ⟨u,_,_,ht⟩ := line_forced h hc hg hl hy zd
  apply noCube_ok h2 (N u)
  rw [ht,normMul,normPow,normNeg,normPow]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def quick (k : ℕ) (c : G) (f : Form) (w : Ray) (i : G) (t : ℕ) : Bool :=
  divides (c^k) (V f w.r w.s) &&
    divides c (1 - i*(3*H f w.r w.s)) &&
    shut k c f w (N c^k) t

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem quick_ok {c p q i : G} {f : Form} {w : Ray} {t : ℕ}
    (h : Tight k c f p q) (hc : N c^(k*2+1)<2^194)
    (hh : quick k c f w i t = true) : False := by
  simp only [quick,Bool.and_eq_true] at hh
  have a := single_ok h.toHit hh.1.1 hh.1.2
  apply shut_ok h hc (g:=1) one_ne_zero _ _ hh.2
  · rw [one_mul];exact a
  · rw [show N 1=1 by decide,one_mul]
end QuarticOdd
