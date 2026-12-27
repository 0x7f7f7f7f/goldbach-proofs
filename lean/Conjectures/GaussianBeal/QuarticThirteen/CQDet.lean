import Conjectures.GaussianBeal.QuarticThirteen.CQJac
namespace QuarticOdd

variable {k : ℕ} {c p q : G} {f : Form}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def CostA (k : ℕ) (c : G) (f : Form) (r s : G) : ℕ :=
  4*(2^103*N (V f r s) + N (K f r s) * N c^k)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def CostB (f : Form) (r s : G) : ℕ :=
  72*2^68*N (H f r s)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def SmallDet (k : ℕ) (c : G) (f : Form) (r s : G) (y : ℕ) : Prop :=
  CostA k c f r s + CostB f r s * y < 64*N c*y^3

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem det_bound (h : Tight k c f p q) (hc : N c^(k*2+1)<2^194) (r s : G) :
    64*N c*N (p*s-q*r)^3 ≤ CostA k c f r s + CostB f r s*N (p*s-q*r) := by
  have z := jacCross f p q r s
  rw [h.dc,h.value,show (2:G)*(4*c) = 8*c by ring] at z
  have t := normSub (K f p q * V f r s - K f r s * -(c^k)) (6*H f p q*H f r s*(p*s-q*r))
  rw [←z] at t
  have w := normSub (K f p q * V f r s) (K f r s * -(c^k))
  simp only [normMul,normPow,normNeg,show N 8=64 by decide,show N 6=36 by decide] at t w
  have u := Nat.mul_le_mul_right (N (V f r s)) (k_limit h)
  have v := Nat.mul_le_mul_right (N (H f r s) * N (p*s-q*r)) (h_limit h hc)
  unfold CostA CostB
  linarith only [t,w,u,v]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem strictMonoAt {X Y A B D : ℕ} (h : D*X^3 ≤ A+B*X)
    (hh : A+B*Y<D*Y^3) : X<Y := by
  by_contra! hl
  have hy : 0<Y := Nat.pos_of_ne_zero (by intro e; simp [e] at hh)
  have hx := hy.trans_le hl
  have h1 := Nat.mul_le_mul_right Y h
  have h2 := Nat.mul_lt_mul_of_pos_right hh hx
  have h3 := Nat.mul_le_mul_left A hl
  have h4 := Nat.mul_le_mul_left (D*X*Y) (Nat.pow_le_pow_left hl 2)
  linarith only [h1,h2,h3,h4]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem det_lt (h : Tight k c f p q) (hc : N c^(k*2+1)<2^194) {r s : G} {y : ℕ}
    (hsm : SmallDet k c f r s y) : N (p*s-q*r) < y :=
  strictMonoAt (det_bound h hc r s) hsm

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem line_forced (h : Tight k c f p q) (hc : N c^(k*2+1)<2^194) {r s g : G}
    (hg : g ≠ 0) (hl : c^k ∣ g*(p*s-q*r)) {y : ℕ}
    (hy : N g*y ≤ N c^k) (hsm : SmallDet k c f r s y) :
    ∃ w : G, r=w*p ∧ s=w*q ∧ V f r s = w^3 * -(c^k) := by
  have he : p*s-q*r=0 := by
    by_contra hn
    have u := normDvd (mul_ne_zero hg hn) hl
    rw [normPow,normMul] at u
    exact (not_lt_of_ge (hy.trans u)) (Nat.mul_lt_mul_of_pos_left (det_lt h hc hsm) (normNonzero hg))
  obtain ⟨a,b,hab⟩ := h.prim
  let w := a*r+b*s
  have hr : r=w*p := by
    dsimp [w]
    linear_combination -r * hab - b * he
  have hs : s=w*q := by
    dsimp [w]
    linear_combination -s * hab + a * he
  refine ⟨w,hr,hs,?_⟩
  rw [hr,hs,←h.value]
  unfold V
  ring
end QuarticOdd
