import Conjectures.GaussianBeal.QuarticThirteen.CQRootBase
namespace QuarticOdd.Root

variable {k : ℕ} {c p q r s t n m : G} {f : Form}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def rationalSq (u : ℕ) := decide (Nat.sqrt u * Nat.sqrt u = u)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def square (w : G) : Bool :=
  let L : ℤ := Nat.sqrt (N w)
  rationalSq (N w) && rationalSq (2*(L+w.re)).toNat && rationalSq (2*(L-w.re)).toNat

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem rationalSq_ok (u : ℤ) : rationalSq (u*u).toNat = true := by
  have e : (u*u).toNat = u.natAbs*u.natAbs := by
    rw [←Int.natAbs_mul]
    have := mul_self_nonneg u
    omega
  simp [e,rationalSq,Nat.sqrt_eq]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem square_ok (u : G) : square (u^2) = true := by
  have z : N (u^2) = N u * N u := by rw [normPow,sq]
  have w : (N u:ℤ)=u.norm := GaussianInt.abs_natCast_norm u
  have p : 2*(u.norm+(u^2).re)=(2*u.re)*(2*u.re) := by
    rw [Zsqrtd.norm_def,sq u,Zsqrtd.re_mul];ring
  have m : 2*(u.norm-(u^2).re)=(2*u.im)*(2*u.im) := by
    rw [Zsqrtd.norm_def,sq u,Zsqrtd.re_mul];ring
  simp only [square,z,Nat.sqrt_eq,w,p,m,rationalSq_ok,Bool.and_true]
  simp [rationalSq,Nat.sqrt_eq]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem fourth_test (B : ℕ) : B^4 % 5 ≤ 1 := by
  rw [Nat.pow_mod]
  have h : B % 5 < 5 := Nat.mod_lt _ (by decide)
  generalize B % 5 = r at *
  interval_cases r <;> decide

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
def row (k : ℕ) (c h j t : G) : Bool :=
  let a := j*c^k - 4*c*t^3
  let b := 3*h*t
  let y := a * star b
  let x : G := ⟨y.re / b.norm,y.im / b.norm⟩
  decide (b ≠ 0) &&
    (decide (a ≠ b*x ∨ N x < 2 ∨ 2^68 < N x) ||
     !(square (4*(x*h+c*t^2))) || decide (1 < N (x^3+(c^k)^2*c) % 5))

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
private theorem exactQuot {a b x : G} (hb : b ≠ 0) (h : a = b*x) :
    (⟨(a * star b).re/b.norm,(a * star b).im/b.norm⟩:G) = x := by
  have hn : b.norm ≠ 0 := mt GaussianInt.norm_eq_zero.mp hb
  have he : a * star b = x * (b.norm : G) := by
    rw [h,mul_comm b x,mul_assoc,Zsqrtd.norm_eq_mul_conj]
  rw [he]
  apply Zsqrtd.ext <;>
    simp only [Zsqrtd.re_mul,Zsqrtd.im_mul,Zsqrtd.re_intCast,Zsqrtd.im_intCast,
      mul_zero,add_zero,zero_add,Int.mul_ediv_cancel _ hn]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem row_ok (h : Tight k c f p q) (hc : N c^(k*2+1)<2^194)
    (hv : V f r s = 0) (ht : t=p*s-q*r)
    (test : row k c (H f r s) (J f r s) t = true) : False := by
  have j := root_cross h.toHit hv ht
  have e : J f r s*c^k - 4*c*t^3 = 3*H f r s*t*H f p q := by linear_combination -j
  have hs : (pair f p q r s)^2 = 4*(H f p q*H f r s+c*t^2) := by
    rw [pair_square,h.dc,ht];ring
  unfold row at test
  dsimp only at test
  obtain ⟨tb,x⟩ := Bool.and_eq_true_iff.mp test
  have bt := of_decide_eq_true tb
  rw [exactQuot bt e,e,←hs,square_ok] at x
  obtain ⟨B,hB⟩ := h.fourth
  simp only [Bool.not_true, Bool.or_false, Bool.or_eq_true, decide_eq_true_eq] at x
  have hb := h_limit h hc
  have hf := fourth_test B
  rw [hB] at x
  rcases x with (r|r|r)|r
  · exact r rfl
  · exact r.not_ge h.minH
  · exact r.not_ge hb
  · exact r.not_ge hf
end QuarticOdd.Root
