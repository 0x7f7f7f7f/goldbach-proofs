import Conjectures.GaussianBeal.FourthDifference.DiffTable

namespace QuartDiff
open GaussianBealOdd Twin

variable {a b c x y u e s t : G} {p : ℕ}

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem limit_one (h : N (c+b) < 2^32) (he : e=1 ∨ e=ram)
    (h1 : c+b=e*x^p) : N x^p < 2^32 := by
  rw [h1,N_mul,N_pow] at h
  exact (Nat.le_mul_of_pos_left _ (show 0<N e by rcases he with rfl|rfl <;> decide)).trans_lt h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem limit_exp (hb : 2 ≤ N b) (hc : 2 ≤ N c) (he : e=1 ∨ e=ram)
    (ox : N x % 2=1) (oy : N y % 2=1) (hx : N x^p<2^32) (hy : N y^p<2^32)
    (h1 : c+b=e*x^p) (h2 : c-b=e*y^p) : p < 21 := by
  by_contra! hn
  have unit (z : G) (o : N z % 2=1) (h : N z^p<2^32) : N z=1 := by
    by_contra h1
    have hl : 3 ≤ N z := by omega
    have ht := (Nat.pow_le_pow_left hl 21).trans (Nat.pow_le_pow_right (by omega : 0 < N z) hn)
    exact (show ¬ (3:ℕ)^21 < 2^32 by decide) (ht.trans_lt h)
  have pl : (N (c+b) : ℤ) + N (c-b) = 2*((N c:ℤ)+N b) := by
    rw [N_cast,N_cast,N_cast,N_cast,Zsqrtd.re_add,Zsqrtd.im_add,Zsqrtd.re_sub,Zsqrtd.im_sub]
    ring
  have le : N e ≤ 2 := by rcases he with rfl|rfl <;> decide
  rw [h1,h2,N_mul,N_mul,N_pow,N_pow,unit x ox hx,unit y oy hy,one_pow,mul_one] at pl
  omega

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem separated (hb : 2 ≤ N b) (hc : 2 ≤ N c) (h1 : c+b=e*x^p)
    (h2 : c-b=e*y^p) : (x^p)^2 ≠ (y^p)^2 := by
  intro h
  have ne := mul_ne_zero (mul_ne_zero (by decide : (4:G) ≠ 0)
    ((nontrivial_iff _).mp hc).1) ((nontrivial_iff _).mp hb).1
  apply ne
  rw [show 4*c*b=(c+b)^2-(c-b)^2 by ring,h1,h2,mul_pow,mul_pow,h,sub_self]

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem identity (eq : a^p+b^4=c^4) (h1 : c+b=e*x^p) (h2 : c-b=e*y^p) :
    N e^4 * weight (imageOf p x) (imageOf p y) = 4 * N a^p := by
  have key : e^4 * (((x^p)^2+(y^p)^2)*x^p*y^p) = 2*a^p := by
    calc
      _ = ((e*x^p)^2+(e*y^p)^2)*(e*x^p)*(e*y^p) := by ring
      _ = 2*a^p := by rw [←h1,←h2];linear_combination -2*eq
  have h := congrArg N key
  rw [N_mul,N_pow,N_mul,N_mul,N_pow,N_pow,N_mul,N_pow,show N 2=4 by decide] at h
  exact h

set_option maxRecDepth 65000 in
set_option maxHeartbeats 25000000 in
theorem eliminate (s : Solution a b c p 4 4) (hp : Nat.Prime p) (hl : 5 ≤ p)
    (hb : N b^4 < 2^120) (hc : N c^4 < 2^120)
    (cert : p < 21 → ∃ gs, good p gs = true) : False := by
  obtain ⟨t,cp,ht,qt,hn⟩ := orient s.bc
  have eq : a^p+t^4=c^4 := by rw [qt,s.eqn]
  obtain ⟨e,x,y,he,ox,oy,h1,h2⟩ := both cp (hp.odd_of_ne_two (by omega)) hp.pos eq hn
  have lb : N t < 2^30 := ht.symm ▸ norm_bound (l:=30) hb (by decide) (by decide)
  have lc := norm_bound (l:=30) hc (by decide) (by decide)
  have lx : N (c+t) < 2^32 := by have := estimate_sum c t;omega
  have ly : N (c + -t) < 2^32 := by
    have h := estimate_sum c (-t)
    rw [N_neg] at h
    omega
  have hx := limit_one lx he h1
  have hy := limit_one ly he (by rw [← sub_eq_add_neg,h2] : c + -t = e*y^p)
  have hnt : 2 ≤ N t := ht.symm ▸ s.hb
  obtain ⟨gs,ok⟩ := cert (limit_exp hnt s.hc he ox oy hx hy h1 h2)
  exact excludes ok hl ox oy hx hy (separated hnt s.hc h1 h2) he (identity eq h1 h2) s.ha

end QuartDiff
