import Mathlib

namespace Conjectures.OddPerfect.ZelinskyZ12First397

/-! Restrict the seventh prime from the radical and the sixth prime.
The endpoint calculation only uses natural-number arithmetic. -/

namespace Z12Root397

/-- Fixed-fuel Newton iteration, with a separate exact-square-root check. -/
def newton (n : ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | k+1, a =>
    let b := (a + n/a)/2
    if b < a then newton n k b else a

def fastSqrt (n : ℕ) : ℕ :=
  let a := newton n 9 (1 <<< (n.log2/2 + 1))
  if a*a ≤ n ∧ n < (a+1)*(a+1) then a else Nat.sqrt n

theorem fastSqrt_eq (n : ℕ) : fastSqrt n = Nat.sqrt n := by
  unfold fastSqrt
  dsimp only
  split
  · exact Nat.eq_sqrt.mpr (by assumption)
  · rfl

/-- If the endpoint polynomial is nonpositive at u, the smaller root
gives a lower bound on u. -/
private theorem smaller_lower {q k t u : ℕ}
    (hq : 0 < q) (hh : q*u*u + t ≤ k*u) :
    4*q*t ≤ k*k ∧ (k - fastSqrt (k*k-4*q*t) + (2*q-1))/(2*q) ≤ u := by
  rw [fastSqrt_eq]
  have hd := Nat.mul_le_mul_left (4*q) hh
  have hdisc : 4*q*t ≤ k*k := by
    zify at hd ⊢
    linarith only [hd,sq_nonneg ((k : ℤ)-2*q*u)]
  have hs : k - 2*q*u ≤ Nat.sqrt (k*k-4*q*t) := by
    rw [Nat.le_sqrt]
    by_cases hk : 2*q*u ≤ k
    · zify [hk,hdisc] at hd ⊢
      linarith only [hd]
    · rw [Nat.sub_eq_zero_of_le (by omega : k ≤ 2*q*u)]
      simp
  refine ⟨hdisc,Nat.le_of_lt_succ ?_⟩
  rw [Nat.div_lt_iff_lt_mul (by omega),Nat.succ_mul u (2*q),mul_comm u]
  omega

/-- On the left of the vertex, a nonnegative endpoint polynomial gives
an upper bound on u. A negative discriminant yields a harmless vertex bound. -/
private theorem smaller_upper {q k t u : ℕ}
    (hq : 0 < q) (hh : k*u ≤ q*u*u + t) (hk : 2*q*u ≤ k) :
    u ≤ (k - fastSqrt (k*k-4*q*t))/(2*q) := by
  rw [fastSqrt_eq]
  have hs : Nat.sqrt (k*k-4*q*t) ≤ k-2*q*u := by
    apply Nat.mul_self_le_mul_self_iff.mp
    apply (Nat.sqrt_le _).trans
    rw [Nat.sub_le_iff_le_add]
    have hd := Nat.mul_le_mul_left (4*q) hh
    zify [hk] at hd ⊢
    linarith only [hd]
  rw [Nat.le_div_iff_mul_le (by omega),mul_comm u]
  omega

/-- The elementary interval for u before using any radical information. -/
theorem broad {A h u v : ℕ} (hA : 1 < A) (hu : 2 ≤ u) (huv : u < v)
    (hs : A*(u+v) = h*(u*v)+A+1) :
    A < h*u ∧ h*u < 2*A := by
  constructor
  · by_contra! hb
    have hm := Nat.mul_le_mul_right v hb
    have h2 := Nat.mul_le_mul_left A hu
    linarith only [hs,hm,h2,hA]
  · by_contra! hb
    have hm := Nat.mul_le_mul_right v hb
    have h2 := Nat.mul_le_mul_left A huv.le
    linarith only [hs,hm,h2]

end Z12Root397

namespace Z12Root397

/-- Given A*(u+v) = h*(u*v)+A+1 and R = p*u*v, determine a closed
integer interval for the smaller root u. The interval may be empty. -/
def rootBounds (p A h lo hi : ℕ) : ℕ × ℕ :=
  let U := (2*A-1)/h
  let q := p*A
  let b := p*(A+1)
  let k := b+h*hi
  let d := 4*q*(A*hi)
  let low := if k*k < d then U+1
    else (k-fastSqrt (k*k-d)+(2*q-1))/(2*q)
  let j := b+h*lo
  let high := if 2*q*U ≤ j then
      min U ((j-fastSqrt (j*j-4*q*(A*lo)))/(2*q)) else U
  (max (A/h+1) low, high)

theorem rootBounds_sound {p A h u v lo hi : ℕ}
    (hp : 0 < p) (hA : 1 < A) (hh : 0 < h) (hu : 2 ≤ u) (huv : u < v)
    (hs : A*(u+v) = h*(u*v)+A+1)
    (hlo : lo ≤ p*u*v) (hhi : p*u*v ≤ hi) :
    (rootBounds p A h lo hi).1 ≤ u ∧ u ≤ (rootBounds p A h lo hi).2 := by
  obtain ⟨hl,hr⟩ := broad hA hu huv hs
  have hbase : A/h + 1 ≤ u := Nat.div_lt_of_lt_mul hl
  have hU : u ≤ (2*A-1)/h := by
    rw [Nat.le_div_iff_mul_le hh,mul_comm u]
    omega
  have hq : 0 < p*A := Nat.mul_pos hp (by omega)
  have hpoly : (p*(A+1)+h*(p*u*v))*u = p*A*u*u + A*(p*u*v) := by
    zify at hs ⊢
    linear_combination -((p:ℤ)*u)*hs
  have hlo' : (p*(A+1)+h*lo)*u ≤ p*A*u*u + A*lo := by
    have hd := Nat.mul_le_mul_right (p*u*v-lo) hl.le
    zify [hlo] at hpoly hd ⊢
    linarith only [hpoly,hd]
  have hhi' : p*A*u*u + A*hi ≤ (p*(A+1)+h*hi)*u := by
    have hd := Nat.mul_le_mul_right (hi-p*u*v) hl.le
    zify [hhi] at hpoly hd ⊢
    linarith only [hpoly,hd]
  obtain ⟨hdisc,hlow⟩ := smaller_lower hq hhi'
  unfold rootBounds
  dsimp only
  refine ⟨max_le hbase ?_,?_⟩
  · split
    · rename_i hbad; exact (hbad.not_ge hdisc).elim
    exact hlow
  · split
    · rename_i hj
      exact le_min hU (smaller_upper hq hlo' ((Nat.mul_le_mul_left _ hU).trans hj))
    · exact hU

/-- Closed endpoints in the branch (3,5,17,397,719). -/
def qinterval (y lo hi : ℕ) : ℕ × ℕ :=
  let b := rootBounds (72787965*y) (24262656*(y-1)) (y-24262656) lo hi
  (max (y+2) b.1,b.2)

theorem qinterval_sound {y u v lo hi : ℕ}
    (hy : 24262656 < y) (hyu : y+2 ≤ u) (huv : u < v)
    (he : 72787965*y*u*v = 72787968*(y-1)*(u-1)*(v-1)+3)
    (hlo : lo ≤ 72787965*y*u*v) (hhi : 72787965*y*u*v ≤ hi) :
    (qinterval y lo hi).1 ≤ u ∧ u ≤ (qinterval y lo hi).2 := by
  have hs : (24262656*(y-1))*(u+v) = (y-24262656)*(u*v)+24262656*(y-1)+1 := by
    zify [show 1 ≤ y by omega,show 1 ≤ u by omega,show 1 ≤ v by omega,hy.le] at he ⊢
    linarith only [he]
  obtain ⟨hl,hr⟩ := rootBounds_sound (by omega) (by omega) (by omega)
    (by omega) huv hs hlo hhi
  exact ⟨max_le hyu hl,hr⟩

end Z12Root397

end Conjectures.OddPerfect.ZelinskyZ12First397
