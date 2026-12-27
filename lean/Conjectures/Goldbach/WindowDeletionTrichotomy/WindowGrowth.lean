import Mathlib.Tactic

/-!
从跨度至多 d 的整点中挑 j+1 项，每跨 t 步增加至多 min(q,t*s) 个位置。
三条线性上界的最小值能同时达到。依次删去首段，给出每个规模的精确递推。
-/

namespace WindowDeletionTrichotomyWindowGrowth

def gain (q s m r d j : ℕ) := min (j*q) (min (d*s) (d*r+j*m*(s-r)))

variable {q s m r d j t : ℕ}

theorem zero (q s m r d : ℕ) : gain q s m r d 0 = 0 := by simp [gain]

theorem one (hq : q = m*s+r) (hr : r ≤ s) (t : ℕ) :
    min q (t*s) ≤ t*r + m*(s-r) := by
  rcases le_or_gt t m with h | h
  · have h1 := Nat.mul_le_mul_right (s-r) h
    have h2 : t*s = t*r+t*(s-r) := by rw [← mul_add,Nat.add_sub_of_le hr]
    omega
  · have h1 := Nat.mul_le_mul_right r h
    rw [Nat.succ_mul] at h1
    have h2 : m*s = m*r+m*(s-r) := by rw [← mul_add,Nat.add_sub_of_le hr]
    omega

theorem add (hq : q = m*s+r) (hr : r ≤ s) (d j t : ℕ) :
    min q (t*s) + gain q s m r d j ≤ gain q s m r (d+t) (j+1) := by
  have h := one hq hr t
  unfold gain
  rw [Nat.succ_mul,Nat.succ_mul,add_mul,add_mul,add_mul]
  omega

theorem narrow (hq : q = m*s+r) (hr : r ≤ s) (hd : d ≤ j*m) :
    gain q s m r d j = d*s := by
  have h1 := Nat.mul_le_mul_right s hd
  have h2 := Nat.mul_le_mul_right (s-r) hd
  have h3 : d*s = d*r+d*(s-r) := by rw [← mul_add,Nat.add_sub_of_le hr]
  rw [gain,hq,mul_add,← mul_assoc]
  omega

theorem mixed (hq : q = m*s+r) (hr : r ≤ s) (hl : j*m ≤ d) (hu : d ≤ j*(m+1)) :
    gain q s m r d j = d*r+j*m*(s-r) := by
  have h1 := Nat.mul_le_mul_right (s-r) hl
  have h2 := Nat.mul_le_mul_right r hu
  rw [mul_add,mul_one,add_mul] at h2
  have h3 : d*s = d*r+d*(s-r) := by rw [← mul_add,Nat.add_sub_of_le hr]
  have h4 : j*m*s = j*m*r+j*m*(s-r) := by rw [← mul_add,Nat.add_sub_of_le hr]
  rw [gain,hq,mul_add,← mul_assoc]
  omega

theorem wide (hq : q = m*s+r) (hr : r ≤ s) (hd : j*(m+1) ≤ d) :
    gain q s m r d j = j*q := by
  have h1 := Nat.mul_le_mul_right s hd
  have h2 := Nat.mul_le_mul_right r hd
  have h3 := Nat.mul_le_mul_left j hr
  rw [mul_add,mul_one,add_mul] at h1 h2
  have h4 : j*m*s = j*m*r+j*m*(s-r) := by rw [← mul_add,Nat.add_sub_of_le hr]
  simp only [hq,mul_add,← mul_assoc,gain]
  omega

theorem split (hq : q = m*s+r) (hr : r ≤ s) (hd : j+1 ≤ d) :
    ∃ t e, 0 < t ∧ j ≤ e ∧ e+t = d ∧
      min q (t*s) + gain q s m r e j = gain q s m r d (j+1) := by
  by_cases h : d ≤ (j+1)*m
  · rw [Nat.succ_mul] at h
    have hm : 0 < m := by by_contra! he; simp [show m = 0 by omega] at h; omega
    let t := min m (d-j)
    have ht : t ≤ m := min_le_left _ _
    have hu := Nat.mul_le_mul_right s ht
    have hl := Nat.mul_le_mul_left j (show 1 ≤ m from hm)
    rw [mul_one] at hl
    refine ⟨t,d-t,by unfold t; omega,by unfold t; omega,by unfold t; omega,?_⟩
    have h1 : d-t ≤ j*m := by unfold t; omega
    rw [narrow hq hr h1,narrow hq hr (by rw [Nat.succ_mul]; omega),min_eq_right (by omega),
      ← add_mul,Nat.add_sub_of_le (show t ≤ d by unfold t; omega)]
  by_cases g : (j+1)*(m+1) ≤ d
  · have h1 : j*(m+1) ≤ d-(m+1) := by rw [Nat.succ_mul] at g; omega
    have h2 := Nat.mul_le_mul_left j (show 1 ≤ m+1 from Nat.succ_pos m)
    rw [mul_one] at h2
    have h3 : m+1 ≤ d := by rw [Nat.succ_mul] at g; omega
    refine ⟨m+1,d-(m+1),by omega,by omega,by omega,?_⟩
    rw [wide hq hr h1,wide hq hr g,Nat.succ_mul,Nat.succ_mul]
    omega
  have hm : 0 < m := by
    by_contra! he
    simp [show m = 0 by omega] at g
    omega
  have h1 : j*m ≤ d-m := by rw [Nat.succ_mul] at h; omega
  have h2 : d-m ≤ j*(m+1) := by rw [Nat.succ_mul] at g; omega
  have h3 := Nat.mul_le_mul_left j (show 1 ≤ m from hm)
  rw [mul_one] at h3
  have h4 : m ≤ d := by rw [Nat.succ_mul] at h; omega
  refine ⟨m,d-m,hm,by omega,by omega,?_⟩
  rw [mixed hq hr h1 h2,mixed hq hr (le_of_not_ge h) (le_of_not_ge g),Nat.succ_mul, add_mul,
    min_eq_right (by omega)]
  have h5 : m*s = m*r+m*(s-r) := by rw [← mul_add,Nat.add_sub_of_le hr]
  have h6 := congrArg (· * r) (Nat.sub_add_cancel h4)
  rw [add_mul] at h6
  omega

end WindowDeletionTrichotomyWindowGrowth
