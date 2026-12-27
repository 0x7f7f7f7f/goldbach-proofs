import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

-- Adapted to exponent eleven from rtchou67, GaussianBeal.QuarticSevenHigh.AreaScan.

namespace Q11H

private def apart (x y z : ℕ) : Bool :=
  decide (x+y ≠ z ∧ x+z ≠ y ∧ y+z ≠ x)

private def checkRoots (i j k : ℕ) : Bool :=
  let a := (i+1)^11
  let b := (j+1)^11
  let c := (k+1)^11
  apart (162*a) b c && apart (81*a) b (2*c)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem table :
    ((List.range 12).all fun i =>
      (List.range (12/(i+1))).all fun j =>
        (List.range (12/((i+1)*(j+1)))).all fun k => checkRoots i j k) = true := by
  decide +kernel

private theorem roots {x y z : ℕ} (h : 0 < x*y*z) (le : x*y*z ≤ 12) :
    (162*x^11+y^11 ≠ z^11 ∧ 162*x^11+z^11 ≠ y^11 ∧ y^11+z^11 ≠ 162*x^11) ∧
    (81*x^11+y^11 ≠ 2*z^11 ∧ 81*x^11+2*z^11 ≠ y^11 ∧ y^11+2*z^11 ≠ 81*x^11) := by
  have hxy := Nat.pos_of_mul_pos_right h
  have hz := Nat.pos_of_mul_pos_left h
  have hx := Nat.pos_of_mul_pos_right hxy
  have hy := Nat.pos_of_mul_pos_left hxy
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
  have h1 := (Nat.le_mul_of_pos_right _ hz).trans le
  have h2 := (Nat.le_mul_of_pos_right _ hy).trans h1
  have e := table
  simp only [List.all_eq_true,List.mem_range] at e
  have v := e i (by omega) j (by
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le hx,mul_comm]
    exact h1) k (by
    apply Nat.lt_of_succ_le
    rw [Nat.le_div_iff_mul_le hxy,mul_comm]
    exact le)
  simpa only [checkRoots,apart,Bool.and_eq_true,decide_eq_true_eq] using v

set_option maxHeartbeats 1500000 in
private theorem split {a b c t : ℤ} (ht : 0 < t.natAbs) (hu : t.natAbs ≤ 12)
    (ab : IsCoprime a b) (ac : IsCoprime a c) (bc : IsCoprime b c)
    (e : a*(b*c) = 81*t^11) (da : 3 ∣ a)
    (rel : 2*a+b=c ∨ 2*c+a=b ∨ 2*c+b=a) : False := by
  have cop := ab.mul_right ac
  have h9 : IsCoprime (81:ℤ) (b*c) := by
    rw [show (81:ℤ)=3^4 by norm_num]
    exact (cop.of_isCoprime_of_dvd_left da).pow_left
  obtain ⟨n,hn⟩ := h9.dvd_of_dvd_mul_right (show (81:ℤ) ∣ a*(b*c) by rw [e]; exact dvd_mul_right _ _)
  have hn' : IsCoprime n (b*c) := cop.of_isCoprime_of_dvd_left (by rw [hn]; exact dvd_mul_left _ _)
  have en : n*(b*c)=t^11 := by
    rw [hn,mul_assoc] at e
    exact mul_left_cancel₀ (by decide : (81:ℤ)≠0) e
  obtain ⟨⟨x,hx⟩,s,hs⟩ := Int.eq_pow_of_mul_eq_pow_odd hn' (by decide) en
  obtain ⟨⟨y,hy⟩,z,hz⟩ := Int.eq_pow_of_mul_eq_pow_odd bc (by decide) hs
  have et : (x*y*z)^11=t^11 := by rw [mul_pow,mul_pow,← hx,← hy,← hz,mul_assoc,en]
  have et' : x.natAbs*y.natAbs*z.natAbs=t.natAbs := by
    have := congrArg Int.natAbs et
    simp only [Int.natAbs_pow,Int.natAbs_mul] at this
    exact (pow_left_inj₀ (by omega) (by omega) (by decide : (11:ℕ) ≠ 0)).mp this
  have h := roots (et'.symm ▸ ht : 0 < x.natAbs*y.natAbs*z.natAbs) (by rwa [et'])
  have ha : a.natAbs = 81*x.natAbs^11 := by simp [hn,hx,Int.natAbs_mul,Int.natAbs_pow]
  have hb : b.natAbs = y.natAbs^11 := by rw [hy,Int.natAbs_pow]
  have hc : c.natAbs = z.natAbs^11 := by rw [hz,Int.natAbs_pow]
  rcases rel with g|g|g <;> omega

theorem progression {v x y t : ℤ} (ht : 0 < t.natAbs) (hu : t.natAbs ≤ 12)
    (vx : IsCoprime v x) (vy : IsCoprime v y) (xy : IsCoprime x y)
    (e : v*x*y=81*t^11) (g : 2*v+x=y) : False := by
  have hd : (3:ℤ) ∣ v*x*y := by rw [e]; exact dvd_mul_of_dvd_left (by decide) _
  have p3 : Prime (3:ℤ) := Int.prime_ofNat_iff.mpr Nat.prime_three
  rcases p3.dvd_or_dvd hd with h|h
  · rcases p3.dvd_or_dvd h with h|h
    · exact split ht hu vx vy xy (by rw [← mul_assoc,e]) h (.inl g)
    · exact split ht hu xy vx.symm vy.symm (by rw [← e]; ring)
        h (.inr (.inl g))
  · exact split ht hu xy.symm vy.symm vx.symm (by rw [← e]; ring) h (.inr (.inr g))

end Q11H
