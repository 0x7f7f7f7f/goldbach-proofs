import Conjectures.GaussianBeal.CubesLarge.SieveSound
import Conjectures.GaussianBeal.CubesLarge.SieveTable

namespace CubesLarge

open Scan

theorem sieve {r : ℕ} {a b c d e : GaussianInt} {k : ℕ}
    (hr : r.Prime) (hr17 : 17 ≤ r)
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (hc : 2 ≤ c.norm.natAbs)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (_hbc : IsCoprime b c)
    (h : a^3+b^3=c^r) (hk : k ≤ 1)
    (hd : (3:GaussianInt)^k * (a+b)=d^r) (he : a^2-a*b+b^2=3^k*e^r)
    (_hde : IsCoprime d e) (hd0 : d≠0) (_he0 : e≠0)
    (_he2 : ¬2 ∣ e.norm.natAbs) (hk3 : k = 1 → (3:GaussianInt) ∣ d)
    (bd : d.norm.natAbs^r < 2^170) (be : e.norm.natAbs^r < 2^316) : False := by
  have hrmax : r < 316 := by
    have H : d^r * e^r = c^r := by
      rw [← hd, ← h]
      calc
        _ = (a+b) * (3^k * e^r) := by ring
        _ = _ := by rw [← he]; ring
    have HN := congrArg (fun z : GaussianInt => z.norm.natAbs) H
    simp only [Zsqrtd.norm_mul, Int.natAbs_mul, normPow] at HN
    by_contra! hge
    have hd1 : d.norm.natAbs ≤ 1 := by
      by_contra! h2
      exact Nat.not_lt_of_le ((Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
        (show 170 ≤ r by omega)).trans (Nat.pow_le_pow_left h2 r)) bd
    have he1 : e.norm.natAbs ≤ 1 := by
      by_contra! h2
      exact Nat.not_lt_of_le ((Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
        hge).trans (Nat.pow_le_pow_left h2 r)) be
    have HC : c.norm.natAbs^r ≤ 1 := by
      rw [← HN]
      simpa using Nat.mul_le_mul (Nat.pow_le_pow_left hd1 r) (Nat.pow_le_pow_left he1 r)
    have hC : 2 ≤ c.norm.natAbs^r := by
      simpa using (Nat.pow_le_pow_left hc 1).trans
        (Nat.pow_le_pow_right (by omega) (show 1 ≤ r by omega))
    omega
  have ex : k = 0 → e ≠ d^2 := by
    rintro rfl hsq
    rw [pow_zero, one_mul] at hd
    rw [pow_zero, one_mul, hsq, ← pow_mul, Nat.mul_comm, pow_mul, ← hd] at he
    have hz : 3*a*b = 0 := by
      calc
        _ = (a+b)^2-(a^2-a*b+b^2) := by ring
        _ = 0 := by rw [he, sub_self]
    have ha0 : a ≠ 0 := by rintro rfl; exact absurd ha (by decide)
    have hb0 : b ≠ 0 := by rintro rfl; exact absurd hb (by decide)
    exact mul_ne_zero (mul_ne_zero (by decide) ha0) hb0 hz
  have HS : (3*3^k*(a-b))^2 + 3*d^(2*r) = 12*27^k*e^r := by
    rw [Nat.mul_comm 2 r, pow_mul, ← hd]
    calc
      _ = 12*(3^k)^2*(a^2-a*b+b^2) := by ring
      _ = 12*((3:GaussianInt)^3)^k*e^r := by
        rw [he, show ((3:GaussianInt)^3)^k = (3^k)^3 by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 k]]
        ring
      _ = _ := by rw [show (3:GaussianInt)^3 = 27 by decide]
  have w : Witness r k d e (3*3^k*(a-b)) := ⟨bd,be,hd0,HS,ex,hk3⟩
  obtain ⟨D,E,T,W,h0,h1⟩ := sector w
  have hre : 0 ≤ D.re := le_trans h0 h1
  obtain ⟨x,hx⟩ := Int.eq_ofNat_of_zero_le hre
  obtain ⟨y,hy⟩ := Int.eq_ofNat_of_zero_le h0
  have hxy : y ≤ x := by omega
  have hx1 : 1 ≤ x := by
    by_contra! hlo
    apply W.dn
    apply Zsqrtd.ext
    · change D.re = 0
      omega
    · change D.im = 0
      omega
  have hn := W.bd
  rw [GaussianInt.natAbs_norm_eq,hx,hy] at hn
  simp only [Int.natAbs_natCast] at hn
  obtain ⟨s,t,hs,ht⟩ := obtain_task hr hr17 hrmax hxy hx1 hn
  rcases (show k = 0 ∨ k = 1 by omega) with h0|h1
  · subst k
    exact exclude hr17 W hx hy hxy hs
  · subst k
    obtain ⟨h3,h4⟩ := divisible hx hy (W.mul3 rfl)
    exact exclude hr17 W hx hy hxy (ht h3 h4)

end CubesLarge
