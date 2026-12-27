import Conjectures.GaussianBeal.FourthSum.SieveSound
import Conjectures.GaussianBeal.FourthSum.SieveTable

namespace G4S

open Scan

private theorem quad (u v : GaussianInt) :
    (u+v).norm + (u-v).norm = 2 * (u.norm + v.norm) := by
  simp only [Zsqrtd.norm_def, Zsqrtd.re_add, Zsqrtd.im_add, Zsqrtd.re_sub, Zsqrtd.im_sub]
  ring

private theorem norm_power (u : GaussianInt) (n : Nat) :
    (u^n).norm = u.norm^n := map_pow Zsqrtd.normMonoidHom u n

theorem sieve {r : ℕ} {a b d e : GaussianInt}
    (hr : Nat.Prime r) (hr5 : 5 ≤ r) (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs)
    (hd : a^2 + (⟨0,1⟩ : GaussianInt)*b^2 = d^r)
    (he : a^2 - (⟨0,1⟩ : GaussianInt)*b^2 = e^r)
    (_de : IsCoprime d e) (dd : d.norm.natAbs % 2 = 1) (_d0 : d ≠ 0) (_e0 : e ≠ 0)
    (bd : d.norm.natAbs^r < 2^64) (be : e.norm.natAbs^r < 2^64) : False := by
  change a^2 + I*b^2 = d^r at hd
  change a^2 - I*b^2 = e^r at he
  have hrmax : r < 64 := by
    by_contra! hge
    have small (z : GaussianInt) (hz : z.norm.natAbs^r < 2^64) : (z^r).norm ≤ 1 := by
      have hu : z.norm.natAbs ≤ 1 := by
        by_contra! h2
        exact Nat.not_lt_of_le ((Nat.pow_le_pow_right (by decide : 0 < (2:Nat))
          hge).trans (Nat.pow_le_pow_left h2 r)) hz
      have hh : (z^r).norm.natAbs ≤ 1 := by
        rw [norm_power, Int.natAbs_pow]
        simpa using Nat.pow_le_pow_left hu r
      omega
    have hn := quad (a^2) (I*b^2)
    rw [hd, he, Zsqrtd.norm_mul, show I.norm = 1 by decide,
        norm_power a, norm_power b] at hn
    have h1 : 2 ≤ a.norm := by have := GaussianInt.norm_nonneg a; omega
    nlinarith [small d bd, small e be, sq_nonneg b.norm]
  have ho : Odd r := hr.odd_of_ne_two (by omega)
  have an : a ≠ 0 := by rintro rfl; exact absurd ha (by decide)
  have bn : b ≠ 0 := by rintro rfl; exact absurd hb (by decide)
  have w : Witness r (2*a) (2*b) d e := by
    refine ⟨bd,be,dd,mul_ne_zero (by decide) an,mul_ne_zero (by decide) bn,?_,?_⟩
    · rw [← hd, ← he]; ring
    · rw [← hd, ← he]
      calc
        _ = -4 * I^2 * b^2 := by rw [isq]; ring
        _ = _ := by ring
  obtain ⟨A,B,D,E,W,h0,h1⟩ := sector ho w
  obtain ⟨x,hx⟩ := Int.eq_ofNat_of_zero_le (le_trans h0 h1)
  obtain ⟨y,hy⟩ := Int.eq_ofNat_of_zero_le h0
  have hxy : y ≤ x := by omega
  have hn := W.bd
  have hp := W.dd
  rw [GaussianInt.natAbs_norm_eq,hx,hy] at hn hp
  simp only [Int.natAbs_natCast] at hn hp
  have hx1 : 1 ≤ x := by
    by_contra! hlo
    rw [show x = 0 by omega, show y = 0 by omega] at hp
    exact absurd hp (by decide)
  obtain ⟨s,hs⟩ := obtain_task hr hr5 hrmax hxy hx1 hn hp
  exact exclude hr5 ho W hx hy hxy hs

end G4S
