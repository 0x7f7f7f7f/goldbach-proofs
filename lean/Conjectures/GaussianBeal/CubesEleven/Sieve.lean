import Conjectures.GaussianBeal.CubesEleven.SieveSound
import Conjectures.GaussianBeal.CubesEleven.SieveTable

namespace CubesEleven

open Scan

theorem sieve {a b c d e : GaussianInt} {k : ℕ}
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs) (_hc : 2 ≤ c.norm.natAbs)
    (_hab : IsCoprime a b) (_hac : IsCoprime a c) (_hbc : IsCoprime b c)
    (_h : a^3+b^3=c^11) (hk : k ≤ 1)
    (hd : (3:GaussianInt)^k * (a+b)=d^11) (he : a^2-a*b+b^2=3^k*e^11)
    (_hde : IsCoprime d e) (hd0 : d≠0) (_he0 : e≠0)
    (_he2 : ¬2 ∣ e.norm.natAbs) (hk3 : k = 1 → (3:GaussianInt) ∣ d)
    (bd : d.norm.natAbs^11 < 2^(if k=0 then 122 else 115))
    (be : e.norm.natAbs^11 < 2^(if k=0 then 248 else 240)) : False := by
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
  have HS : (3*3^k*(a-b))^2 + 3*d^(2*11) = 12*27^k*e^11 := by
    rw [Nat.mul_comm 2 11, pow_mul, ← hd]
    calc
      _ = 12*(3^k)^2*(a^2-a*b+b^2) := by ring
      _ = 12*((3:GaussianInt)^3)^k*e^11 := by
        rw [he, show ((3:GaussianInt)^3)^k = (3^k)^3 by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 k]]
        ring
      _ = _ := by rw [show (3:GaussianInt)^3 = 27 by decide]
  have bE : e.norm.natAbs^11 < 2^248 := by
    split at be
    · exact be
    · exact lt_of_lt_of_le be (by decide)
  have hm : k=0 → ∃ v : GaussianInt, e = d^2 + 3*v := by
    rintro rfl
    rw [pow_zero, one_mul] at hd he
    exact aligned hd he
  have w : Witness 11 k d e (3*3^k*(a-b)) := ⟨bd,bE,hd0,HS,ex,hm,hk3⟩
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
  have hn' : (x*x+y*y)^11 < 2^122 := by
    split at hn
    · exact hn
    · exact lt_of_lt_of_le hn (by decide)
  obtain ⟨s,t,hs,ht⟩ := obtain_task hxy hx1 hn'
  rcases (show k = 0 ∨ k = 1 by omega) with h0|h1
  · subst k
    obtain ⟨v,hv⟩ := W.mod3 rfl
    have hr : E.re = ((x*x:Nat):ℤ) - ((y*y:Nat):ℤ) + 3*v.re := by
      rw [hv, sq, Zsqrtd.re_add, Zsqrtd.re_mul, Zsqrtd.re_mul, hx, hy,
        show (3:GaussianInt).re = 3 by decide, show (3:GaussianInt).im = 0 by decide]
      push_cast
      ring
    have hi : E.im = (2*x*y:Nat) + 3*v.im := by
      rw [hv, sq, Zsqrtd.im_add, Zsqrtd.im_mul, Zsqrtd.im_mul, hx, hy,
        show (3:GaussianInt).re = 3 by decide, show (3:GaussianInt).im = 0 by decide]
      push_cast
      ring
    have hsq := Nat.mul_le_mul hxy hxy
    exact exclude W hx hy hxy (Nat.mod_lt _ (by decide : 0 < 3)) (Nat.mod_lt _ (by decide : 0 < 3))
      (by omega) (by omega) hs
  · subst k
    obtain ⟨h3,h4⟩ := divisible hx hy (W.mul3 rfl)
    have h5 : (x*x+y*y)^11 < 2^115 := hn
    let A := (E.re % 3).toNat
    let B := (E.im % 3).toNat
    have hA : A < 3 := by unfold A; omega
    have hB : B < 3 := by unfold B; omega
    exact exclude W hx hy hxy hA hB (by unfold A; omega) (by unfold B; omega)
      (ht h3 h4 h5 A B hA hB)

end CubesEleven
