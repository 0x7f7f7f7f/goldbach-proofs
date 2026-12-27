import Conjectures.GaussianBeal.CubesFive.Geometry
import Conjectures.GaussianBeal.CubesFive.SieveSound
import Conjectures.GaussianBeal.CubesFive.SieveTable

namespace CubesFive

open Scan

theorem sieveCore {a b d e : GaussianInt} {k : ℕ}
    (ha : 2 ≤ a.norm.natAbs) (hb : 2 ≤ b.norm.natAbs)
    (hk : k ≤ 1)
    (hd : (3:GaussianInt)^k * (a+b)=d^5) (he : a^2-a*b+b^2=3^k*e^5)
    (hde : IsCoprime d e) (hd0 : d≠0)
    (he2 : ¬2 ∣ e.norm.natAbs) (hk3 : k = 1 → (3:GaussianInt) ∣ d)
    (bd : d.norm.natAbs^5 < 2^(if k=0 then 68 else 64)) (be : e.norm.natAbs^5 < 2^(if k=0 then 135 else 120)) : False := by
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
  have HS : (3*3^k*(a-b))^2 + 3*d^(2*5) = 12*27^k*e^5 := by
    rw [Nat.mul_comm 2 5, pow_mul, ← hd]
    calc
      _ = 12*(3^k)^2*(a^2-a*b+b^2) := by ring
      _ = 12*((3:GaussianInt)^3)^k*e^5 := by
        rw [he, show ((3:GaussianInt)^3)^k = (3^k)^3 by
          rw [← pow_mul, ← pow_mul, Nat.mul_comm 3 k]]
        ring
      _ = _ := by rw [show (3:GaussianInt)^3 = 27 by decide]
  have hm : k=0 → ∃ v : GaussianInt, e = d^2 + 3*v := by
    rintro rfl
    rw [pow_zero, one_mul] at hd he
    exact aligned hd he
  have ax : k=1 → ∃ z v : GaussianInt, e=z^2+3*v := by
    rintro rfl
    rw [pow_one] at hd he
    exact Scan.axis hd he (hk3 rfl)
  have be' : e.norm.natAbs^5 < 2^135 := by
    split at be
    · exact be
    · exact lt_of_lt_of_le be (by decide)
  have hn3 : ¬((3:GaussianInt) ∣ d ∧ (3:GaussianInt) ∣ e) := by
    rintro ⟨hu,hv⟩
    have ht := Zsqrtd.norm_eq_one_iff.mpr (hde.isUnit_of_dvd' hu hv)
    exact absurd ht (by decide)
  have w : Witness 5 k d e (3*3^k*(a-b)) := ⟨bd,be',hd0,HS,ex,hm,ax,hn3,he2,hk3⟩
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
  have hn' : (x*x+y*y)^5 < 2^68 := by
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
    have hnz : ¬(x % 3 = 0 ∧ y % 3 = 0) := by
      rintro ⟨h1,h2⟩
      have h3 : (3:GaussianInt) ∣ D := three_of_coords (by omega) (by omega)
      apply W.no3
      refine ⟨h3, ?_⟩
      rw [hv]
      exact dvd_add (by rw [sq]; exact dvd_mul_of_dvd_left h3 _) (dvd_mul_right _ _)
    exact exclude W (by decide) hx hy (by omega) (by omega) (hs hnz)
  · subst k
    obtain ⟨h3,h4⟩ := divisible hx hy (W.mul3 rfl)
    obtain ⟨z,q,hq⟩ := W.ax rfl
    let A := (E.re % 3).toNat
    let B := (E.im % 3).toNat
    have hAB : A = 0 ∨ B = 0 := Scan.coords hq
    have hA : A < 3 := by unfold A; omega
    have hB : B < 3 := by unfold B; omega
    have hnz : ¬(A=0 ∧ B=0) := by
      rintro ⟨hA,hB⟩
      unfold A at hA
      unfold B at hB
      exact W.no3 ⟨W.mul3 rfl,three_of_coords (by omega) (by omega)⟩
    have hm : (A,B) ∈ axes := by
      simp only [axes,List.mem_cons, Prod.mk.injEq,List.not_mem_nil,or_false]
      omega
    exact exclude W (by decide) hx hy (u := A) (v := B) rfl rfl (ht h3 h4 hn (A,B) hm)

open SeventeenThreeHighMaster

theorem Data.sieve (s : Data) (hr : s.r=5)
    (ha : 2 ≤ s.a.norm.natAbs) (hb : 2 ≤ s.b.norm.natAbs)
    (hd : gN (s.d^s.r) < 2^(if s.k=0 then 68 else 64)) (he : gN (s.e^s.r) < 2^(if s.k=0 then 135 else 120)) : False := by
  have h1 := s.hd
  have h2 := s.he
  rw [hr] at h1 h2 hd he
  change (s.d^5).norm.natAbs < 2^(if s.k=0 then 68 else 64) at hd
  change (s.e^5).norm.natAbs < 2^(if s.k=0 then 135 else 120) at he
  rw [Scan.normPow] at hd he
  exact sieveCore ha hb s.hk h1 h2 s.hde s.hd0 s.he2 s.hk3 hd he

end CubesFive
