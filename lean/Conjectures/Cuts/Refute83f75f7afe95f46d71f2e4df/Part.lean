import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Weights
import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.Frame

open Finset Filter Real
noncomputable section
namespace EG02


/-- A coordinate realized as a small multiplier times a specified large prime. -/
structure Part (Y : ℕ) (S : Finset ℕ) (a b m : ℕ) where
  t : ℕ
  r : ℕ
  p : ℕ
  h : ℕ
  ht : t ∈ S
  bandp : p ∈ band Y b (b+4)
  pkt : Packet Y t r p h
  value : t*r*p*h = m

namespace Part
variable {Y P : ℕ} {S : Finset ℕ} {a b m : ℕ}

theorem exists_of_pos [Fact P.Prime] (hp : P ≤ Y^2001) (rd : RangeData Y S a b)
    (x : ZMod P) (hv : 0 < mults (products Y S a b) x) :
    Nonempty (Part Y S a b x.val) := by
  obtain ⟨w,hw,hz,hdiv⟩ := mults_mem_iff.mp hv
  obtain ⟨t,ht,r,hr,p,hpp,rfl⟩ := mem_products.mp hw
  obtain ⟨h,hh⟩ := hdiv
  have hp' : 0 < h := Nat.pos_of_ne_zero (by
    rintro rfl
    rw [mul_zero] at hh
    exact hz hh)
  exact ⟨⟨t,r,p,h,ht,hpp,rd.packet ht hr hpp hp'
    ((le_of_eq hh.symm).trans (x.val_lt.le.trans hp)),hh.symm⟩⟩

variable (c : Part Y S a b m)

def seed := c.t * c.r * c.h

theorem seed_mul : c.seed * c.p = m := by
  rw [seed,mul_right_comm]
  exact c.value

theorem prime : c.p.Prime := c.pkt.pp
theorem lower : Y^b < c.p := (mem_band.mp c.bandp).2.1
theorem upper : c.p ≤ Y^(b+4) := (mem_band.mp c.bandp).2.2
theorem seed_pos : 0 < c.seed :=
  Nat.mul_pos (Nat.mul_pos c.pkt.base.pos c.pkt.rp.pos) c.pkt.hpos
include c
theorem seed_odd (hm : Odd m) : Odd c.seed := by
  rw [← c.seed_mul] at hm
  exact (Nat.odd_mul.mp hm).1

theorem divides : c.p ∣ m := ⟨c.seed, c.seed_mul.symm.trans (mul_comm _ _)⟩

theorem other (hy : 2 ≤ Y) {q : ℕ} (hq : q.Prime) (hl : Y^1376 < q)
    (hne : q ≠ c.p) : ¬ q ∣ m := by
  rw [← c.seed_mul]
  intro hd
  rcases hq.dvd_mul.mp hd with hd|hd
  · exact hl.not_ge ((Nat.le_of_dvd c.seed_pos hd).trans (c.pkt.smaller hy))
  exact hne ((Nat.prime_dvd_prime_iff_eq hq c.prime).mp hd)

end Part

theorem slice_of_light {P Y A a b : ℕ} [Fact P.Prime] {D : Finset ℕ}
    {x : ZMod P} (hp : 0 < light Y A D a b x) :
    slab (Y^2000) A x.val ∧ 0 < mults (products Y D a b) x := by
  have hh : 0 ≤ mass D := sum_nonneg (by intros; positivity)
  have hv : 0 < slice (Y^2000) A (products Y D a b) x := by
    by_contra! hv
    exact hp.not_ge (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hv) hh)
  unfold slice at hv
  split at hv
  · exact ⟨by assumption,hv⟩
  · exact (lt_irrefl _ hv).elim

end EG02
