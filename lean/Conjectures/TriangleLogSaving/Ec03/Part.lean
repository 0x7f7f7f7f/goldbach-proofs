import Conjectures.TriangleLogSaving.Ec03.Divisibility
import Conjectures.TriangleLogSaving.Ec03.Frame

open Finset
noncomputable section
namespace EC03

/-- One realization of a nonzero representative in a chosen family. -/
structure Part (R Y d : ℕ) (σ : ℤ) (k m : ℕ) where
  v : ℕ
  r : ℕ
  p : ℕ
  h : ℕ
  tag : Tagged R Y d σ v
  rp : r.Prime
  rlo : Y^400 < r
  rhi : r ≤ Y^496
  bandp : p ∈ band Y k (k+4)
  hpos : 0 < h
  hhi : h ≤ R^7
  value : v*r*p*h = m

namespace Part
variable {U R Y Z d P j k m : ℕ} {σ : ℤ} {D : Finset (ℕ × ℕ)}

theorem obtain_part [Fact P.Prime] (a : Params U R Y Z d P)
    (l : Levels j k) (hw : Marked R Y σ D)
    (x : ZMod P) (hx : 0 < mults (roster R Y d j D) x) :
    Nonempty (Part R Y d σ k x.val) := by
  obtain ⟨w,hw',hz,hd⟩ := mults_mem_iff.mp hx
  obtain ⟨h,he⟩ := hd
  obtain ⟨hh,hs⟩ := (roster_set a l hw).leftover a hw' hz he
  obtain ⟨i,hi,p,hp,rfl⟩ := mem_appendPrimes.mp hw'
  have hbp := (band_narrow a l hw hi hp).1
  obtain ⟨v,hv,r,hr,rfl⟩ := mem_addBand.mp hi
  obtain ⟨hrp,hlo,hhi⟩ := mem_band.mp hr
  have := l.rhi
  exact ⟨⟨v,r,p,h,tagged_of_mem hw hv,hrp,powBelow hlo a.sc.hy l.rlo,
    powUp hhi a.sc.hy (by omega),hbp,hh,hs,he.symm⟩⟩

variable (x : Part R Y d σ k m)

def seed := x.v*x.r*x.h

theorem seed_mul : x.seed*x.p = m := by
  rw [seed,mul_right_comm]
  exact x.value

theorem prime : x.p.Prime := (mem_band.mp x.bandp).1
theorem lower : Y^k < x.p := (mem_band.mp x.bandp).2.1
theorem upper : x.p ≤ Y^(k+4) := (mem_band.mp x.bandp).2.2
include x
theorem seed_odd (hm : Odd m) : Odd x.seed := by
  rw [← x.seed_mul] at hm
  exact (Nat.odd_mul.mp hm).1

theorem divides : x.p ∣ m := ⟨x.seed, x.seed_mul.symm.trans (mul_comm _ _)⟩

theorem other (a : Params U R Y Z d P) {q : ℕ} (hq : q.Prime) (hl : Y^1376 < q)
    (hne : q ≠ x.p) : ¬ q ∣ m := by
  have hv := x.tag.sizes a.sc
  have hp : 0 < x.seed :=
    Nat.mul_pos (Nat.mul_pos ((a.sc.ypow _).trans hv.1) x.rp.pos) x.hpos
  have hu : x.seed ≤ Y^1376 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hv.2 x.rhi) (x.hhi.trans (a.rbound (by decide : 7 ≤ 20)))
    rw [← pow_add,← pow_succ] at h
    exact powUp h a.sc.hy (by decide)
  rw [← x.seed_mul]
  intro hd
  rcases hq.dvd_mul.mp hd with hd|hd
  · exact hl.not_ge ((Nat.le_of_dvd hp hd).trans hu)
  exact hne ((Nat.prime_dvd_prime_iff_eq hq x.prime).mp hd)

end Part

end EC03
