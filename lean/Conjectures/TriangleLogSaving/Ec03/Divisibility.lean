import Conjectures.TriangleLogSaving.Ec03.Roster
import Conjectures.TriangleLogSaving.Ec03.TransferInterval
import Conjectures.TriangleLogSaving.Ec03.FreqCenter

open Finset Real
open scoped BigOperators
noncomputable section
namespace EC03

variable {U R Y Z d P j k i p v r m : ℕ} {σ : ℤ} {D : Finset (ℕ × ℕ)}
variable {S : Finset ℕ}

structure NarrowSet (Y R : ℕ) (S : Finset ℕ) : Prop where
  shape : ∀ m ∈ S, Y^2000 < m*R^6 ∧ m*R^5 ≤ Y^2000 ∧
    ∀ p : ℕ, p.Prime → p ∣ m → R^20 < p

lemma roster_set (a : Params U R Y Z d P) (l : Levels j k) (h : Marked R Y σ D) :
    NarrowSet Y R (roster R Y d j D) := by
  constructor
  intro m hm
  obtain ⟨i,hi,p,hp,rfl⟩ := mem_appendPrimes.mp hm
  have hi' := (a.sc.ypow _).trans_le (begin_bounds a.sc l h hi).2.2.1
  obtain ⟨hp',hl,hu⟩ := (narrow_iff a hi').mp hp
  have hpb := (mem_band.mp (band_narrow a l h hi hp).1).2.1
  refine ⟨hl,hu,?_⟩
  intro q hq hd
  obtain ⟨v,hv,r,hr,rfl⟩ := mem_addBand.mp hi
  obtain ⟨hrp,hrl,_⟩ := mem_band.mp hr
  rcases hq.dvd_mul.mp hd with hv' | hpq
  · rcases hq.dvd_mul.mp hv' with hv' | hr'
    · exact (tagged_of_mem h hv).rough a _ hq hv'
    rw [(Nat.prime_dvd_prime_iff_eq hq hrp).mp hr']
    exact a.rmax.trans_lt ((Nat.le_self_pow (by have := l.rlo; omega : j ≠ 0) Y).trans_lt hrl)
  rw [(Nat.prime_dvd_prime_iff_eq hq hp').mp hpq]
  exact a.rmax.trans_lt ((Nat.le_self_pow (by have := l.low; omega : k ≠ 0) Y).trans_lt hpb)

lemma mults_mem_iff [Fact P.Prime] {x : ZMod P} :
    0 < mults S x ↔ ∃ m ∈ S, x.val ≠ 0 ∧ m ∣ x.val := by
  rw [mults,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_pos,card_pos]
  exact exists_congr fun _ => mem_filter

lemma mults_nonneg [Fact P.Prime] (S : Finset ℕ) (x : ZMod P) : 0 ≤ mults S x := by
  rw [mults,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  positivity

namespace NarrowSet
variable (ns : NarrowSet Y R S) (a : Params U R Y Z d P)
include ns a

lemma odd (hm : m ∈ S) : Odd m := by
  apply Nat.not_even_iff_odd.mp
  intro h
  have h₂ : 2 ≤ R := by have := a.rbig; omega
  exact ((ns.shape m hm).2.2 2 Nat.prime_two (even_iff_two_dvd.mp h)).not_ge
    (h₂.trans (Nat.le_self_pow (by decide) _))

lemma size (hm : m ∈ S) {i : ℕ} (hi : i ≤ Z) : 16*i*m ≤ Y^2000 := by
  refine le_trans ?_ (ns.shape m hm).2.1
  rw [mul_comm m]
  have hR := (Nat.mul_le_mul (by decide : 16 ≤ 10000) hi).trans a.zR
  exact Nat.mul_le_mul_right _ (hR.trans (Nat.le_self_pow (by decide) _))

lemma leftover [Fact P.Prime] {x : ZMod P} (hm : m ∈ S) (hx : x.val ≠ 0)
    {g : ℕ} (he : x.val = m*g) : 0 < g ∧ g ≤ R^7 := by
  have hp : 0 < g := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at he; exact hx he)
  have hm' : 0 < m := Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at he; exact hx he)
  refine ⟨hp,Nat.le_of_mul_le_mul_left ?_ hm'⟩
  calc
    m*g = x.val := he.symm
    _ ≤ 200 * Y^2000 := x.val_lt.le.trans a.sc.pup
    _ ≤ R * (m*R^6) := Nat.mul_le_mul a.rbig (ns.shape m hm).1.le
    _ = m * R^7 := by ring

private lemma divides_other [Fact P.Prime] {x : ZMod P} (hm : m ∈ S) (hi : i ∈ S)
    (hx : x.val ≠ 0) (hd : m ∣ x.val) (he : i ∣ x.val) : m ∣ i := by
  obtain ⟨g,hg⟩ := he
  obtain ⟨hp,hl⟩ := ns.leftover a hi hx hg
  have hc : m.Coprime g := by
    by_contra h
    obtain ⟨p,hp',hd₁,hd₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact ((ns.shape m hm).2.2 p hp' hd₁).not_ge
      ((Nat.le_of_dvd hp hd₂).trans (powUp hl (by have := a.rbig; omega) (by decide)))
  rw [hg] at hd
  exact hc.dvd_of_dvd_mul_right hd

theorem one [Fact P.Prime] (x : ZMod P) : mults S x ≤ 1 := by
  rw [mults,← sum_filter,sum_const,nsmul_eq_mul,mul_one,Nat.cast_le_one]
  apply card_le_one.mpr
  intro m hm i hi
  obtain ⟨hm,hx,hd⟩ := mem_filter.mp hm
  obtain ⟨hi,_,he⟩ := mem_filter.mp hi
  exact Nat.dvd_antisymm (ns.divides_other a hm hi hx hd he) (ns.divides_other a hi hm hx he hd)

theorem small [Fact P.Prime] (i : ZMod P) :
    ‖coeff (fun x : ZMod P => mults S x - (𝔼 t : ZMod P, mults S t)) i‖ ≤
      1/(U:ℝ)^10000 := by
  refine le_trans (coeff_center_mults S (le_trans (by decide) a.rbig) a.rdvd
    a.sc.plow a.sc.pup (a.sc.ypow _) ?_ i) a.tiny
  intro m hm
  obtain ⟨hl,hu,hr⟩ := ns.shape m hm
  exact ⟨hl,hu,fun p hp hd => (Nat.pow_le_pow_right a.rpos
    (by decide : 3 ≤ 20)).trans (hr p hp hd).le⟩

end NarrowSet
end EC03
