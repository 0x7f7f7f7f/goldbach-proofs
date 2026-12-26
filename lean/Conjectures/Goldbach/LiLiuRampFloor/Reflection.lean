import Mathlib

open Finset

namespace CentralRamp
noncomputable section

def window (X : ℕ) := (Icc ((X + 2) / 3) (2 * X / 3)).filter Nat.Prime

def weight (X d : ℕ) := (ArithmeticFunction.moebius d : ℝ) *
    (Real.log X / 3 - Real.log d)

def short (X n : ℕ) := ∑ d ∈ n.divisors.filter (fun d => d ^ 3 ≤ X), weight X d

def total (X : ℕ) (g : ℕ → ℝ) := ∑ p ∈ window X, Real.log p * g (X - p)

def root (X : ℕ) := (X : ℝ) ^ (1 / 3 : ℝ)

def moduli (X : ℕ) := (Icc 1 ⌊root X⌋₊).filter (fun d => d.Coprime X)

def theta (X d : ℕ) := ∑ p ∈ (window X).filter (fun p => Nat.ModEq d p X), Real.log p

def density (X : ℕ) := ∑ d ∈ moduli X, weight X d / (d.totient : ℝ)

theorem root_cube (X : ℕ) : root X ^ 3 = (X : ℝ) := by
  rw [root, ← Real.rpow_mul_natCast (Nat.cast_nonneg X)]
  norm_num

theorem root_cut (X d : ℕ) : d ≤ ⌊root X⌋₊ ↔ d ^ 3 ≤ X := by
  have h : 0 ≤ root X := by unfold root; positivity
  rw [Nat.le_floor_iff h, ← pow_le_pow_iff_left₀ (Nat.cast_nonneg d) h (by decide : 3 ≠ 0),
    root_cube]
  norm_cast

theorem central {X p : ℕ} (hX : 128 ≤ X) (hp : p ∈ window X) :
    p.Prime ∧ 1 < X - p ∧ p ≤ X ∧ X < p ^ 3 := by
  obtain ⟨h, hp'⟩ := mem_filter.mp hp
  obtain ⟨ha,hb⟩ := mem_Icc.mp h
  have hsq : 4 * p ≤ p * p := Nat.mul_le_mul_right p (by omega)
  have hcu : p * p ≤ p ^ 3 := by
    simpa only [pow_succ, pow_zero, one_mul, mul_one] using
      Nat.mul_le_mul_left (p * p) (show 1 ≤ p by omega)
  exact ⟨hp', by omega, by omega, by omega⟩

theorem unit_of_hit {X p d : ℕ} (hX : 128 ≤ X) (hp : p ∈ window X)
    (hd : 1 ≤ d) (hc : d ^ 3 ≤ X) (h : d ∣ X - p) : d.Coprime X := by
  obtain ⟨hpr,_,hle,hgt⟩ := central hX hp
  have hlt : d < p := by
    by_contra! hbad
    exact hgt.not_ge ((Nat.pow_le_pow_left hbad 3).trans hc)
  have hco := (Nat.coprime_of_lt_prime (by omega) hlt hpr).symm
  refine Nat.coprime_of_dvd fun q hq hqd hqX => ?_
  have hpq : q ∣ p := by
    have hx := Nat.dvd_sub hqX (dvd_trans hqd h)
    rwa [Nat.sub_sub_self hle] at hx
  exact hq.ne_one (Nat.eq_one_of_dvd_coprimes hco hqd hpq)

theorem divisors_eq {X p : ℕ} (hX : 128 ≤ X) (hp : p ∈ window X) :
    (X - p).divisors.filter (fun d => d ^ 3 ≤ X) =
      (moduli X).filter (fun d => Nat.ModEq d p X) := by
  obtain ⟨_,hn,hpX,_⟩ := central hX hp
  ext d
  rw [mem_filter, Nat.mem_divisors, mem_filter, moduli, mem_filter, mem_Icc,
    root_cut, Nat.modEq_iff_dvd' hpX]
  constructor
  · rintro ⟨⟨hd, hn'⟩, hc⟩
    have hd1 := Nat.pos_of_dvd_of_pos hd (show 0 < X - p by omega)
    exact ⟨⟨⟨hd1, hc⟩, unit_of_hit hX hp hd1 hc hd⟩, hd⟩
  · rintro ⟨⟨⟨_, hc⟩, _⟩, hd⟩
    exact ⟨⟨hd, by omega⟩, hc⟩

theorem exchange {X : ℕ} (hX : 128 ≤ X) :
    total X (short X) = ∑ d ∈ moduli X, weight X d * theta X d := by
  unfold total short theta
  calc
    _ = ∑ p ∈ window X, ∑ d ∈ moduli X,
        if Nat.ModEq d p X then Real.log p * weight X d else 0 := by
      refine sum_congr rfl fun p hp => ?_
      rw [divisors_eq hX hp, mul_sum, sum_filter]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun d _ => ?_
      rw [mul_sum, sum_filter]
      simp_rw [mul_comm (weight X d)]

theorem signed_error {X : ℕ} (hX : 128 ≤ X) :
    total X (short X) - X / 3 * density X =
      ∑ d ∈ moduli X, weight X d * (theta X d - (X : ℝ) / 3 / (d.totient : ℝ)) := by
  rw [exchange hX, density, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end
end CentralRamp
