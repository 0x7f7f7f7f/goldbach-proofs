import Conjectures.TriangleLogSaving.Ek04.Params
import Conjectures.TriangleLogSaving.Ek04.Isolated
import Conjectures.TriangleLogSaving.Ek04.FactorMass

open Finset Real
noncomputable section
namespace EK04

/-- Multiply g by a prime at the scale dictated by its marked divisor b. -/
def tip (d b : ℕ) := win ((d:ℝ) / (2*b))

variable {U R Y Z d P b g t v : ℕ} {σ : ℤ}

lemma mem_tip (hb : 0 < b) :
    t ∈ tip d b ↔ t.Prime ∧ d < 2*(t*b) ∧ t*b ≤ d := by
  rw [tip,mem_win (by positivity)]
  have h : (d:ℝ)/(2*b) < t ↔ d < 2*(t*b) := by
    rw [div_lt_iff₀ (by positivity),mul_left_comm]
    exact_mod_cast Iff.rfl
  have k : (t:ℝ) ≤ 2*((d:ℝ)/(2*b)) ↔ t*b ≤ d := by
    rw [show 2*((d:ℝ)/(2*b)) = d/(b:ℝ) by field_simp,le_div_iff₀ (by positivity)]
    exact_mod_cast Iff.rfl
  exact and_congr_right fun _ => and_congr h k

lemma Isolated.bpos (a : Isolated R Y σ g b) : 0 < b :=
  Nat.pos_of_dvd_of_pos a.dvd a.pos

lemma Isolated.ble (a : Isolated R Y σ g b) : b ≤ g :=
  Nat.le_of_dvd a.pos a.dvd

lemma Isolated.above (a : Isolated R Y σ g b)
    (s : Scale Y Z d P) (ht : t ∈ tip d b) : Y^124 < t := by
  have h := ((mem_tip a.bpos).mp ht).2.1
  by_contra! hle
  have hu : t*b ≤ Y^125 := (Nat.mul_le_mul hle
    (a.ble.trans a.small)).trans_eq (pow_succ Y 124).symm
  exact h.not_ge ((Nat.mul_le_mul_left _ hu).trans s.dlow)

lemma Isolated.lower (a : Isolated R Y σ g b) (s : Scale Y Z d P)
    (ht : t ∈ tip d b) : Y^125 < g*t := by
  have h := ((mem_tip a.bpos).mp ht).2.1
  have h' : t*b ≤ g*t := by rw [mul_comm t]; exact Nat.mul_le_mul_right _ a.ble
  exact lt_of_lt_of_le (Nat.lt_of_mul_lt_mul_left (s.dlow.trans_lt h)) h'

lemma Isolated.upper (a : Isolated R Y σ g b) (s : Scale Y Z d P)
    (ht : t ∈ tip d b) : g*t ≤ Y^127 := by
  have h := ((mem_tip a.bpos).mp ht).2.2
  have ht' := (Nat.le_mul_of_pos_right t a.bpos).trans (h.trans s.dup)
  rw [show (127:ℕ)=126+1 by decide,pow_succ,mul_comm g]
  exact Nat.mul_le_mul ht' a.small

lemma Isolated.tip_mass (a : Isolated R Y σ g b) (s : Scale Y Z d P) :
    1/(10000*log Y) ≤ mass (tip d b) := by
  have hb := a.bpos
  apply s.supply
  · rw [le_div_iff₀ (by positivity)]
    have h : Y*(2*b) ≤ d := by
      rw [mul_left_comm]
      refine (Nat.mul_le_mul_left _ ?_).trans s.dlow
      refine powUp ?_ s.hy (by decide : 2 ≤ 125)
      rw [sq]
      exact Nat.mul_le_mul_left _ (a.ble.trans a.small)
    exact_mod_cast h
  · rw [show 2*((d:ℝ)/(2*b)) = d/(b:ℝ) by field_simp,div_le_iff₀ (by positivity)]
    have h : d ≤ Y^2000*b :=
      (powUp s.dup s.hy (by decide : 126 ≤ 2000)).trans (Nat.le_mul_of_pos_right _ hb)
    exact_mod_cast h

def Tagged (R Y d : ℕ) (σ : ℤ) (v : ℕ) : Prop :=
  ∃ g b t : ℕ, Isolated R Y σ g b ∧ t ∈ tip d b ∧ g*t = v

lemma Tagged.sizes (a : Tagged R Y d σ v) (s : Scale Y Z d P) :
    Y^125 < v ∧ v ≤ Y^127 := by
  obtain ⟨g,b,t,w,ht,rfl⟩ := a
  exact ⟨w.lower s ht,w.upper s ht⟩

lemma Tagged.rough (a : Tagged R Y d σ v) (s : Params U R Y Z d P)
    (p : ℕ) (hp : p.Prime) (hd : p ∣ v) : R^20 < p := by
  obtain ⟨g,b,t,w,ht,rfl⟩ := a
  rcases hp.dvd_mul.mp hd with h | h
  · exact w.rough p hp h
  rw [(Nat.prime_dvd_prime_iff_eq hp ((mem_tip w.bpos).mp ht).1).mp h]
  exact s.rmax.trans_lt ((Nat.le_self_pow (by decide : 124 ≠ 0) Y).trans_lt (w.above s.sc ht))

end EK04
