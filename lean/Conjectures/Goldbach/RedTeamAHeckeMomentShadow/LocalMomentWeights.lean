import Mathlib
import Conjectures.Goldbach.ThetaFiberProjection
import Conjectures.Goldbach.ReflectionEnergy
import Conjectures.Goldbach.RedTeamAHeckeProgressionMoments
-- SPDX-License-Identifier: Apache-2.0

/-! The central window, reduced residue tags and normalized Fourier coefficient. -/

section
namespace HeckeShadow

open Finset

noncomputable section

def tag (p : ℕ) : Fin 30 := ⟨p % 30, Nat.mod_lt _ (by decide)⟩

def part (P : Finset ℕ) (a : Fin 30) := P.filter fun p => p % 30 = a.val
end
end HeckeShadow
end
section
namespace HeckeShadow

open Finset Filter

noncomputable section

def primes (n : ℕ) := (Icc ((n+2)/3) (2*n/3)).filter Nat.Prime
def order (n : ℕ) := 2 * ⌊(Real.log n) ^ (1/8 : ℝ)⌋₊
def val (p : ℕ) : ℝ := (HeckeNormalization.frozenTau p : ℝ) / (2 * (p:ℝ) ^ (11/2 : ℝ))
def wt (p : ℕ) : ℝ := Real.log p

theorem prime_facts {n p : ℕ} (hp : p ∈ primes n) :
    p.Prime ∧ (n+2)/3 ≤ p ∧ p ≤ 2*n/3 :=
  ⟨(mem_filter.mp hp).2, mem_Icc.mp (mem_filter.mp hp).1⟩

theorem prime_le {n p : ℕ} (hp : p ∈ primes n) : p ≤ n := by
  have h := (prime_facts hp).2.2
  omega

theorem val_bound {n p : ℕ} (hn : 4032 ≤ n) (hp : p ∈ primes n) : |val p| ≤ 1 := by
  obtain ⟨h,hp',_⟩ := prime_facts hp
  have : Fact p.Prime := ⟨h⟩
  exact HeckeNormalization.normalized_abs_le_one p h (R67.tau_bound (by omega))

theorem wt_bound {n p : ℕ} (hn : 9 ≤ n) (hp : p ∈ primes n) :
    1 ≤ wt p ∧ wt p ≤ Real.log n := by
  obtain ⟨h,hl,_⟩ := prime_facts hp
  have hr : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have hpos : (0:ℝ) < p := by linarith
  exact ⟨(Real.le_log_iff_exp_le hpos).mpr (by linarith [Real.exp_one_lt_d9]),
    Real.log_le_log hpos (by exact_mod_cast prime_le hp)⟩

theorem reduced {n : ℕ} (hn : 93 ≤ n) {a : Fin 30}
    (ha : (part (primes n) a).Nonempty) : a.val.Coprime 30 := by
  obtain ⟨p, hp⟩ := ha
  obtain ⟨hp,e⟩ := mem_filter.mp hp
  obtain ⟨h,hp',_⟩ := prime_facts hp
  have hc : Nat.Coprime p 30 := h.coprime_iff_not_dvd.mpr
    (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 30) hd; omega)
  rw [← e, Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec]
  exact hc.symm
end
end HeckeShadow
end
section
namespace HeckeShadow

open Finset

noncomputable section


def denSq (p : ℕ) : ℤ := 4 * (p:ℤ)^11

theorem denSq_cast (p : ℕ) : (denSq p : ℝ) = 4 * (p:ℝ)^11 := by
  unfold denSq
  push_cast
  rfl


theorem val_num {p : ℕ} (hp : 0 < p) :
    ((HeckeNormalization.frozenTau p ^ 2:ℤ):ℝ) = (denSq p:ℝ) * val p ^ 2 := by
  have hpos : (0:ℝ) < p := by exact_mod_cast hp
  have hr : ((p:ℝ)^(11/2:ℝ))^2 = (p:ℝ)^11 := by
    rw [← Real.rpow_mul_natCast hpos.le]
    norm_num
  rw [denSq_cast,val,div_pow,mul_pow,hr,Int.cast_pow]
  field_simp
  norm_num
end
end HeckeShadow
end
