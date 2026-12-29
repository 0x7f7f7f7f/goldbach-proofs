import Conjectures.TriangleLogSaving.Hd04.FourSieve

/-!
After translating the coordinate 3u by R=(z−1)m, the four forbidden
residues have nonnegative representatives 0, R, R+m, R+3m.
-/

open Finset

namespace HD04.FP

def exceptional (z m D : ℕ) : ℕ := m * D * (z * (z-1) * (z+2))

def shift (z m : ℕ) : ℕ := (z-1)*m

def roots (z m p : ℕ) : Finset ℕ :=
  {0, shift z m % p, (shift z m + m) % p, (shift z m + 3*m) % p}

lemma shift_eq {z m : ℕ} (hz : 4 ≤ z) :
    shift z m + m = z*m := by
  rw [shift, ← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ z)]

lemma point_eq {u v z m : ℕ} (hz : 4 ≤ z) (hm : m = 3*u+z*v) :
    shift z m + 3*u = z*(3*u+(z-1)*v) := by
  have h : z-1+1 = z := Nat.sub_add_cancel (by omega : 1 ≤ z)
  rw [shift, hm]
  calc
    _ = (z-1+1)*(3*u) + z*((z-1)*v) := by ring
    _ = _ := by rw [h, Nat.mul_add z]

lemma tri_eq {u v z m : ℕ} (hm : m = 3*u+z*v) :
    3*u + 3*(2*u+z*v) = 3*m := by rw [hm]; ring

lemma jump {x y d p : ℕ} (h : x+d=y) (hd : ¬ p ∣ d) : x % p ≠ y % p := by
  intro he
  subst y
  have h' := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he.symm)
  exact hd (by simpa using h')

structure Good (z m D p : ℕ) : Prop where
  pr : p.Prime
  large : 9 ≤ p
  nd : ¬ p ∣ D
  nm : ¬ p ∣ m
  nz : ¬ p ∣ z
  nz₁ : ¬ p ∣ z-1
  nz₂ : ¬ p ∣ z+2

lemma good_of_prime {z m D p : ℕ} (hp : p.Prime) (h : 9 ≤ p)
    (hn : ¬ p ∣ exceptional z m D) : Good z m D p := by
  simp only [exceptional, hp.dvd_mul, not_or] at hn
  exact ⟨hp,h,hn.1.2,hn.1.1,hn.2.1.1,hn.2.1.2,hn.2.2⟩

lemma not_mul {p a b : ℕ} (hp : p.Prime) (ha : ¬ p ∣ a) (hb : ¬ p ∣ b) :
    ¬ p ∣ a*b := fun hd => (hp.dvd_mul.mp hd).elim ha hb

lemma roots_valid {z m D p : ℕ} (hz : 4 ≤ z) (h : Good z m D p) :
    FourSieve.Sieve.Valid (roots z m) p := by
  have h₂ : ¬ p ∣ 2 := fun hd => (show 2 < p by have := h.large; omega).not_ge
    (Nat.le_of_dvd (by decide) hd)
  have h₃ : ¬ p ∣ 3 := fun hd => (show 3 < p by have := h.large; omega).not_ge
    (Nat.le_of_dvd (by decide) hd)
  have h₀₁ : 0 ≠ shift z m % p :=
    fun he => not_mul h.pr h.nz₁ h.nm (Nat.dvd_of_mod_eq_zero he.symm)
  have h₀₂ : 0 ≠ (shift z m + m) % p := by
    rw [shift_eq hz]
    exact fun he => not_mul h.pr h.nz h.nm (Nat.dvd_of_mod_eq_zero he.symm)
  have h₀₃ : 0 ≠ (shift z m + 3*m) % p := by
    rw [show shift z m + 3*m = (z+2)*m by
      rw [show shift z m + 3*m = (shift z m + m) + 2*m by ring, shift_eq hz, Nat.add_mul]]
    exact fun he => not_mul h.pr h.nz₂ h.nm (Nat.dvd_of_mod_eq_zero he.symm)
  have h₁₂ : shift z m % p ≠ (shift z m + m) % p := jump rfl h.nm
  have h₁₃ : shift z m % p ≠ (shift z m + 3*m) % p := jump rfl (not_mul h.pr h₃ h.nm)
  have h₂₃ : (shift z m + m) % p ≠ (shift z m + 3*m) % p :=
    jump (by ring) (not_mul h.pr h₂ h.nm)
  constructor
  · intro i hi
    simp only [roots, mem_insert, mem_singleton] at hi
    rcases hi with rfl | rfl | rfl | rfl
    · exact mem_range.mpr h.pr.pos
    all_goals exact mem_range.mpr (Nat.mod_lt _ h.pr.pos)
  · simp [roots, h₀₁, h₀₂, h₀₃, h₁₂, h₁₃, h₂₃]

lemma roots_avoid {u v z m D p : ℕ} (hz : 4 ≤ z) (h : Good z m D p)
    (hm : m = 3*u+z*v)
    (hs : ¬ p ∣ u ∧ ¬ p ∣ v ∧ ¬ p ∣ 3*u+(z-1)*v ∧ ¬ p ∣ 2*u+z*v) :
    (shift z m + 3*u) % p ∉ roots z m p := by
  have h₃ : ¬ p ∣ 3 := fun hd => (show 3 < p by have := h.large; omega).not_ge
    (Nat.le_of_dvd (by decide) hd)
  simp only [roots, mem_insert, mem_singleton, not_or]
  refine ⟨?_, (jump rfl (not_mul h.pr h₃ hs.1)).symm, ?_, ?_⟩
  · rw [point_eq hz hm]
    exact fun he => not_mul h.pr h.nz hs.2.2.1 (Nat.dvd_of_mod_eq_zero he)
  · exact jump (by rw [Nat.add_assoc, ← hm]) (not_mul h.pr h.nz hs.2.1)
  · exact jump (by rw [Nat.add_assoc, tri_eq hm]) (not_mul h.pr h₃ hs.2.2.2)

end HD04.FP
