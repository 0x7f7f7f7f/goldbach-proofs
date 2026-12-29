import Conjectures.Cuts.Refute83f75f7afe95f46d71f2e4df.FreqWave
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Int.Basic

open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace EG02

variable {P : ℕ} [Fact P.Prime]

namespace Freq

/-- An integral form of the approximation, retaining coprimality. -/
theorem approximate (i : ZMod P) (Q : ℕ) (hQ : 0 < Q) :
    ∃ (a : ℤ) (q : ℕ), 0 < q ∧ q ≤ Q ∧ IsCoprime (q : ℤ) a ∧
      |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ) := by
  obtain ⟨r,hr,hq⟩ := Real.exists_rat_abs_sub_le_and_den_le
    ((i.val : ℝ) / (P : ℝ)) hQ
  refine ⟨r.num,r.den,r.pos,hq,?_,?_⟩
  · exact Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced.symm)
  have hp : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hd : 0 < (r.den : ℝ) := by exact_mod_cast r.pos
  rw [Rat.cast_def, div_sub_div _ _ hp.ne' hd.ne', abs_div,
    abs_of_pos (mul_pos hp hd), div_le_div_iff₀ (mul_pos hp hd) (by positivity)] at hr
  have hh : |(r.den : ℝ)*i.val - r.num*P| * ((Q : ℝ)+1) ≤ (P : ℝ) := by
    apply (mul_le_mul_iff_of_pos_right hd).mp
    rw [mul_assoc, mul_comm (r.den : ℝ) (i.val : ℝ)]
    simpa only [one_mul, mul_comm (P : ℝ) (r.num : ℝ)] using hr
  have hh' : |(r.den : ℝ)*i.val - r.num*P| * (Q : ℝ) ≤ P :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (abs_nonneg _)).trans hh
  exact_mod_cast hh'

def remLift (i : ZMod P) (b : ℕ) : ℤ := ((b : ZMod P)*i).valMinAbs

def quotient (i : ZMod P) (b : ℕ) : ℤ :=
  ((b : ℤ)*i.val - remLift i b) / P

def residue (i : ZMod P) (a : ℤ) (q b : ℕ) : ℤ :=
  a*b - (q : ℤ)*quotient i b

theorem residue_eq (i : ZMod P) (a : ℤ) (q b : ℕ) :
    (P : ℤ) * residue i a q b =
      (q : ℤ) * remLift i b - (b : ℤ) * ((q : ℤ)*i.val - a*P) := by
  have hdiv : (P : ℤ) ∣ ((b : ℤ)*i.val - remLift i b) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val, remLift, ZMod.coe_valMinAbs, sub_self]
  have hmul : (P : ℤ) * quotient i b = (b : ℤ)*i.val - remLift i b :=
    Int.mul_ediv_cancel' hdiv
  unfold residue
  rw [mul_sub, mul_left_comm (P : ℤ) (q : ℤ), hmul]
  ring

theorem residue_ne (i : ZMod P) (a : ℤ) (q b : ℕ) (ha : IsCoprime (q : ℤ) a)
    (hb : ¬ q ∣ b) : residue i a q b ≠ 0 := by
  intro h
  have he : (q : ℤ) ∣ a*b := ⟨quotient i b, sub_eq_zero.mp h⟩
  exact hb (by exact_mod_cast ha.dvd_of_dvd_mul_left he)

theorem residue_inj (i : ZMod P) (a : ℤ) (q : ℕ) (hq : 0 < q)
    (ha : IsCoprime (q : ℤ) a) :
    Function.Injective (fun b : ℕ => (b/q,residue i a q b)) := by
  intro b c h
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have hd : (q : ℤ) ∣ a*((b : ℤ)-c) := by
    refine ⟨quotient i b - quotient i c, ?_⟩
    unfold residue at h2
    linarith
  have he : (q : ℤ) ∣ ((b : ℤ)-c) := ha.dvd_of_dvd_mul_left hd
  have hcast : (b : ℤ)-c = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs he
    have h3 := Nat.mod_add_div b q
    have h4 := Nat.mod_add_div c q
    rw [h1] at h3
    have h5 := Nat.mod_lt b hq
    have h6 := Nat.mod_lt c hq
    omega
  omega

theorem residue_short (i : ZMod P) (a : ℤ) (q Q T b : ℕ)
    (ha : IsCoprime (q : ℤ) a)
    (hap : |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ))
    (hb : 2*b ≤ Q) (hn : ¬ q ∣ b) (hc : close i T b) :
    (residue i a q b).natAbs * T ≤ 2*q := by
  have hp : (0 : ℤ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hclose : |remLift i b| * (T : ℤ) < (P : ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast (show (remLift i b).natAbs * T < P from hc)
  have hlarge : 1 ≤ |residue i a q b| := by
    have hh := abs_pos.mpr (residue_ne i a q b ha hn)
    omega
  have hmain : (P : ℤ) * |residue i a q b| ≤
      (q : ℤ) * |remLift i b| + (b : ℤ) * |(q : ℤ)*i.val - a*P| := by
    have hh := abs_sub ((q : ℤ) * remLift i b) ((b : ℤ) * ((q : ℤ)*i.val - a*P))
    rwa [← residue_eq, abs_mul, abs_of_pos hp, abs_mul, abs_of_nonneg (Int.natCast_nonneg q),
      abs_mul, abs_of_nonneg (Int.natCast_nonneg b)] at hh
  have hb' : 2*(b : ℤ) ≤ Q := by exact_mod_cast hb
  have hl : (P : ℤ) * |residue i a q b| ≤ 2 * q * |remLift i b| := by
    nlinarith only [hmain, hap, mul_le_mul_of_nonneg_left hb'
      (abs_nonneg ((q : ℤ)*i.val - a*P)), mul_le_mul_of_nonneg_left hlarge hp.le]
  have hr : |residue i a q b| * (T : ℤ) ≤ 2 * (q : ℤ) := by
    apply (mul_le_mul_iff_of_pos_left hp).mp
    nlinarith only [mul_le_mul_of_nonneg_right hl (Int.natCast_nonneg T),
      mul_le_mul_of_nonneg_left hclose.le (show 0 ≤ 2*(q : ℤ) by positivity)]
  rw [← Int.natCast_natAbs] at hr
  exact_mod_cast hr

end Freq

end EG02
