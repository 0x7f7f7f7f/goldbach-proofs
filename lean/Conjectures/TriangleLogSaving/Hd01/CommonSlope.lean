import Conjectures.TriangleLogSaving.Hd01.Kernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Interval.Finset.Nat
import Conjectures.TriangleLogSaving.Hd01.Slabs
import Conjectures.TriangleLogSaving.Hd01.Transference
import Conjectures.TriangleLogSaving.Hd01.Frequencies

-- FreqWave
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq

private theorem char_angle (t : ℤ) :
    ZMod.stdAddChar (t : ZMod P) =
    Complex.exp (Complex.I * ((2 * Real.pi * (t : ℝ) / P : ℝ) : ℂ)) := by
  rw [ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring

theorem chord_upper (t : ℤ) :
    ‖ZMod.stdAddChar (t : ZMod P) - 1‖ ≤ 8 * |(t : ℝ)| / P := by
  rw [char_angle]
  refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg
    (show (0 : ℝ) ≤ 2*Real.pi by positivity),
    abs_of_nonneg (Nat.cast_nonneg P : (0 : ℝ) ≤ P)]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [Real.pi_lt_four]) (abs_nonneg _)) (by positivity)

theorem chord_lower (t : ℤ) (ht : |t| * 2 ≤ (P : ℤ)) :
    4 * |(t : ℝ)| / P ≤ ‖ZMod.stdAddChar (t : ZMod P) - 1‖ := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hp' := Real.pi_pos
  have ht' : |(t : ℝ)| * 2 ≤ (P : ℝ) := by exact_mod_cast ht
  have hs : |Real.pi * (t : ℝ) / P| ≤ Real.pi / 2 := by
    rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hp', div_le_div_iff₀ hp (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_left ht' hp'.le]
  rw [char_angle, Complex.norm_exp_I_mul_ofReal_sub_one,
    show 2 * Real.pi * (t : ℝ) / P / 2 = Real.pi * (t : ℝ) / P by ring,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Real.mul_abs_le_abs_sin hs)
    (show (0 : ℝ) ≤ 2 by norm_num))
  rw [abs_div, abs_mul, abs_of_pos hp, abs_of_pos hp']
  exact le_of_eq (by field_simp; ring)

def wave (i : ZMod P) (b : ℕ) : ℂ :=
  ZMod.stdAddChar ((b : ZMod P)*i)

def prog (i : ZMod P) (b : ℕ) : ℂ :=
  wave i b * ∑ j ∈ range ((P-1)/b), wave i b ^ j

theorem wave_unit (i : ZMod P) (b : ℕ) : ‖wave i b‖ = 1 := by
  simp [wave, ZMod.stdAddChar_apply]

theorem prog_trivial (i : ZMod P) (b : ℕ) :
    ‖prog i b‖ ≤ (((P-1)/b : ℕ) : ℝ) := by
  rw [prog, norm_mul, wave_unit, one_mul]
  refine (norm_sum_le _ _).trans ?_
  simp [norm_pow, wave_unit]

theorem prog_geom (i : ZMod P) (b : ℕ) :
    ‖prog i b‖ * ‖wave i b - 1‖ = ‖wave i b ^ ((P-1)/b) - 1‖ := by
  rw [prog, norm_mul, wave_unit, one_mul, ← norm_mul, geom_sum_mul]

def close (i : ZMod P) (T b : ℕ) : Prop :=
  (((b : ZMod P) * i).valMinAbs).natAbs * T < P

theorem prog_far (i : ZMod P) (T b : ℕ) (hT : 0 < T) (hf : ¬ close i T b) :
    ‖prog i b‖ ≤ (T : ℝ) := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  let t := ((b : ZMod P) * i).valMinAbs
  have hl : 4 * |(t : ℝ)| / P ≤ ‖wave i b - 1‖ := by
    have hs : |t| * 2 ≤ (P : ℤ) := by
      rw [← abs_of_pos (by norm_num : (0 : ℤ) < 2), ← abs_mul, abs_le]
      exact ⟨(ZMod.valMinAbs_mem_Ioc _).1.le, (ZMod.valMinAbs_mem_Ioc _).2⟩
    have hh := chord_lower (P := P) t hs
    simpa [t, wave] using hh
  have hfa : (P : ℝ) ≤ |(t : ℝ)| * T := by
    have hnat : P ≤ t.natAbs * T := Nat.le_of_not_gt hf
    simpa using (Nat.cast_le (α := ℝ)).mpr hnat
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have hr : 4 ≤ (T : ℝ) * ‖wave i b - 1‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hl ht.le)
    rw [← mul_div_assoc, le_div_iff₀ hp]
    linarith
  have hpos : 0 < ‖wave i b - 1‖ := by
    by_contra! hh
    linarith [mul_nonpos_of_nonneg_of_nonpos ht.le hh]
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [prog_geom]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_pow, wave_unit, one_pow, norm_one]
  linarith

end Freq

end HD01
end
end

-- FreqRat
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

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

end HD01
end
end

-- FreqCount
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

private theorem card_short_excl (D : Finset ℕ) (i : ZMod P) (a : ℤ) (q Q T B : ℕ)
    (hq : 0 < q) (ha : IsCoprime (q : ℤ) a)
    (hap : |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ))
    (hB : 2*B ≤ Q) (hT : 0 < T)
    (hd : ∀ b ∈ D, b ≤ B ∧ ¬ q ∣ b ∧ close i T b) :
    D.card * T ≤ 4*(B+q) := by
  let L := 2*q/T
  let R := (Icc (-(L : ℤ)) (L : ℤ)).erase 0
  have hr : R.card = 2*L := by
    have hm : (0 : ℤ) ∈ Icc (-(L : ℤ)) (L : ℤ) :=
      mem_Icc.mpr ⟨neg_nonpos.mpr (Int.natCast_nonneg L), Int.natCast_nonneg L⟩
    unfold R
    rw [card_erase_of_mem hm, Int.card_Icc]
    omega
  have hc : D.card ≤ ((range (B/q+1)) ×ˢ R).card := by
    refine card_le_card_of_injOn _ ?_ (residue_inj i a q hq ha).injOn
    intro b hb
    obtain ⟨hb',hn,hh⟩ := hd b hb
    have hres := residue_short i a q Q T b ha hap ((Nat.mul_le_mul_left 2 hb').trans hB) hn hh
    have hres' : (residue i a q b).natAbs ≤ L := (Nat.le_div_iff_mul_le hT).mpr hres
    refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hb')), ?_⟩
    exact mem_erase.mpr ⟨residue_ne i a q b ha hn, mem_Icc.mpr (by dsimp; omega)⟩
  rw [card_product, card_range, hr] at hc
  have hl : L*T ≤ 2*q := Nat.div_mul_le_self _ _
  calc
    _ ≤ ((B/q+1)*(2*L))*T := Nat.mul_le_mul_right T hc
    _ = (B/q+1)*2*(L*T) := by ring
    _ ≤ (B/q+1)*2*(2*q) := Nat.mul_le_mul_left _ hl
    _ = 4*((B/q)*q+q) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_mul_le_self _ _) _)

private theorem card_short_mult (D : Finset ℕ) (q T B : ℕ) (hq : 1 < q)
    (hd : ∀ b ∈ D, 0 < b ∧ b ≤ B ∧ q ∣ b ∧
      ∀ p : ℕ, p.Prime → p ∣ b → T ≤ p) : D.card * T ≤ B := by
  rcases D.eq_empty_or_nonempty with h | ⟨b,hb⟩
  · simp [h]
  obtain ⟨p,hp,hpq⟩ := Nat.exists_prime_and_dvd (by omega : q ≠ 1)
  have ht : T ≤ q := ((hd b hb).2.2.2 p hp (hpq.trans (hd b hb).2.2.1)).trans
    (Nat.le_of_dvd (by omega) hpq)
  have hc : D.card ≤ (Icc 1 (B/q)).card := by
    refine card_le_card_of_injOn (fun n : ℕ => n/q) ?_ ?_
    · intro n hn
      obtain ⟨hn0,hn1,hn2,_⟩ := hd n hn
      exact mem_Icc.mpr ⟨(Nat.le_div_iff_mul_le (by omega : 0 < q)).mpr
        (by rw [one_mul]; exact Nat.le_of_dvd hn0 hn2), Nat.div_le_div_right hn1⟩
    · intro n hn m hm he
      have he' := congrArg (fun l : ℕ => l*q) he
      change n/q*q=m/q*q at he'
      rwa [Nat.div_mul_cancel (hd n hn).2.2.1, Nat.div_mul_cancel (hd m hm).2.2.1] at he'
  have hc' : D.card ≤ B/q := by simpa using hc
  exact (Nat.mul_le_mul hc' ht).trans (Nat.div_mul_le_self _ _)

theorem card_close (D : Finset ℕ) (i : ZMod P) (a : ℤ) (q Q T B : ℕ)
    (hq : 1 < q) (hq' : q ≤ Q) (ha : IsCoprime (q : ℤ) a)
    (hap : |(q : ℤ)*i.val - a*P| * (Q : ℤ) ≤ (P : ℤ))
    (hB : 2*B ≤ Q) (hT : 0 < T)
    (hd : ∀ b ∈ D, 0 < b ∧ b ≤ B ∧ ∀ p : ℕ, p.Prime → p ∣ b → T ≤ p) :
    (D.filter (close i T)).card * T ≤ 9*Q := by
  let E := D.filter (close i T)
  have he := card_short_excl (E.filter (fun b => ¬ q ∣ b)) i a q Q T B
    (by omega) ha hap hB hT (by
      intro b hb
      obtain ⟨hb0,hb1⟩ := mem_filter.mp hb
      obtain ⟨hd0,hc⟩ := mem_filter.mp hb0
      exact ⟨(hd b hd0).2.1,hb1,hc⟩)
  have hm := card_short_mult (E.filter (fun b => q ∣ b)) q T B hq (by
    intro b hb
    obtain ⟨hb0,hb1⟩ := mem_filter.mp hb
    obtain ⟨h1,h2,h3⟩ := hd b (mem_filter.mp hb0).1
    exact ⟨h1,h2,hb1,h3⟩)
  change E.card * T ≤ _
  rw [← card_filter_add_card_filter_not (fun b => q ∣ b), add_mul]
  omega

end Freq

end HD01
end
end

-- FreqProg
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq

theorem prog_small (i : ZMod P) (hi : i ≠ 0) (b : ℕ) (hb : 0 < b)
    (t : ℤ) (ht : (t : ZMod P) = i) (ht' : |t| * (2*b) ≤ (P : ℤ)) : ‖prog i b‖ ≤ 2 := by
  have hp : (0 : ℝ) < P := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have ht0 : t ≠ 0 := by intro he; apply hi; rw [← ht, he, Int.cast_zero]
  have ht0' : (0 : ℝ) < |(t : ℝ)| := abs_pos.mpr (by exact_mod_cast ht0)
  have hl : 4 * ((b : ℝ) * |(t : ℝ)|) / P ≤ ‖wave i b - 1‖ := by
    have hs : |(b : ℤ)*t| * 2 ≤ (P : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg b)]
      nlinarith
    have he := chord_lower (P := P) ((b : ℤ)*t) hs
    simpa only [Int.cast_mul, Int.cast_natCast, ht, abs_mul, abs_of_pos hb', wave] using he
  have hpos : 0 < ‖wave i b - 1‖ := lt_of_lt_of_le (by positivity) hl
  let m := (P-1)/b
  let u : ℤ := ((m*b : ℕ) : ℤ) - P
  have hu : |u| ≤ (b : ℤ) := by
    have hp₀ := (Fact.out : Nat.Prime P).pos
    have hs : (P-1) % b + m*b = P-1 := Nat.mod_add_div' _ _
    have hr := Nat.mod_lt (P-1) hb
    unfold u
    rw [abs_le]
    omega
  have he : wave i b ^ m = ZMod.stdAddChar ((u*t : ℤ) : ZMod P) := by
    rw [wave, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← mul_assoc]
    unfold u
    rw [Int.cast_mul, ht, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_self,
      sub_zero, Nat.cast_mul]
  apply (mul_le_mul_iff_of_pos_right hpos).mp
  rw [prog_geom, he]
  refine (chord_upper _).trans ?_
  rw [Int.cast_mul, abs_mul]
  have hu' : |(u : ℝ)| ≤ b := by exact_mod_cast hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 2 by norm_num))
  rw [← mul_div_assoc, div_le_div_iff_of_pos_right hp]
  nlinarith [mul_le_mul_of_nonneg_right hu' ht0'.le]

theorem prog_as_sum (i : ZMod P) (b : ℕ) (hb : 0 < b) :
    (∑ x ∈ univ.filter (fun x : ZMod P => x.val ≠ 0 ∧ b ∣ x.val),
      ZMod.stdAddChar (x*i)) = prog i b := by
  have hr (t : ℕ) (ht : t ∈ range ((P-1)/b)) : (t+1)*b < P := by
    have hmul := (Nat.le_div_iff_mul_le hb).mp (Nat.succ_le_of_lt (mem_range.mp ht))
    have hp := (Fact.out : Nat.Prime P).pos
    rw [Nat.succ_eq_add_one] at hmul
    omega
  have hs (x : ZMod P) (hx : x.val ≠ 0 ∧ b ∣ x.val) :
      (x.val/b-1+1)*b = x.val ∧ x.val/b-1 < (P-1)/b := by
    have hp : 1 ≤ x.val/b := (Nat.le_div_iff_mul_le hb).mpr (by
      rw [one_mul]
      exact Nat.le_of_dvd (Nat.pos_of_ne_zero hx.1) hx.2)
    have hh : x.val/b ≤ (P-1)/b := Nat.div_le_div_right (Nat.le_pred_of_lt x.val_lt)
    exact ⟨by rw [Nat.sub_add_cancel hp, Nat.div_mul_cancel hx.2], by omega⟩
  rw [prog, Finset.mul_sum]
  symm
  refine sum_nbij' (fun t : ℕ => (((t+1)*b : ℕ) : ZMod P)) (fun x => x.val/b-1)
    ?_ ?_ ?_ ?_ ?_
  · intro t ht
    rw [mem_filter, ZMod.val_natCast_of_lt (hr _ ht)]
    exact ⟨mem_univ _, (Nat.mul_pos (by omega) hb).ne', dvd_mul_left _ _⟩
  · intro x hx
    exact mem_range.mpr (hs x (mem_filter.mp hx).2).2
  · intro t ht
    rw [ZMod.val_natCast_of_lt (hr _ ht), Nat.mul_div_cancel _ hb, Nat.add_sub_cancel]
  · intro x hx
    rw [(hs x (mem_filter.mp hx).2).1, ZMod.natCast_zmod_val]
  · intro t _
    rw [wave, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    push_cast
    ring

theorem center_zero (f : ZMod P → ℝ) :
    coeff (fun x => f x - (𝔼 y, f y)) 0 = 0 := by
  simp only [coeff, mul_zero, neg_zero, AddChar.map_zero_eq_one, mul_one, Complex.ofReal_sub]
  rw [expect_sub_distrib, Fintype.expect_const, ofReal_avg, sub_self]

theorem center_as_sum (D : Finset ℕ) (hd : ∀ b ∈ D, 0 < b) (i : ZMod P) (hi : i ≠ 0) :
    coeff (fun x : ZMod P => mults D x - (𝔼 y : ZMod P, mults D y)) i =
      (∑ b ∈ D, prog (-i) b) / (P : ℂ) := by
  have hs : (𝔼 x : ZMod P, ZMod.stdAddChar (-(x*i))) = 0 := by
    simp_rw [show ∀ x : ZMod P, -(x*i) = (-i)*x from fun x => by ring]
    rw [avg_wave, ite_eq_right (neg_ne_zero.mpr hi)]
  simp only [coeff, Complex.ofReal_sub, sub_mul]
  rw [expect_sub_distrib, ← mul_expect, hs, mul_zero, sub_zero, Fintype.expect_eq_sum_div_card,
    ZMod.card]
  simp only [mults, Complex.ofReal_sum, Finset.sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun b hb => ?_
  rw [← prog_as_sum _ _ (hd b hb), sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp [apply_ite Complex.ofReal, ite_mul]

end Freq

end HD01
end
end

-- FreqCenter
section
open Finset
open scoped BigOperators ComplexConjugate

noncomputable section
namespace HD01

variable {P : ℕ} [Fact P.Prime]

namespace Freq
open scoped Classical

private theorem prog_batch (D : Finset ℕ) (i : ZMod P) (hi : i ≠ 0) (Q T B E M : ℕ)
    (hQ : 0 < Q) (hT : 2 ≤ T) (hB : 2*B ≤ Q) (hE : 9*Q ≤ E*T)
    (hd : ∀ b ∈ D, 0 < b ∧ b ≤ B ∧ ∀ p : ℕ, p.Prime → p ∣ b → T ≤ p)
    (hM : ∀ b ∈ D, (P-1)/b ≤ M) :
    ‖∑ b ∈ D, prog i b‖ ≤ ((B*T+E*M : ℕ) : ℝ) := by
  have hc : D.card ≤ B := by
    have hs : D ⊆ Icc 1 B := fun b hb => mem_Icc.mpr ⟨(hd b hb).1,(hd b hb).2.1⟩
    simpa using card_le_card hs
  refine (norm_sum_le _ _).trans ?_
  obtain ⟨a,q,hq,hq',ha,hap⟩ := approximate i Q hQ
  by_cases h : q = 1
  · subst q
    let t : ℤ := (i.val : ℤ) - a*P
    have ht : (t : ZMod P) = i := by
      simp [t]
    have ht' : |t| * (Q : ℤ) ≤ P := by simpa [t] using hap
    have hsmall (b : ℕ) (hb : b ∈ D) : ‖prog i b‖ ≤ (T : ℝ) := by
      refine (prog_small i hi b (hd b hb).1 t ht ?_).trans (by exact_mod_cast hT)
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) ht'
      exact_mod_cast (Nat.mul_le_mul_left 2 (hd b hb).2.1).trans hB
    refine (sum_le_sum hsmall).trans ?_
    rw [sum_const, nsmul_eq_mul]
    exact_mod_cast (Nat.mul_le_mul_right T hc).trans (Nat.le_add_right _ (E*M))
  have ht : 0 < T := by omega
  have he := card_close D i a q Q T B (by omega) hq' ha hap hB ht hd
  have hcount : (D.filter (close i T)).card ≤ E :=
    (Nat.le_of_mul_le_mul_right (he.trans hE) ht)
  have hterm (b : ℕ) (hb : b ∈ D) :
      ‖prog i b‖ ≤ (T : ℝ) + if close i T b then (M : ℝ) else 0 := by
    by_cases hclose : close i T b
    · rw [ite_eq_left hclose]
      exact (prog_trivial i b).trans ((Nat.cast_le.mpr (hM b hb)).trans
        (le_add_of_nonneg_left (by positivity)))
    rw [ite_eq_right hclose, add_zero]
    exact prog_far i T b ht hclose
  refine (sum_le_sum hterm).trans ?_
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  exact_mod_cast Nat.add_le_add (Nat.mul_le_mul_right T hc) (Nat.mul_le_mul_right M hcount)

private theorem budget_factor {y p m n : ℕ} (hp : 100*y^m < p) (hy : 1 ≤ y)
    (hn : n ≤ m) : 1801*y^n ≤ 1000*p := by
  have h := Nat.pow_le_pow_right hy hn
  omega

private theorem prime_lower {y p m n : ℕ} (hp : y^m < p) (hy : 1 ≤ y)
    (hn : n ≤ m) : y^n ≤ p := (Nat.pow_le_pow_right hy hn).trans hp.le

private theorem room (y m n : ℕ) (hy : 2 ≤ y^4) (hm : m = 4+n) : 2*y^n ≤ y^m := by
  rw [hm, pow_add]
  exact Nat.mul_le_mul_right _ hy

private theorem total_budget (Y P : ℕ) (hy : 1 ≤ Y) (hp : 100*Y^2000 < P) :
    (Y^1984*Y^14+(9*Y^1974)*(200*Y^24))*Y ≤ 1000*P := by
  calc
    _ = 1801 * Y^1999 := by ring
    _ ≤ _ := budget_factor hp hy (by decide)

end Freq

theorem coeff_center_mults (Y : ℕ) (D : Finset ℕ) (hY : 200 ≤ Y)
    (hP : 100 * Y^2000 < P) (hP' : P ≤ 200 * Y^2000)
    (hd : ∀ b ∈ D, Y^1976 < b ∧ b ≤ Y^1984 ∧
      ∀ p : ℕ, p.Prime → p ∣ b → Y^500 < p) (i : ZMod P) :
    ‖coeff (fun x : ZMod P => mults D x - (𝔼 t : ZMod P, mults D t)) i‖ ≤ 1000/(Y : ℝ) := by
  have hpos : 0 < Y := by omega
  have hR : 0 < (Y : ℝ) := Nat.cast_pos.mpr hpos
  have hp : 0 < (P : ℝ) := by exact_mod_cast (Fact.out : Nat.Prime P).pos
  have hb (b : ℕ) (hh : b ∈ D) : 0 < b := lt_trans (pow_pos hpos _) (hd b hh).1
  by_cases hi : i = 0
  · subst i
    rw [Freq.center_zero, norm_zero]
    positivity
  rw [Freq.center_as_sum D hb i hi, norm_div, Complex.norm_natCast,
    div_le_div_iff₀ hp hR]
  have ht (j : ℕ) (hj : 1 ≤ j) : 2 ≤ Y^j :=
    (show 2 ≤ Y by omega).trans (by simpa using Nat.pow_le_pow_right hpos hj)
  have hB : 2*Y^1984 ≤ Y^1988 :=
    Freq.room Y 1988 1984 (ht 4 (by decide)) (by decide)
  have hE : 9*Y^1988 ≤ 9*Y^1974*Y^14 := by
    rw [mul_assoc, ← pow_add]
  have hM (b : ℕ) (hh : b ∈ D) : (P-1)/b ≤ 200*Y^24 := by
    apply Nat.le_of_mul_le_mul_right _ (hb b hh)
    calc
      _ ≤ P-1 := Nat.div_mul_le_self _ _
      _ ≤ 200*Y^2000 := (Nat.sub_le P 1).trans hP'
      _ = (200*Y^24)*Y^1976 := by rw [mul_assoc, ← pow_add]
      _ ≤ _ := Nat.mul_le_mul_left _ (hd b hh).1.le
  have hd' (b : ℕ) (hh : b ∈ D) :
      0 < b ∧ b ≤ Y^1984 ∧ ∀ p : ℕ, p.Prime → p ∣ b → Y^14 ≤ p := by
    refine ⟨hb b hh, (hd b hh).2.1, fun p hp' hpb => ?_⟩
    exact Freq.prime_lower ((hd b hh).2.2 p hp' hpb) hpos (by decide)
  have hs := Freq.prog_batch D (-i) (neg_ne_zero.mpr hi) (Y^1988) (Y^14) (Y^1984)
    (9*Y^1974) (200*Y^24) (pow_pos hpos _) (ht _ (by decide)) hB hE hd' hM
  refine (mul_le_mul_of_nonneg_right hs hR.le).trans ?_
  exact_mod_cast Freq.total_budget Y P hpos hP

end HD01
end
end

-- Choices
section
open Finset Filter Real
noncomputable section
namespace HD01


open scoped BigOperators

def pool {P : ℕ} [Fact P.Prime] (Y Z z : ℕ) (D : Finset ℕ) :
    Finset (ZMod P × ZMod P) :=
  survivors (light Y 1 D 400 1456) (light Y Z D 480 1376)
    (heavy Y 520 1456) (heavy Y 600 1376) z

def threshold : ℝ := densityC ^ 4 / (2 * 200000000 ^ 2)

theorem threshold_pos : 0 < threshold := by
  have := densityC_pos
  unfold threshold
  positivity

structure Sample (Y Z d P z : ℕ) [Fact P.Prime] (D : Finset ℕ) : Prop where
  scale : Scale Y Z d P
  divs : Thin Y d D
  low : Z ≤ z
  high : z ≤ 2*Z
  cong : z % 4 = 1
  size : threshold * ((Y^2000:ℕ):ℝ)^2 ≤
    (Z:ℝ) * ((pool (P := P) Y Z z D).card:ℝ) * (log Y)^2

theorem enough : ∃ Z : ℕ, 4 ≤ Z ∧ ∀ K : ℕ, Z ≤ K → ∀ᶠ Y : ℕ in atTop,
    ∃ (P : ℕ) (hp : P.Prime), letI : Fact P.Prime := ⟨hp⟩; ∃ z D, Sample Y Z (K*Y^125) P z D := by
  obtain ⟨k, hk, mix⟩ := mixing densityC densityC_pos densityC_le
  let Z := k^16
  have hz : 4 ≤ Z := (show 4 ≤ 2^16 by decide).trans (Nat.pow_le_pow_left hk 16)
  refine ⟨Z,hz,?_⟩
  intro K hK
  filter_upwards [mix,Scale.eventually Z K hz hK] with Y hy hs
  obtain ⟨P,hp,s⟩ := hs
  have : Fact P.Prime := ⟨hp⟩
  obtain ⟨D,v⟩ := s.dset
  have a : RangeData Y D 400 1456 := RangeData.sparse s.hy s.dlow s.dup v
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have b : RangeData Y D 480 1376 := RangeData.sparse s.hy s.dlow s.dup v
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have e : RangeData Y {1} 520 1456 := RangeData.dense s.hy
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have f : RangeData Y {1} 600 1376 := RangeData.dense s.hy
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have he := coeff_center_mults Y (products Y {1} 520 1456) s.ybig s.plow s.pup
    (dense_info s.hy (by decide) (by decide) (by decide) (by decide) (by decide))
  have hf := coeff_center_mults Y (products Y {1} 600 1376) s.ybig s.plow s.pup
    (dense_info s.hy (by decide) (by decide) (by decide) (by decide) (by decide))
  have hu := light_mean s v a le_rfl s.zone
  have hw := light_mean s v b s.zone le_rfl
  obtain ⟨z,hz,hz',hr,hc⟩ := hy P s.plow
    (light Y 1 D 400 1456) (light Y Z D 480 1376)
    (heavy Y 520 1456) (heavy Y 600 1376) (nu D)
    (light_first s v a) (light_second s v b)
    (heavy_unit s e) (heavy_unit s f) (s.nuBound v)
    hu.1 hu.2 hw.1 hw.2 (heavy_lower s e) (heavy_lower s f) he hf
    (s.cubeOne v) (s.cubeKernel v)
  refine ⟨P,hp,z,D,s,v,hz,hz',hr,?_⟩
  refine survivors_many (light Y 1 D 400 1456) (light Y Z D 480 1376)
    (heavy Y 520 1456) (heavy Y 600 1376) (z : ZMod P) (Y^2000) Z (mass D)
    (log Y) densityC ((Nat.le_mul_of_pos_left _ (by decide : 0 < 100)).trans s.plow.le)
    (zero_lt_one.trans_le s.hlog) densityC_pos v.lower ?_ ?_
    (heavy_unit s e) (heavy_unit s f) hc
  · exact fun x => ⟨light_nonneg _ _ _ _ _ _,by simpa only [Nat.cast_one] using light_limit s v a 1 x⟩
  · exact fun x => ⟨light_nonneg _ _ _ _ _ _, light_limit s v b Z x⟩

end HD01
end
end
