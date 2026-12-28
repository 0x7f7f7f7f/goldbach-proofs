import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.Model12
-- SPDX-License-Identifier: Apache-2.0

@[local simp] private theorem modulusCastExclude (n : ℕ) : (n : ZMod n) = 0 := ZMod.natCast_self n

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup017, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace DM.Sound
variable {n p q : ℕ}
lemma lift_ch (h : p ∣ q) (c : DirichletCharacter ℂ p) (hc : n.Coprime q) :
    DirichletCharacter.changeLevel h c (n : ZMod q) = c (n : ZMod p) := by
  have he := DirichletCharacter.changeLevel_eq_cast_of_dvd c h (ZMod.unitOfCoprime n hc)
  simpa only [ZMod.coe_unitOfCoprime,ZMod.cast_natCast h] using he
end DM.Sound
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
-- Marks
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Mark
open Sound

variable {D P S : Finset ℕ} {n d N M Q X : ℕ} {F : ℕ → ℝ} {f : ℕ → ℂ} {B L : ℝ}

lemma pos_div (hn : 0 < n) (hd : d ∣ n) : 0 < n/d :=
  Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)

lemma sum_multiples {A : Type*} [AddCommMonoid A] (hd : 0 < d) (N : ℕ)
    (f : ℕ → ℕ → A) :
    ∑ n ∈ Ioc 0 N with d ∣ n, f n (n/d) =
      ∑ b ∈ Ioc 0 (N/d), f (d*b) b := by
  refine sum_nbij' (fun n => n/d) (fun b => d*b) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn,hh⟩ := mem_filter.mp hn
    exact mem_Ioc.mpr ⟨pos_div (mem_Ioc.mp hn).1 hh,Nat.div_le_div_right (mem_Ioc.mp hn).2⟩
  · intro b hb
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hb
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨Nat.mul_pos hd h1,
      (mul_comm d b).le.trans ((Nat.le_div_iff_mul_le hd).mp h2)⟩,dvd_mul_right _ _⟩
  · exact fun _ hn => Nat.mul_div_cancel' (mem_filter.mp hn).2
  · exact fun _ _ => Nat.mul_div_cancel_left _ hd
  · intro n hn;rw [Nat.mul_div_cancel' (mem_filter.mp hn).2]

end Mark

end DM
end

-- Exclude
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Exclude

variable {N k q m n : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}

def neu (q : ℕ) (χ : DirichletCharacter ℂ N) : DirichletCharacter ℂ (N*q^2) :=
  DirichletCharacter.changeLevel (dvd_mul_right _ _) χ

lemma neu_nat (q : ℕ) (χ : DirichletCharacter ℂ N) (n : ℕ) :
    neu q χ n = χ n * ((1:DirichletCharacter ℂ q) n)^2 := by
  by_cases h1 : n.Coprime N
  · by_cases h2 : n.Coprime q
    · have hu := h1.mul_right (h2.pow_right 2)
      rw [neu,Sound.lift_ch _ _ hu,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).2 h2)]
      ring
    · have hn : ¬ n.Coprime (N*q^2) :=
        fun h => h2 (h.of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self _ (by decide)) _))
      rw [MulChar.apply_eq_zero_iff.mpr (mt ((ZMod.isUnit_iff_coprime _ _).mp) hn),
        MulChar.apply_eq_zero_iff.mpr (mt ((ZMod.isUnit_iff_coprime _ _).mp) h2)]
      ring
  · have hn : ¬ n.Coprime (N*q^2) := fun h => h1 (h.of_dvd_right (dvd_mul_right _ _))
    rw [MulChar.apply_eq_zero_iff.mpr (mt ((ZMod.isUnit_iff_coprime _ _).mp) hn),
      MulChar.apply_eq_zero_iff.mpr (mt ((ZMod.isUnit_iff_coprime _ _).mp) h1)]
    ring

lemma neu_int {u v w d : ℤ} (h : u*d-v*w=1) (hw : ((N*q^2 : ℕ) : ℤ) ∣ w)
    (χ : DirichletCharacter ℂ N) :
    twistNeb χ (1:DirichletCharacter ℂ q) d = neu q χ d := by
  obtain ⟨l,hl⟩ := hw
  have hc : IsCoprime d ((N*q^2 : ℕ) : ℤ) := by
    refine ⟨u,-v*l,?_⟩
    rw [hl] at h
    linear_combination h
  have he := char_unit (1:DirichletCharacter ℂ q) h
    (dvd_trans (by exact_mod_cast
      (dvd_mul_of_dvd_right (dvd_pow_self q (by decide : 2 ≠ 0)) N)) ⟨l,hl⟩)
  have hu : IsUnit (d:ZMod q) := MulChar.apply_ne_zero_iff.mp
    (show (1:DirichletCharacter ℂ q) d ≠ 0 from fun h0 => by rw [h0,norm_zero] at he;exact zero_ne_one he)
  rw [twistNeb,neb,neb,MulChar.one_apply hu,one_pow,mul_one,neu,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hc]

lemma psi_value (ψ : DirichletCharacter ℂ q) {r : ℕ} (hr : r ∈ (m.gcd n).divisors) :
    ψ m * ψ n = ψ r ^ 2 * ψ (m*n/r^2) := by
  have hd := (Nat.mem_divisors.mp hr).1
  have h0 : r^2 ∣ m*n := by
    rw [sq]
    exact mul_dvd_mul (dvd_trans hd (Nat.gcd_dvd_left _ _))
      (dvd_trans hd (Nat.gcd_dvd_right _ _))
  rw [← map_mul,← map_pow,← map_mul,← Nat.cast_pow,← Nat.cast_mul,← Nat.cast_mul,
    Nat.mul_div_cancel' h0]
end Exclude

end DM
end

-- NewForm
noncomputable section
namespace DM
open UpperHalfPlane OGP Finset MeasureTheory Filter
open scoped Real Topology ComplexConjugate UpperHalfPlane Classical

namespace Exclude

variable {N k q m n : ℕ} {a : ℕ → ℂ} {χ : DirichletCharacter ℂ N}

def remove (q : ℕ) (a : ℕ → ℂ) := twist a (1:DirichletCharacter ℂ q)

theorem form (f : Form N k χ a) [NeZero q] : Form (N*q^2) k (neu q χ) (remove q a) := by
  obtain ⟨C,hc⟩ := form_bound f
  have he := hc.twist f.summ (1:DirichletCharacter ℂ q)
  refine ⟨Nat.mul_pos f.level (pow_pos (NeZero.pos q) _),f.weight,
    by simp [remove,twist,f.zero],by simp [remove,twist,f.one],
    Fourier.twist f.summ _,⟨_,he.pos,he.growth⟩,?_,?_⟩
  · intro u v w d h hw z hz
    rw [remove,twist_rule f _ u v w d h hw z hz,neu_int h hw]
  · intro m n hm hn
    let ψ : DirichletCharacter ℂ q := 1
    change a m*ψ m * (a n*ψ n) = _
    rw [mul_mul_mul_comm,f.hecke m n hm hn,sum_mul]
    apply sum_congr rfl
    intro r hr
    rw [neu_nat,psi_value ψ hr,remove,twist]
    unfold ψ
    ring

lemma value (a : ℕ → ℂ) (h : n.Coprime q) : remove q a n = a n := by
  rw [remove,twist,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),mul_one]

lemma noncm (hq : 0 < q) (h : ¬CM a) : ¬CM (remove q a) := by
  rintro ⟨s,h1,φ,h2,h3,m,hm⟩
  refine h ⟨s,h1,φ,h2,h3,q+1+m,?_⟩
  intro p hp hpr
  have he := hm p (by omega) hpr
  rw [value a (hpr.coprime_iff_not_dvd.mpr
    (show ¬p ∣ q from fun h4 => by have := Nat.le_of_dvd hq h4;omega))] at he
  exact he

lemma wt_remove (k : ℕ) (a : ℕ → ℂ) (n q : ℕ) :
    wt k (remove q a) n = if n.Coprime q then wt k a n else 0 := by
  split
  next h => rw [wt,wt,normalized,normalized,value a h]
  next h =>
    have hz : (1:DirichletCharacter ℂ q) n = 0 :=
      MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp h)
    simp [remove,twist,wt,normalized,hz]
end Exclude
end DM
end
end SignedDelta

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book001Engine, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Engine.Coverage
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift
variable {k N p q H : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ} {X δ R α : ℝ}
  {h : ℤ} {S : Finset ℕ}
def absolute (k : ℕ) (a : ℕ → ℂ) (n : ℕ) := ‖OGP.normalized k a n‖
def extent (X : ℝ) := ⌊2*X⌋₊
lemma ext_bounds (hx : 1 ≤ X) : X ≤ (extent X:ℝ) ∧ (extent X:ℝ) ≤ 2*X :=
  ⟨by unfold extent;linarith [Nat.lt_floor_add_one (2*X)], Nat.floor_le (by linarith)⟩
lemma center_grow : Tendsto center atTop atTop :=
  Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
end HolShift
end
end

-- Engine.Local
section
noncomputable section
open Finset Filter OGP OGP.Gain OGP.Gain.Pairs OGP.Model MaassReduction
open scoped Real Classical
open Real (exp log)
namespace HolShift
variable {k N H M p q j n : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
  {h b : ℤ} {S : Finset ℕ} {X C : ℝ}
lemma absolute_nn (k : ℕ) (a : ℕ → ℂ) (n : ℕ) : 0 ≤ absolute k a n := norm_nonneg _
namespace Sieve
end Sieve
end HolShift
end
end

end Ogp01AnglesFixedProof
end SignedDelta
