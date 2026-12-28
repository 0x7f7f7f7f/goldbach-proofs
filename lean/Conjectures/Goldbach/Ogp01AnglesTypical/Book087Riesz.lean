import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book010Line
import Conjectures.Goldbach.Ogp01AnglesTypical.Book074Siegel
import Conjectures.Goldbach.Ogp01AnglesTypical.Book079Compare
import Conjectures.Goldbach.Ogp01AnglesTypical.Book086RankMellin
import Mathlib
import New.Main
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Riesz.Saving
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Riesz
variable {X A B D W ε d : ℝ} {p q k N n r h i j b m : ℕ} {f g : ℕ → ℂ}
open Real (exp log)
open GLPrime.Line Law.Trunc OGP.Gain.Pairs
variable {C : ℝ}
lemma scale_cube (hx : Setup X) : scale X ^ (3:ℕ) = log X := by
  rw [scale,← Real.rpow_mul_natCast (Real.log_pos hx.large).le,
    show (1:ℝ)/3 * ((3:ℕ):ℝ) = 1 by norm_num,Real.rpow_one]
lemma range_size (hx : Setup X) (hs : 100 ≤ scale X) :
    limitQ X^16 ≤ X := by
  have ht : 16 ≤ scale X^2 := by nlinarith
  rw [limitQ,← Real.exp_nat_mul]
  apply (Real.le_log_iff_exp_le (by linarith [hx.large] : 0 < X)).mp
  change ((16:ℕ):ℝ) * scale X ≤ _
  rw [← scale_cube hx]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right ht (by linarith : 0 ≤ scale X)]
end GLPrime.Riesz
end
end

-- Riesz.Classes
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Riesz
variable {X A B D W ε d : ℝ} {p q k N n r h i j b m : ℕ} {f g : ℕ → ℂ}
open Real (exp log)
open GLPrime.Line Law.Trunc OGP.Gain.Pairs
variable {C : ℝ}
variable {P M : ℕ} {w : ℕ → ℕ → ℂ} {θ : ℕ → ℝ} {ω : ℕ → ℂ}
def select (P q b : ℕ) (u : ℕ → ℂ) (p : ℕ) : ℂ :=
  if P ≤ p ∧ p.Prime ∧ p % q = b then log p * u p else 0
def Law (P N : ℕ) (θ : ℕ → ℝ) (m : ℕ) (ω : ℕ → ℂ) (u : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → ¬ p ∣ N → P ≤ p →
    (log p:ℂ) * u p = ω p * Circle.coeff θ m p
lemma size (hx : Setup X) (hm : (m:ℝ) ≤ log X) (hω : Phase N ω)
    (hp : p.Prime) (hn : ¬p ∣ N) (hu : (p:ℝ) ≤ 2*X) :
    ‖ω p * Circle.coeff θ m p‖ ≤ limitQ X := by
  rw [norm_mul,hω p hp hn,one_mul]
  have hX := zero_lt_one.trans hx.large
  have hh : 0 ≤ log p := Real.log_nonneg (by exact_mod_cast hp.one_le)
  have hw : log p ≤ 2*log X := by
    have hv := Real.log_le_log (Nat.cast_pos.mpr hp.pos) hu
    rw [Real.log_mul (by norm_num) hX.ne'] at hv
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),hx.log_large]
  refine (Circle.coeff_le _ _ hp).trans ?_
  refine le_trans (mul_le_mul (by linarith [hx.log_large] : (m:ℝ)+1 ≤ 2*log X) hw hh
    (by linarith [hx.log_large])) ?_
  exact le_trans (by ring_nf;exact le_rfl) hx.saves
lemma prime_ne_level (hl : N < P) (hN : 0 < N) (hp : P ≤ p) : ¬p ∣ N :=
  fun d => (Nat.le_of_dvd hN d).not_gt (lt_of_lt_of_le hl hp)
lemma restore (hx : Setup X) (hm : (m:ℝ) ≤ log X) (hω : Phase N ω)
    (hl : N < P) (hN : 0 < N) (he : Law P N θ m ω f) (hn : (n:ℝ) ≤ X) :
    ‖(∑ p ∈ (good N (n:ℝ)).filter (fun p => p % q = b), ω p * Circle.coeff θ m p) -
      ∑ p ∈ range (n+1), select P q b f p‖ ≤ (P:ℝ)*limitQ X := by
  let S := (good N (n:ℝ)).filter (fun p => p % q = b)
  have hb : (∑ p ∈ range (n+1), select P q b f p) =
      ∑ p ∈ S.filter (P ≤ ·), ω p * Circle.coeff θ m p := by
    unfold S
    rw [ranges,filter_filter,filter_filter,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    rw [select]
    split
    · rename_i h
      have hd := prime_ne_level hl hN h.1
      rw [ite_eq_left (And.intro (And.intro h.2.1 hd) (And.intro h.2.2 h.1))]
      exact he _ h.2.1 hd h.1
    rename_i h
    rw [ite_eq_right (fun e => h ⟨e.2.2,e.1.1,e.2.1⟩)]
  have hp : S.filter (fun p => ¬P ≤ p) ⊆ range P :=
    fun _ hh => mem_range.mpr (lt_of_not_ge (mem_filter.mp hh).2)
  have hs : ∀ p ∈ S.filter (fun p => ¬P ≤ p), ‖ω p * Circle.coeff θ m p‖ ≤ limitQ X := by
    intro p hh
    obtain ⟨h₁,h₂,h₃⟩ := (mem_good (by positivity : (0:ℝ) ≤ n)).mp
      (mem_filter.mp (mem_filter.mp hh).1).1
    exact size hx hm hω h₁ h₂ (by linarith [hx.large])
  rw [hb,← sum_filter_add_sum_filter_not S (P ≤ ·),add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ _ hs).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_le_card hp).trans_eq (card_range _)))
    (q_pos X).le
end GLPrime.Riesz
end
end

-- Riesz.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Riesz
variable {X A B D W ε d : ℝ} {p q k N n r h i j b m : ℕ} {f g : ℕ → ℂ}
open Real (exp log)
open GLPrime.Line Law.Trunc OGP.Gain.Pairs
variable {C : ℝ}
variable {P M : ℕ} {w : ℕ → ℕ → ℂ} {θ : ℕ → ℝ} {ω : ℕ → ℂ}
def Related (P N M : ℕ) (w : ℕ → ℕ → ℂ) (θ : ℕ → ℝ) :=
  ∀ m : ℕ, M ≤ m → ∃ ω : ℕ → ℂ, Phase N ω ∧
    (∀ q : ℕ, N ∣ q → ∀ p : ℕ, ω p = ω (p % q)) ∧ Law P N θ m ω (w m)
def Remaining (M N : ℕ) (θ : ℕ → ℝ) := ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, M ≤ m →
  (m:ℝ) ≤ center X^2 →
    Circle.OnProgressions N (Circle.coeff θ m) X (limitQ X) (X/limitQ X^6)
end GLPrime.Riesz
end
end

-- Riesz.Chain
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Riesz
variable {X A B D W ε d : ℝ} {p q k N n r h i j b m : ℕ} {f g : ℕ → ℂ}
open Real (exp log)
open GLPrime.Line Law.Trunc OGP.Gain.Pairs
variable {C : ℝ}
variable {P M : ℕ} {w : ℕ → ℕ → ℂ} {θ : ℕ → ℝ} {ω : ℕ → ℂ}
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.GalChar GLPrime.Local
open OGP HolShift
variable {ℓ : ℕ} [Fact ℓ.Prime] {c : GQ} {χ : DirichletCharacter ℂ N}
  {a : ℕ → ℂ} {ζ : ℂ → ℂ}
def values (k : ℕ) (a : ℕ → ℂ) (m p : ℕ) := a (p^m) / (root k p:ℂ)^m
end GLPrime.Riesz
end
end

-- Riesz.Angles
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Riesz
variable {X A B D W ε d : ℝ} {p q k N n r h i j b m : ℕ} {f g : ℕ → ℂ}
open Real (exp log)
open GLPrime.Line Law.Trunc OGP.Gain.Pairs
variable {C : ℝ}
variable {P M : ℕ} {w : ℕ → ℕ → ℂ} {θ : ℕ → ℝ} {ω : ℕ → ℂ}
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.GalChar GLPrime.Local
open OGP HolShift
variable {ℓ : ℕ} [Fact ℓ.Prime] {c : GQ} {χ : DirichletCharacter ℂ N}
  {a : ℕ → ℂ} {ζ : ℂ → ℂ}
open GLPrime.Eisen.Quartic.Axis (phase)
theorem identify (hf : Form N k χ a) (ht : Angles k χ a ζ θ)
    (hp : p.Prime) (hn : ¬p ∣ N) (m : ℕ) :
    values k a m p = ζ (χ p)^m * U m (θ p) := by
  have hu := (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hn)
  have hz : χ p ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖χ p‖=1 from χ.unit_norm_eq_one hu.unit];norm_num)
  let ψ : DirichletCharacter ℂ 1 := 1
  have hψ : ψ p = 1 := by rw [show (p:ZMod 1) = 1 from Subsingleton.elim _ _,map_one]
  have hm := sym_formula hf hp hn m ψ
  rw [Satake.sym_eq ht,twist,ite_eq_left (And.intro hp hn),power hf hp,hψ,mul_one,mul_one,
    inv_pow] at hm
  have hv : ζ (χ p)^m = ζ (χ p)^(m % 2)*(χ p)^(m/2) := by
    rw [← (Nat.mod_add_div m 2)]
    conv_lhs => rw [pow_add,pow_mul,(ht _ hp hn).1]
    rw [Nat.mod_add_div]
  rw [values,hv,← (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hz)).mp hm]
  ring
theorem related (hf : Form N k χ a) (ht : Angles k χ a ζ θ) (P M : ℕ) :
    Related P N M (values k a) θ := by
  intro m _
  refine ⟨fun p => ζ (χ p)^m,fun p hp hd => ?_,fun q hd p => ?_,fun p hp hd _ => ?_⟩
  · rw [norm_pow,phase ht p hp hd,one_pow]
  · have h : (p:ZMod N) = ((p % q:ℕ):ZMod N) := by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_mod_of_dvd p hd]
    dsimp only
    rw [h]
  · rw [identify hf ht hp hd,Circle.coeff]
    ring
end GLPrime.Riesz
end
end

-- Riesz.Low
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Riesz
variable {X A B D W ε d : ℝ} {p q k N n r h i j b m : ℕ} {f g : ℕ → ℂ}
open Real (exp log)
open GLPrime.Line Law.Trunc OGP.Gain.Pairs
variable {C : ℝ}
variable {P M : ℕ} {w : ℕ → ℕ → ℂ} {θ : ℕ → ℝ} {ω : ℕ → ℂ}
open New GLPrime.PlaceTheory GLPrime.Harmonic GLPrime.GalChar GLPrime.Local
open OGP HolShift
variable {ℓ : ℕ} [Fact ℓ.Prime] {c : GQ} {χ : DirichletCharacter ℂ N}
  {a : ℕ → ℂ} {ζ : ℂ → ℂ}
open GLPrime.Circle
lemma Remaining.short (h : Remaining M N θ) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, M ≤ m → (m:ℝ) ≤ center X^2 →
    OnProgressions N (coeff θ m) X (cut X) (X/log X ^ (26:ℕ)) := by
  filter_upwards [h,GLPrime.Law.Trunc.ready] with X hu hr m hm hb q hq ht b h₁ H hH
  have h₂ := ht.trans ((pow_le_pow_right₀ hr.base.lo (by decide : 8 ≤ 32)).trans hr.lower)
  have h₃ := (pow_le_pow_right₀ hr.base.lo (by decide : 26 ≤ 32)).trans (hr.lower.trans hr.inc)
  exact (hu m hm hb q hq h₂ b h₁ H hH).trans
    (div_le_div_of_nonneg_left hr.base.pos.le (pow_pos hr.base.lp _) h₃)
end GLPrime.Riesz
end
end

end Ogp01AnglesTypicalProof
