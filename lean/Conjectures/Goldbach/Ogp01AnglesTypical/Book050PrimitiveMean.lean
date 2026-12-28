import Conjectures.Goldbach.Ogp01AnglesTypical.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book037Square
import Conjectures.Goldbach.Ogp01AnglesTypical.Book049DiagonalMean
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- PrimitiveMean.Reflect
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
lemma full_direct (χ : DirichletCharacter ℂ q) (x : ℝ) :
    full D initial χ x = waveSum D χ x 0 := by
  rw [full,sound_initial,waveSum,signal,spectrum,sumAt]
  refine tsum_congr fun n => ?_
  rw [direct,coeff_eq,Adjoint.mark]
  ring
lemma full_reverse (χ : DirichletCharacter ℂ q) (x : ℝ) :
    conj (full D (reverse D) χ x) = Select.chord D χ (parity χ) x 0 := by
  rw [full,spectrum,conj_tsum,Select.chord,spectrum]
  refine tsum_congr fun n => ?_
  rw [map_mul,Rankin.char_conj,sound_reverse]
lemma full_reflect [NeZero q] (hi : Select.Suitable D q) (hc : χ.IsPrimitive) (x : ℝ) :
    full D initial χ x = Zag.omega χ (hi.level D) D.ξ *
      conj (full D (reverse D) χ (conductor q-x)) := by
  rw [full_direct,full_reverse,Select.reflect D hi hc,neg_zero]
lemma filtered_reflect [NeZero q] (hi : Select.Suitable D q) (hc : χ.IsPrimitive)
    (hp' : p.Prime) (x : ℝ) :
    filtered D p initial χ x = Zag.omega χ (hi.level D) D.ξ *
      conj (filtered D p (reverse D) χ (conductor q-x)) := by
  rw [expand_filter D hp' (valid_initial D),expand_filter D hp' (valid_reverse D),sum_comm]
  simp only [map_sum,map_mul,starRingEnd_self_apply,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [full_reflect D hi hc,
    show conductor q - (x + i*Real.log p - j*Real.log p) =
      conductor q - x + j*Real.log p - i*Real.log p by ring]
  ring
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Root
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
lemma cube_at (hc : ψ^3 = 1) (s : ZMod b) (hs : IsUnit s) :
    ψ s ^3 = 1 := by
  rw [← MulChar.pow_apply' _ (by decide : 3 ≠ 0),hc,MulChar.one_apply hs]
lemma cube_even (hc : ψ^3 = 1) : ψ.Even := by
  rcases ψ.even_or_odd with h|h
  · exact h
  have he := cube_at ψ hc (-1) isUnit_one.neg
  rw [show ψ (-1) = -1 from h] at he
  norm_num at he
lemma tag_cube (hc : ψ^3 = 1) (s : Bool) : Select.tag ψ s = s := by
  have hh : ψ (-1) = 1 := cube_even ψ hc
  cases s <;> norm_num [Select.tag,hh]
lemma parity_cube [NeZero q] (hb : b^2 ∣ q) (hc : ψ^3 = 1) (χ : DirichletCharacter ℂ q) :
    parity (Select.twist hb ψ χ) = parity χ := by rw [Select.parity_twist,tag_cube ψ hc]
lemma undo (hb : b^2 ∣ q) (χ : DirichletCharacter ℂ q) :
    Select.twist hb ψ⁻¹ (Select.twist hb ψ χ) = χ := by
  rw [Select.twist,Select.twist,map_inv,mul_inv_cancel_right]
lemma twist_sum [NeZero q] (hb : b^2 ∣ q) (F : DirichletCharacter ℂ q → ℂ) :
    ∑ χ ∈ primitive q, F (Select.twist hb ψ χ) = ∑ χ ∈ primitive q, F χ := by
  refine sum_bij' (fun χ _ => Select.twist hb ψ χ) (fun χ _ => Select.twist hb ψ⁻¹ χ)
    ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _,Select.top hb (mem_filter.mp hχ).2⟩
  · intro χ hχ
    exact mem_filter.mpr ⟨mem_univ _,Select.top hb (mem_filter.mp hχ).2⟩
  · exact fun χ _ => undo ψ hb χ
  intro χ _
  simpa using undo ψ⁻¹ hb χ
lemma phase_cube [NeZero q] [NeZero b] (hb : b^2 ∣ q) (hc : ψ^3 = 1)
    (h : D.L ∣ q) (hp : χ.IsPrimitive) :
    conj (Zag.omega χ h D.ξ) * Zag.omega (Select.twist hb ψ χ) h D.ξ = 1 := by
  have he := Select.phase_quotient h D.ξ hb (1:DirichletCharacter ℂ b) hp
  rw [show Select.twist hb 1 χ = χ by simp [Select.twist],conj_mul',
    Zag.norm_omega χ h D.ξ hp,ofReal_one,one_pow,one_pow] at he
  rw [Select.phase_quotient h D.ξ hb ψ hp,hc]
  have ht : Select.turn ψ (parity χ) = Select.turn (1:DirichletCharacter ℂ b) (parity χ) := by
    rw [Select.turn,Select.turn,tag_cube ψ hc,tag_cube _ (one_pow _)]
  rw [ht]
  exact he.symm
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Mirror
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
def summand (p e : ℕ) (G : Bool → ℝ → ℂ) (hb : b^2 ∣ q)
    (χ : DirichletCharacter ℂ q) (w : ℝ) :=
  raw p ^ e * χ p ^ e *
    (conj (filtered D p G χ (w+e*Real.log p)) * filtered D p G (Select.twist hb ψ χ) w)
def averaged (p e : ℕ) (G : Bool → ℝ → ℂ) (q : ℕ) (w : ℝ) :=
  if hb : b^2 ∣ q then (∑ χ ∈ primitive q, summand D ψ p e G hb χ w)/(q.totient:ℂ)
  else 0
def opposite (q p e : ℕ) (w : ℝ) := conductor q - w - e*Real.log p
lemma across [NeZero q] [NeZero b] (hi : Select.Suitable D b) (hb : b^2 ∣ q)
    (hc : ψ^3 = 1) (hχ : χ.IsPrimitive) (hp : p.Prime) (e : ℕ) (w : ℝ) :
    ψ p ^ e * summand D ψ p e initial hb χ w =
      summand D ψ⁻¹ p e (reverse D) hb (Select.twist hb ψ χ) (opposite q p e w) := by
  have hm := hi.enlarged D (Select.extendBase hb)
  have hζ : (Select.twist hb ψ χ).IsPrimitive := Select.top hb hχ
  rw [summand,summand,filtered_reflect D hm hχ hp,filtered_reflect D hm hζ hp,
    undo ψ hb,Select.twist_nat ψ hb χ p,mul_pow,map_mul,starRingEnd_self_apply,
    opposite,sub_add_cancel,← sub_sub]
  have he := phase_cube D ψ hb hc (hm.level D) hχ
  linear_combination (ψ p)^e*(raw p)^e*(χ p)^e *
    filtered D p (reverse D) χ (conductor q-w-e*Real.log p) *
    conj (filtered D p (reverse D) (Select.twist hb ψ χ) (conductor q-w)) * he
theorem reflect_average [NeZero q] [NeZero b] (hi : Select.Suitable D b) (hb : b^2 ∣ q)
    (hc : ψ^3 = 1) (hp : p.Prime) (e : ℕ) (w : ℝ) :
    ψ p ^ e * averaged D ψ p e initial q w =
      averaged D ψ⁻¹ p e (reverse D) q (opposite q p e w) := by
  rw [averaged,averaged,dif_pos hb,dif_pos hb,← mul_div_assoc,mul_sum,
    ← twist_sum ψ hb (fun χ => summand D ψ⁻¹ p e (reverse D) hb χ (opposite q p e w))]
  exact congrArg (fun z : ℂ => z/(q.totient:ℂ)) (sum_congr rfl fun χ hχ =>
    across D ψ hi hb hc (mem_filter.mp hχ).2 hp e w)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Axis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
variable (χ : DirichletCharacter ℂ q)
def axis (i j : ℕ) (x : ℝ) :=
  conj (spectrum q χ (shifted D hp i x)) *
    spectrum q χ ((base ψ).apply (shifted D hp j x))
lemma axis_eq [NeZero q] (h : b^2 ∣ q) (i j : ℕ) (x : ℝ) :
    axis D hp ψ χ i j x =
      conj (χ p ^ i * raw p ^ i * beam D p initial χ (x-i*Real.log p)) *
      (Select.twist h ψ χ p ^ j * raw p ^ j *
        beam D p initial (Select.twist h ψ χ) (x-j*Real.log p)) := by
  rw [axis,← spectrum_at D hp,← spectrum_at D hp]
  congr 1
  rw [spectrum,spectrum]
  refine tsum_congr fun n => ?_
  rw [Select.twist_nat ψ h χ n,Mask.apply,mul_assoc]
  rfl
def middle (p e i j : ℕ) (w : ℝ) :=
  w + (↑(e+i+j:ℕ):ℝ) * Real.log p
def scalar (p e i j : ℕ) :=
  localBack D p i * localBack D p j * conj (ψ p ^ (e+i+j))
def entry (p e i j : ℕ) (h : b^2 ∣ q) (χ : DirichletCharacter ℂ q) (w : ℝ) :=
  raw p ^ e * χ p ^ e *
    (conj (conj (coeffAt D p χ i) *
      beam D p initial χ (w+e*Real.log p+i*Real.log p)) *
    (conj (coeffAt D p (Select.twist h ψ χ) j) *
      beam D p initial (Select.twist h ψ χ) (w+j*Real.log p)))
lemma local_scalar (z : ℂ) (hz : conj z * z = 1) (e i j : ℕ) :
    conj (z^(e+i+j)) * z^(e+i) = conj z ^ j := by
  rw [pow_add,map_mul,mul_right_comm,map_pow,← mul_pow,hz,one_pow,one_mul,map_pow]
lemma entry_eq [NeZero q] (h : b^2 ∣ q) (hq : p.Coprime q) (e i j : ℕ) (w : ℝ) :
    entry D ψ p e i j h χ w =
      scalar D ψ p e i j * axis D hp ψ χ j (e+i) (middle p e i j w) := by
  have hm : p.Coprime b := Nat.Coprime.of_dvd_right (Select.extendBase h) hq
  have h₁ : middle p e i j w - j*Real.log p = w+e*Real.log p+i*Real.log p := by
    unfold middle;push_cast;ring
  have h₂ : middle p e i j w - (↑(e+i:ℕ):ℝ)*Real.log p = w+j*Real.log p := by
    unfold middle;push_cast;ring
  rw [entry,axis_eq D hp ψ χ h,scalar,h₁,h₂,coeffAt,coeffAt,Select.twist_nat ψ h χ p]
  simp only [map_mul,starRingEnd_self_apply,map_pow,raw_conj,local_real,mul_pow]
  have hc := local_scalar (ψ p) (conj_at ψ hm) e i j
  rw [map_pow] at hc
  rw [← hc]
  simp only [pow_add]
  ring
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Product
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
def response (p e : ℕ) (G : Bool → ℝ → ℂ) (T w : ℝ) (q : ℕ) :=
  (taxQ b p T q:ℂ) * averaged D ψ p e G q w
lemma summand_eq (p e : ℕ) (h : b^2 ∣ q) (χ : DirichletCharacter ℂ q) (w : ℝ) :
    summand D ψ p e initial h χ w =
      ∑ i ∈ range 4, ∑ j ∈ range 4, entry D ψ p e i j h χ w := by
  simp only [summand,filtered,map_sum,sum_mul,mul_sum,entry]
  rw [sum_comm]
lemma sum_level [NeZero q] (h : b^2 ∣ q) (hq : p.Coprime q) (e : ℕ) (w : ℝ) :
    averaged D ψ p e initial q w = ∑ i ∈ range 4, ∑ j ∈ range 4,
      scalar D ψ p e i j *
        (trial D hp ψ j (e+i) 1 (middle p e i j w) 0 0).twistedPair q := by
  rw [averaged,dite_eq_left h]
  simp_rw [summand_eq,entry_eq D hp ψ _ h hq]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [← mul_sum,mul_div_assoc]
  rfl
lemma response_eq (e : ℕ) (T w : ℝ) (q : ℕ) :
    response D ψ p e initial T w q = ∑ i ∈ range 4, ∑ j ∈ range 4,
      scalar D ψ p e i j *
        (trial D hp ψ j (e+i) 1 (middle p e i j w) 0 0).weighted b p T q := by
  by_cases hq : q = 0
  · simp [hq,response,Screen.weighted,taxQ_zero]
  by_cases ha : allowedModulus b p q
  · let _ : NeZero q := ⟨hq⟩
    rw [response,sum_level D hp ψ (Select.extendBase ha.1) ha.2]
    simp only [mul_sum,Screen.weighted]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    ring
  simp [response,Screen.weighted,taxQ,ha]
def measured (p e : ℕ) (G : Bool → ℝ → ℂ) (T w : ℝ) :=
  ∑' q, response D ψ p e G T w q
include hp in
lemma direct_total (e : ℕ) (T w : ℝ) :
    HasSum (response D ψ p e initial T w) (∑ i ∈ range 4, ∑ j ∈ range 4,
      scalar D ψ p e i j * average D hp ψ j (e+i) T (middle p e i j w)) := by
  refine (hasSum_sum (s:=range 4) fun i _ => hasSum_sum (s:=range 4) fun j _ =>
    ((trial D hp ψ j (e+i) 1 (middle p e i j w) 0 0).weighted_sum b p T).hasSum.mul_left
      (scalar D ψ p e i j)).congr_fun ?_
  exact response_eq D hp ψ e T w
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Estimate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
def mainAt (p e : ℕ) (T w : ℝ) :=
  ∑ i ∈ range 4, ∑ j ∈ range 4, scalar D ψ p e i j *
    expected D ψ p j (e+i) T (middle p e i j w)
lemma main_bound (hp' : p.Prime) (hb : 0 < b) (e : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T w : ℝ),
      ‖measured D ψ p e initial T w - mainAt D ψ p e T w‖ ≤ K * baseLine T w := by
  obtain ⟨C,hC,h⟩ := asymptotic D hp' hb
  refine ⟨∑ i ∈ range 4, ∑ j ∈ range 4, ‖scalar D ψ p e i j‖ *
    (C * Real.exp ((1/4+1/3200)*((↑(e+i+j:ℕ):ℝ)*Real.log p))),by positivity,fun T w => ?_⟩
  rw [measured,(direct_total D hp'.pos ψ e T w).tsum_eq,mainAt,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  rw [← mul_sub,norm_mul]
  apply (mul_le_mul_of_nonneg_left (h ψ j (e+i) T (middle p e i j w)) (norm_nonneg _)).trans
  rw [baseLine,baseLine,middle,mul_add,add_right_comm,add_comm _ ((1/4+1/3200)*_),
    Real.exp_add]
  exact le_of_eq (by ring)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Reduction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
def barCoin (p : ℕ) := conj (ψ p) * (p:ℂ)⁻¹
lemma main_entry (h : p.Coprime b) (e i j : ℕ) (T w : ℝ) :
    scalar D ψ p e i j * expected D ψ p j (e+i) T (middle p e i j w) =
    if j=e+i then localBack D p i * localBack D p j *
      barCoin ψ p ^ j * traceAt D ψ p T (w+j*Real.log p) else 0 := by
  by_cases he : j=e+i
  · have hx : middle p e i j w - j*Real.log p = w+j*Real.log p := by
      rw [middle,← he,Nat.cast_add];ring
    have hcoef : conj (ψ p ^ (e+i+j)) * coin ψ p ^ j = barCoin ψ p ^ j := by
      rw [← he,pow_add,map_mul,map_pow,coin,barCoin,div_eq_mul_inv,← mul_pow]
      rw [← mul_pow,← mul_assoc,mul_assoc (conj (ψ p)) (conj (ψ p)),conj_at ψ h,mul_one]
    rw [expected,ite_eq_left he,ite_eq_left he,hx,scalar,← hcoef];ring
  simp [expected,he]
lemma reduced (h : p.Coprime b) (e : ℕ) (T w : ℝ) :
    mainAt D ψ p e T w = ∑ i ∈ range 4, if e+i<4 then
      localBack D p i * localBack D p (e+i) * barCoin ψ p ^ (e+i) *
        traceAt D ψ p T (w+(e+i:ℕ)*Real.log p) else 0 := by
  simp only [mainAt,main_entry D ψ h,sum_ite_eq',mem_range]
lemma barCube (hc : ψ^3 = 1) (h : p.Coprime b) :
    barCoin ψ p ^ 3 = (p:ℂ)⁻¹ ^ 3 := by
  rw [barCoin,mul_pow,← map_pow,cube_at ψ hc p ((ZMod.isUnit_iff_coprime _ _).mpr h),
    map_one,one_mul]
lemma barSquare (hc : ψ^3 = 1) (h : p.Coprime b) :
    barCoin ψ p ^ 2 = ψ p * (p:ℂ)⁻¹ ^ 2 := by
  have h3 : conj (ψ p) ^ 3 = 1 := by
    rw [← map_pow,cube_at ψ hc p ((ZMod.isUnit_iff_coprime _ _).mpr h),map_one]
  rw [barCoin,mul_pow]
  congr 1
  calc
    _ = conj (ψ p) ^ 2 * (conj (ψ p) * ψ p) := by rw [conj_at ψ h,mul_one]
    _ = ψ p := by rw [← mul_assoc,← pow_succ,h3,one_mul]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- PrimitiveMean.Euler
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
lemma main_three (hc : ψ^3 = 1) (h : p.Coprime b) (hL : ¬p ∣ D.L) (T w : ℝ) :
    mainAt D ψ p 3 T w = -((p:ℂ)⁻¹ ^ 3) * traceAt D ψ p T (w+3*Real.log p) := by
  rw [reduced D ψ h]
  norm_num [sum_range_succ,localBack,Periodic.a₃,hL,barCube ψ hc h]
lemma main_two (hc : ψ^3 = 1) (h : p.Coprime b) (hL : ¬p ∣ D.L)
    (hp' : p.Prime) (T w : ℝ) :
    mainAt D ψ p 2 T w = coeff D p *
      (ψ p * (p:ℂ)⁻¹ ^ 2 * traceAt D ψ p T (w+2*Real.log p) +
        (p:ℂ)⁻¹ ^ 3 * traceAt D ψ p T (w+3*Real.log p)) := by
  rw [reduced D ψ h,coeff_eq,Periodic.A_prime _ _ D.form hp']
  norm_num [sum_range_succ,localBack,Periodic.a₂,Periodic.a₃,hL,
    barCube ψ hc h,barSquare ψ hc h]
  ring
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Comparison.Left
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
section
variable (a : Fin 3 → ℕ)
theorem left_div_price :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ s w : ℂ, 1/4 ≤ s.re → s.re ≤ w.re → w.re ≤ 3 →
      s.im^2 = w.im^2 → ‖Edge.factor a s‖ ≤ A * ‖Edge.factor a w‖ := by
  let S := Set.Icc (1/4:ℝ) 3
  have hc : ContinuousOn (fun x : ℝ => Edge.factor a x) S := by
    intro x hx
    exact ((factor_diff a (s := x) (by simp; linarith [hx.1])).continuousAt.comp
      continuous_ofReal.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (1/4:ℝ)) (b := 3)).exists_bound_of_continuousOn
    (((inv_factor_diff a).continuous.comp continuous_ofReal).continuousOn)
  refine ⟨|B| * |C|,by positivity,fun s w hs he hw him => ?_⟩
  have h₁ : ‖Edge.factor a s.re‖ ≤ |B| := (hB _ ⟨hs,he.trans hw⟩).trans (le_abs_self _)
  have h₂ : ‖(Edge.factor a w.re)⁻¹‖ ≤ |C| := (hC _ ⟨hs.trans he,hw⟩).trans (le_abs_self _)
  have hn := factor_ne a (s := w.re) (by simp; linarith)
  have h := mul_le_mul_of_nonneg_right (factor_order a (by linarith) he him)
    (norm_nonneg ((Edge.factor a w.re)⁻¹))
  rw [mul_assoc,← norm_mul,mul_inv_cancel₀ hn,norm_one,mul_one,
    mul_assoc] at h
  rw [mul_comm (|B| * |C|)]
  exact h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (norm_nonneg _) (abs_nonneg _)) (norm_nonneg _))
theorem left_strip :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ σ ∈ Set.Icc (-(1/4):ℝ) 0, PolyAt (transform a) B 0 σ := by
  obtain ⟨A,hA,h⟩ := left_div_price a
  refine ⟨A,hA,fun σ hs z hz => ?_⟩
  rw [transform,pow_zero,mul_one,norm_mul,norm_inv]
  have h₂ := h (1/2+z) (1/2-z) (by simp; linarith [hs.1])
    (by simp; linarith [hs.2]) (by simp; linarith [hs.1]) (by simp)
  rw [← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr (factor_ne a (by simp;linarith [hs.2])))]
  exact h₂
theorem left_diff {z : ℂ} (hz : -(1/4) ≤ z.re) : DifferentiableAt ℂ (transform a) z := by
  exact ((factor_diff a (s:=1/2+z) (by simp; linarith)).comp z
    (differentiableAt_const _ |>.add differentiableAt_id)).mul
      ((inv_factor_diff a).differentiableAt.comp z ((differentiableAt_const _).sub differentiableAt_id))
lemma kernel_left : ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, ‖kernel (transform a) x 0‖ ≤
      A * Real.exp (-(1/4)*x) := by
  obtain ⟨B,hB,h⟩ := left_strip a
  have := momentCost_nn 0
  refine ⟨Real.exp ((-(1/4))^2/2)*B*momentCost 0,by positivity,fun x => ?_⟩
  have hx : kernel (transform a) x 0 = verticalInt (Smoothed.packet (transform a) x 0) (-(1/4)) := by
    apply contour (C := Real.exp (1+|x|)*(B*(1+|(0:ℝ)|)^0)) (k := 0)
    · intro z hz
      rw [Set.uIcc_of_ge (by norm_num : -(1/4:ℝ) ≤ 0)] at hz
      exact (Smoothed.bump_diff x 0 z).mul ((left_diff a (by simpa using hz.1)).comp z
        (differentiableAt_id.add_const _))
    intro z hz
    rw [Set.uIcc_of_ge (by norm_num : -(1/4:ℝ) ≤ 0)] at hz
    apply (line_bound hB (h _ hz) x 0 rfl).trans
    apply mul_le_mul_of_nonneg_right _ (majorant_nonneg _ _)
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [Real.exp_le_exp]
    nlinarith [hz.1,hz.2,mul_le_mul_of_nonpos_left (neg_abs_le x) hz.2,
      mul_le_mul_of_nonneg_right hz.1 (abs_nonneg x),abs_nonneg x]
  rw [hx]
  apply (verticalInt_bound hB (h _ (Set.left_mem_Icc.mpr (by norm_num))) x 0).trans
  rw [pow_zero,Real.exp_add]
  exact le_of_eq (by ring)
end
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Comparison.Regular
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
structure Decays (F : ℝ → ℂ) : Prop where
  cont : Continuous F
  estimate : ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖F x‖ ≤ A * Real.exp x ∧
    ‖F x‖ ≤ A * Real.exp (-(1/4)*x)
lemma Decays.envelope {F : ℝ → ℂ} (h : Decays F) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖F x‖ ≤ A * tail (1/4*x) := by
  obtain ⟨A,hA,h⟩ := h.estimate
  refine ⟨A,hA,fun x => ?_⟩
  rw [tail,abs_mul,abs_of_pos (by norm_num : 0 < (1/4:ℝ))]
  rcases le_total 0 x with hx|hx
  · rw [abs_of_nonneg hx,← neg_mul]
    exact (h x).2
  rw [abs_of_nonpos hx]
  exact (h x).1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hA)
lemma Decays.int {F : ℝ → ℂ} (h : Decays F) : Integrable F := by
  obtain ⟨A,_,ha⟩ := h.envelope
  exact ((Band.tail_int.comp_mul_left' (by norm_num : (1/4:ℝ) ≠ 0)).const_mul A).mono'
    h.cont.aestronglyMeasurable (.of_forall ha)
lemma Decays.shift {F : ℝ → ℂ} (h : Decays F) (a : ℝ) :
    Decays (fun x => F (x+a)) := by
  obtain ⟨A,hA,hf⟩ := h.estimate
  refine ⟨h.cont.comp (continuous_id.add continuous_const),
    A * Real.exp |a|,by positivity, fun x => ⟨(hf _).1.trans ?_,(hf _).2.trans ?_⟩⟩
  · rw [mul_assoc,← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [le_abs_self a])) hA
  rw [mul_assoc,← Real.exp_add]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [neg_le_abs a,abs_nonneg a])) hA
lemma Decays.bar {F : ℝ → ℂ} (h : Decays F) : Decays (fun x => conj (F x)) := by
  refine ⟨continuous_star.comp h.cont,?_⟩
  simpa only [norm_conj] using h.estimate
lemma initial_good (s : Bool) : Decays (initial s) := by
  refine ⟨continuous_const.mul (continuous_ofReal.comp gauss_cont),
    mass * Real.exp 1, mul_nonneg mass_pos.le (Real.exp_pos _).le,fun x => ?_⟩
  simp only [initial,norm_mul,norm_real,Real.norm_eq_abs,abs_of_pos mass_pos,abs_of_pos (Real.exp_pos _),
    mul_assoc,← Real.exp_add,gauss]
  constructor <;> apply mul_le_mul_of_nonneg_left _ mass_pos.le <;> rw [Real.exp_le_exp] <;>
    nlinarith [sq_nonneg (x+1),sq_nonneg (x-1/4)]
def inverseWave (s : Bool) (x : ℝ) := kernel (transform (params D.k s)) x 0
lemma inverse_good (s : Bool) : Decays (inverseWave D s) := by
  constructor
  · refine LipschitzWith.continuous (K:=⟨momentCost 1,momentCost_nn 1⟩) ?_
    apply lipschitzWith_iff_norm_sub_le.mpr
    intro x y
    change ‖inverseWave D s x - inverseWave D s y‖ ≤ momentCost 1 * ‖x-y‖
    simpa [Real.norm_eq_abs,mul_comm,inverseWave] using
      GLPrime.Smooth.Dual.kernel_change _ (Adjoint.params_bound D.k s) x y 0
  obtain ⟨A,hA,ha⟩ := kernel_right _ (Adjoint.params_bound D.k s)
  obtain ⟨B,hB,hb⟩ := kernel_left (params D.k s)
  refine ⟨A+B,by positivity, fun x => ⟨?_,(hb x).trans (by gcongr;linarith)⟩⟩
  have h₁ : ‖inverseWave D s x‖ ≤ A * Real.exp x := by simpa [inverseWave] using ha x 0
  exact h₁.trans (by gcongr;linarith)
lemma reverse_good (s : Bool) : Decays (reverse D s) := (inverse_good D s).bar
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Comparison.Isometry
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
open scoped RealInnerProductSpace
lemma conjugated_fourier (f : ℝ → ℂ) (x : ℝ) :
    𝓕 (fun t => conj (f t)) x = conj (𝓕⁻ f x) := by
  rw [Real.fourier_eq',Real.fourierInv_eq',← integral_conj]
  refine integral_congr_ae (.of_forall fun u => ?_)
  dsimp only
  rw [smul_eq_mul,smul_eq_mul,map_mul,← exp_conj,map_mul,conj_ofReal,conj_I]
  push_cast
  ring_nf
lemma parseval {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g)
    (hc : Continuous f) (hF : Integrable (𝓕 f)) :
    (∫ t, conj (𝓕 f t) * 𝓕 g t) = (∫ t, conj (f t) * g t) := by
  have hb : Integrable (fun t => conj (𝓕 f t)) := by
    exact hF.norm.mono' hF.aestronglyMeasurable.star (.of_forall fun x => by simp)
  have he : (∫ t, 𝓕 g t • conj (𝓕 f t)) =
      (∫ t, g t • 𝓕 (fun v => conj (𝓕 f v)) t) := by
    simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
      Real.continuous_fourierChar continuous_inner hg hb)
  simp only [conjugated_fourier,hc.fourierInv_fourier_eq hf hF,smul_eq_mul] at he
  simpa only [mul_comm] using he
def Reads (f : ℝ → ℂ) (V : ℝ → ℂ) : Prop :=
  ∀ t, 𝓕 f t = V (-2*π*t)
lemma same_pair {f g f' g' V U V' U' : ℝ → ℂ}
    (hf : Reads f V) (hg : Reads g U) (hf' : Reads f' V') (hg' : Reads g' U')
    (hc : Continuous f) (hc' : Continuous f') (hi : Integrable f) (hi' : Integrable f')
    (hj : Integrable g) (hj' : Integrable g') (hv : Integrable V) (hv' : Integrable V')
    (hh : ∀ x, conj (f x) * g x = conj (f' x) * g' x) :
    (∫ t, conj (V t) * U t) = (∫ t, conj (V' t) * U' t) := by
  have hn : -2*π ≠ 0 := by positivity
  have hF : Integrable (𝓕 f) := by
    rw [show 𝓕 f = fun t => V (-2*π*t) from funext hf]
    exact hv.comp_mul_left' hn
  have hF' : Integrable (𝓕 f') := by
    rw [show 𝓕 f' = fun t => V' (-2*π*t) from funext hf']
    exact hv'.comp_mul_left' hn
  have he := (parseval hi hj hc hF).trans
    ((integral_congr_ae (.of_forall hh)).trans (parseval hi' hj' hc' hF').symm)
  unfold Reads at hf hg hf' hg'
  simp only [hf,hg,hf',hg'] at he
  rw [Measure.integral_comp_mul_left (fun t => conj (V t)*U t),
    Measure.integral_comp_mul_left (fun t => conj (V' t)*U' t)] at he
  exact smul_right_injective ℂ (abs_ne_zero.mpr (inv_ne_zero hn)) he
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Comparison.Phase
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
def carrier (V : ℂ → ℂ) (x u : ℝ) := Smoothed.packet V x 0 (line 0 u)
lemma carrier_reads (V : ℂ → ℂ) (x : ℝ) :
    Reads (carrier V x) (fun y => kernel V (y+x) 0) := by
  intro y
  dsimp only
  rw [Real.fourier_eq',kernel,verticalInt]
  apply integral_congr_ae
  filter_upwards with v
  rw [Real.inner_apply,smul_eq_mul,carrier,Smoothed.packet,Smoothed.packet,Smoothed.bump,
    Smoothed.bump,← mul_assoc,← exp_add]
  congr 2
  unfold line
  push_cast
  ring
lemma carrier_cont {V : ℂ → ℂ} (hv : Smoothed.Strip V) (x : ℝ) :
    Continuous (carrier V x) :=
  continuous_iff_continuousAt.mpr fun v =>
    (hv.packet_diff x 0 (z := line 0 v) (by simp)).continuousAt.comp (line_cont 0).continuousAt
lemma carrier_int {V : ℂ → ℂ} (hv : Smoothed.Strip V) (x : ℝ) :
    Integrable (carrier V x) := hv.integrable x 0 (by simp)
lemma one_strip : Smoothed.Strip 1 := by
  refine ⟨fun z _ => differentiableAt_const _,1,0,zero_le_one,fun σ _ z _ => ?_⟩
  simp
lemma one_kernel (s : Bool) (x : ℝ) : kernel 1 x 0 = initial s x := by
  rw [kernel,verticalInt,initial,← gauss_transform]
  apply integral_congr_ae
  filter_upwards with v
  rw [GLPrime.Smooth.Dual.line_packet,add_zero,Pi.one_apply,mul_one,mul_comm]
  congr 1
  unfold wave
  ring_nf
lemma ratio_unit (s : Bool) (v : ℝ) :
    ‖transform (params D.k s) (line 0 v)‖ = 1 := by
  have h : 1/2-line 0 v = conj (1/2+line 0 v) := by apply Complex.ext <;> simp
  rw [transform,norm_mul,norm_inv,h,factor_conj,RCLike.norm_conj]
  exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (factor_ne _ (by simp)))
lemma phase_pair (s : Bool) (a b v : ℝ) :
    conj (carrier (transform (params D.k s)) a v) * carrier (transform (params D.k s)) b v =
      conj (carrier 1 a v) * carrier 1 b v := by
  let r := transform (params D.k s) (line 0 v)
  have hr : conj r * r = 1 := by rw [conj_mul',ratio_unit D s];norm_num
  have he (x : ℝ) : carrier (transform (params D.k s)) x v = carrier 1 x v * r := by
    simp [carrier,Smoothed.packet,r]
  rw [he,he,map_mul]
  linear_combination conj (carrier 1 a v) * carrier 1 b v * hr
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Comparison.Identity
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
lemma Decays.pair {U V : ℝ → ℂ} (hu : Decays U) (hv : Decays V) :
    Integrable (fun t => conj (U t)*V t) := by
  obtain ⟨A,hA,h⟩ := hv.envelope
  exact hu.bar.int.mul_bdd hv.cont.aestronglyMeasurable (.of_forall fun t =>
    (h t).trans (mul_le_of_le_one_right hA (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg _)))))
theorem inverse_identity (s : Bool) (a b : ℝ) :
    (∫ t : ℝ, conj (inverseWave D s (t+a)) * inverseWave D s (t+b)) =
    (∫ t : ℝ, conj (initial s (t+a)) * initial s (t+b)) := by
  let V := transform (params D.k s)
  have hV : Smoothed.Strip V := strip_transform _ (Adjoint.params_bound D.k s)
  have he (u : ℝ) : Reads (carrier 1 u) (fun t => initial s (t+u)) := by
    simpa only [one_kernel s] using (carrier_reads 1 u)
  exact same_pair (carrier_reads V a) (carrier_reads V b) (he a) (he b)
    (carrier_cont hV _) (carrier_cont one_strip _) (carrier_int hV _) (carrier_int one_strip _)
    (carrier_int hV _) (carrier_int one_strip _) ((inverse_good D s).shift a).int
    ((initial_good s).shift a).int (phase_pair D s a b)
theorem kernel_identity (s : Bool) (a b : ℝ) :
    (∫ t : ℝ, conj (reverse D s (t+a)) * reverse D s (t+b)) =
    (∫ t : ℝ, conj (initial s (t+a)) * initial s (t+b)) := by
  have he := congrArg (conj : ℂ → ℂ) (inverse_identity D s a b)
  rw [← integral_conj,← integral_conj] at he
  simpa only [map_mul,starRingEnd_self_apply,inverseWave,reverse,initial,conj_ofReal] using he
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Comparison.Superpose
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U V : ((Bool → ℝ → ℂ) → ℝ → ℂ)} {ζ : DirichletCharacter ℂ q}
def product (U V : ((Bool → ℝ → ℂ) → ℝ → ℂ)) (F : (Bool → ℝ → ℂ)) (t : ℝ) := conj (U F t) * V F t
structure Agreement (U V : ((Bool → ℝ → ℂ) → ℝ → ℂ)) : Prop where
  dual : Integrable (product U V (reverse D))
  input : Integrable (product U V initial)
  eq : (∫ t, product U V (reverse D) t) = ∫ t, product U V initial t
lemma agreement_mul (h : Agreement D U V) (u v : ℂ) :
    Agreement D (fun F t => u * U F t) (fun F t => v * V F t) := by
  have he (F : (Bool → ℝ → ℂ)) :
      product (fun G t => u * U G t) (fun G t => v * V G t) F =
        fun t => (conj u * v) * product U V F t := by
    funext t
    simp only [product,map_mul];ring
  constructor
  · rw [he]; exact h.dual.const_mul _
  · rw [he]; exact h.input.const_mul _
  rw [he,he,integral_const_mul,integral_const_mul,h.eq]
lemma agreement_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ)
    (A : ι → ((Bool → ℝ → ℂ) → ℝ → ℂ)) (B : κ → ((Bool → ℝ → ℂ) → ℝ → ℂ)) (h : ∀ i ∈ s, ∀ j ∈ t, Agreement D (A i) (B j)) :
    Agreement D (fun F x => ∑ i ∈ s, A i F x) (fun F x => ∑ j ∈ t, B j F x) := by
  have he (F : (Bool → ℝ → ℂ)) :
      product (fun G x => ∑ i ∈ s, A i G x) (fun G x => ∑ j ∈ t, B j G x) F =
        fun x => ∑ i ∈ s, ∑ j ∈ t, product (A i) (B j) F x := by
    funext x
    simp only [product,map_sum,sum_mul,mul_sum]
    rw [sum_comm]
  have step (F : (Bool → ℝ → ℂ)) (hh : ∀ i ∈ s, ∀ j ∈ t, Integrable (product (A i) (B j) F)) :
      Integrable (fun x => ∑ i ∈ s, ∑ j ∈ t, product (A i) (B j) F x) ∧
      (∫ x, ∑ i ∈ s, ∑ j ∈ t, product (A i) (B j) F x) =
        ∑ i ∈ s, ∑ j ∈ t, ∫ x, product (A i) (B j) F x := by
    have hs (i : ι) (hi : i ∈ s) := integrable_finsetSum t (hh i hi)
    refine ⟨integrable_finsetSum s hs,?_⟩
    rw [integral_finsetSum s hs]
    exact sum_congr rfl fun i hi => integral_finsetSum t (hh i hi)
  obtain ⟨h₁,h₂⟩ := step (reverse D) (fun i hi j hj => (h i hi j hj).dual)
  obtain ⟨h₃,h₄⟩ := step initial (fun i hi j hj => (h i hi j hj).input)
  constructor
  · rw [he];exact h₁
  · rw [he];exact h₃
  rw [he,he,h₂,h₄]
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => (h i hi j hj).eq
lemma agreement_kernel {s t : Bool} (hs : s=t) (a b : ℝ) :
    Agreement D (fun F x => F s (x+a)) (fun F x => F t (x+b)) := by
  subst t
  exact ⟨((reverse_good D s).shift a).pair ((reverse_good D s).shift b),
    ((initial_good s).shift a).pair ((initial_good s).shift b),kernel_identity D s a b⟩
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Comparison.Partial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U V : ((Bool → ℝ → ℂ) → ℝ → ℂ)} {ζ : DirichletCharacter ℂ q}
def partialWave (p : ℕ) (χ : DirichletCharacter ℂ q) (n : ℕ) :=
  (χ n * (if n.Coprime p then coeff D n * raw n else 0))
def partialBeam (p : ℕ) (I : Finset ℕ) (F : (Bool → ℝ → ℂ)) (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  ∑ n ∈ I, partialWave D p χ n * F (parity χ) (x-Real.log n)
def partialFilter (p : ℕ) (I : Finset ℕ) (F : (Bool → ℝ → ℂ)) (χ : DirichletCharacter ℂ q) (x : ℝ) :=
  ∑ i ∈ range 4, conj (coeffAt D p χ i) * partialBeam D p I F χ (x+i*Real.log p)
lemma partial_eq (p : ℕ) (I : Finset ℕ) (F : (Bool → ℝ → ℂ)) (χ : DirichletCharacter ℂ q) (x : ℝ) :
    partialBeam D p I F χ x =
      spectrum q χ (fun n => if n ∈ I then free D p F (parity χ) x n else 0) := by
  rw [spectrum,tsum_eq_sum (s:=I) (fun n hn => by simp [hn]),partialBeam]
  refine sum_congr rfl fun n hn => ?_
  simp only [partialWave,ite_eq_left hn,free,sound]
  split <;> ring
lemma agreement_beam (p : ℕ) (I : Finset ℕ) (hs : parity χ = parity ζ) (a b : ℝ) :
    Agreement D (fun F t => partialBeam D p I F χ (t+a))
      (fun F t => partialBeam D p I F ζ (t+b)) := by
  unfold partialBeam
  simp only [add_sub_assoc]
  refine agreement_sum D I I
    (fun n F t => partialWave D p χ n * F (parity χ) (t+(a-Real.log n)))
    (fun n F t => partialWave D p ζ n * F (parity ζ) (t+(b-Real.log n)))
    (fun i _ j _ => ?_)
  exact agreement_mul D (agreement_kernel D hs _ _) _ _
lemma agreement_filter (p : ℕ) (I : Finset ℕ) (hs : parity χ = parity ζ) (a b : ℝ) :
    Agreement D (fun F t => partialFilter D p I F χ (t+a))
      (fun F t => partialFilter D p I F ζ (t+b)) := by
  unfold partialFilter
  simp only [add_assoc]
  refine agreement_sum D (range 4) (range 4)
    (fun i F t => conj (coeffAt D p χ i) * partialBeam D p I F χ (t+(a+i*Real.log p)))
    (fun i F t => conj (coeffAt D p ζ i) * partialBeam D p I F ζ (t+(b+i*Real.log p)))
    (fun i _ j _ => ?_)
  exact agreement_mul D (agreement_beam D p I hs _ _) _ _
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- Comparison.Preserve
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U V : ((Bool → ℝ → ℂ) → ℝ → ℂ)} {ζ : DirichletCharacter ℂ q}
def piece (p e : ℕ) (I : Finset ℕ) (F : (Bool → ℝ → ℂ)) (hb : b^2 ∣ q)
    (χ : DirichletCharacter ℂ q) (w : ℝ) :=
  raw p ^ e * χ p ^ e *
    (conj (partialFilter D p I F χ (w+e*Real.log p)) *
      partialFilter D p I F (Select.twist hb ψ χ) w)
def clipped (p e : ℕ) (I : Finset ℕ) (F : (Bool → ℝ → ℂ)) (T : ℝ) (q : ℕ) (w : ℝ) :=
  (taxQ b p T q:ℂ) * (if hb : b^2 ∣ q then
    (∑ χ ∈ primitive q, piece D ψ p e I F hb χ w)/(q.totient:ℂ) else 0)
structure Intact (U : ((Bool → ℝ → ℂ) → ℝ → ℂ)) : Prop where
  dual : Integrable (U (reverse D))
  input : Integrable (U initial)
  eq : (∫ t, U (reverse D) t) = ∫ t, U initial t
lemma piece_intact [NeZero q] (hc : ψ^3 = 1) (p e : ℕ) (I : Finset ℕ)
    (hb : b^2 ∣ q) (χ : DirichletCharacter ℂ q) :
    Intact D (fun F => piece D ψ p e I F hb χ) := by
  have ha := agreement_filter D p I (parity_cube ψ hb hc χ).symm (e*Real.log p) 0
  simp only [add_zero] at ha
  constructor
  · exact ha.dual.const_mul _
  · exact ha.input.const_mul _
  simp only [piece,integral_const_mul]
  exact congrArg (fun z : ℂ => raw p ^ e * χ p ^ e * z) ha.eq
lemma preserved (hc : ψ^3 = 1) (p e : ℕ) (I : Finset ℕ) (T : ℝ) (q : ℕ) :
    Intact D (fun F w => clipped D ψ p e I F T q w) := by
  by_cases hq : q=0
  · subst q
    constructor <;> simp [clipped,taxQ_zero]
  let _ : NeZero q := ⟨hq⟩
  by_cases hb : b^2 ∣ q
  · have hd (χ : DirichletCharacter ℂ q) (_ : χ ∈ primitive q) :=
      (piece_intact D ψ hc p e I hb χ).dual
    have hi (χ : DirichletCharacter ℂ q) (_ : χ ∈ primitive q) :=
      (piece_intact D ψ hc p e I hb χ).input
    constructor <;> simp only [clipped,dite_eq_left hb]
    · exact ((integrable_finsetSum _ hd).div_const _).const_mul _
    · exact ((integrable_finsetSum _ hi).div_const _).const_mul _
    rw [integral_const_mul,integral_const_mul,integral_div,integral_div,
      integral_finsetSum _ hd,integral_finsetSum _ hi]
    exact congrArg (fun z : ℂ => (taxQ b p T q:ℂ)*(z/q.totient))
      (sum_congr rfl fun χ _ => (piece_intact D ψ hc p e I hb χ).eq)
  constructor <;> simp [clipped,hb]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Grain
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
def grain (n : ℕ) := ‖coeff D n * raw n‖^2
def roundTerm (x : ℝ) (n : ℕ) :=
  grain D n * (mass^2 * Real.exp (-(x-Real.log n)^2))
lemma grain_nn (n : ℕ) : 0 ≤ grain D n := sq_nonneg _
lemma round_nn (x : ℝ) (n : ℕ) : 0 ≤ roundTerm D x n :=
  mul_nonneg (grain_nn D n) (by positivity)
lemma bead_eq (x : ℝ) (n : ℕ) :
    bead D ψ x n = ψ n * (roundTerm D x n:ℂ) := by
  rw [bead,Band.pair,Quartic.product,Band.tinted,Mask.apply]
  change conj (direct D x 0 n) * (ψ n * direct D x 0 n) = _
  rw [mul_left_comm,Complex.conj_mul',← sound_initial D false,sound,initial,
    ← mul_assoc,norm_mul,norm_mul (mass:ℂ),norm_real,norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos mass_pos,abs_of_pos (gauss_pos _),← ofReal_pow,mul_pow,mul_pow]
  rw [roundTerm,grain,gauss,sq (Real.exp _),← Real.exp_add]
  push_cast
  ring_nf
lemma round_move (x : ℝ) (n : ℕ) :
    bead D ψ x n = (Real.exp (-(1/4)):ℂ) *
      ((n:ℂ)*bead D ψ (x-1/2) n / Real.exp (x-1/2)) := by
  rw [bead_eq,bead_eq,roundTerm,roundTerm]
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · simp [grain]
  have he : Real.exp (-(x-Real.log n)^2) =
      Real.exp (-(1/4)) * n * Real.exp (-(x-1/2-Real.log n)^2) / Real.exp (x-1/2) := by
    calc
      _ = Real.exp (-(1/4)+Real.log n+ (-(x-1/2-Real.log n)^2) - (x-1/2)) :=
        congrArg Real.exp (by ring)
      _ = _ := by rw [Real.exp_sub,Real.exp_add,Real.exp_add,Real.exp_log (by positivity)]
  rw [he]
  push_cast
  ring
lemma bead_total (x : ℝ) :
    ∑' n, bead D ψ x n = (Real.exp (-(1/4)):ℂ) * Outer.mean ψ D (x-1/2) 0 0 := by
  rw [Outer.mean,Band.moment,← tsum_div_const,← tsum_mul_left]
  exact tsum_congr (round_move D ψ x)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
def cleanTerm (b : ℕ) (x : ℝ) (n : ℕ) :=
  if n.Coprime b then roundTerm D x n else 0
lemma clean_nn (b : ℕ) (x : ℝ) (n : ℕ) : 0 ≤ cleanTerm D b x n :=
  ite_nonneg (round_nn _ _ _) le_rfl
lemma bead_one (b : ℕ) (x : ℝ) (n : ℕ) :
    bead D (1 : DirichletCharacter ℂ b) x n = cleanTerm D b x n := by
  rw [bead_eq,cleanTerm]
  by_cases h : n.Coprime b
  · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr h),ite_eq_left h,one_mul]
  rw [MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime _ _).mp h),zero_mul,
    ite_eq_right h,ofReal_zero]
lemma clean_sum (b : ℕ) (x : ℝ) : Summable (cleanTerm D b x) := by
  have hs := (bead_sum D (1 : DirichletCharacter ℂ b) x).norm
  simpa only [bead_one,norm_real,Real.norm_eq_abs,abs_of_nonneg (clean_nn _ _ _ _)] using hs
lemma positive_total (b : ℕ) (x : ℝ) :
    ∑' n, cleanTerm D b x n =
    Real.exp (-(1/4)) * ‖Outer.mean (1 : DirichletCharacter ℂ b) D (x-1/2) 0 0‖ := by
  have he := bead_total D (1 : DirichletCharacter ℂ b) x
  simp only [bead_one,← ofReal_tsum] at he
  have hh := congrArg norm he
  simpa only [norm_mul,norm_real,Real.norm_eq_abs,abs_of_nonneg
    (tsum_nonneg (clean_nn D b x)),abs_of_pos (Real.exp_pos _)] using hh
lemma clean_bound [NeZero b] (hi : Select.Suitable D b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ∑' n, cleanTerm D b x n ≤ C := by
  obtain ⟨A,hA,ha⟩ := Square.small_mean D
  obtain ⟨B,hB,hb⟩ := Outer.moment_limit D
  obtain ⟨z,hz⟩ := hb (1 : DirichletCharacter ℂ b) hi 0 0
  let E := B*b^105*Outer.bandwidth 0 0 ^ 102
  have hE : 0 ≤ E := by unfold E;positivity
  refine ⟨Real.exp (-(1/4)) * max (A * Real.exp (2*Outer.start))
    (E * Real.exp (-Outer.rate*Outer.start) + ‖z‖),by positivity,fun x => ?_⟩
  rw [positive_total]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  rcases le_total (x-1/2) Outer.start with hx|hx
  · apply le_max_of_le_left
    exact (ha _ _ _).trans (by gcongr)
  apply le_max_of_le_right
  apply (norm_le_norm_sub_add _ z).trans
  refine add_le_add_left ?_ _
  apply (hz _ hx).trans
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonpos_left hx (neg_nonpos.mpr Outer.rate_pos.le))) hE
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Large
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
abbrev FamilyL := (q : ℕ) → DirichletCharacter ℂ q → ℂ
def weightL (q : ℕ) := (q:ℝ)/q.totient
lemma weightL_nn (q : ℕ) : 0 ≤ weightL q := by unfold weightL;positivity
def force (S : Finset ℕ) (P : FamilyL) :=
  ∑ q ∈ S, weightL q * ∑ χ ∈ primitive q, ‖P q χ‖^2
def transformOf (f : ℕ → ℂ) : FamilyL := fun q χ => spectrum q χ f
lemma force_mono {S R : Finset ℕ} (h : S ⊆ R) (P : FamilyL) :
    force S P ≤ force R P :=
  sum_le_sum_of_subset_of_nonneg h fun _ _ _ =>
    mul_nonneg (weightL_nn _) (sum_nonneg fun _ _ => sq_nonneg _)
theorem sharp_weighted (N Y : ℕ) (f : ℕ → ℂ) (hf : ∀ n, N ≤ n → f n = 0) :
    force (Icc 1 Y) (transformOf f) ≤ ((N:ℝ)+Y^2) * ∑ n ∈ range N, ‖f n‖^2 := by
  have hc := Conjectures.Goldbach.SharpMultiplicativeLargeSieve 0 N Y f
  rw [Nat.zero_add,Nat.Ico_zero_eq_range] at hc
  refine le_trans (le_of_eq ?_) hc
  refine sum_congr rfl fun q _ => congrArg (fun x : ℝ => weightL q * x)
    (sum_congr rfl fun χ _ => ?_)
  rw [transformOf,spectrum,tsum_eq_sum (s:=range N)
    (fun n hn => by rw [hf _ (Nat.le_of_not_lt (mt mem_range.mpr hn)),mul_zero])]
  exact congrArg (fun z : ℂ => ‖z‖^2) (sum_congr rfl fun n _ => mul_comm _ _)
theorem local_mass [NeZero b] (hi : Select.Suitable D b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (I : Finset ℕ),
      (∀ n ∈ I, n.Coprime b ∧ |x-Real.log n| ≤ 1) → ∑ n ∈ I, grain D n ≤ C := by
  obtain ⟨A,hA,h⟩ := clean_bound D hi
  let B := mass^2 * Real.exp (-1)
  have hp : 0 < B := mul_pos (pow_pos mass_pos _) (Real.exp_pos _)
  refine ⟨A/B,by positivity,fun x I hI => ?_⟩
  rw [le_div_iff₀ hp,sum_mul]
  refine le_trans ?_ (((clean_sum D b x).sum_le_tsum I (fun n _ => clean_nn D b x n)).trans (h x))
  refine sum_le_sum fun n hn => ?_
  obtain ⟨hc,hx⟩ := hI n hn
  rw [cleanTerm,ite_eq_left hc,roundTerm]
  apply mul_le_mul_of_nonneg_left _ (grain_nn D n)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Real.exp_le_exp]
  nlinarith [sq_le_sq.mpr (hx.trans (le_abs_self _))]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Recombine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {κ : Type*}
lemma weighted_cauchy (J : Finset κ) (r : κ → ℝ) (hr : ∀ i, 0 < r i)
    (P : κ → ℂ) :
    ‖∑ i ∈ J, P i‖^2 ≤ (∑ i ∈ J, r i) * ∑ i ∈ J, ‖P i‖^2 / r i := by
  have hs := sum_mul_sq_le_sq_mul_sq J (fun i => Real.sqrt (r i))
    (fun i => ‖P i‖ / Real.sqrt (r i))
  have he (i : κ) := Real.sq_sqrt (hr i).le
  have hp (i : κ) : Real.sqrt (r i) ≠ 0 := (Real.sqrt_pos.mpr (hr i)).ne'
  simp only [div_pow,he,mul_div_cancel₀ _ (hp _)] at hs
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans hs
lemma force_add (S : Finset ℕ) (J : Finset κ) (r : κ → ℝ) (hr : ∀ i, 0 < r i)
    (P : κ → FamilyL) :
    force S (fun q χ => ∑ i ∈ J, P i q χ) ≤
      (∑ i ∈ J, r i) * ∑ i ∈ J, force S (P i) / r i := by
  unfold force
  simp only [Finset.sum_div]
  rw [sum_comm (s:=J) (t:=S),mul_sum]
  refine sum_le_sum fun q _ => ?_
  rw [show (∑ i ∈ J, weightL q * (∑ χ ∈ primitive q, ‖P i q χ‖^2) / r i) =
      weightL q * ∑ χ ∈ primitive q, ∑ i ∈ J, ‖P i q χ‖^2 / r i by
    rw [sum_comm (s:=primitive q)]
    rw [mul_sum]
    simp only [← Finset.sum_div,mul_div_assoc]]
  rw [mul_left_comm (∑ i ∈ J, r i)]
  apply mul_le_mul_of_nonneg_left _ (weightL_nn q)
  rw [mul_sum]
  exact sum_le_sum fun χ _ => weighted_cauchy J r hr fun i => P i q χ
def weightZ (k : ℤ) := Real.exp (-(1/8) * |(k:ℝ)|)
lemma weightZ_pos (k : ℤ) : 0 < weightZ k := Real.exp_pos _
lemma weightZ_sum : Summable weightZ := by
  have h := summable_geometric_of_lt_one (Real.exp_pos (-(1/8:ℝ))).le
    (Real.exp_lt_one_iff.mpr (by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  simpa only [weightZ,Int.cast_neg,abs_neg,Int.cast_natCast,Nat.abs_cast,
    mul_comm (-(1/8):ℝ),Real.exp_nat_mul] using And.intro h h
lemma force_combine (S : Finset ℕ) (J : Finset ℤ) (P : ℤ → FamilyL)
    (hC : 0 ≤ C) (h : ∀ i ∈ J, force S (P i) ≤ C * weightZ i ^ 2) :
    force S (fun q χ => ∑ i ∈ J, P i q χ) ≤ C * (∑' i, weightZ i)^2 := by
  have hw : 0 ≤ ∑ i ∈ J, weightZ i := sum_nonneg fun i _ => (weightZ_pos i).le
  have hs := weightZ_sum.sum_le_tsum J (fun i _ => (weightZ_pos i).le)
  refine (force_add S J weightZ weightZ_pos P).trans ?_
  apply le_trans (b := (∑ i ∈ J, weightZ i) * (C * ∑ i ∈ J, weightZ i))
  · apply mul_le_mul_of_nonneg_left _ hw
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [div_le_iff₀ (weightZ_pos i),mul_assoc,← sq]
    exact h i hi
  rw [mul_left_comm,← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hs 2) hC
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Block
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
def tick (x : ℝ) (n : ℕ) : ℤ := ⌊Real.log n - x⌋
def costZ (k : ℤ) := Real.exp (max (k:ℝ) 0 + 1)
lemma costZ_one (k : ℤ) : 1 ≤ costZ k :=
  Real.one_le_exp_iff.mpr (by linarith [le_max_right (k:ℝ) 0])
lemma costZ_pos (k : ℤ) : 0 < costZ k := lt_of_lt_of_le zero_lt_one (costZ_one _)
lemma tick_bounds (he : tick x n = k) :
    (k:ℝ) ≤ Real.log n - x ∧ Real.log n - x < (k:ℝ) + 1 := by
  subst k
  exact ⟨Int.floor_le _,Int.lt_floor_add_one _⟩
lemma tick_near (he : tick x n = k) :
    |x + k - Real.log n| ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := tick_bounds he
  rw [abs_le]; constructor <;> linarith
structure Controlled (b : ℕ) (A X x : ℝ) (f : ℕ → ℂ) : Prop where
  nn : 0 ≤ A
  clean : ∀ n, f n ≠ 0 → n.Coprime b
  cap : ∀ n, f n ≠ 0 → Real.log n ≤ X + max (Real.log n - x) 0
  price : ∀ n, f n ≠ 0 → ‖f n‖^2 ≤
    grain D n * (A * weightZ (tick x n)^2 / costZ (tick x n))
def slab (f : ℕ → ℂ) (x : ℝ) (k : ℤ) (n : ℕ) :=
  if tick x n = k then f n else 0
def endIndex (X : ℝ) (k : ℤ) := ⌊Real.exp X * costZ k⌋₊ + 1
variable {D}
lemma support_slab (hf : Controlled D b A X x f) (k : ℤ) (n : ℕ)
    (hn : endIndex X k ≤ n) : slab f x k n = 0 := by
  by_contra he
  obtain ⟨ht,hn'⟩ : tick x n = k ∧ f n ≠ 0 := by
    simpa [slab] using he
  have hc := hf.cap n hn'
  have hh : Real.log n ≤ X + (max (k:ℝ) 0 + 1) := by
    apply hc.trans
    exact add_le_add_right (max_le (by linarith [(tick_bounds ht).2,le_max_left (k:ℝ) 0])
      (by linarith [le_max_right (k:ℝ) 0])) _
  have hp : (0:ℝ) < n := by
    have : 0 < n := lt_of_lt_of_le (Nat.succ_pos _) hn
    positivity
  have hu := Real.exp_le_exp.mpr hh
  rw [Real.exp_log hp,Real.exp_add] at hu
  exact (Nat.not_succ_le_self _ (hn.trans (Nat.le_floor hu)))
lemma length_slab (X : ℝ) (k : ℤ) (Y : ℕ) :
    (endIndex X k:ℝ)+Y^2 ≤ (1+Real.exp X+Y^2) * costZ k := by
  have hc := costZ_one k
  have hp := costZ_pos k
  have hl := Nat.floor_le (mul_nonneg (Real.exp_pos X).le hp.le)
  rw [endIndex,Nat.cast_add,Nat.cast_one]
  nlinarith [le_mul_of_one_le_right (sq_nonneg (Y:ℝ)) hc]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Price
section
namespace GLPrime.BaseBlockEnergyPrice
alias tsum_subtypeBase := tsum_subtype
end GLPrime.BaseBlockEnergyPrice
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
def CompactMass (b : ℕ) (C : ℝ) : Prop :=
  ∀ (x : ℝ) (I : Finset ℕ), (∀ n ∈ I, n.Coprime b ∧ |x-Real.log n| ≤ 1) →
    ∑ n ∈ I, grain D n ≤ C
variable {D}
lemma slab_energy (hf : Controlled D b A X x f) (hc : CompactMass D b C) (k : ℤ) (N : ℕ) :
    ∑ n ∈ range N, ‖slab f x k n‖^2 ≤ C * (A * weightZ k^2 / costZ k) := by
  let I := (range N).filter (fun n => tick x n = k ∧ f n ≠ 0)
  have he (n : ℕ) (hn : n ∈ I) : tick x n = k ∧ f n ≠ 0 := (mem_filter.mp hn).2
  have ha := hf.nn
  have hd := costZ_pos k
  have hsub : I ⊆ range N := filter_subset _ _
  rw [← sum_subset hsub (fun n hn hne => show ‖slab f x k n‖^2 = 0 by
    by_cases ht : tick x n = k
    · have hh : f n = 0 := by
        by_contra h
        exact hne (mem_filter.mpr ⟨hn,ht,h⟩)
      simp [slab,hh]
    simp [slab,ht])]
  have hi : ∑ n ∈ I, grain D n ≤ C :=
    hc (x+k) I fun n hn => ⟨hf.clean n (he n hn).2,tick_near (he n hn).1⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hi (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun n hn => ?_
  obtain ⟨ht,hu⟩ := he n hn
  rw [slab,ite_eq_left ht,← ht]
  exact hf.price n hu
lemma block_price (hf : Controlled D b A X x f) (hc : CompactMass D b C)
    (k : ℤ) (Y : ℕ) :
    force (Icc 1 Y) (transformOf (slab f x k)) ≤
      (C*A*(1+Real.exp X+(Y:ℝ)^2)) * weightZ k ^ 2 := by
  have ha := hf.nn
  have hd := costZ_pos k
  apply (sharp_weighted _ _ _ (support_slab hf k)).trans
  apply (mul_le_mul (length_slab X k Y) (slab_energy hf hc k _)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans
  exact le_of_eq (by field_simp)
lemma open_slabs (hf : Summable f) (x : ℝ) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    HasSum (fun k : ℤ => transformOf (slab f x k) q χ) (transformOf f q χ) := by
  refine ((marked_sum χ hf).hasSum.tsum_fiberwise (tick x)).congr_fun fun k => ?_
  rw [transformOf,spectrum,GLPrime.BaseBlockEnergyPrice.tsum_subtypeBase _ (fun n : ℕ => χ n * f n)]
  refine tsum_congr fun n => ?_
  simp [slab,Set.indicator,mul_ite]
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.All
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
def Effective (b : ℕ) (K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ {A X x : ℝ} {f : ℕ → ℂ}, Summable f → Controlled D b A X x f →
    ∀ Y : ℕ, force (Icc 1 Y) (transformOf f) ≤ K*A*(1+Real.exp X+(Y:ℝ)^2)
theorem effective [NeZero b] (hi : Select.Suitable D b) :
    ∃ K : ℝ, Effective D b K := by
  obtain ⟨C,hC,hc⟩ := local_mass D hi
  refine ⟨C*(∑' i, weightZ i)^2,by positivity,?_⟩
  intro A X x f hf ha Y
  have hs (q : ℕ) (χ : DirichletCharacter ℂ q) := open_slabs hf x q χ
  have ht : Tendsto (fun J : Finset ℤ =>
      force (Icc 1 Y) (fun q χ => ∑ i ∈ J, transformOf (slab f x i) q χ))
      atTop (𝓝 (force (Icc 1 Y) (transformOf f))) :=
    tendsto_finsetSum _ (fun q _ => (tendsto_finsetSum (primitive q)
      (fun χ _ => (hs q χ).norm.pow 2)).const_mul (weightL q))
  refine le_of_tendsto ht (.of_forall fun J => ?_)
  have hA := ha.nn
  apply (force_combine _ J (fun i => transformOf (slab f x i)) (by positivity)
    (fun i _ => block_price ha hc i Y)).trans
  exact le_of_eq (by ring)
lemma Effective.real {D : Datum} (he : Effective D b K) (hf : Summable f)
    (ha : Controlled D b A X x f) (hV : 0 ≤ V)
    (hS : ∀ q ∈ S, 0 < q ∧ (q:ℝ) ≤ V) :
    force S (transformOf f) ≤ K*A*(1+Real.exp X+V^2) := by
  refine (force_mono (R:=Icc 1 ⌊V⌋₊)
    (fun q hq => mem_Icc.mpr ⟨(hS q hq).1,Nat.le_floor (hS q hq).2⟩) _).trans ?_
  refine (he.2 hf ha _).trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (pow_le_pow_left₀ (by positivity) (Nat.floor_le hV) 2) _) (mul_nonneg he.1 ha.nn)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Expense
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
lemma one_price {W : ℝ → ℂ} (h : Decays W) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x d : ℝ, ∀ n : ℕ, d ≤ |x-Real.log n| →
      ‖W (x-Real.log n)‖^2 ≤ B * Real.exp (-(1/4)*d) * weightZ (tick x n)^2 /
        costZ (tick x n) := by
  obtain ⟨A,hA,h⟩ := h.estimate
  refine ⟨A^2 * Real.exp 2,by positivity,fun x d n hd => ?_⟩
  let k := tick x n
  obtain ⟨h₁,h₂⟩ := tick_bounds (x:=x) (n:=n) (k:=k) rfl
  have haux (t : ℝ) (ht : ‖W (x-Real.log n)‖ ≤ A * Real.exp t)
      (he : 2*t ≤ 2 + (-(1/4)*d) + 2 * (-(1/8)*|(k:ℝ)|) - (max (k:ℝ) 0 + 1)) :
      ‖W (x-Real.log n)‖^2 ≤ A^2 * Real.exp 2 * Real.exp (-(1/4)*d) *
        weightZ k^2 / costZ k := by
    apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
    rw [weightZ,costZ,mul_pow,← Real.exp_nat_mul,← Real.exp_nat_mul,
      mul_assoc (A^2) (Real.exp 2),← Real.exp_add,mul_assoc (A^2),
      ← Real.exp_add,mul_div_assoc,← Real.exp_sub]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by simpa using he)) (sq_nonneg _)
  rcases le_total (Real.log n) x with hx|hx
  · rw [abs_of_nonneg (sub_nonneg.mpr hx)] at hd
    have hk : (k:ℝ) ≤ 0 := by linarith
    apply haux _ (h _).2
    rw [abs_of_nonpos hk,max_eq_right hk]
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr hx)] at hd
  apply haux _ (h _).1
  rcases le_total (k:ℝ) 0 with hk|hk
  · rw [abs_of_nonpos hk,max_eq_right hk]
    linarith
  rw [abs_of_nonneg hk,max_eq_left hk]
  linarith
lemma Decays.price {W : ℝ → ℂ} (h : Decays W) (a : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x d : ℝ, ∀ n : ℕ, d ≤ |x-Real.log n| →
      ‖W (x+a-Real.log n)‖^2 ≤ B * Real.exp (-(1/4)*d) * weightZ (tick x n)^2 /
        costZ (tick x n) := by
  obtain ⟨B,hB,hb⟩ := one_price (h.shift a)
  refine ⟨B,hB,fun x d n hd => ?_⟩
  rw [add_sub_right_comm]
  exact hb x d n hd
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Locate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
structure Located (E : Set ℕ) (x X d : ℝ) : Prop where
  position : ∀ n ∈ E, Real.log n ≤ X + max (Real.log n - x) 0
  gap : ∀ n ∈ E, d ≤ |x - Real.log n|
lemma Located.center (E : Set ℕ) (hx : x ≤ X) : Located E x X 0 := by
  refine ⟨fun n _ => ?_,fun _ _ => abs_nonneg _⟩
  linarith [le_max_left (Real.log n - x) 0]
def selected (p : ℕ) (F : (Bool → ℝ → ℂ)) (s : Bool) (E : Set ℕ) (x : ℝ) (n : ℕ) :=
  if n ∈ E then free D p F s x n else 0
lemma selected_sum (hv : Valid D F) (p : ℕ) (s : Bool) (E : Set ℕ) (x : ℝ) :
    Summable (selected D p F s E x) := by
  refine Summable.of_norm_bounded (free_sum D hv p s x).norm fun n => ?_
  rw [selected]
  split
  · exact le_rfl
  rw [norm_zero]; exact norm_nonneg _
def guarded (b p : ℕ) (F : (Bool → ℝ → ℂ)) (s : Bool) (E : Set ℕ) (x : ℝ) (n : ℕ) :=
  if n.Coprime b then selected D p F s E x n else 0
lemma guarded_sum (hv : Valid D F) (b p : ℕ) (s : Bool) (E : Set ℕ) (x : ℝ) :
    Summable (guarded D b p F s E x) := by
  refine Summable.of_norm_bounded (selected_sum D hv p s E x).norm fun n => ?_
  rw [guarded]
  split
  · exact le_rfl
  rw [norm_zero]; exact norm_nonneg _
lemma guarded_at (h : b ∣ q) (p : ℕ) (F : (Bool → ℝ → ℂ)) (s : Bool) (E : Set ℕ)
    (x : ℝ) (χ : DirichletCharacter ℂ q) :
    spectrum q χ (guarded D b p F s E x) = spectrum q χ (selected D p F s E x) := by
  unfold spectrum
  refine tsum_congr fun n => ?_
  rw [guarded]
  split
  · rfl
  next hn =>
    have he : χ n = 0 := MulChar.map_nonunit _ (fun hu => hn
      (((ZMod.isUnit_iff_coprime _ _).mp hu).of_dvd_right h))
    rw [he,zero_mul,zero_mul]
lemma guarded_control (b p : ℕ) (s : Bool) (hd : Decays (F s)) (a : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {E : Set ℕ} {x X d : ℝ}, Located E x X d →
      Controlled D b (B*Real.exp (-(1/4)*d)) X x (guarded D b p F s E (x+a)) := by
  obtain ⟨B,hB,h⟩ := hd.price a
  refine ⟨B,hB,?_⟩
  intro E x X d he
  constructor
  · positivity
  · intro n hn
    by_contra hc
    exact hn (by simp [guarded,hc])
  · intro n hn
    apply he.position
    by_contra hc
    exact hn (by simp [guarded,selected,hc])
  intro n hn
  have ht : n.Coprime b ∧ n ∈ E ∧ n.Coprime p := by
    by_cases hc : n.Coprime b
    · by_cases hm : n ∈ E
      · exact ⟨hc,hm,by
          by_contra h'
          exact hn (by simp [guarded,selected,free,h'])⟩
      exact (hn (by simp [guarded,selected,hm])).elim
    exact (hn (by simp [guarded,hc])).elim
  rw [guarded,ite_eq_left ht.1,selected,ite_eq_left ht.2.1,free,ite_eq_left ht.2.2,
    sound,← mul_assoc,norm_mul,mul_pow,grain]
  exact mul_le_mul_of_nonneg_left (h _ _ _ (he.gap n ht.2.1)) (sq_nonneg _)
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Stable
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
abbrev Ensemble := Set ℕ → ℝ → FamilyL
def priceAt (X V d : ℝ) := Real.exp (-(1/4)*d) * (1+Real.exp X+V^2)
def Levels (b : ℕ) (V : ℝ) (S : Finset ℕ) :=
  ∀ q ∈ S, 0 < q ∧ (q:ℝ) ≤ V ∧ b ∣ q
def Budget (b : ℕ) (P : Ensemble) (A : ℝ) : Prop :=
  0 ≤ A ∧ ∀ {E x X d V S}, Located E x X d → 0 ≤ V → Levels b V S →
    force S (P E x) ≤ A * priceAt X V d
def BoundedBy (b : ℕ) (P : Ensemble) : Prop := ∃ A : ℝ, Budget b P A
lemma force_le {P R : FamilyL}
    (h : ∀ q ∈ S, ∀ χ ∈ primitive q, ‖P q χ‖^2 ≤ A * ‖R q χ‖^2) :
    force S P ≤ A * force S R := by
  rw [force,force,mul_sum]
  refine sum_le_sum fun q hq => ?_
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (weightL_nn q)
  rw [mul_sum]
  exact sum_le_sum (h q hq)
lemma force_pair {P U V : FamilyL}
    (h : ∀ q ∈ S, ∀ χ ∈ primitive q, ‖P q χ‖^2 ≤ ‖U q χ‖^2 + ‖V q χ‖^2) :
    force S P ≤ force S U + force S V := by
  rw [force,force,force,← sum_add_distrib]
  refine sum_le_sum fun q hq => ?_
  rw [← mul_add,← sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (h q hq)) (weightL_nn q)
lemma bounded_weight {P : Ensemble} (h : BoundedBy b P)
    (L : FamilyL) (hl : ∀ q χ, ‖L q χ‖ ≤ A) :
    BoundedBy b (fun E x q χ => L q χ * P E x q χ) := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨A^2*C,by positivity,?_⟩
  intro E x X d V S he hv hs
  rw [mul_assoc]
  refine le_trans (force_le ?_) (mul_le_mul_of_nonneg_left (h he hv hs) (sq_nonneg A))
  intro q _ χ _
  rw [norm_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hl _ _) 2) (sq_nonneg _)
lemma bounded_sum {κ : Type*} (I : Finset κ) (P : κ → Ensemble)
    (h : ∀ i, BoundedBy b (P i)) :
    BoundedBy b (fun E x q χ => ∑ i ∈ I, P i E x q χ) := by
  unfold BoundedBy at h
  choose C hC using h
  have ha (i : κ) := (hC i).1
  refine ⟨(∑ _i ∈ I, (1:ℝ))*(∑ i ∈ I, C i),
    mul_nonneg (by positivity) (sum_nonneg fun i _ => ha i),?_⟩
  intro E x X d V S he hv hs
  refine (force_add S I (fun _ => 1) (fun _ => zero_lt_one) (fun i => P i E x)).trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [sum_mul]
  simp only [div_one]
  exact sum_le_sum fun i _ => (hC i).2 he hv hs
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

-- BlockEnergy.Beams
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.DiagonalMean
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory GLPrime.Smooth GLPrime.Smooth.Smoothed
open Band (Mask bellReal pairHeight)
open Select (mu base)
variable {r h v l l' b c i j d w u₀ s : ℕ} {x y t u X Y R Q T K A B C ε : ℝ}
  {m₀ : Datum} {ψ : DirichletCharacter ℂ b} {f g : ℕ → ℂ}
open Band (tail)
variable {a z s₀ v₀ y₀ : ℝ}
open Quartic.Lattice (Packet)
variable {χ : DirichletCharacter ℂ q}
open Quartic.Lattice (spread)
variable (D : Datum) (hp : 0 < p)
variable (ψ : DirichletCharacter ℂ b)
open Adjoint (parity params conductor)
variable {F G : Bool → ℝ → ℂ}
open scoped FourierTransform
open GLPrime.Smooth.Edge
variable {H L Y V : ℝ} {G' : Bool → ℝ → ℂ}
variable {I J : Finset ℕ}
variable {U : ℝ} {ζ : DirichletCharacter ℂ q}
variable {k : ℤ} {S : Finset ℕ}
variable {E : Set ℕ} {d : ℝ}
def segmentBeam (p : ℕ) (F : (Bool → ℝ → ℂ)) (a : ℝ) : Ensemble :=
  fun E x q χ => spectrum q χ (selected D p F (parity χ) E (x+a))
def segmentFilter (p : ℕ) (F : (Bool → ℝ → ℂ)) (a : ℝ) : Ensemble :=
  fun E x q χ => ∑ i ∈ range 4, conj (coeffAt D p χ i) *
    segmentBeam D p F (a+i*Real.log p) E x q χ
def safeBeam (b p : ℕ) (F : (Bool → ℝ → ℂ)) (s : Bool) (a : ℝ) : Ensemble :=
  fun E x => transformOf (guarded D b p F s E (x+a))
lemma safe_bound (he : Effective D b K) (hv : Valid D F)
    (p : ℕ) (s : Bool) (hd : Decays (F s)) (a : ℝ) :
    BoundedBy b (safeBeam D b p F s a) := by
  obtain ⟨B,hB,h⟩ := guarded_control D b p s hd a
  refine ⟨K*B,mul_nonneg he.1 hB,?_⟩
  intro E x X d V S hl hV hs
  refine (he.real (guarded_sum D hv b p s E _) (h hl) hV
    (S:=S) (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩)).trans_eq ?_
  rw [priceAt];ring
theorem beam_bound (he : Effective D b K) (hv : Valid D F) (hd : ∀ s, Decays (F s))
    (p : ℕ) (a : ℝ) :
    BoundedBy b (segmentBeam D p F a) := by
  obtain ⟨C,hC,hc⟩ := safe_bound D he hv p true (hd _) a
  obtain ⟨B,hB,hb⟩ := safe_bound D he hv p false (hd _) a
  refine ⟨C+B,add_nonneg hC hB,?_⟩
  intro E x X d V S hl hV hs
  rw [add_mul]
  refine le_trans (force_pair ?_) (add_le_add (hc hl hV hs) (hb hl hV hs))
  intro q hq χ _
  rw [segmentBeam,safeBeam,safeBeam,transformOf,transformOf,
    guarded_at D (hs q hq).2.2,guarded_at D (hs q hq).2.2]
  cases parity χ <;> simp
lemma coeffAt_price (p i : ℕ) (q : ℕ) (χ : DirichletCharacter ℂ q) :
    ‖conj (coeffAt D p χ i)‖ ≤ ‖localBack D p i‖ * ‖raw p‖^i := by
  rw [norm_conj,coeffAt,norm_mul,norm_mul,norm_pow,norm_pow]
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) (χ.norm_le_one _)))
    (norm_nonneg _)
theorem filter_bound [NeZero b] (hi : Select.Suitable D b)
    (hv : Valid D F) (hd : ∀ s, Decays (F s)) (p : ℕ) (a : ℝ) :
    BoundedBy b (segmentFilter D p F a) := by
  obtain ⟨K,he⟩ := effective D hi
  exact bounded_sum (range 4)
    (fun i E x q χ => conj (coeffAt D p χ i) * segmentBeam D p F (a+i*Real.log p) E x q χ)
    (fun i => bounded_weight (beam_bound D he hv hd p _) _ (coeffAt_price D p i))
end GLPrime.Eisen.Quartic.DiagonalMean
end
end

end Ogp01AnglesTypicalProof
