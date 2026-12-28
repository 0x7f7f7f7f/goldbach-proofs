import Conjectures.Goldbach.Ogp01AnglesTypical.Book031Quartic
import Conjectures.Goldbach.Ogp01AnglesTypical.Book033Rise
import Conjectures.Goldbach.Ogp01AnglesTypical.Book056Critical
import Conjectures.Goldbach.Ogp01AnglesTypical.Book057Paired
import Conjectures.Goldbach.Ogp01AnglesTypical.Book058Frequency
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Paired.Flip
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Residual (Exact smooth_ne smooth_unit)
variable {i : PartLevel} {x t u : ℝ} {b c : ℕ}
theorem admissible_member (hi : Exact g i) (hj : j ∈ (g/i.val).divisors) :
    j ∈ g.divisors ∧ j.Coprime base :=
  ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hj).trans (Nat.div_dvd_of_dvd hi.1),
    by intro hz; simp [hz] at hj⟩,
    (prime_to j).mp (hi.2.of_dvd_left (Nat.dvd_of_mem_divisors hj))⟩
lemma lifting (hi : Exact g i) (hj : j ∈ g.divisors) (hc : j.Coprime base) :
    j ∈ (g/i.val).divisors :=
  Nat.mem_divisors.mpr ⟨(hi.coprime_divisor ((prime_to j).mpr hc)).mp
    (Nat.dvd_of_mem_divisors hj),(Nat.pos_of_dvd_of_pos (Nat.div_dvd_of_dvd hi.1)
    (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hj).2)).ne'⟩
lemma flipped_level (hi : Exact g i) (hj : j ∈ (g/i.val).divisors) (t : ℝ) (b c d : ℕ) :
    levelArg (t-Real.log i.val) c b d (g/i.val/j) =
      levelArg t c b d (g/j) := by
  have he : g/j = i.val*(g/i.val/j) := by
    conv_lhs => lhs; rw [← Nat.mul_div_cancel' hi.1]
    exact Nat.mul_div_assoc _ (Nat.dvd_of_mem_divisors hj)
  unfold levelArg
  rw [he,Nat.cast_mul,Real.log_mul (Nat.cast_ne_zero.mpr (smooth_ne i))
    (Nat.cast_ne_zero.mpr (quotient_ne hj))]
  ring
lemma flipped_cell (hi : Exact (gap neg m n) i)
    (hj : j ∈ (gap neg m n/i.val).divisors) (hm : m ≠ 0) (hn : n ≠ 0)
    (W : Joint) (x u : ℝ) (b c d : ℕ) :
    cellAt (complementary neg W) x (x-u-Real.log i.val) c b d (gap neg m n/i.val/j) m n =
      cellAt W x u b c d j m n := by
  rw [← complementary_cell neg W hm hn (admissible_member hi hj).1,cellAt,cellAt,
    flipped_level hi hj]
def weightedEntry (neg : Bool) (W : Joint) (x u : ℝ) (p : Point) :=
  if valid (Weyl.key p) then entry neg W x u p else 0
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Exchange
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Residual (Exact smooth_ne smooth_unit)
variable {i : PartLevel} {x t u : ℝ} {b c : ℕ}
def badgeAt (i : PartLevel) : ℂ := value i.val level
def chosen (neg : Bool) (i : PartLevel) (p : Point) : Prop :=
  Exact (gap neg (tail p).1 (tail p).2) i
theorem cost_badge (i : PartLevel) : ‖badgeAt i‖ ≤ ((units level).card:ℝ) := by
  have hu := ram_bound true (q:=level) i.val 0
  rw [value_ram _ _ _ (NeZero.ne _),show gap true i.val 0 = i.val by simp [gap]] at hu
  exact hu
lemma on_divisors (hi : Exact (gap neg m n) i)
    (hj : j ∈ (gap neg m n/i.val).divisors) (x u : ℝ) (b c d : ℕ) :
    piece neg W x u i (b,c,d,j,m,n) =
      badgeAt i * weightedEntry neg (complementary neg W) x (x-u-Real.log i.val)
        (c,b,d,gap neg m n/i.val/j,m,n) := by
  let k := gap neg m n/i.val/j
  obtain ⟨ha,hb⟩ := admissible_member hi hj
  obtain ⟨hc,hd⟩ := admissible_member hi (complement_mem hj)
  have hu : valid (Weyl.key (b,c,d,j,m,n)) ↔ valid (Weyl.key (c,b,d,k,m,n)) := by
    dsimp [k]
    simp only [valid,Weyl.key,Nat.coprime_mul_iff_left]
    tauto
  simp only [piece,tail,ite_eq_left hi,bundle,mark,weightedEntry,off,ite_eq_left ha,Weyl.entry,
    ite_eq_left (show gap neg m n/i.val/j ≠ 0 ∧ gap neg m n/i.val/j ∣ gap neg m n from
      ⟨(Nat.pos_of_mem_divisors hc).ne',Nat.dvd_of_mem_divisors hc⟩)]
  by_cases hv : valid (Weyl.key (b,c,d,j,m,n))
  · rw [ite_eq_left hv,ite_eq_left (hu.mp hv),badge,badgeAt,
      value_ram _ _ _ (NeZero.ne _),ram_supported _ hi,amp_comm c b]
    by_cases hz : m=0 ∨ n=0
    · simp [amp_zero hz]
    rw [flipped_cell hi hj (not_or.mp hz).1 (not_or.mp hz).2]
  rw [ite_eq_right hv,ite_eq_right (mt hu.mpr hv),zero_mul,mul_zero]
lemma off_divisors (hi : Exact (gap neg m n) i)
    (hj : j ∉ (gap neg m n/i.val).divisors) (W : Joint) (x u : ℝ) (b c d : ℕ) :
    piece neg W x u i (b,c,d,j,m,n) = 0 ∧
      weightedEntry neg (complementary neg W) x (x-u-Real.log i.val) (b,c,d,j,m,n) = 0 := by
  by_cases hv : valid (Weyl.key (b,c,d,j,m,n))
  · have hc : j.Coprime base := hv.2.of_dvd_left
      ((dvd_mul_left j d).trans (dvd_mul_left _ b))
    have hn : j ∉ (gap neg m n).divisors := fun h => hj (lifting hi h hc)
    simp only [piece,bundle,weightedEntry,ite_eq_left hv,entry_split,complement_no_diag,
      off,ite_eq_right hn,mul_zero,ite_self,zero_add,and_self]
  simp [piece,bundle,mark,weightedEntry,hv]
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Other
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Residual (Exact smooth_ne smooth_unit)
variable {i : PartLevel} {x t u : ℝ} {b c : ℕ}
open Quartic.Select (mu sum_shared)
theorem other_way (neg : Bool) (W : Joint) (x u : ℝ) (i : PartLevel) (p : Point) :
    piece neg W x u i (exchangeAt neg i p) = badgeAt i *
      (if chosen neg i p then
        weightedEntry neg (complementary neg W) x (x-u-Real.log i.val) p else 0) := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  rw [show exchangeAt neg i (b,c,d,j,m,n) = flip neg i (b,c,d,j,m,n) from rfl]
  simp only [flip]
  by_cases hi : Exact (gap neg m n) i
  · rw [ite_eq_left (show chosen neg i (b,c,d,j,m,n) from hi)]
    by_cases hj : j ∈ (gap neg m n/i.val).divisors
    · rw [ite_eq_left hj,on_divisors hi (complement_mem hj),complement_twice hj]
    have h := off_divisors hi hj W x u b c d
    rw [ite_eq_right hj,h.1,h.2,mul_zero]
  split <;> simp [chosen,piece,hi,tail]
theorem exact_sum (i : PartLevel) (g : ℕ) :
    (if Exact g i then (1:ℂ) else 0) =
      ∑ e ∈ level.divisors, mu e * (if i.val * e ∣ g then (1:ℂ) else 0) := by
  by_cases hg : i.val ∣ g
  · simp only [Exact,hg,true_and,← Nat.dvd_div_iff_mul_dvd hg,show (g/i.val).Coprime level ↔ level.Coprime (g/i.val) from Nat.coprime_comm]
    rw [← sum_shared (NeZero.pos level)]
    exact sum_congr rfl fun e _ => by split <;> simp
  have h (e : ℕ) : ¬ i.val*e ∣ g := fun he => hg ((dvd_mul_right _ _).trans he)
  simp [Exact,hg,h]
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Color
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Residual (Exact smooth_ne smooth_unit)
variable {i : PartLevel} {x t u : ℝ} {b c : ℕ}
def color (χ : DirichletCharacter ℂ q) (p : Indices) := conj (χ p.1) * χ p.2
def sign (neg : Bool) (χ : DirichletCharacter ℂ q) := if neg then χ (-1) else 1
lemma sign_norm [NeZero q] (neg : Bool) (χ : DirichletCharacter ℂ q) :
    ‖sign neg χ‖ ≤ 1 := by
  unfold sign
  split
  · exact χ.norm_le_one _
  exact (norm_one).le
theorem color_sum [NeZero q] (neg : Bool) (hm : m.Coprime q) (n : ℕ) :
    ((q.totient:ℂ)⁻¹ * ∑ χ : DirichletCharacter ℂ q, sign neg χ * color χ (m,n)) =
      if q ∣ gap neg m n then (1:ℂ) else 0 := by
  let s : ZMod q := if neg then -1 else 1
  have he (χ : DirichletCharacter ℂ q) :
      sign neg χ * color χ (m,n) = conj (χ m)*χ ((s*n).val) := by
    rw [ZMod.natCast_zmod_val,map_mul]
    cases neg <;> simp [sign,color,s] <;> ring
  have hi : m ≡ (s*n).val [MOD q] ↔ q ∣ gap neg m n := by
    rw [← ZMod.natCast_eq_natCast_iff,ZMod.natCast_zmod_val,← divides]
    cases neg
    · simp [s,congruent,ZMod.natCast_eq_natCast_iff]
    simp [s,congruent,← ZMod.natCast_eq_zero_iff,eq_neg_iff_add_eq_zero]
  simp only [he,Quartic.orthogonal,hi]
  have hu : (q.totient:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  by_cases hg : q ∣ gap neg m n <;> simp [hg,hm,hu]
def tagged (neg : Bool) (W : Joint) (x t : ℝ) (χ : DirichletCharacter ℂ q) (p : Point) :=
  color χ (tail p) * weightedEntry neg W x t p
def trace (neg : Bool) (W : Joint) (x t : ℝ) (χ : DirichletCharacter ℂ q) :=
  ∑' p, tagged neg W x t χ p
theorem tagged_sum [NeZero q] (hw : Valid neg W) (x t : ℝ) (χ : DirichletCharacter ℂ q) :
    Summable (tagged neg W x t χ) := by
  refine (hw x t).norm.of_norm_bounded fun p => ?_
  rw [tagged,norm_mul,color,norm_mul,norm_conj]
  refine (mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀
    (χ.norm_le_one _) (norm_nonneg _) (χ.norm_le_one _))).trans ?_
  unfold weightedEntry
  split <;> simp
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Characters
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Residual (Exact smooth_ne smooth_unit)
variable {i : PartLevel} {x t u : ℝ} {b c : ℕ}
open Quartic.Select (mu)
abbrev Divisor := ↥(level.divisors)
def modulus (i : PartLevel) (e : Divisor) := i.val*e.val
instance (i : PartLevel) (e : Divisor) : NeZero (modulus i e) :=
  ⟨mul_ne_zero (smooth_ne i) (Nat.pos_of_mem_divisors e.2).ne'⟩
theorem modulus_cop (i : PartLevel) (e : Divisor) (hm : m.Coprime base) :
    m.Coprime (modulus i e) := by
  have h := (prime_to m).mpr hm
  exact (smooth_unit i h).mul_right (h.of_dvd_right (Nat.dvd_of_mem_divisors e.2))
def signedMean (neg : Bool) (q : ℕ) [NeZero q] (f : DirichletCharacter ℂ q → ℂ) :=
  (q.totient:ℂ)⁻¹ * ∑ χ, sign neg χ * f χ
def combine (neg : Bool) (i : PartLevel)
    (f : ∀ e : Divisor, DirichletCharacter ℂ (modulus i e) → ℂ) :=
  badgeAt i * ∑ e : Divisor, mu e.val * signedMean neg (modulus i e) (f e)
theorem combine_entry (neg : Bool) (W : Joint) (x t : ℝ) (i : PartLevel) (p : Point) :
    combine neg i (fun _ χ => tagged neg W x t χ p) =
      badgeAt i * (if chosen neg i p then weightedEntry neg W x t p else 0) := by
  obtain ⟨b,c,d,j,m,n⟩ := p
  by_cases hm : m.Coprime base
  · have he (e : Divisor) :
        signedMean neg (modulus i e) (fun χ => tagged neg W x t χ (b,c,d,j,m,n)) =
          (if i.val*e.val ∣ gap neg m n then (1:ℂ) else 0) *
            weightedEntry neg W x t (b,c,d,j,m,n) := by
      simp only [tagged,tail,signedMean,← mul_assoc,← sum_mul]
      rw [color_sum neg (modulus_cop i e hm)]
      rfl
    simp only [combine,he,← mul_assoc,← sum_mul,chosen,tail]
    have hh := exact_sum i (gap neg m n)
    rw [← sum_attach] at hh
    change _ = ∑ e : Divisor, mu e.val * (if i.val*e.val ∣ gap neg m n then (1:ℂ) else 0) at hh
    rw [← hh]
    by_cases hg : Exact (gap neg m n) i <;> simp [hg]
  have ha : active d m = 0 := ite_eq_right (fun h => hm (h.of_dvd_left (dvd_mul_left _ _)))
  have hz : weightedEntry neg W x t (b,c,d,j,m,n) = 0 := by
    simp [weightedEntry,Weyl.entry,amp,Weyl.coeff,ha]
  simp [combine,signedMean,tagged,hz]
theorem combine_sum (hw : Valid neg W) (x t : ℝ) (i : PartLevel) :
    HasSum (fun p => combine neg i (fun _ χ => tagged neg W x t χ p))
      (combine neg i (fun _ χ => trace neg W x t χ)) := by
  unfold combine signedMean
  exact (hasSum_sum fun e _ => ((hasSum_sum fun χ _ =>
    (tagged_sum hw x t χ).hasSum.mul_left (sign neg χ)).mul_left
      (((modulus i e).totient:ℂ)⁻¹)).mul_left (mu e.val)).mul_left (badgeAt i)
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.AverageCost
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Residual (Exact smooth_ne smooth_unit)
variable {i : PartLevel} {x t u : ℝ} {b c : ℕ}
open Quartic.Select (mu)
open GapAnalysis
variable {z w y D ε C : ℝ}
theorem signed_bound [NeZero q] {f : DirichletCharacter ℂ q → ℂ} (neg : Bool)
    (hf : ∀ χ, ‖f χ‖ ≤ C) : ‖signedMean neg q f‖ ≤ C := by
  have hn : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [signedMean,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀
    (Nat.cast_pos.mpr (Nat.totient_pos.mpr (NeZero.pos q)))]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C ?_).trans_eq
    (by rw [card_univ,hn,nsmul_eq_mul]))
  intro ψ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (sign_norm neg ψ)).trans (hf ψ)
def fee : ℝ := (units level).card * (Fintype.card Divisor:ℝ)
theorem fee_nn : 0 ≤ fee := by unfold fee; positivity
theorem combine_bound {f : ∀ e : Divisor, DirichletCharacter ℂ (modulus i e) → ℂ}
    (neg : Bool) (hf : ∀ e χ, ‖f e χ‖ ≤ C) :
    ‖combine neg i f‖ ≤ fee * C := by
  rw [combine,fee,mul_assoc,norm_mul]
  apply mul_le_mul (cost_badge _) _ (norm_nonneg _) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ C ?_).trans_eq
    (by rw [card_univ,nsmul_eq_mul]))
  intro e _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Quartic.Select.mu_small _)).trans
    (signed_bound neg (hf e))
theorem combine_sub (neg : Bool) (i : PartLevel)
    (f g : ∀ e : Divisor, DirichletCharacter ℂ (modulus i e) → ℂ) (u : ℂ) :
    combine neg i f - u * combine neg i g =
    combine neg i (fun e χ => f e χ - u*g e χ) := by
  unfold combine signedMean
  rw [mul_left_comm u,← mul_sub,mul_sum,← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun e _ => ?_)
  rw [mul_left_comm u,← mul_sub,mul_left_comm u,← mul_sub,mul_sum,← sum_sub_distrib]
  exact congrArg _ (congrArg _ (sum_congr rfl fun χ _ => by ring))
end GLPrime.Eisen.Higher.Paired
end
end

-- Paired.Aggregate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Paired
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex
open Voronoi hiding layer
open Weyl
open GLPrime.Smooth GLPrime.Smooth.Smoothed
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {K B v h r' a' d' e' F₀ b' c' g l : ℕ} {neg : Bool} {W : Joint} {F : Face}
open Residual (Exact smooth_ne smooth_unit)
variable {i : PartLevel} {x t u : ℝ} {b c : ℕ}
open Quartic.Select (mu)
open GapAnalysis
variable {z w y D ε C : ℝ}
def marked (neg : Bool) (W : Joint) (z : ℝ) (i : PartLevel) {q : ℕ}
    (χ : DirichletCharacter ℂ q) (t : ℝ) :=
  trace neg (complementary neg W) (3*t-z) (t+Real.log level-Real.log i.val) χ
def composite (neg : Bool) (W : Joint) (z t : ℝ) (i : PartLevel) :=
  combine neg i (fun _ χ => marked neg W z i χ t)
lemma complementary_valid (hw : Valid neg W) : Valid neg (complementary neg W) := by
  intro x t
  have h := complement_sum (hw x (x-t))
  rwa [sub_sub_cancel] at h
theorem aggregate (hw : Valid neg W) (z t : ℝ) :
    HasSum (composite neg W z t) (center (remainder neg W) z t) := by
  refine (pieces hw (3*t-z) (2*t-z)).congr_fun fun i => ?_
  rw [← (exchangeAt neg i).tsum_eq]
  unfold composite marked
  rw [← (combine_sum (complementary_valid hw) (3*t-z) (t+Real.log level-Real.log i.val) i).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [combine_entry,other_way,show 3*t-z-(2*t-z-Real.log level)=t+Real.log level by ring]
theorem aggregate_delta (hw : Valid neg W) (z w t : ℝ) :
    HasSum (fun i => combine neg i (fun _ χ => shiftErr (marked neg W z i χ) w t))
      (shiftErr (center (remainder neg W) z) w t) := by
  refine ((aggregate hw z (t+w)).sub ((aggregate hw z t).mul_left (E w))).congr_fun fun i => ?_
  rw [composite,composite,combine_sub]
  rfl
def Estimate (neg : Bool) (W : Joint) (z w : ℝ) :=
  ∃ C ε : ℝ, 0 ≤ C ∧ 0 < ε ∧ ∀ i : PartLevel, ∀ e : Divisor,
    ∀ χ : DirichletCharacter ℂ (modulus i e), ∀ t : ℝ,
      ‖shiftErr (marked neg W z i χ) w t‖ ≤ C * Real.exp (rate*t) * Residual.fade ε i.val
theorem from_estimate (hw : Valid neg W) (h : Estimate neg W z w) :
    slow (shiftErr (center (remainder neg W) z) w) := by
  obtain ⟨C,ε,hC,hε,h⟩ := h
  let d (i : PartLevel) := Residual.fade ε i.val
  have hd : Summable d := Residual.smooth_sum level hε
  have hu : 0 ≤ ∑' i, d i := tsum_nonneg fun _ => (Real.exp_pos _).le
  refine ⟨fee*C * ∑' i, d i,mul_nonneg (mul_nonneg fee_nn hC) hu,fun t => ?_⟩
  rw [← (aggregate_delta hw z w t).tsum_eq,mul_right_comm]
  refine tsum_of_norm_bounded (hd.hasSum.mul_left _) fun i => ?_
  refine (combine_bound neg (fun e χ => h i e χ t)).trans_eq ?_
  simp only [d,mul_assoc]
theorem reduce (h : ∀ {W : Joint}, Good 11 W → ∀ neg z w, Estimate neg W z w) : Reduction :=
  fun hw n z w => from_estimate (hw.fast.valid n) (h hw n z w)
end GLPrime.Eisen.Higher.Paired
end
end

-- Sampling.Action
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
structure Action (A : Face → ℂ) : Prop where
  scale : ∀ c F, A (scaleBy c F) = c * A F
  int : ∀ {K : Pair → Face}, BoundedFamily K → Integrable (fun z => A (K z))
  commute : ∀ {K : Pair → Face}, BoundedFamily K → A (addUp K) = ∫ z, A (K z)
lemma Action.mul (h : Action A) (c : ℂ) : Action (fun F => c*A F) := by
  refine ⟨fun u F => by rw [h.scale];ring,fun {_} hh => (h.int hh).const_mul c,fun {_} hh => ?_⟩
  rw [h.commute hh,integral_const_mul]
lemma Action.sum {ι : Type} {J : ι → Face → ℂ} {s : Finset ι}
    (h : ∀ i ∈ s, Action (J i)) : Action (fun F => ∑ i ∈ s, J i F) := by
  refine ⟨fun u F => ?_,fun {K} hh => ?_,fun {K} hh => ?_⟩
  · rw [mul_sum]
    exact sum_congr rfl fun i hi => (h i hi).scale _ _
  · exact integrable_finsetSum _ (fun i hi => (h i hi).int hh)
  rw [integral_finsetSum _ (fun i hi => (h i hi).int hh)]
  exact sum_congr rfl fun i hi => (h i hi).commute hh
variable {ι : Type} [Countable ι] (c : ι → ℂ) (l r : ι → ℝ)
def atomic (F : Face) := ∑' i, c i * F (l i) (r i)
def absolute := Summable (fun i => ‖c i‖ * Real.exp (l i+r i))
theorem atomic_action (hc : absolute c l r) : Action (atomic c l r) := by
  have hh {K : Pair → Face} (hk : BoundedFamily K) : ∃ g,
      Bound (fun i z => c i*K z (l i) (r i)) g (fun i => ‖c i‖ * Real.exp (l i+r i)) := by
    obtain ⟨g,hg⟩ := hk
    refine ⟨g,hg.int,hc,fun i => measurable_const.mul (hg.meas _ _),fun i z => ?_⟩
    rw [norm_mul,mul_left_comm (g z)]
    exact mul_le_mul_of_nonneg_left (hg.le _ _ _) (norm_nonneg _)
  refine ⟨fun u F => ?_,fun {_} hk => (hh hk).choose_spec.int_sum,fun {K} hk => ?_⟩
  · simp only [atomic,scaleBy,← tsum_mul_left]
    exact tsum_congr fun i => by ring
  simp only [atomic,addUp,← integral_const_mul]
  exact (hh hk).choose_spec.swap
end GLPrime.Eisen.Higher.Sampling
end
end

-- Sampling.Recover
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
variable {φ : ℂ → ℂ} {h : Signal}
def probe (A : Face → ℂ) (φ : ℂ → ℂ) (v z : Pair) :=
  A (beams φ φ z.1 v.1 z.2 v.2)
theorem recover (ha : Action A) (hf : Strip φ) (hh : Load h)
    (hi : Integrable (fun p => symbol φ p * Spectral.read h p)) :
    (mass:ℂ)^2 * A (synth (fun p => symbol φ p * Spectral.read h p)) =
      ∫ v, ∫ z, h z * probe A φ v z := by
  let S := fun p => symbol φ p * Spectral.read h p
  have hm : Measurable S := (symbol_cont hf).measurable.mul (read_meas hh.meas)
  rw [← ha.scale,← family_integral hm hi,ha.commute (family_bound hm hi)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  have hb := orbit_family (cut_cont hf v).measurable (cut_int hf v) hh
  dsimp only [family,S]
  rw [← integrated_cut hf hh,ha.commute hb]
  refine integral_congr_ae (.of_forall fun z => ?_)
  have he : orbit (cut (symbol φ) v) h z = scaleBy (h z) (beams φ φ z.1 v.1 z.2 v.2) := by
    funext s t
    rw [orbit,synth_value hf]
    rfl
  dsimp only
  rw [he,ha.scale,probe]
theorem recover_one (ha : Action A) (hm : Modes h) (hc : Continuous h) :
    (mass:ℂ)^2 * A (fun s t => h (s,t)) =
      jac * ∫ v, ∫ z, Spectral.flip h z * probe A (fun _ => 1) v z := by
  have hs : symbol (fun _ => 1) = fun _ => 1 := by funext p;simp [symbol]
  have hi : Integrable (fun p => symbol (fun _ => 1) p * Spectral.read (Spectral.flip h) p) := by
    simpa only [hs,one_mul] using hm.direct_int
  have he := recover ha one_strip hm.minus hi
  simp only [hs,one_mul] at he
  rw [← hm.invert hc,ha.scale,mul_left_comm,he]
theorem recover_two (ha : Action A) (hm : Modes h) (j : Bool) :
    (mass:ℂ)^2 * A (Spectral.image h j) =
      jac * ∫ v, ∫ z, Spectral.flip h z * probe A (mult j) (-v) (-z) := by
  rw [Spectral.image,ha.scale,mul_left_comm]
  unfold Spectral.spectrum
  rw [recover ha (mult_strip j) hm.plus (hm.dual_int j)]
  rw [← integral_neg_eq_self (fun v => ∫ z, h z * probe A (mult j) v z) volume]
  exact congrArg _ (integral_congr_ae (.of_forall fun v =>
    (integral_neg_eq_self (fun z => h z * probe A (mult j) (-v) z) volume).symm))
end GLPrime.Eisen.Higher.Sampling
end
end

-- Sampling.Both
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
open GapAnalysis
variable {W : Test}
include Λ in
theorem Action.identify (ha : Action A) (hb : Action B)
    (he : ∀ v z, probe A (fun _ => 1) v z = probe B (fun _ => 1) v z)
    (hW : Good 10 W) (n : Bool) (r : ℝ) :
    A (complementary n W r) = B (complementary n W r) := by
  have hm := switched_modes hW n r
  have hc := hW.fast.across n r
  apply mul_left_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr mass_pos.ne'))
  change (mass:ℂ)^2 * A (fun s t => switched n W r (s,t)) =
    _ * B (fun s t => switched n W r (s,t))
  rw [recover_one ha hm hc,recover_one hb hm hc]
  simp only [he]
theorem Action.reflection (ha : Action A) (hb : Action B) {j : Bool}
    (he : ∀ v z, probe A (fun _ => 1) v z = probe B (mult j) (-v) (-z))
    (hW : Good 10 W) (n : Bool) (r : ℝ) :
    A (complementary n W r) = B (Spectral.image (switched n W r) j) := by
  have hm := switched_modes hW n r
  have hc := hW.fast.across n r
  apply mul_left_cancel₀ (pow_ne_zero 2 (ofReal_ne_zero.mpr mass_pos.ne'))
  change (mass:ℂ)^2 * A (fun s t => switched n W r (s,t)) = _
  rw [recover_one ha hm hc,recover_two hb hm]
  simp only [he]
end GLPrime.Eisen.Higher.Sampling
end
end

-- Sampling.Expense
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
abbrev Seq := ℕ → ℂ
def adjusted (f : Seq) (n : ℕ) := f n * raw n
def expense (σ : ℝ) (f : Seq) (n : ℕ) :=
  ‖adjusted f n‖ * Real.exp (-σ*Real.log n)
def FiniteAt (σ : ℝ) (f : Seq) := Summable (expense σ f)
variable {f g : Seq}
theorem expense_eq (h₀ : f 0 = 0) (σ : ℝ) (n : ℕ) :
    expense σ f n = ‖LSeries.term f (1/2+(σ:ℂ)) n‖ := by
  rw [expense,adjusted,LSeries.norm_term_eq]
  by_cases hn : n = 0
  · simp [hn,h₀]
  rw [ite_eq_right hn,norm_mul,raw,norm_exp,mul_assoc,← Real.exp_add,div_eq_mul_inv ‖f n‖,
    Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ)),← Real.exp_neg]
  simp only [div_ofNat_re,neg_re,ofReal_re,add_re,one_re]
  ring_nf
theorem finiteAt (h₀ : f 0 = 0) (hs : LSeriesSummable f (1/2+(σ:ℂ))) : FiniteAt σ f := by
  exact hs.norm.congr fun n => (expense_eq h₀ σ n).symm
theorem from_right (h₀ : f 0 = 0) (hs : LSeriesSummable f (3/2)) : FiniteAt 1 f :=
  finiteAt h₀ (by convert hs using 1;norm_num)
theorem from_tiny (h₀ : f 0 = 0) (hf : General.Tiny f) (hs : 1/2 < σ) : FiniteAt σ f :=
  finiteAt h₀ (hf.sum (by simp;linarith))
theorem expense_nn (σ : ℝ) (f : Seq) (n : ℕ) : 0 ≤ expense σ f n :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
def size (σ : ℝ) (f : Seq) := ∑' n, expense σ f n
theorem size_nn (σ : ℝ) (f : Seq) : 0 ≤ size σ f := tsum_nonneg (expense_nn _ _)
def massAt (f g : Seq) (p : Indices) := conj (adjusted f p.1) * adjusted g p.2
def two (f g : Seq) (a b : ℝ) :=
  atomic (massAt f g) (fun p => a-Real.log p.1) (fun p => b-Real.log p.2)
end GLPrime.Eisen.Higher.Sampling
end
end

-- Sampling.Two
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
variable {f g : Seq} {φ : ℂ → ℂ}
def Grade (σ C : ℝ) (F : Face) := ∀ s t, ‖F s t‖ ≤ C * Real.exp (σ*(s+t))
def summand (f g : Seq) (a b : ℝ) (F : Face) (p : Indices) :=
  massAt f g p * F (a-Real.log p.1) (b-Real.log p.2)
def tariff (σ : ℝ) (f g : Seq) (p : Indices) :=
  expense σ f p.1 * expense σ g p.2
lemma tariff_sum (hf : FiniteAt σ f) (hg : FiniteAt σ g) :
    HasSum (tariff σ f g) (size σ f * size σ g) := by
  unfold FiniteAt at hf hg
  exact hf.hasSum.mul hg.hasSum (hf.mul_of_nonneg hg (expense_nn _ _) (expense_nn _ _))
theorem scaling (f g : Seq) (σ a b : ℝ) (p : Indices) :
    ‖massAt f g p‖ * Real.exp (σ*(a-Real.log p.1+(b-Real.log p.2))) =
      Real.exp (σ*(a+b)) * tariff σ f g p := by
  simp only [massAt,norm_mul,norm_conj,tariff,expense]
  rw [mul_mul_mul_comm ‖adjusted f p.1‖,mul_left_comm (Real.exp _),
    ← Real.exp_add,← Real.exp_add]
  ring_nf
lemma two_action (hf : FiniteAt 1 f) (hg : FiniteAt 1 g) (a b : ℝ) :
    Action (two f g a b) := by
  apply atomic_action
  refine ((tariff_sum hf hg).summable.mul_left (Real.exp (1*(a+b)))).congr fun p => ?_
  rw [← scaling,one_mul]
lemma point_cost (h : Grade σ C F) (f g : Seq) (a b : ℝ) (p : Indices) :
    ‖summand f g a b F p‖ ≤ C * Real.exp (σ*(a+b)) * tariff σ f g p := by
  rw [summand,norm_mul,mul_assoc C,← scaling,mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (h _ _) (norm_nonneg _)
lemma two_sum (h : Grade σ C F) (hf : FiniteAt σ f) (hg : FiniteAt σ g) (a b : ℝ) :
    HasSum (summand f g a b F) (two f g a b F) :=
  ((tariff_sum hf hg).summable.mul_left _).of_norm_bounded (point_cost h f g a b) |>.hasSum
theorem two_cost (h : Grade σ C F) (hf : FiniteAt σ f) (hg : FiniteAt σ g) (a b : ℝ) :
    ‖two f g a b F‖ ≤ C * Real.exp (σ*(a+b)) * (size σ f * size σ g) :=
  tsum_of_norm_bounded ((tariff_sum hf hg).mul_left _) (point_cost h f g a b)
lemma reads (h : Strip φ) (hf : f 0=0) (hg : g 0=0)
    (hf' : LSeriesSummable f (3/2)) (hg' : LSeriesSummable g (3/2))
    (a b : ℝ) (v z : Pair) :
    probe (two f g a b) φ v z =
      conj (sumAt φ f (a+z.1) v.1) * sumAt φ g (b+z.2) v.2 := by
  have hh := Voronoi.hermitian_sum (sumAt_summable h hf hf' (a+z.1) v.1).hasSum
    (sumAt_summable h hg hg' (b+z.2) v.2).hasSum
  symm
  refine HasSum.tsum_eq (hh.congr_fun fun p => ?_) |>.symm
  dsimp only [massAt,adjusted,beams,sample]
  rw [show a-Real.log p.1+z.1 = a+z.1-Real.log p.1 by ring,
    show b-Real.log p.2+z.2 = b+z.2-Real.log p.2 by ring]
  simp only [map_mul]
  ring
end GLPrime.Eisen.Higher.Sampling
end
end

-- Sampling.Mirror
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
variable {f g : Seq} {φ : ℂ → ℂ}
open GapAnalysis
variable {W : Test} {j : Bool} {ω : ℂ}
structure Right (f : Seq) : Prop where
  zero : f 0 = 0
  sum : LSeriesSummable f (3/2)
lemma Right.finite (hf : Right f) : FiniteAt 1 f :=
  from_right hf.zero hf.sum
lemma Right.action (hf : Right f) (hg : Right g) (a b : ℝ) : Action (two f g a b) :=
  two_action hf.finite hg.finite _ _
def Turn (j : Bool) (ω : ℂ) (u : ℝ) (f g : Seq) :=
  ∀ x t : ℝ, sumAt (fun _ => 1) f x t = ω * sumAt (mult j) g (u-x) (-t)
theorem reflect (hf : Right f) (hg : Right g) (h : Turn j ω u f g)
    (hw : Good 10 W) (n : Bool) (a b r : ℝ) :
    two f f a b (complementary n W r) =
      ((‖ω‖:ℂ)^2) * two g g (u-a-3*r) (u-b-3*r) (result n W j r) := by
  have he (v z : Pair) :
      probe (two f f a b) (fun _ => 1) v z =
      probe (fun F => (‖ω‖:ℂ)^2*two g g (u-a) (u-b) F) (mult j) (-v) (-z) := by
    change _ = _ * probe (two g g (u-a) (u-b)) _ _ _
    rw [reads one_strip hf.zero hf.zero hf.sum hf.sum,
      reads (mult_strip _) hg.zero hg.zero hg.sum hg.sum,h,h,map_mul,
      Prod.fst_neg,Prod.snd_neg,Prod.fst_neg,Prod.snd_neg,← sub_eq_add_neg,← sub_eq_add_neg,
      ← sub_add_eq_sub_sub,← sub_add_eq_sub_sub]
    rw [mul_mul_mul_comm,conj_mul']
  refine ((hf.action hf a b).reflection ((hg.action hg (u-a) (u-b)).mul _) he hw n r).trans ?_
  simp only [two,atomic,result,imageOf,shiftBy,switched,show ∀ c d : ℝ, c-3*r-d+3*r=c-d
    by intros;ring]
end GLPrime.Eisen.Higher.Sampling
end
end

-- Sampling.Smooth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
variable {f g : Seq} {φ : ℂ → ℂ}
open Residual (smooth_ne smooth_sum)
abbrev PP (q : ℕ) := Residual.Smooth q × Residual.Smooth q
def legal (c : Residual.Smooth q → ℂ) :=
  ∀ i, ‖c i‖ ≤ Weyl.fade (1/2) i.val
def pairCost {ι : Type} (c : ι → ℂ) (i : ι × ι) : ℂ := conj (c i.1) * c i.2
def costAt (σ : ℝ) (i : PP q) :=
  Weyl.fade σ i.1.val * Weyl.fade σ i.2.val
lemma costAt_nn (σ : ℝ) (i : PP q) : 0 ≤ costAt σ i :=
  mul_nonneg (fade_nn _ _) (fade_nn _ _)
lemma costAt_sum (q : ℕ) (hσ : 0 < σ) : Summable (fun i : PP q => costAt σ i) := by
  have hs : Summable (fun i : Residual.Smooth q => Weyl.fade σ i.val) := smooth_sum _ hσ
  exact hs.mul_of_nonneg hs (fun _ => fade_nn _ _) (fun _ => fade_nn _ _)
variable {c : Residual.Smooth q → ℂ}
def corrected (f : Seq) (c : Residual.Smooth q → ℂ) (a b : ℝ) (i : PP q) (F : Face) :=
  pairCost c i * two f f (a-Real.log i.1.val) (b-Real.log i.2.val) F
lemma price (hc : legal c) (hf : FiniteAt σ f) (h : Grade σ C F)
    (a b : ℝ) (i : PP q) :
    ‖corrected f c a b i F‖ ≤
      C * (Real.exp (σ*(a+b)) * (size σ f)^2 * costAt (1/2+σ) i) := by
  rw [corrected,norm_mul,pairCost,norm_mul,norm_conj]
  apply (mul_le_mul (mul_le_mul (hc _) (hc _) (norm_nonneg _) (fade_nn _ _))
    (two_cost h hf hf _ _) (norm_nonneg _) (costAt_nn (1/2) i)).trans_eq
  have hh (s t : ℝ) :
      Real.exp (-(1/2)*s) * Real.exp (-(1/2)*t) * Real.exp (σ*(a-s+(b-t))) =
      Real.exp (σ*(a+b)) * (Real.exp (-(1/2+σ)*s)*Real.exp (-(1/2+σ)*t)) := by
    simp only [← Real.exp_add]
    ring_nf
  simp only [costAt,fade]
  linear_combination C*(size σ f)^2 * hh (Real.log i.1.val) (Real.log i.2.val)
lemma corrected_act (hc : legal c) (hf : Right f) (a b : ℝ) :
    Action (fun F => ∑' i, corrected f c a b i F) := by
  have hh {K : Pair → Face} (hk : BoundedFamily K) : ∃ g,
      Bound (fun i z => corrected f c a b i (K z)) g
        (fun i => Real.exp (1*(a+b)) * (size 1 f)^2 * costAt (1/2+1) i) := by
    obtain ⟨g,hg⟩ := hk
    refine ⟨g,hg.int,(costAt_sum q (by norm_num : (0:ℝ)<1/2+1)).mul_left _,?_,?_⟩
    · intro i
      refine measurable_const.mul (Measurable.tsum (fun p => measurable_const.mul (hg.meas _ _)))
    exact fun i z => price hc hf.finite (show Grade 1 (g z) (K z) by
      intro s t;rw [one_mul];exact hg.le _ _ _) a b i
  have ha (i : PP q) : Action (corrected f c a b i) := (hf.action hf _ _).mul _
  refine ⟨fun u F => ?_,fun {_} hk => (hh hk).choose_spec.int_sum,fun {K} hk => ?_⟩
  · rw [← tsum_mul_left]
    exact tsum_congr fun i => (ha i).scale _ _
  rw [← (hh hk).choose_spec.swap]
  exact tsum_congr fun i => (ha i).commute hk
end GLPrime.Eisen.Higher.Sampling
end
end

-- Sampling.Restore
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
variable {f g : Seq} {φ : ℂ → ℂ}
open GapAnalysis
variable {c : Residual.Smooth q → ℂ} {W : Test}
def Restore (f g : Seq) (c : Residual.Smooth q → ℂ) :=
  ∀ x t : ℝ, HasSum (fun i => c i * sumAt (fun _ => 1) g (x-Real.log i.val) t)
    (sumAt (fun _ => 1) f x t)
lemma paired_sum {ι : Type} {f g : ι → ℂ} {a b : ℂ} (hf : HasSum f a) (hg : HasSum g b) :
    HasSum (fun p : ι × ι => conj (f p.1) * g p.2) (conj a * b) := by
  have h₁ : HasSum (fun n => conj (f n)) (conj a) := hf.map (conj : ℂ →+* ℂ) continuous_star
  have hs := summable_mul_of_summable_norm h₁.summable.norm hg.summable.norm
  exact h₁.mul hg hs
theorem packet_restore (hf : Right f) (hg : Right g) (hr : Restore f g c)
    (a b : ℝ) (v z : Pair) :
    probe (two f f a b) (fun _ => 1) v z =
      probe (fun F => ∑' i, corrected g c a b i F) (fun _ => 1) v z := by
  rw [reads one_strip hf.zero hf.zero hf.sum hf.sum]
  symm
  refine (paired_sum (hr (a+z.1) v.1) (hr (b+z.2) v.2)).congr_fun ?_ |>.tsum_eq
  intro i
  change pairCost c i * probe (two g g (a-Real.log i.1.val) (b-Real.log i.2.val))
    (fun _ => 1) v z = _
  rw [pairCost,reads one_strip hg.zero hg.zero hg.sum hg.sum,map_mul,
    show a-Real.log i.1.val+z.1=a+z.1-Real.log i.1.val by ring,
    show b-Real.log i.2.val+z.2=b+z.2-Real.log i.2.val by ring]
  ring
lemma corrected_sum (hc : legal c) (hf : Right f) (h : Grade 1 C F) (a b : ℝ) :
    Summable (fun i => corrected f c a b i F) := by
  refine ((costAt_sum q (by norm_num : (0:ℝ)<1/2+1)).mul_left
    (C * (Real.exp (1*(a+b)) * (size 1 f)^2))).of_norm_bounded fun i => ?_
  exact (price hc hf.finite h a b i).trans_eq (mul_assoc _ _ _).symm
include Λ in
theorem restore (hf : Right f) (hg : Right g) (hc : legal c) (hr : Restore f g c)
    (hw : Good 10 W) (n : Bool) (a b r : ℝ) :
    HasSum (fun i => corrected g c a b i (complementary n W r))
      (two f f a b (complementary n W r)) := by
  have he := Action.identify (Λ:=Λ) (hf.action hf a b) (corrected_act hc hg a b)
    (packet_restore hf hg hr a b) hw n r
  obtain ⟨C,hC,h⟩ := hw.fast.estimate
  have hh : Grade 1 C (complementary n W r) := by
    intro x y
    rw [complementary]
    split
    · rw [norm_zero];positivity
    apply h
    linarith [neg_le_abs x,neg_le_abs y,abs_nonneg x,abs_nonneg y,
      abs_nonneg (Real.log (delta n x y)-r)]
  rw [he]
  exact (corrected_sum hc hg hh a b).hasSum
end GLPrime.Eisen.Higher.Sampling
end
end

-- Sampling.Complement
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Sampling
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {A B : Face → ℂ} {F G : Face} {K T : Pair → Face}
variable {f g : Seq} {φ : ℂ → ℂ}
open GapAnalysis
variable {W : Test} {c : Residual.Smooth q → ℂ}
theorem direct_price (hw : Fast W) (n : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r, Grade 1 (C*Real.exp (-2*r)) (complementary n W r) := by
  obtain ⟨B,hB,h⟩ := hw.estimate
  refine ⟨B*Real.exp (2*Real.log 2),by positivity,fun r s t => ?_⟩
  rw [complementary]
  split
  · rw [norm_zero];positivity
  next hd =>
    have hh := size_large hd r
    change Real.exp r ≤ 2 * Real.exp (|offset n r s t|+|s|+|t|) at hh
    rw [show (2:ℝ)=Real.exp (Real.log 2) from (Real.exp_log (by norm_num)).symm,
      ← Real.exp_add,Real.exp_le_exp] at hh
    rw [mul_assoc B,mul_assoc B,← Real.exp_add,← Real.exp_add]
    apply h
    unfold offset at hh
    linarith [neg_le_abs s,neg_le_abs t,abs_nonneg s,abs_nonneg t,
      abs_nonneg (Real.log (delta n s t)-r)]
end GLPrime.Eisen.Higher.Sampling
end
end

-- Weights.Stair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
def Limited (w : ℕ → ℂ) := ∀ j, ‖w j‖ ≤ 1
def prefixOf (w : ℕ → ℂ) (m : ℕ) := ∑ j ∈ Ioc 0 m, w j
def stepAt (w : ℕ → ℂ) (g : ℝ → ℂ) (q r : ℝ) := prefixOf w (count (q+r)) * g r
variable {w : ℕ → ℂ} {f g : ℝ → ℂ}
theorem Limited.bound (hw : Limited w) (m : ℕ) : ‖prefixOf w m‖ ≤ m := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hw j).trans_eq ?_)
  simp
theorem Limited.step_int (hw : Limited w) (h : Tail f g) (q : ℝ) :
    Integrable (stepAt w g q) := by
  have ht : Measurable (fun r => prefixOf w (count (q+r))) :=
    (measurable_of_countable (prefixOf w)).comp (measurable_count.comp (measurable_const.add measurable_id))
  refine (h.count_int q).mono' (ht.mul h.meas).aestronglyMeasurable (.of_forall fun r => ?_)
  rw [stepAt,norm_mul]
  exact mul_le_mul_of_nonneg_right (hw.bound _) (norm_nonneg _)
theorem Limited.counted (hw : Limited w) (h : Tail f g) (q : ℝ) :
    HasSum (fun j => w j * readings f q j) (∫ r, stepAt w g q r) := by
  let F (j : ℕ) (r : ℝ) := if readAt q j r then w j * g r else 0
  let G (j : ℕ) (r : ℝ) := if readAt q j r then ‖g r‖ else 0
  have eq (j : ℕ) : F j = if j ≠ 0 then
      (Set.Ici (Real.log j-q)).indicator (fun r => w j * g r) else 0 := by
    funext r
    by_cases hz : j=0 <;> simp [F,readAt,hz,Set.indicator]
  have fm (j : ℕ) : AEStronglyMeasurable (F j) volume := by
    rw [eq]
    split
    · exact (measurable_const.mul h.meas).aestronglyMeasurable.indicator measurableSet_Ici
    exact aestronglyMeasurable_zero
  have gs (r : ℝ) : HasSum (fun j => G j r) ((count (q+r):ℝ)*‖g r‖) := by
    simpa only [nsmul_eq_mul] using count_sum ‖g r‖ q r
  have gi : Integrable (fun r => ∑' j, G j r) := by
    simpa only [(gs _).tsum_eq] using h.count_int q
  have fs (r : ℝ) : HasSum (fun j => F j r) (stepAt w g q r) := by
    rw [stepAt,prefixOf,sum_mul]
    have hz : HasSum (fun j => F j r) (∑ j ∈ Ioc 0 (count (q+r)), F j r) := hasSum_sum_of_ne_finset_zero (s:=Ioc 0 (count (q+r))) (f:=fun j => F j r)
      (fun j hj => ite_eq_right (mt (count_iff q r j).mp hj))
    refine (sum_congr rfl (fun j hj => ?_) : (∑ j ∈ Ioc 0 (count (q+r)), F j r) =
        ∑ j ∈ Ioc 0 (count (q+r)), w j * g r) ▸ hz
    exact ite_eq_left ((count_iff q r j).mpr hj)
  have hs := hasSum_integral_of_dominated_convergence G fm
    (fun j => .of_forall fun r => by
      simp only [F,G];split
      · rw [norm_mul];exact mul_le_of_le_one_left (norm_nonneg _) (hw _)
      simp)
    (.of_forall fun r => (gs r).summable) gi (.of_forall fs)
  refine hs.congr_fun fun j => ?_
  rw [eq,readings]
  split
  · rw [h.repr,integral_indicator measurableSet_Ici,integral_const_mul]
  simp
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Midpoint.Gauss
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Midpoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
def centered (F : ℂ → ℂ) (v p : ℝ) := (gauss (p-v):ℂ)*F (line 0 p)
theorem slide (F : ℂ → ℂ) (x v p : ℝ) :
    Smoothed.packet F x v (line 0 (p-v)) = centered F v p * wave p x := by
  have h : line 0 (p-v) + v*I = line 0 p := by unfold line;push_cast;ring
  have hx : (line 0 (p-v))^2/2 = ((-(1/2)*(p-v)^2:ℝ):ℂ) := by
    unfold line
    push_cast
    rw [zero_add,mul_pow,I_sq]
    ring
  rw [Smoothed.packet,Smoothed.bump,h,hx,exp_add,centered,gauss,wave,ofReal_exp]
  simp only [line,ofReal_zero,zero_add]
  ring
lemma middle (F : ℂ → ℂ) (x v : ℝ) :
    kernel F x v = ∫ p, centered F v p * wave p x := by
  rw [kernel,verticalInt,← integral_sub_right_eq_self
    (fun p => Smoothed.packet F x v (line 0 p)) v]
  simp only [slide]
theorem center_cont (h : Strip F) (v : ℝ) : Continuous (centered F v) := by
  have hc : Continuous (fun p => F (line 0 p)) := by
    refine continuous_iff_continuousAt.mpr fun p => ?_
    exact (h.diff _ (by simp [Set.mem_Icc])).continuousAt.comp (line_cont 0).continuousAt
  exact (show Continuous (fun p : ℝ => (gauss (p-v):ℂ)) by unfold gauss; fun_prop).mul hc
theorem center_int (h : Strip F) (v : ℝ) : Integrable (centered F v) := by
  have h₁ := (h.integrable 0 v (Set.left_mem_Icc.mpr zero_le_one)).comp_sub_right v
  simp only [slide,show ∀ p, wave p 0 = 1 by intro p;simp [wave],mul_one] at h₁
  exact h₁
def disk (j : Bool) (v p : Pair) :=
  conj (centered (mult j) v.1 p.1) * centered (mult j) v.2 p.2
lemma disk_cont (j : Bool) (v : Pair) : Continuous (disk j v) :=
  ((center_cont (mult_strip j) _).comp continuous_fst).star.mul
    ((center_cont (mult_strip j) _).comp continuous_snd)
lemma disk_int (j : Bool) (v : Pair) : Integrable (disk j v) := by
  rw [Measure.volume_eq_prod]
  refine ((center_int (mult_strip j) v.1).norm.mul_prod
    (center_int (mult_strip j) v.2).norm).mono' (disk_cont j v).aestronglyMeasurable
    (.of_forall fun p => ?_)
  rw [disk,norm_mul,norm_conj]
end GLPrime.Eisen.Higher.Midpoint
end
end

-- Midpoint.Synthesis
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Midpoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
theorem synth_disk (j : Bool) (v : Pair) (x y : ℝ) :
    synth (disk j v) x y = E (x+y) * synth (partner j v) x y := by
  rw [partner,synth_value (mult_strip _),middle,middle,← integral_conj,
    ← integral_prod_mul,← integral_const_mul,synth,Measure.volume_eq_prod]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [disk,liftPair,liftWave,liftWave,map_mul,map_mul,E_add,E,E,conj_ofReal]
  ring
theorem center_bound (j : Bool) (v p : ℝ) :
    ‖centered (mult j) v p‖ ≤ ‖gaussian (p-v)‖ := by
  have h : ‖mult j (line 0 p)‖ ≤ 1 := by
    simpa only [pow_zero,one_mul,mult] using
      transform_mid (Voronoi.arch j) (line 0 p) (line_re _ _)
  rw [centered,norm_mul,gaussian_norm,norm_real,Real.norm_eq_abs,abs_of_pos (gauss_pos _)]
  exact (mul_le_of_le_one_right (gauss_pos _).le h).trans
    (le_mul_of_one_le_left (gauss_pos _).le (Real.one_le_exp (by norm_num)))
theorem disk_bound (j : Bool) (v p : Pair) :
    ‖disk j v p‖ ≤ ‖doubleGauss (p-v)‖ := by
  rw [disk,doubleGauss,norm_mul,norm_mul,norm_conj,norm_conj]
  exact mul_le_mul (center_bound _ _ _) (center_bound _ _ _) (norm_nonneg _) (norm_nonneg _)
def lower (k : Signal) : Signal := fun z => E (-(z.1+z.2))*k z
lemma orbit_disk (j : Bool) (v : Pair) (k : Signal) (x y : ℝ) :
    addUp (orbit (disk j v) (lower k)) x y =
      E (x+y) * addUp (orbit (partner j v) k) x y := by
  simp only [addUp,← integral_const_mul,orbit,lower,synth_disk]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [mul_mul_mul_comm,← E_add,show -(p.1+p.2)+(x+p.1+(y+p.2))=x+y by ring]
theorem same_cut (hk : Load k) (hl : Load (lower k)) (j : Bool) (v : Pair) (x y : ℝ) :
    synth (fun p => disk j v p * Spectral.read (lower k) p) x y =
    E (x+y) * synth (cut (spectrum k j) v) x y := by
  rw [← orbit_value (disk_cont _ _).measurable (disk_int _ _) hl,orbit_disk,
    partner,integrated_cut (mult_strip _) hk]
  rfl
end GLPrime.Eisen.Higher.Midpoint
end
end

-- Midpoint.Bound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Midpoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
theorem family_est (hk : Load k) (hl : Load (lower k))
    (hi : Integrable (Spectral.read (lower k))) (j : Bool) (v : Pair) (x y : ℝ) :
    ‖family (spectrum k j) v x y‖ ≤ ∫ p, ‖cut (Spectral.read (lower k)) v p‖ := by
  apply le_of_mul_le_mul_right _ (Real.exp_pos (x+y))
  rw [family,mul_comm,← E_norm,← norm_mul,← same_cut hk hl,synth]
  rw [← integral_mul_const]
  apply norm_integral_le_of_norm_le
    ((single_cut (read_meas hl.meas) hi v).norm.mul_const _)
  filter_upwards with p
  rw [norm_mul,lift_norm,cut,norm_mul,norm_mul,E_norm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (disk_bound j v p) (norm_nonneg (Spectral.read (lower k) p))) (Real.exp_pos (x+y)).le
lemma cutoff_norm (hm : Measurable f) (hi : Integrable f) :
    (∫ v, ∫ p, ‖cut f v p‖) = (∫ p, ‖doubleGauss p‖) * ∫ p, ‖f p‖ := by
  rw [integral_integral_swap (joint_cut hm hi).norm,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [cut,norm_mul,integral_mul_const]
  rw [integral_sub_left_eq_self (fun p => ‖doubleGauss p‖)]
def volumeRatio : ℝ := ‖jac‖ * ((∫ p, ‖doubleGauss p‖) / mass^2)
theorem volume_nn : 0 ≤ volumeRatio := by
  have hh : 0 ≤ ∫ p, ‖doubleGauss p‖ := integral_nonneg (fun p => norm_nonneg _)
  unfold volumeRatio
  positivity
theorem synth_est (hk : Load k) (hl : Load (lower k))
    (hi : Integrable (Spectral.read (lower k))) (j : Bool) (hj : Integrable (spectrum k j))
    (x y : ℝ) :
    ‖jac * synth (spectrum k j) x y‖ ≤ volumeRatio * ∫ p, ‖Spectral.read (lower k) p‖ := by
  have h : ‖addUp (family (spectrum k j)) x y‖ ≤
      (∫ p, ‖doubleGauss p‖) * ∫ p, ‖Spectral.read (lower k) p‖ := by
    rw [← cutoff_norm (read_meas hl.meas) hi]
    exact norm_integral_le_of_norm_le
      (joint_cut (read_meas hl.meas) hi).norm.integral_prod_left
      (.of_forall fun v => family_est hk hl hi j v x y)
  rw [family_integral (spectrum_meas hk.meas _) hj,scaleBy,norm_mul,norm_pow,
    Complex.norm_real,Real.norm_eq_abs,abs_of_pos mass_pos] at h
  rw [norm_mul,volumeRatio,mul_assoc,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left ((le_div_iff₀ (pow_pos mass_pos _)).mpr
    (by rw [mul_comm];exact h)) (norm_nonneg _)
end GLPrime.Eisen.Higher.Midpoint
end
end

-- Midpoint.Triangle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Midpoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
def flatRead (n : Bool) (W : Test) (r : ℝ) (p : Pair) : Signal :=
  fun z => lower (switched n W r) z * liftPair p z
theorem lower_meas (hm : Measurable k) : Measurable (lower k) :=
  (show Continuous (fun z : Pair => E (-(z.1+z.2))) by unfold E;fun_prop).measurable.mul hm
theorem flat_meas (hw : Fast W) (n : Bool) (r : ℝ) (p : Pair) :
    Measurable (flatRead n W r p) :=
  (lower_meas (hw.across n r).measurable).mul (lift_meas measurable_const measurable_id)
theorem flat_pull (n : Bool) (W : Test) (r : ℝ) (p : Pair) :
    flatRead n W r p ∘ triangle r =
      mode (sectionAt n W 0 0 0 r) (horizontal false p) (vertical false r p) := by
  funext z
  have he := lift_triangle false r p z
  simp only [orient,direction,Bool.false_eq_true,ite_false,one_mul] at he
  rw [Function.comp_apply,flatRead,lower,he]
  simp only [mode,switched,Spectral.trace,sectionAt,term,
    triangle,pow_zero,mul_one,zero_mul,E_zero,one_mul]
  have hh : E (-(z.1+edge r z.1 z.2))*E (z.1+edge r z.1 z.2) = 1 := by
    rw [← E_add,neg_add_cancel,E_zero]
  linear_combination complementary n W r z.1 (edge r z.1 z.2) * wave (horizontal false p) z.1 *
    wave (vertical false r p) z.2 * hh
theorem flat_int (hw : Fast W) (n : Bool) (r : ℝ) (p : Pair) :
    Integrable (flatRead n W r p ∘ triangle r) := by
  rw [flat_pull]
  exact (hw.covered n (show |(0:ℝ)| ≤ 1 by simp) (i:=0) (j:=0)
    (by decide)).choose_spec.mode_int _ _ _
theorem flat_load (hw : Fast W) (n : Bool) (r : ℝ) : Load (lower (switched n W r)) := by
  refine ⟨lower_meas (hw.across n r).measurable,?_⟩
  have ht := (triangle_int (flat_meas hw n r 0) r (flat_int hw n r 0)).norm
  simp only [flatRead,norm_mul,lift_norm] at ht
  exact ht
theorem flat_formula (hw : Fast W) (n : Bool) (r : ℝ) (p : Pair) :
    Spectral.read (lower (switched n W r)) p = E r *
      four (sectionAt n W 0 0 0 r) (horizontal false p) (vertical false r p) := by
  have he := triangle_integral (flat_meas hw n r p) r (flat_int hw n r p)
  have hh := flat_pull n W r p
  exact he.trans (congrArg (E r * ·) (integral_congr_ae (.of_forall (fun z => congrFun hh z))))
end GLPrime.Eisen.Higher.Midpoint
end
end

-- Midpoint.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Midpoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
lemma flat_cost (h : Good 10 W) (n : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r p,
    ‖Spectral.read (lower (switched n W r)) p‖ ≤ C * (Real.exp r * weight r) * surface r p := by
  obtain ⟨A,hA,hp⟩ := four_price h n (show |(0:ℝ)| ≤ 1 by simp)
  refine ⟨4*A,by positivity,fun r p => ?_⟩
  rw [flat_formula h.fast,norm_mul,E_norm,← div_le_iff₀ (surface_pos _ _),div_eq_mul_inv]
  have hc := band_cover (horizontal false p) (vertical false r p)
  rw [surface_eq] at hc
  have hc' := hc.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀
    (band_one _ _) (by decide : (4:ℕ) ≤ 10)) (by norm_num))
  refine (mul_le_mul_of_nonneg_left hc' (mul_nonneg (Real.exp_pos _).le
    (norm_nonneg _))).trans ?_
  have hw := mul_le_mul_of_nonneg_left (hp r (horizontal false p) (vertical false r p))
    (show 0 ≤ 4*Real.exp r by positivity)
  refine (le_of_eq ?_).trans (hw.trans_eq ?_) <;> ring
lemma flat_est (h : Good 10 W) (n : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r,
      Integrable (Spectral.read (lower (switched n W r))) ∧
      (∫ p, ‖Spectral.read (lower (switched n W r)) p‖) ≤ C * weight r := by
  obtain ⟨A,hA,hp⟩ := flat_cost h n
  refine ⟨A*area,mul_nonneg hA area_nonneg,fun r => ?_⟩
  have hm := read_meas (flat_load h.fast n r).meas
  have hi := ((surface_int r).const_mul (A*(Real.exp r*weight r))).mono'
    hm.aestronglyMeasurable (.of_forall (hp r))
  refine ⟨hi,(integral_mono hi.norm ((surface_int r).const_mul _) (hp r)).trans_eq ?_⟩
  rw [integral_const_mul,surface_integral,Real.exp_neg]
  field_simp
theorem uniform (h : Good 10 W) (n j : Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r x y,
      ‖result n W j r x y‖ ≤ C*Real.exp (-8*max r 0) := by
  obtain ⟨C,hC,hb⟩ := flat_est h n
  refine ⟨volumeRatio*C,mul_nonneg volume_nn hC,fun r x y => ?_⟩
  have he := synth_est (k:=switched n W r) (switched_load h.fast n false r)
    (flat_load h.fast n r) (hb r).1 j (dual_integrable h n r j) (x+3*r) (y+3*r)
  exact he.trans ((mul_le_mul_of_nonneg_left (hb r).2 volume_nn).trans_eq
    (mul_assoc _ _ _).symm)
end GLPrime.Eisen.Higher.Midpoint
end
end

-- Midpoint.Interpolate
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Midpoint
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl Spectral GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {F : ℂ → ℂ} {j n : Bool} {x y z t u r s v : ℝ} {k f : Signal} {W : Test}
lemma intermediate (hw : Good 10 W) (n j : Bool) {σ : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ r s t, ‖result n W j r s t‖ ≤ C * Real.exp (σ*(s+t)-2*max r 0) := by
  obtain ⟨A,hA,ha⟩ := image_bound hw n j
  obtain ⟨B,hB,hb⟩ := uniform hw n j
  refine ⟨A+B,by positivity,fun r s t => ?_⟩
  rcases le_total (s+t) 0 with h|h
  · refine (ha _ _ _).trans (mul_le_mul (le_add_of_nonneg_right hB)
      (Real.exp_le_exp.mpr (sub_le_sub_right ?_ _)) (Real.exp_pos _).le (by positivity))
    simpa using mul_le_mul_of_nonpos_right hs' h
  refine (hb _ _ _).trans (mul_le_mul (le_add_of_nonneg_left hA)
    (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le (by positivity))
  linarith [mul_nonneg hs h,le_max_right r 0]
theorem derivative (hw : Good 11 W) (n j : Bool) {σ η : ℝ}
    (hs : 0 ≤ σ) (hs' : σ ≤ 1) (he : 0 < η) (he' : η < 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s t, ∃ g,
      Tail (fun r => result n W j r s t) g ∧ Integrable (tilted η g) ∧
      (∫ r, tilted η g r) ≤ C*Real.exp (σ*(s+t)) := by
  obtain ⟨hf,U,S,T,hd,hu,hs₁,ht⟩ := hw
  have h' : Good 10 (directionTest U S T) := hu.combine hs₁ ht _ _ _
  obtain ⟨B,hb,hg⟩ := intermediate h' n j hs hs'
  let D := result n (directionTest U S T) j
  let M := ∫ r, GapAnalysis.envelope η r
  have hm : 0 ≤ M := integral_nonneg fun r => (Real.exp_pos _).le
  have hi (s t : ℝ) {a : ℝ} (hy : 0<a) (hy' : a<2) :
      Integrable (tilted a (fun r => D r s t)) ∧
        (∫ r, tilted a (fun r => D r s t) r) ≤
          B * (∫ r, GapAnalysis.envelope a r) * Real.exp (σ*(s+t)) := by
    simpa only [add_sub_cancel_left] using cost_bound (g:=fun z r => D r s (z-s)) (θ:=σ) (C:=B)
      (fun z => result_meas h'.fast n j s (z-s)) (fun z r => by
        simpa only [add_sub_cancel] using hg r s (z-s)) hy hy' (s+t)
  refine ⟨B*M,by positivity,fun s t => ⟨fun r => D r s t,?_,hi s t he he'⟩⟩
  refine ⟨result_meas h'.fast n j s t,
    (hi s t (by norm_num : (0:ℝ)<1) (by norm_num)).1,fun r => ?_⟩
  rw [integral_Ici_eq_integral_Ioi]
  exact result_primitive hd hf h' n j s t r
end GLPrime.Eisen.Higher.Midpoint
end
end

-- Weights.Delta
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
variable {w : ℕ → ℂ} {L : ℝ → ℂ} {W : Test}
def total (w : ℕ → ℂ) (L : ℝ → ℂ) (q : ℝ) := ∑' j, w j * readings L q j
def Cancel (w : ℕ → ℂ) (u η C : ℝ) :=
  ∀ x : ℝ, ‖prefixOf w (count (x+u)) - E u * prefixOf w (count x)‖ ≤ C * Real.exp (η*x)
theorem oscillate {g : ℝ → ℂ} (hl : Limited w) (hw : Cancel w u η C)
    (h : Tail L g) (hi : Integrable (tilted η g)) (q : ℝ) :
    ‖total w L (q+u) - E u*total w L q‖ ≤ C * Real.exp (η*q) * ∫ r, tilted η g r := by
  rw [total,total,(hl.counted h (q+u)).tsum_eq,(hl.counted h q).tsum_eq,
    ← integral_const_mul,
    ← integral_sub (hl.step_int h _) ((hl.step_int h _).const_mul _),
    ← integral_const_mul]
  refine norm_integral_le_of_norm_le (hi.const_mul _) (.of_forall fun r => ?_)
  rw [stepAt,stepAt,add_right_comm q u r,← mul_assoc,← sub_mul,norm_mul,tilted,← mul_assoc,
    mul_assoc C,← Real.exp_add,← mul_add]
  exact mul_le_mul_of_nonneg_right (hw _) (norm_nonneg _)
theorem limited_result (h : Good 11 W) (n j : Bool) (hs : 0 ≤ σ) (hs' : σ ≤ 1)
    (he : 0 < η) (he' : η < 2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ s t, ∀ (w : ℕ → ℂ), Limited w →
      ∀ u C : ℝ, 0 ≤ C → Cancel w u η C → ∀ q : ℝ,
      ‖total w (fun r => result n W j r s t) (q+u) -
        E u * total w (fun r => result n W j r s t) q‖ ≤
        C * B * Real.exp (η*q + σ*(s+t)) := by
  obtain ⟨B,hB,hb⟩ := Midpoint.derivative h n j hs hs' he he'
  refine ⟨B,hB,fun s t w hl u C hC hw q => ?_⟩
  obtain ⟨g,hg,hi,hb⟩ := hb s t
  exact (oscillate hl hw hg hi q).trans ((mul_le_mul_of_nonneg_left hb
    (by positivity)).trans_eq (by rw [Real.exp_add];ring))
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Pattern
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
structure Pattern (U : ℕ) (w : ℕ → ℂ) : Prop where
  le : Limited w
  residues : ∃ ρ : ZMod U → ℂ, (∀ a, ‖ρ a‖ ≤ 1) ∧ ∀ n : ℕ, 1 < n → w n = ρ n
theorem Pattern.dilate (hw : Pattern U w) (hl : 0 < l) :
    Pattern U (fun n => w (l*n)) := by
  obtain ⟨ρ,hρ,h⟩ := hw.residues
  refine ⟨fun _ => hw.le _,fun t => ρ (l*t),fun _ => hρ _,fun n hn => ?_⟩
  rw [h (l*n) (hn.trans_le (Nat.le_mul_of_pos_left _ hl)),Nat.cast_mul]
theorem prefix_range (w : ℕ → ℂ) (N : ℕ) :
    prefixOf w N = (∑ j ∈ range N, w (j+1)) := by
  symm
  refine sum_bij (fun j _ => j+1) (fun j hj => mem_Ioc.mpr
    ⟨by omega,mem_range.mp hj⟩) (fun _ _ _ _ he => Nat.succ.inj he) ?_ (fun _ _ => rfl)
  intro j hj
  rw [mem_Ioc] at hj
  exact ⟨j-1,mem_range.mpr (by omega),by omega⟩
def cyc (ρ : ZMod U → ℂ) (n : ℕ) := ρ n
def mean (ρ : ZMod U → ℂ) := prefixOf (cyc ρ) U / (U:ℂ)
variable [NeZero U]
theorem full (ρ : ZMod U → ℂ) : prefixOf (cyc ρ) U = mean ρ * (U:ℂ) := by
  rw [mean,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne U))]
theorem mean_bound (h : ∀ a, ‖ρ a‖ ≤ 1) : ‖mean ρ‖ ≤ 1 := by
  have hx := (show Limited (cyc ρ) from fun _ => h _).bound U
  rw [full,norm_mul,norm_natCast] at hx
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using hx)
    (show (0:ℝ)<U by exact_mod_cast NeZero.pos U)
theorem prefix_mod (ρ : ZMod U → ℂ) (N : ℕ) :
    prefixOf (cyc ρ) N = mean ρ * ((N:ℂ)-↑(N % U)) + prefixOf (cyc ρ) (N % U) := by
  have he : N = U*(N/U)+N % U := (Nat.div_add_mod N U).symm
  rw [prefix_range,he,sum_range_add,Voronoi.period_sum _ (show ∀ j, cyc ρ (j+U+1) =
    cyc ρ (j+1) from fun j => by simp [cyc,ZMod.natCast_self])]
  have hh (j : ℕ) : cyc ρ (U*(N/U)+j+1) = cyc ρ (j+1) := by simp [cyc,ZMod.natCast_self]
  simp_rw [hh]
  rw [← prefix_range,full,← prefix_range,← he]
  have hs : (N:ℂ)-↑(N % U) = (U:ℂ) * (↑(N/U):ℂ) := by
    rw [sub_eq_iff_eq_add,← Nat.cast_mul,← Nat.cast_add,← he]
  rw [hs]
  ring
theorem prefix_error (h : ∀ a, ‖ρ a‖ ≤ 1) (N : ℕ) :
    ‖prefixOf (cyc ρ) N - mean ρ * (N:ℂ)‖ ≤ 2*U := by
  rw [prefix_mod,show mean ρ * ((N:ℂ)-↑(N % U))+prefixOf (cyc ρ) (N % U)-mean ρ*N =
    prefixOf (cyc ρ) (N % U)-mean ρ*(↑(N % U):ℂ) by ring]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,norm_natCast,two_mul]
  have hv : (↑(N % U):ℝ) ≤ U := by exact_mod_cast (Nat.mod_lt N (NeZero.pos _)).le
  exact add_le_add (((show Limited (cyc ρ) from fun _ => h _).bound _).trans hv)
    ((mul_le_of_le_one_left (by positivity) (mean_bound h)).trans hv)
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Period
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
def massDiff (w : ℕ → ℂ) (u x : ℝ) :=
  prefixOf w (count (x+u)) - E u * prefixOf w (count x)
def periodCost (U : ℕ) (u : ℝ) := (2*U+3)*(1+Real.exp u)
lemma period_nn (U : ℕ) (u : ℝ) : 0 ≤ periodCost U u := by unfold periodCost;positivity
variable [NeZero U]
lemma Pattern.offset (hw : Pattern U w) : ∃ α : ℂ, ∀ x,
    ‖prefixOf w (count x)-α*E x‖ ≤ 2*U+3 := by
  obtain ⟨ρ,hρ,h⟩ := hw.residues
  refine ⟨mean ρ,fun x => ?_⟩
  have he : ‖prefixOf w (count x)-prefixOf (cyc ρ) (count x)‖ ≤ 2 := by
    by_cases hx : count x = 0
    · simp [prefixOf,hx,Ioc_self]
    unfold prefixOf
    rw [← sum_sub_distrib,sum_eq_single 1]
    · exact (norm_sub_le _ _).trans (by simpa [cyc,one_add_one_eq_two] using add_le_add (hw.le 1) (hρ (1:ℕ)))
    · intro b hb hn
      exact sub_eq_zero.mpr (h b (by have := (mem_Ioc.mp hb).1;omega))
    intro hn
    simp only [mem_Ioc] at hn
    exfalso
    exact hn ⟨by decide,Nat.pos_of_ne_zero hx⟩
  have hf : ‖mean ρ * (count x:ℂ) - mean ρ * E x‖ ≤ 1 := by
    rw [← mul_sub,norm_mul,E,← ofReal_natCast,← ofReal_sub,norm_real,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (abs_nonneg _) (mean_bound hρ)).trans ?_
    simpa using count_error le_rfl zero_le_one x
  apply (norm_sub_le_norm_sub_add_norm_sub _ (prefixOf (cyc ρ) (count x)) _).trans
  refine (add_le_add he ((norm_sub_le_norm_sub_add_norm_sub _ (mean ρ * (count x:ℂ)) _).trans
    (add_le_add (prefix_error hρ (count x)) hf))).trans_eq ?_
  ring
theorem Pattern.price (hw : Pattern U w) (u x : ℝ) :
    ‖massDiff w u x‖ ≤ periodCost U u := by
  obtain ⟨α,h⟩ := hw.offset
  rw [massDiff,show prefixOf w (count (x+u))-E u*prefixOf w (count x) =
    (prefixOf w (count (x+u))-α*E (x+u)) - E u*(prefixOf w (count x)-α*E x) by
      rw [E_add];ring,periodCost,mul_add,mul_one,mul_comm _ (Real.exp u)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,E_norm]
  exact add_le_add (h _) (mul_le_mul_of_nonneg_left (h _) (Real.exp_pos _).le)
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
theorem massDiff_const (u x : ℝ) (c : ℂ) (w : ℕ → ℂ) :
    massDiff (fun n => c*w n) u x = c*massDiff w u x := by
  simp only [massDiff,prefixOf,← mul_sum]
  ring
theorem massDiff_sum {ι : Type} (S : Finset ι) (u x : ℝ) (V : ι → ℕ → ℂ) :
    massDiff (fun n => ∑ i ∈ S, V i n) u x = ∑ i ∈ S, massDiff (V i) u x := by
  simp only [massDiff,prefixOf,mul_sum,sum_sub_distrib]
  congr 1 <;> exact sum_comm
def restrict (d : ℕ) (w : ℕ → ℂ) (n : ℕ) := if d ∣ n then w (n/d) else 0
theorem scale_count (hd : 0 < d) (x : ℝ) (w : ℕ → ℂ) :
    prefixOf (restrict d w) (count x) = prefixOf w (count (x-Real.log d)) := by
  rw [prefixOf,prefixOf,restrict_eq]
  symm
  refine sum_bij (fun j _ => d*j) ?_ (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hd h) ?_
    (fun j _ => by rw [Nat.mul_div_cancel_left _ hd])
  · intro j hj
    obtain ⟨hj,hx⟩ := mem_Ioc.mp hj
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨mul_pos hd hj,?_⟩,dvd_mul_right _ _⟩
    rw [count,Nat.le_floor_iff (Real.exp_pos _).le,Real.exp_sub,Real.exp_log (by positivity),
      le_div_iff₀ (by positivity : (0:ℝ)<d)] at hx
    rw [count,Nat.le_floor_iff (Real.exp_pos _).le,Nat.cast_mul,mul_comm]
    exact hx
  intro n hn
  obtain ⟨hn,h⟩ := mem_filter.mp hn
  obtain ⟨m,rfl⟩ := h
  obtain ⟨hm,hx⟩ := mem_Ioc.mp hn
  refine ⟨m,mem_Ioc.mpr ⟨Nat.pos_of_ne_zero (by intro he; simp [he] at hm),?_⟩,rfl⟩
  rw [count,Nat.le_floor_iff (Real.exp_pos _).le,Nat.cast_mul,mul_comm] at hx
  rw [count,Nat.le_floor_iff (Real.exp_pos _).le,Real.exp_sub,Real.exp_log (by positivity),
    le_div_iff₀ (by positivity : (0:ℝ)<d)]
  exact hx
where
  restrict_eq : (∑ i ∈ Ioc 0 (count x), restrict d w i) =
    ∑ i ∈ (Ioc 0 (count x)).filter (d ∣ ·), w (i/d) := (sum_filter _ _).symm
theorem scale_delta (hd : 0 < d) (u x : ℝ) (w : ℕ → ℂ) :
    massDiff (restrict d w) u x = massDiff w u (x-Real.log d) := by
  rw [massDiff,massDiff,scale_count hd,scale_count hd,add_sub_right_comm]
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Correction
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
def correction (q f : ℕ) :=
  ∑ d ∈ q.divisors, if d ∣ f then mu d/(d:ℂ) else 0
lemma correction_gcd (hq : 0 < q) (f : ℕ) :
    correction q f = (↑(q.gcd f).totient:ℂ)/(q.gcd f:ℕ) := by
  have hi : NeZero (q.gcd f) := ⟨(Nat.gcd_pos_of_pos_left _ hq).ne'⟩
  have he : q.divisors.filter (· ∣ f) = (q.gcd f).divisors := by
    ext d
    simp [Nat.mem_divisors,hq.ne',NeZero.ne (q.gcd f),Nat.dvd_gcd_iff]
  rw [correction,← sum_filter,he,sum_mobius]
lemma correction_bound (hq : 0 < q) (f : ℕ) : ‖correction q f‖ ≤ 1 := by
  rw [correction_gcd hq,norm_div,norm_natCast,norm_natCast,
    div_le_iff₀ (Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left f hq)),one_mul]
  exact_mod_cast (q.gcd f).totient_le
lemma correction_eq (hq : 0 < q) (hf : 0 < f) :
    correction q f = (q.totient:ℂ)*f.totient/(q*f:ℕ).totient := by
  rw [correction_gcd hq,div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.gcd_pos_of_pos_left _ hq).ne')
    (Nat.cast_ne_zero.mpr (Nat.totient_pos.mpr (mul_pos hq hf)).ne')]
  exact_mod_cast Nat.totient_gcd_mul_totient_mul q f
def cop (M f : ℕ) : ℂ := if M.Coprime f then 1 else 0
lemma cop_eq (hm : 0 < m) (f : ℕ) :
    cop m f = ∑ k ∈ m.divisors, if k ∣ f then mu k else 0 :=
  (sum_shared hm f).symm
lemma cop_bound (m f : ℕ) : ‖cop m f‖ ≤ 1 := by unfold cop;split <;> simp
lemma cop_mul (m l f : ℕ) : cop m (l*f) = cop m l * cop m f := by
  simp only [cop,Nat.coprime_mul_iff_right]
  split_ifs <;> simp_all
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Cycle
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
def filtered (q m : ℕ) (w : ℕ → ℂ) (n : ℕ) := correction q n * cop m n * w n
def swept (w : ℕ → ℂ) (d k : ℕ) :=
  restrict (d.lcm k) (fun f => w (d.lcm k * f))
lemma swept_eq (w : ℕ → ℂ) (d k n : ℕ) :
    swept w d k n = if d ∣ n ∧ k ∣ n then w n else 0 := by
  have h : d.lcm k ∣ n ↔ d ∣ n ∧ k ∣ n :=
    ⟨fun h => ⟨(Nat.dvd_lcm_left _ _).trans h,(Nat.dvd_lcm_right _ _).trans h⟩,
      fun h => Nat.lcm_dvd h.1 h.2⟩
  rw [swept,restrict]
  by_cases he : d.lcm k ∣ n
  · rw [ite_eq_left he,ite_eq_left (h.mp he),Nat.mul_div_cancel' he]
  rw [ite_eq_right he,ite_eq_right (mt h.mpr he)]
lemma filtered_eq (q : ℕ) (hm : 0 < m) (w : ℕ → ℂ) :
    filtered q m w = fun n =>
      ∑ d ∈ q.divisors, ∑ k ∈ m.divisors, (mu d/d*mu k)*swept w d k n := by
  funext n
  simp only [filtered,correction,cop_eq hm,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun d _ => sum_congr rfl fun k _ => by
    rw [swept_eq]
    by_cases hd : d ∣ n <;> by_cases hk : k ∣ n <;> simp [hd,hk]
lemma filtered_price [NeZero U] (hw : Pattern U w) (q : ℕ) (hm : 0 < m) (u x : ℝ) :
    ‖massDiff (filtered q m w) u x‖ ≤ tauD q * tauD m * periodCost U u := by
  rw [filtered_eq q hm,massDiff_sum]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_assoc]
  refine (sum_le_card_nsmul _ _ (tauD m * periodCost U u) ?_).trans_eq
    (by rw [nsmul_eq_mul];rfl)
  intro d hd
  rw [massDiff_sum]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (periodCost U u) ?_).trans_eq
    (by rw [nsmul_eq_mul];rfl))
  intro k hk
  have hl := Nat.lcm_pos (Nat.pos_of_mem_divisors hd) (Nat.pos_of_mem_divisors hk)
  rw [massDiff_const,norm_mul,swept,scale_delta hl]
  apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans ((hw.dilate hl).price _ _)
  rw [norm_mul,norm_div,norm_natCast]
  exact mul_le_one₀ ((div_le_iff₀ (Nat.cast_pos.mpr (Nat.pos_of_mem_divisors hd))).mpr
    (by rw [one_mul]; exact (mu_small _).trans (by exact_mod_cast Nat.pos_of_mem_divisors hd)))
      (norm_nonneg _) (mu_small _)
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Unequal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
def gated (q m g : ℕ) (w : ℕ → ℂ) (n : ℕ) := if n ∣ g then filtered q m w n else 0
lemma filtered_small (hw : Limited w) (hq : 0 < q) (m n : ℕ) :
    ‖filtered q m w n‖ ≤ 1 := by
  rw [filtered,norm_mul,norm_mul]
  exact mul_le_one₀ (mul_le_one₀ (correction_bound hq _) (norm_nonneg _) (cop_bound _ _))
    (norm_nonneg _) (hw n)
lemma sparse (hw : Limited w) (hq : 0 < q) (hg : g ≠ 0) (m N : ℕ) :
    ‖prefixOf (gated q m g w) N‖ ≤ tauD g := by
  rw [prefixOf,show (∑ n ∈ Ioc 0 N, gated q m g w n) =
    ∑ n ∈ (Ioc 0 N).filter (· ∣ g), filtered q m w n by rw [sum_filter];rfl]
  have hh : (Ioc 0 N).filter (· ∣ g) ⊆ g.divisors :=
    fun n hn => Nat.mem_divisors.mpr ⟨(mem_filter.mp hn).2,hg⟩
  apply (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 (fun _ _ =>
    filtered_small hw hq _ _)).trans ?_)
  rw [nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr (card_le_card hh)
lemma comparison [NeZero U] (hw : Pattern U w) (hq : 0 < q) (hm : 0 < m) (g : ℕ) (u x : ℝ) :
    ‖massDiff (gated q m g w) u x‖ ≤
    tauD q * tauD m * periodCost U u + tauD g * (1+Real.exp u) := by
  have ht := tauD_nn g
  by_cases hg : g=0
  · rw [show gated q m g w = filtered q m w from funext fun i => by simp [gated,hg]]
    exact (filtered_price hw _ hm _ _).trans (le_add_of_nonneg_right (by positivity))
  apply le_add_of_nonneg_of_le
    (mul_nonneg (mul_nonneg (tauD_nn _) (tauD_nn _)) (period_nn _ _))
  rw [massDiff,mul_add,mul_one,mul_comm _ (Real.exp u)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,E_norm]
  exact add_le_add (sparse hw.le hq hg _ _) (mul_le_mul_of_nonneg_left
    (sparse hw.le hq hg _ _) (Real.exp_pos _).le)
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Convolution
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
def scalar (e m l : ℕ) : ℂ := mu l * cop m l * (e.totient:ℂ)/(e*l:ℕ).totient
def ray (w : ℕ → ℂ) (e m g l : ℕ) := gated (e*l) m g (fun f => w (l*f))
def kernel (w : ℕ → ℂ) (e m g v : ℕ) :=
  ∑ l ∈ v.divisors, scalar e m l * ray w e m g l (v/l)
theorem prefix_rule (v N : ℕ) (hv : v ∈ Ioc 0 N) (e m g : ℕ) (w : ℕ → ℂ) :
    kernel w e m g v = ∑ l ∈ Ioc 0 N, scalar e m l * restrict l (ray w e m g l) v := by
  obtain ⟨hv,hN⟩ := mem_Ioc.mp hv
  have he : v.divisors = (Ioc 0 N).filter (· ∣ v) := by
    ext l
    rw [mem_filter,mem_Ioc,Nat.mem_divisors,and_iff_left hv.ne']
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h hv,(Nat.le_of_dvd hv h).trans hN⟩,h⟩,And.right⟩
  simp only [kernel,he,sum_filter,restrict,mul_ite,mul_zero]
theorem prefix_le {K N : ℕ} (h : K ≤ N) (e m g : ℕ) (w : ℕ → ℂ) :
    prefixOf (kernel w e m g) K = ∑ l ∈ Ioc 0 N,
      scalar e m l * prefixOf (restrict l (ray w e m g l)) K := by
  simp only [prefixOf,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun v hv => prefix_rule v N ?_ _ _ _ _
  exact mem_Ioc.mpr ⟨(mem_Ioc.mp hv).1,(mem_Ioc.mp hv).2.trans h⟩
def top (x u : ℝ) := max (count (x+u)) (count x)
lemma top_log (hl : l ∈ Ioc 0 (top x u)) : Real.log l ≤ x+max u 0 := by
  obtain ⟨hl,h⟩ := mem_Ioc.mp hl
  rw [Real.log_le_iff_le_exp (by positivity)]
  refine (Nat.cast_le.mpr h).trans ?_
  rw [top,Nat.cast_max]
  exact max_le ((count_bound _).trans (Real.exp_le_exp.mpr
    (by linarith [le_max_left u 0]))) ((count_bound _).trans
    (Real.exp_le_exp.mpr (by linarith [le_max_right u 0])))
lemma diff_rule (w : ℕ → ℂ) (e m g : ℕ) (u x : ℝ) :
    massDiff (kernel w e m g) u x =
    ∑ l ∈ Ioc 0 (top x u), scalar e m l * massDiff (ray w e m g l) u (x-Real.log l) := by
  rw [massDiff,prefix_le (le_max_left _ (count x)),
    prefix_le (le_max_right (count (x+u)) _),mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun l hl => ?_
  rw [mul_left_comm (E u),← mul_sub,← scale_delta (mem_Ioc.mp hl).1]
  rfl
lemma scalar_bound (he : 0 < e) (hl : 0 < l) (m : ℕ) :
    ‖scalar e m l‖ ≤ tauD l * Real.exp (-Real.log l) := by
  have h₁ := Nat.totient_pos.mpr he
  have h₂ := Nat.totient_pos.mpr hl
  rw [scalar,norm_div,norm_mul,norm_mul,norm_natCast,norm_natCast,
    Real.exp_neg,Real.exp_log (by positivity)]
  calc
    _ ≤ (e.totient:ℝ) / ((e.totient:ℝ)*l.totient) := by
      apply div_le_div₀ (by positivity) (mul_le_of_le_one_left (by positivity)
        (mul_le_one₀ (mu_small _) (norm_nonneg _) (cop_bound _ _))) (by positivity)
      exact_mod_cast Nat.totient_super_multiplicative e l
    _ ≤ _ := by
      rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left (totient_weight l hl)
        (Nat.cast_nonneg e.totient)).trans_eq (by ring)
end GLPrime.Eisen.Higher.Quadrature
end
end

-- Weights.Price
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Higher.Quadrature
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Complex MeasureTheory
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Weyl GapAnalysis
variable {Δ₀ : Quartic.Datum} [Λ : Setting Δ₀]
variable {x y z t u r s v a b η C D σ ε : ℝ} {l g d e j k f U V H R X Y : ℕ}
open Quartic (tauD tauD_nn totient_weight)
open Quartic.Select (mu mu_small sum_shared sum_mobius)
variable {w : ℕ → ℂ} {ρ : ZMod U → ℂ}
variable [NeZero U]
def cost (B : ℝ) (U : ℕ) (u : ℝ) :=
  B^2 * periodCost U u + B*(1+Real.exp u)
lemma cost_nn {B : ℝ} (hB : 0 ≤ B) (U : ℕ) (u : ℝ) :
    0 ≤ cost B U u := add_nonneg (mul_nonneg (sq_nonneg _) (period_nn _ _)) (by positivity)
lemma pointwise (hc : Controlled ε C) (hε : 0 ≤ ε) (hw : Pattern U w) (he : 0 < e)
    (hm : 0 < m) (hn : 0 < n) (neg : Bool) (u x : ℝ) (hl : 0 < l) :
    ‖massDiff (ray w e (m*n) (gap neg m n) l) u x‖ ≤ cost C U u *
      Real.exp (ε*(Real.log 2+Real.log e+(Real.log m+Real.log n)+Real.log l)) := by
  have hC := zero_le_one.trans hc.1
  apply (comparison (hw.dilate hl) (mul_pos he hl) (mul_pos hm hn) (gap neg m n) u x).trans
  rw [cost,add_mul]
  refine add_le_add ?_ ?_
  · apply (mul_le_mul_of_nonneg_right (mul_le_mul (hc.2 _) (hc.2 _)
      (tauD_nn _) (by positivity)) (period_nn _ _)).trans
    rw [mul_mul_mul_comm C _ C,← sq,← Real.exp_add,mul_right_comm (C^2),
      Nat.cast_mul,Nat.cast_mul,Real.log_mul (by positivity : (e:ℝ) ≠ 0) (by positivity),
      Real.log_mul (by positivity : (m:ℝ) ≠ 0) (by positivity)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (mul_nonneg (sq_nonneg _) (period_nn _ _))
    linarith [mul_nonneg hε (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]
  apply (mul_le_mul_of_nonneg_right (hc.2 _) (by positivity : 0 ≤ 1+Real.exp u)).trans
  rw [mul_right_comm]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ?_ hε)) (by positivity)
  linarith [gap_log neg hm hn,Real.log_natCast_nonneg e,Real.log_natCast_nonneg l]
lemma individual (hc : Controlled ε C) (hε : 0 ≤ ε) (hw : Pattern U w) (he : 0 < e)
    (hm : 0 < m) (hn : 0 < n) (neg : Bool) (hη : 0 ≤ η) (hl : l ∈ Ioc 0 (top x u)) :
    ‖scalar e (m*n) l * massDiff (ray w e (m*n) (gap neg m n) l) u (x-Real.log l)‖ ≤
      (C * cost C U u * Real.exp (ε*Real.log 2+η*max u 0)) *
      Real.exp (ε*(Real.log e+Real.log m+Real.log n)) * Real.exp (η*x) *
      fade (1+η-2*ε) l := by
  have hC := zero_le_one.trans hc.1
  have ht := cost_nn hC U u
  have hs := (scalar_bound he (mem_Ioc.mp hl).1 (m*n)).trans
    (mul_le_mul_of_nonneg_right (hc.2 _) (Real.exp_pos _).le)
  rw [norm_mul]
  apply (mul_le_mul hs (pointwise hc hε hw he hm hn neg u (x-Real.log l) (mem_Ioc.mp hl).1)
    (norm_nonneg _) (by positivity)).trans
  rw [mul_assoc C,mul_mul_mul_comm C _ (cost C U u)]
  simp only [fade,mul_assoc (C * cost C U u),
    ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  linarith [mul_le_mul_of_nonneg_left (top_log hl) hη]
end GLPrime.Eisen.Higher.Quadrature
end
end

end Ogp01AnglesTypicalProof
