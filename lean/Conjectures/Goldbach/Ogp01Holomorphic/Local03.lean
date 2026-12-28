import Conjectures.Goldbach.Ms01VaalerSelbergChebyshevSatoTateSandwich
import Conjectures.Goldbach.Ogp01Maass
import Conjectures.Goldbach.Ogp06LocalLaw.Invert.Actual
import Conjectures.Goldbach.Ogp06ModelDivisor.Joint.Sieve
import Conjectures.Goldbach.Ogp06ModelSquare.ZGroup022
import Conjectures.Goldbach.Ogp01Holomorphic.Local00
import Conjectures.Goldbach.Ogp01Holomorphic.Local01
import Conjectures.Goldbach.Ogp01Holomorphic.Local02
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
import Mathlib
-- SPDX-License-Identifier: Apache-2.0
-- Includes adaptations of Goldbach-Proofs and OpenAI math 0364b3e06d for v4.36.
-- Line.LocalBound
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Satake
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP HolShift GLPrime.Mass
variable {k f : ℕ} {χ : DirichletCharacter ℂ N} {ψ : DirichletCharacter ℂ q}
  {θ : ℕ → ℝ} {ζ : ℂ → ℂ} {Q : Quad f}
lemma sym_even (N k : ℕ) (a : ℕ → ℂ) (n p : ℕ) :
    sym N k a (2*n) (1:DirichletCharacter ℂ 1) p =
    if p.Prime ∧ ¬p ∣ N then (P (absolute k a p) (2*n):ℂ) else 0 := by
  simp only [sym,term,Nat.mul_mod_right,pow_zero,mul_one,DirichletCharacter.modOne_eq_one']
end GLPrime.Line.Satake
end
end
-- Series.Sparse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
open Satake
lemma norm_mult (f : Form N k χ a) (hc : n.Coprime m) :
    normalized k a (n*m) = normalized k a n * normalized k a m := by
  rw [normalized,normalized,normalized,f.mul n m hc,Nat.cast_mul,Real.mul_rpow (by positivity)
    (by positivity),Complex.ofReal_mul,div_mul_div_comm]
lemma normalized_power (k n m : ℕ) (a : ℕ → ℂ) :
    normalized k a (n^m) = a (n^m) / (↑((n:ℝ)^(((k:ℝ)-1)/2)):ℂ)^m := by
  rw [normalized,Nat.cast_pow,← Complex.ofReal_pow,← Real.rpow_mul_natCast (by positivity),
    mul_comm,Real.rpow_natCast_mul (by positivity)]
lemma normalized_rec (f : Form N k χ a) (hp : p.Prime) (j : ℕ) :
    normalized k a (p^(j+2)) =
      normalized k a p * normalized k a (p^(j+1)) - χ p * normalized k a (p^j) := by
  let u := (p:ℝ)^(((k:ℝ)-1)/2)
  have h : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hu : (u:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos h _).ne'
  have hv : (p:ℂ)^(k-1) = (u:ℂ)^2 := by
    rw [← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_pow]
    unfold u
    rw [← Real.rpow_mul_natCast h.le,← Real.rpow_natCast (p:ℝ) (k-1),
      Nat.cast_sub (by have := f.weight;omega),Nat.cast_one]
    norm_num
  rw [normalized_power,normalized_power,normalized_power,normalized,f.recursion hp,hv]
  change (a p * a (p^(j+1)) - χ p * (u:ℂ)^2 * a (p^j)) / (u:ℂ)^(j+2) =
    a p / (u:ℂ) * (a (p^(j+1))/(u:ℂ)^(j+1)) - χ p * (a (p^j)/(u:ℂ)^j)
  rw [pow_succ,pow_succ]
  field_simp
  ring
lemma phase (f : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N) :
    ∃ z : ℂ, ‖z‖ = 1 ∧ z^2 = χ p ∧ normalized k a p = (HolShift.absolute k a p:ℂ)*z := by
  have hc := hp.coprime_iff_not_dvd.mpr hd
  have hy : ‖χ p‖ = 1 := χ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hc).unit
  let v := normalized k a p
  change ∃ z : ℂ, ‖z‖ = 1 ∧ z^2 = χ p ∧ v = (‖v‖:ℂ)*z
  by_cases hv : v = 0
  · obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (χ p) (by decide : 0 < 2)
    have he : ‖z‖^2 = 1 := by rw [← norm_pow,hz,hy]
    exact ⟨z,by nlinarith [norm_nonneg z],hz,by simp [hv]⟩
  have hu : v = χ p * conj v := by
    unfold v
    rw [normalized,map_div₀,Complex.conj_ofReal,← mul_div_assoc,← OGP.Model.self_dual f hp hc]
  have hh := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
  refine ⟨v/(‖v‖:ℂ),?_,?_,(mul_div_cancel₀ _ hh).symm⟩
  · rw [norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),div_self
      (norm_ne_zero_iff.mpr hv)]
  rw [div_pow,div_eq_iff (pow_ne_zero _ hh),← Complex.ofReal_pow,
    ← Complex.normSq_eq_norm_sq,← Complex.mul_conj,sq,mul_left_comm,← hu]
lemma P_power (f : Form N k χ a) (hp : p.Prime) (hz : z^2 = χ p)
    (he : normalized k a p = (HolShift.absolute k a p:ℂ)*z) (m : ℕ) :
    normalized k a (p^m) = (Satake.P (HolShift.absolute k a p) m:ℂ) * z^m := by
  induction m using Nat.twoStepInduction with
  | zero => simp [Satake.P,normalized,f.one]
  | one => simpa [Satake.P] using he
  | more n h₁ h₂ =>
    rw [normalized_rec f hp,h₂,h₁,he,← hz,Satake.P]
    push_cast
    ring
lemma abs_power (f : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N) (m : ℕ) :
    HolShift.absolute k a (p^m) = |Satake.P (HolShift.absolute k a p) m| := by
  obtain ⟨z,hz,hu,he⟩ := phase f hp hd
  rw [HolShift.absolute,P_power f hp hu he,norm_mul,norm_pow,hz,one_pow,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
lemma sym_coefficient (f : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N) (m : ℕ)
    (ψ : DirichletCharacter ℂ q) :
    sym N k a m ψ p = normalized k a (p^m) * (χ p)⁻¹^(m/2) * ψ p := by
  obtain ⟨z,hz,hu,he⟩ := phase f hp hd
  have hv : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz];norm_num)
  have hh := Nat.mod_add_div m 2
  rw [sym,ite_eq_left (And.intro hp hd),he]
  have hs := signed m (HolShift.absolute k a p) z
  rw [abs_of_nonneg (HolShift.absolute_nn _ _ _)] at hs
  rw [hs,P_power f hp hu he,← hu,inv_pow,← pow_mul]
  have h : z^m = z^(m % 2)*z^(2*(m/2)) := by rw [← pow_add,hh]
  rw [h]
  field_simp
end GLPrime.Line.Series
end
end
-- Series.Divisor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
open Conjectures.Goldbach.Ogp12DiagonalWeighted_aux
lemma divisor_summable (h : ∀ n, ‖a n‖ ≤ tau n ^ m) (hs : 1 < s.re) :
    LSeriesSummable a s := by
  let δ := (s.re-1)/2
  have hδ : 0 < δ := by unfold δ;linarith
  apply LSeriesSummable_of_sum_norm_bigO _ (by positivity : 0 ≤ 1+δ) (by unfold δ;linarith)
  refine Asymptotics.isBigO_iff.mpr ⟨1,?_⟩
  let l := (2:ℕ)^m
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (Mass.saving hδ ((2:ℝ)^l) l),tendsto_natCast_atTop_atTop.eventually
      (Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)),
    eventually_ge_atTop 1] with n hn hh hv
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hv
  have hu := tau_moment hn' m
  rw [Nat.floor_natCast] at hu
  rw [one_mul,Real.norm_of_nonneg (sum_nonneg (fun i _ => norm_nonneg _)),
    Real.norm_of_nonneg (by positivity),Real.rpow_add (zero_lt_one.trans_le hn'),Real.rpow_one]
  refine (sum_le_sum (fun i _ => h i)).trans (hu.trans (mul_le_mul_of_nonneg_left ?_
    (Nat.cast_nonneg n)))
  have hv : 1 + log n ≤ 2*log n := by linarith
  have hl := pow_le_pow_left₀ (by linarith) hv l
  rw [mul_pow] at hl
  exact hl.trans hn
lemma divisor_bound (ha : a 0 = 0) (hm : ∀ n j : ℕ, n.Coprime j → a (n*j) = a n*a j)
    (h : ∀ p : ℕ, p.Prime → ∀ j : ℕ, ‖a (p^j)‖ ≤ ((j:ℝ)+1)^m)
    (n : ℕ) : ‖a n‖ ≤ tau n ^ m := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => rw [ha,norm_zero];unfold tau;positivity
  | prime_pow p j hp =>
    simpa [tau,Nat.divisors_prime_pow hp] using h p hp j
  | coprime n l _ _ hc ih jh =>
    rw [hm n l hc,norm_mul,show tau (n*l) = tau n * tau l by
      rw [tau,tau,tau,hc.card_divisors_mul,Nat.cast_mul],mul_pow]
    exact mul_le_mul ih jh (norm_nonneg _) ((norm_nonneg _).trans ih)
lemma polynomial_euler (h0 : a 0 = 0) (h1 : a 1 = 1)
    (hm : ∀ n j : ℕ, n.Coprime j → a (n*j) = a n*a j)
    (h : ∀ p : ℕ, p.Prime → ∀ j : ℕ, ‖a (p^j)‖ ≤ (j:ℝ)*m+1)
    (hs : ∀ p : ℕ, p.Prime → (p:ℝ) < (4*((m:ℝ)+1))^2 → ∀ j : ℕ, 0 < j → a (p^j) = 0) :
    Euler a ((m:ℝ)+1) := by
  refine ⟨by simp,h0,h1,hm,fun p hp j => (h p hp j).trans ?_,hs,
    fun _ hx => divisor_summable (m:=m) (divisor_bound h0 hm ?_) hx⟩
  · simpa only [add_comm] using one_add_mul_le_pow (by linarith [Nat.cast_nonneg (α:=ℝ) m] : -2 ≤ (m:ℝ)) j
  intro p hp j
  refine (h p hp j).trans ?_
  simpa only [mul_comm (j:ℝ),add_comm] using one_add_mul_le_pow (by linarith [Nat.cast_nonneg (α:=ℝ) j] : -2 ≤ (j:ℝ)) m
end GLPrime.Line.Series
end
end
-- Series.PowerMean
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
def size (K : ℝ) (j m : ℕ) := K*((m:ℝ)+1)^j
def allowance (D : ℝ) (q : ℕ) := exp (D*(1+log (q+1)))
end GLPrime.Line.Series
end
end
-- Series.Polynomial
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
variable {g h' : ℕ → ℝ}
def Controlled (g : ℕ → ℝ) :=
  (∀ m, 0 ≤ g m) ∧ ∃ K : ℝ, ∃ j : ℕ, 0 < K ∧ ∀ m, g m ≤ size K j m
lemma Controlled.const (h : 0 ≤ C) : Controlled (fun _ => C) :=
  ⟨fun _ => h,C+1,0,by linarith,fun m => by simp [size]⟩
lemma Controlled.shift : Controlled (fun m => (m:ℝ)+1) :=
  ⟨fun _ => by positivity,1,1,one_pos,fun m => by simp [size]⟩
lemma Controlled.mul (h : Controlled g) (k : Controlled h') :
    Controlled (fun m => g m * h' m) := by
  obtain ⟨h₀,B,l,hB,h₁⟩ := h
  obtain ⟨h₂,C,j,hC,h₃⟩ := k
  refine ⟨fun m => mul_nonneg (h₀ m) (h₂ m),B*C,l+j,by positivity,fun m => ?_⟩
  refine (mul_le_mul (h₁ m) (h₃ m) (h₂ m) ((h₀ m).trans (h₁ m))).trans_eq ?_
  rw [size,size,size,pow_add];ring
lemma Controlled.add (h : Controlled g) (k : Controlled h') :
    Controlled (fun m => g m + h' m) := by
  obtain ⟨h₀,B,l,hB,h₁⟩ := h
  obtain ⟨h₂,C,j,hC,h₃⟩ := k
  refine ⟨fun m => add_nonneg (h₀ m) (h₂ m),B+C,l+j,by positivity,fun m => ?_⟩
  rw [size,add_mul]
  refine (add_le_add (h₁ m) (h₃ m)).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (Nat.le_add_right _ _)) hB.le
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by simp) (Nat.le_add_left _ _)) hC.le
lemma Controlled.pow (h : Controlled g) (l : ℕ) : Controlled (fun m => g m ^ l) := by
  induction l with
  | zero => simp only [pow_zero]; exact const zero_le_one
  | succ l ih => simpa only [pow_succ] using ih.mul h
lemma Controlled.mono (h : Controlled g) (h₀ : ∀ m, 0 ≤ h' m) (hb : ∀ m, h' m ≤ g m) :
    Controlled h' := by
  obtain ⟨_,B,l,hB,h₁⟩ := h
  exact ⟨h₀,B,l,hB,fun m => (hb m).trans (h₁ m)⟩
lemma Controlled.budget (h : Controlled g) : Controlled (fun m => Series.budget (g m)) :=
  ((const (by norm_num : (0:ℝ) ≤ 6)).mul (h.pow 2)).mul
    (const (tsum_nonneg (fun _ => by positivity)))
end GLPrime.Line.Series
end
end
-- Series.Uniform
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open OGP
variable {k P : ℕ} {χ : DirichletCharacter ℂ N} {θ : ℕ → ℝ} {ζ : ℂ → ℂ}
lemma allowance_le (hP : 0 < P) (hD : 0 ≤ D) (q : ℕ) (t : ℝ) :
    allowance D (P*q) ≤ exp (D*(1+log P)*toll q t) := by
  have hv : (P:ℝ)*q+1 ≤ P*(q+1:ℝ) := by
    linarith [show (1:ℝ) ≤ P by exact_mod_cast hP]
  have ht := Real.log_le_log (by positivity) hv
  rw [Real.log_mul (by positivity) (by positivity)] at ht
  have hs : 1 + log (q+1) ≤ toll q t := by
    rw [toll]
    exact le_add_of_nonneg_right (Real.log_nonneg (by linarith [abs_nonneg t]))
  rw [allowance,Nat.cast_mul,mul_assoc D]
  refine Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hD)
  linarith [le_mul_of_one_le_right (Real.log_natCast_nonneg P) (toll_base q t)]
def coverCost (D Z : ℝ) := 20*D+D*(1+Z)+2
lemma Saving.uniform (h : Saving a 0 (1/D) (allowance D (P*q))) (hP : 0 < P)
    (hD : 4 ≤ D) : Covered (value a 0 false) (1/D) (coverCost D (log P)) q := by
  intro s hs
  have hd := h.pos
  have hD' : 0 < D := by linarith
  have hB := h.nn
  have hl := hs.1
  refine ⟨h.value_analytic (by linarith),(h.value_le false hs).trans ?_⟩
  have hn : 1+‖s‖ ≤ 2*(2+|s.im|) := by
    have hv : |s.re| ≤ 2 := abs_le.mpr ⟨by linarith [h.small],hs.2⟩
    linarith [Complex.norm_le_abs_re_add_abs_im s,abs_nonneg s.im]
  have hv := allowance_le hP hD'.le q s.im
  have hu := const_exp (by positivity : 0 ≤ 20*D) q s.im
  refine le_trans (b := 20*D*allowance D (P*q)*(2+|s.im|)^2) ?_ ?_
  · refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn 2)
      (by positivity : 0 ≤ 5*allowance D (P*q)/(1/D))).trans_eq ?_
    rw [one_div,div_inv_eq_mul];ring
  refine (mul_le_mul (mul_le_mul hu hv hB (Real.exp_pos _).le)
    (pow_le_pow_left₀ (by positivity) (t_exp q s.im) 2) (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add,coverCost]
  push_cast
  congr 1
  ring
lemma Euler.uniform (ha : Euler a A) (h : Saving a 0 (1/D) (allowance D (P*q)))
    (hP : 0 < P) (hD : 4 ≤ D) : Model (selected a) (1/D) (coverCost D (log P)+budget A) q := by
  have hd := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hD
  refine ⟨_,(h.uniform hP hD).mul (ha.remove hd),fun s hs => ?_⟩
  rw [Pi.mul_apply,value_eq h (fun _ => rfl) hs (ha.converges s hs),factor,
    ha.expansion hs,Function.comp_apply,Pi.neg_apply]
  simp [← Complex.exp_add]
def price (D Z A B : ℝ) := coverCost D Z + budget A + 2*(Z+1)*(B+A)
def total (D Z A B : ℝ) := D * (2*price D Z A B+4*B*D+1)
lemma price_nn (hD : 0 ≤ D) (hZ : 0 ≤ x) (ha : 0 ≤ A) (hb : 0 ≤ B) :
    0 ≤ price D x A B := by
  have := budget_nn A
  unfold price coverCost
  positivity
lemma total_poly {D Z A B : ℕ → ℝ} (hD : Controlled D) (hZ : Controlled Z)
    (ha : Controlled A) (hb : Controlled B) : Controlled fun m => total (D m) (Z m) (A m) (B m) := by
  have h₁ := Controlled.const (by norm_num : (0:ℝ) ≤ 1)
  have h₂ := Controlled.const (by norm_num : (0:ℝ) ≤ 2)
  have h₄ := Controlled.const (by norm_num : (0:ℝ) ≤ 4)
  have h₂₀ := Controlled.const (by norm_num : (0:ℝ) ≤ 20)
  have h₃ := ((h₂₀.mul hD).add (hD.mul (h₁.add hZ))).add h₂
  have h₅ := (h₃.add ha.budget).add ((h₂.mul (hZ.add h₁)).mul (hb.add ha))
  exact hD.mul (((h₂.mul h₅).add ((h₄.mul hb).mul hD)).add h₁)
lemma Euler.flexible (ha : Euler a A) (h : Saving a 0 (1/D) (allowance D (P*q)))
    (hP : 0 < P) (hD : 4 ≤ D) (hq : 0 < q) (hb : ∀ n, ‖b n‖ ≤ B)
    (hp : ∀ n : ℕ, ¬n.Prime → b n = 0)
    (he : ∀ n, n ∉ (P*q).primeFactors → selected a n = b n)
    (hk : total D (log P) A B ≤ size K j m) : Flexible b K j m q := by
  have hd := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hD
  have hD' : 0 < D := by linarith
  have hv := (ha.uniform h hP hD).change hd hP hq ha.bounded hb he
  have hu := price_nn hD'.le (Real.log_natCast_nonneg P) ha.pos.le
    ((norm_nonneg _).trans (hb 0))
  refine hv.flexible h.pos h.small hu hb hp ?_
  rw [one_div,div_inv_eq_mul,inv_mul_eq_div,le_div_iff₀ hD',mul_comm _ D]
  exact hk
end GLPrime.Line.Series
end
end
-- Dihedral.Decay
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {g : ℍ → ℂ} {γ : SL(2, ℤ)} {τ : ℍ}
open Function Metric
lemma vanishing_disk {F : ℂ → ℂ} (hd : DifferentiableOn ℂ F (ball 0 1))
    (h₀ : F 0 = 0) (hr : 0 < r) (hr' : r < 1)
    (h : ∀ w : ℂ, ‖w‖ = r → ‖F w‖ ≤ B) (hz : ‖z‖ < r) :
    ‖F z‖ ≤ ‖z‖ * (B/r) := by
  have hu (w : ℂ) : ‖w‖ * ‖dslope F 0 w‖ = ‖F w‖ := by
    simpa only [sub_zero,h₀,norm_smul] using congrArg norm (sub_smul_dslope F 0 w)
  have hv := (Complex.differentiableOn_dslope
    (ball_mem_nhds (0:ℂ) (by norm_num : (0:ℝ) < 1))).mpr hd
  rw [← hu]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hs := hv.mono (closedBall_subset_ball hr' (x:=(0:ℂ)))
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    (hs.diffContOnCl_ball subset_rfl) ?_ (subset_closure (mem_ball_zero_iff.mpr hz))
  intro w hw
  have hw' := mem_sphere_zero_iff_norm.mp (frontier_ball_subset_sphere hw)
  rw [le_div_iff₀' hr,← hw',hu]
  exact h w hw'
lemma decay (hM : 0 < x) (hp : Periodic (g ∘ ofComplex) (x:ℂ)) (hd : MDiff g)
    (hc : IsZeroAtImInfty g) (h : ∀ z : ℍ, z.im = 1/4 → ‖g z‖ ≤ B)
    (ht : 1/2 ≤ τ.im) :
    ‖g τ‖ ≤ exp (-2*π*τ.im/x) * (B / exp (-2*π*(1/4)/x)) := by
  let F := cuspFunction x g
  let r := exp (-2*π*(1/4)/x)
  have hr : 0 < r := Real.exp_pos _
  have hr' : r < 1 := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos
    (by nlinarith [Real.pi_pos]) hM)
  have hz : ‖Periodic.qParam x τ‖ < r :=
    (Periodic.norm_qParam_lt_iff hM _ _).mpr (by rw [coe_im];linarith)
  have hh (w : ℂ) (hw : ‖w‖ = r) : ‖F w‖ ≤ B := by
    have hn := norm_pos_iff.mp (hr.trans_eq hw.symm)
    have hu : (Periodic.invQParam x w).im = 1/4 := by
      rw [Periodic.im_invQParam,hw]
      unfold r
      rw [Real.log_exp]
      field_simp
    let t : ℍ := ⟨Periodic.invQParam x w,by rw [hu];norm_num⟩
    have he : Periodic.qParam x t = w := Periodic.qParam_right_inv hM.ne' hn
    rw [show F w = g t by rw [← he];exact eq_cuspFunction t hM.ne' hp]
    exact h t hu
  have he := vanishing_disk (differentiableOn_cuspFunction_ball hM hp hd hc.isBoundedAtImInfty)
    (hc.cuspFunction_apply_zero hM) hr hr' hh hz
  rw [eq_cuspFunction τ hM.ne' hp,Periodic.norm_qParam,coe_im] at he
  exact he
end GLPrime.Dihedral
end
end
-- Dihedral.Slash
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {g : ℍ → ℂ} {γ : SL(2, ℤ)} {τ : ℍ}
open ModularGroup
def slide (k : ℕ) (a : ℕ → ℂ) (γ : SL(2, ℤ)) := waveFun a ∣[(k:ℤ)] γ
lemma slide_inv (hf : Form N k χ a) (hγ : γ ∈ Gamma N) :
    waveFun a ∣[(k:ℤ)] γ = waveFun a := by
  rw [hf.slash_char γ (Gamma0_mem.mpr (Gamma_mem.mp hγ).2.2.1),
    (Gamma_mem.mp hγ).2.2.2,map_one,one_smul]
lemma slide_shift (g : ℍ → ℂ) (k : ℕ) (n : ℤ) (τ : ℍ) :
    (g ∣[(k:ℤ)] (T^n)) τ = g ((n:ℝ) +ᵥ τ) := by
  rw [SL_slash_apply,modular_T_zpow_smul]
  have hd : denom (T^n : SL(2, ℤ)) τ = 1 := by
    change (↑(((T^n) 1 0:ℤ):ℝ):ℂ)*τ + (↑(((T^n) 1 1:ℤ):ℝ):ℂ) = 1
    rw [coe_T_zpow]
    simp
  rw [hd,one_zpow,mul_one]
lemma slide_period (hf : Form N k χ a) (γ : SL(2, ℤ)) :
    Function.Periodic (slide k a γ ∘ ofComplex) ((N:ℝ):ℂ) := by
  have ht : T^(N:ℤ) ∈ Gamma N := by
    simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma N N (dvd_refl _)
  have hv := (Gamma_normal N).conj_mem _ ht γ
  apply periodic_comp_ofComplex
  intro τ
  have he : slide k a γ ∣[(k:ℤ)] (T^(N:ℤ)) = slide k a γ := by
    rw [slide,← SlashAction.slash_mul,show γ*T^(N:ℤ) = (γ*T^(N:ℤ)*γ⁻¹)*γ by group,
      SlashAction.slash_mul,slide_inv hf hv]
  simpa only [slide_shift,Int.cast_natCast] using congrFun he τ
lemma slide_holo (hf : Form N k χ a) (γ : SL(2, ℤ)) : MDiff (slide k a γ) :=
  hf.wave.holo.slash _ (γ:GL (Fin 2) ℝ)
lemma reps (hN : 0 < N) :
    ∃ S : Finset SL(2, ℤ), ∀ γ : SL(2, ℤ), ∃ σ ∈ S, γ*σ⁻¹ ∈ Gamma N := by
  let _ : NeZero N := ⟨hN.ne'⟩
  let G := Gamma N
  have _ : Fintype (SL(2, ℤ) ⧸ G) := Subgroup.fintypeQuotientOfFiniteIndex
  refine ⟨univ.image (fun c : SL(2, ℤ) ⧸ G => c.out⁻¹),fun γ => ?_⟩
  let c : SL(2, ℤ) ⧸ G := QuotientGroup.mk γ⁻¹
  refine ⟨c.out⁻¹,mem_image.mpr ⟨c,mem_univ _,rfl⟩,?_⟩
  have he : (QuotientGroup.mk γ⁻¹ : SL(2, ℤ) ⧸ G) = QuotientGroup.mk c.out :=
    c.out_eq.symm
  rw [QuotientGroup.eq,inv_inv] at he
  rwa [inv_inv]
lemma slide_eq (hf : Form N k χ a) {σ : SL(2, ℤ)} (hh : γ*σ⁻¹ ∈ Gamma N) :
    slide k a γ = slide k a σ := by
  unfold slide
  rw [← inv_mul_cancel_right γ σ,SlashAction.slash_mul,slide_inv hf hh]
lemma slide_line (γ : SL(2, ℤ)) (ht : τ.im = 1/4) :
    ∃ (σ : SL(2, ℤ)) (x : ℝ), x ∈ Set.Icc (0:ℝ) 1 ∧
      slide k a γ τ = slide k a σ (line (1/4) (by norm_num) x) := by
  let n := ⌊τ.re⌋
  refine ⟨γ*T^n,Int.fract τ.re,⟨Int.fract_nonneg _ ,(Int.fract_lt_one _).le⟩,?_⟩
  have hh : (n:ℝ) +ᵥ line (1/4) (by norm_num) (Int.fract τ.re) = τ := by
    refine ext_re_im ?_ ?_
    · rw [← coe_re,coe_vadd]
      simp [line,n,add_comm]
    rw [← coe_im,coe_vadd]
    simp [line,ht]
  rw [slide,slide,SlashAction.slash_mul,slide_shift,hh]
end GLPrime.Dihedral
end
end
-- Dihedral.Band
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {g : ℍ → ℂ} {γ : SL(2, ℤ)} {τ : ℍ}
lemma rpow_exp (hr : 0 < r) (hy : 0 < y) (hx : 0 ≤ x) :
    y^x ≤ exp (r*y + x^2/r) := by
  rw [Real.rpow_def_of_pos hy,Real.exp_le_exp]
  have hu := Real.log_le_rpow_div hy.le (by norm_num : (0:ℝ) < 1/2)
  rw [← Real.sqrt_eq_rpow] at hu
  rw [add_comm (r*y),← sub_le_iff_le_add,le_div_iff₀ hr]
  nlinarith only [sq_nonneg (r*Real.sqrt y-x),congrArg (fun v => r^2*v) (Real.sq_sqrt hy.le),
    mul_le_mul_of_nonneg_right hu (mul_nonneg hx hr.le)]
lemma coefficient_exp (hf : Form N k χ a) (ha : ∀ n : ℕ, ‖normalized k a n‖ ≤ n)
    (hr : 0 < r) (hn : 0 < n) : ‖a n‖ ≤ exp (r*n+(k:ℝ)^2/r) := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hl := zero_lt_one.trans_le hn'
  have ht := ha n
  rw [normalized,norm_div,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    div_le_iff₀ (by positivity),mul_comm (n:ℝ),← Real.rpow_add_one hl.ne'] at ht
  exact ht.trans ((Real.rpow_le_rpow_of_exponent_le hn'
    (show ((k:ℝ)-1)/2+1 ≤ k by
      linarith [show (2:ℝ) ≤ k by exact_mod_cast hf.weight])).trans
    (rpow_exp hr hl (Nat.cast_nonneg _)))
lemma exp_height (ht : 0 < t) (k : ℕ) (hy : 0 < y) :
    y^((k:ℝ)/2) ≤ exp (t*y+(k:ℝ)^2/t) := by
  refine (rpow_exp ht hy (by positivity : 0 ≤ (k:ℝ)/2)).trans ?_
  exact Real.exp_le_exp.mpr (add_le_add le_rfl (div_le_div_of_nonneg_right
    (by nlinarith) ht.le))
def bill (r : ℝ) (k : ℕ) := (k:ℝ)^2/r + (k:ℝ)^2
lemma term_bound (hf : Form N k χ a) (ha : ∀ n : ℕ, ‖normalized k a n‖ ≤ n)
    (hr : 0 < r) (hτ : r ≤ τ.im) (n : ℕ) :
    ‖term a τ n‖ * τ.im^((k:ℝ)/2) ≤ exp (bill r k) * exp (-r) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · rw [term,hf.zero,zero_mul,norm_zero,zero_mul]
    positivity
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [term_eq,smul_eq_mul,norm_mul,norm_pow,Function.Periodic.norm_qParam,coe_im,div_one,
    ← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add]
  refine (mul_le_mul (mul_le_mul_of_nonneg_right (coefficient_exp hf ha hr hn)
    (Real.exp_pos _).le) (exp_height one_pos k τ.im_pos) (by positivity) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp,bill,div_one]
  have ht := le_mul_of_one_le_left τ.im_pos.le hn'
  linarith only [mul_le_mul_of_nonneg_left hτ (Nat.cast_nonneg n),ht,τ.im_pos,
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le
      (mul_nonneg (Nat.cast_nonneg n) τ.im_pos.le)]
def tail (r : ℝ) := (1-exp (-r))⁻¹
lemma tail_pos (hr : 0 < r) : 0 < tail r :=
  inv_pos.mpr (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
lemma band (hf : Form N k χ a) (ha : ∀ n : ℕ, ‖normalized k a n‖ ≤ n)
    (hr : 0 < r) (hτ : r ≤ τ.im) :
    ‖waveFun a τ‖ * τ.im^((k:ℝ)/2) ≤ exp (bill r k + tail r) := by
  have he := hasSum_geometric_of_lt_one (Real.exp_pos (-r)).le
    (Real.exp_lt_one_iff.mpr (by linarith : -r < 0))
  rw [waveFun,series,Real.exp_add]
  refine (mul_le_mul_of_nonneg_right (norm_tsum_le_tsum_norm (hf.summ _ τ.im_pos).norm)
    (by positivity : 0 ≤ τ.im^((k:ℝ)/2))).trans ?_
  refine (hasSum_le (term_bound hf ha hr hτ) ((hf.summ _ τ.im_pos).norm.hasSum.mul_right _)
    (he.mul_left (exp (bill r k)))).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  change tail r ≤ _
  linarith [Real.add_one_le_exp (tail r)]
end GLPrime.Dihedral
end
end
-- Dihedral.Height
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {g : ℍ → ℂ} {γ : SL(2, ℤ)} {τ : ℍ}
lemma slide_norm (k : ℕ) (a : ℕ → ℂ) (γ : SL(2, ℤ)) (τ : ℍ) :
    ‖slide k a γ τ‖ * τ.im^((k:ℝ)/2) =
    ‖waveFun a (γ • τ)‖ * (γ • τ).im^((k:ℝ)/2) := by
  have he (x : ℝ) (hx : 0 < x) : (x^((k:ℝ)/2))^2 = x^k := by
    rw [← Real.rpow_mul_natCast hx.le,Nat.cast_ofNat,div_mul_cancel₀ _ (by norm_num),
      Real.rpow_natCast]
  apply (sq_eq_sq₀ (by have := τ.im_pos;positivity)
    (by have := (γ • τ).im_pos;positivity)).mp
  rw [mul_pow,mul_pow,he _ τ.im_pos,he _ (γ • τ).im_pos]
  exact Form.slash_energy γ τ
def stripe (x : ℝ) := line (1/4) (by norm_num) x
lemma height_pos (S : Finset SL(2, ℤ)) :
    ∃ r : ℝ, 0 < r ∧ ∀ γ ∈ S, ∀ x ∈ Set.Icc (0:ℝ) 1, r ≤ (γ • stripe x).im := by
  induction S using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert σ S h ih =>
    obtain ⟨r,hr,hv⟩ := ih
    have hc : Continuous (fun x : ℝ => (σ • stripe x).im) := by
      have : Continuous stripe := line_continuous (1/4) (by norm_num)
      exact UpperHalfPlane.continuous_im.comp ((continuous_const_smul (σ:GL (Fin 2) ℝ)).comp this)
    obtain ⟨z,_,hz⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr (show (0:ℝ) ≤ 1 by norm_num)) hc.continuousOn
    refine ⟨min r (σ • stripe z).im,lt_min hr (im_pos _),fun γ hg x hx => ?_⟩
    rcases mem_insert.mp hg with rfl|hg
    · exact min_le_of_right_le (hz hx)
    exact min_le_of_left_le (hv γ hg x hx)
def lineCost (r : ℝ) (k : ℕ) := bill r k + tail r + (k:ℝ)*log 2
lemma all_heights (hN : 0 < N) :
    ∃ r : ℝ, 0 < r ∧ ∀ (k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ),
      Form N k χ a → (∀ n : ℕ, ‖normalized k a n‖ ≤ n) → ∀ (γ : SL(2, ℤ)) (τ : ℍ),
        τ.im = 1/4 → ‖slide k a γ τ‖ ≤ exp (lineCost r k) := by
  obtain ⟨S,hS⟩ := reps hN
  obtain ⟨r,hr,h⟩ := height_pos S
  refine ⟨r,hr,fun k χ a hf ha γ τ ht => ?_⟩
  obtain ⟨σ,x,hx,he⟩ := slide_line (k:=k) (a:=a) γ ht
  obtain ⟨u,hu,hσ⟩ := hS σ
  have hy := band hf ha hr (h u hu x hx)
  rw [← slide_norm] at hy
  have hr' : (stripe x).im^((k:ℝ)/2) = ((2:ℝ)^k)⁻¹ := by
    rw [stripe,line_im,show (1:ℝ)/4 = ((2:ℝ)^2)⁻¹ by norm_num,Real.inv_rpow (by norm_num),
      ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),Nat.cast_ofNat,mul_div_cancel₀ _
        (by norm_num : (2:ℝ) ≠ 0),Real.rpow_natCast]
  rw [hr',← div_eq_mul_inv,div_le_iff₀ (by positivity)] at hy
  rw [he,slide_eq hf hσ,lineCost,Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num)]
  exact hy
end GLPrime.Dihedral
end
end
-- Dihedral.Control
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {g : ℍ → ℂ} {γ : SL(2, ℤ)} {τ : ℍ}
def supCost (r : ℝ) (N k : ℕ) :=
  lineCost r k + 2*π*(1/4)/N + (k:ℝ)^2/(2*π/N)
theorem uniform (hN : 0 < N) :
    ∃ r : ℝ, 0 < r ∧ ∀ (k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ),
      Form N k χ a → (∀ n : ℕ, ‖normalized k a n‖ ≤ n) →
        DM.Moderate k (exp (supCost r N k)) (series a) := by
  obtain ⟨r,hr,h⟩ := all_heights hN
  refine ⟨r,hr,fun k χ a hf ha => ⟨Real.exp_pos _,?_,?_⟩⟩
  · obtain ⟨C,hC⟩ := DM.form_bound hf
    exact hC.holo
  intro z hz
  let τ : ℍ := ⟨z,hz⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_one_half_le_im_smul τ
  have hd := decay (Nat.cast_pos.mpr hN) (slide_period hf g⁻¹) (slide_holo hf g⁻¹)
    (hf.vanishes g⁻¹) (h _ _ _ hf ha g⁻¹) hg
  have ht := exp_height (by positivity : 0 < 2*π/(N:ℝ)) k (g • τ).im_pos
  change ‖waveFun a τ‖ * τ.im^((k:ℝ)/2) ≤ _
  have he := slide_norm k a g⁻¹ (g • τ)
  rw [inv_smul_smul] at he
  rw [← he]
  refine (mul_le_mul hd ht (by have := (g • τ).im_pos;positivity)
    (by positivity)).trans_eq ?_
  rw [← Real.exp_sub,← Real.exp_add,← Real.exp_add,supCost]
  congr 1
  ring
open GLPrime.Line.Series
def overhead (k : ℕ) :=
  10*exp 1 + (k:ℝ)*log 2 + (k:ℝ)*log (4*π) + 1/(1-ratio)
lemma fee_exp (k : ℕ) : fee k/(1-ratio) ≤ exp (overhead k) := by
  have ht := sub_pos.mpr ratio_lt
  have h₀ : 0 < log (4*π) := Real.log_pos (by linarith [Real.pi_gt_three])
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ (x : ℝ) : x ≤ exp x := by linarith [Real.add_one_le_exp x]
  rw [overhead,Real.exp_add,Real.exp_add,Real.exp_add,div_eq_mul_one_div,fee,
    Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    Real.rpow_def_of_pos (by positivity : 0 < 4*π)]
  refine mul_le_mul (mul_le_mul (mul_le_mul (h₁ _) (Real.exp_le_exp.mpr ?_)
    (by positivity) (by positivity)) (Real.exp_le_exp.mpr ?_) (by positivity)
    (by positivity)) (h₁ _) (by positivity) (by positivity)
  · nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  · nlinarith [Nat.cast_nonneg (α:=ℝ) k]
def charge (r : ℝ) (N k : ℕ) := overhead k + supCost r N k
lemma charge_poly {κ : ℕ → ℕ} (hr : 0 < r) (hN : 0 < N)
    (hk : Controlled (fun m => (κ m:ℝ))) : Controlled fun m => charge r N (κ m) := by
  have h₂ := Controlled.const (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hπ := Controlled.const (Real.log_nonneg (by linarith [Real.pi_gt_three] : 1 ≤ 4*π))
  have h₁ := (Controlled.const (by positivity : 0 ≤ 10 * exp 1)).add (hk.mul h₂)
  have ho := (h₁.add (hk.mul hπ)).add
    (Controlled.const (one_div_pos.mpr (sub_pos.mpr ratio_lt)).le)
  have hb := ((hk.pow 2).mul (Controlled.const (inv_nonneg.mpr hr.le))).add (hk.pow 2)
  have hl := (hb.add (Controlled.const (tail_pos hr).le)).add (hk.mul h₂)
  have hv := hl.add (Controlled.const (by positivity : 0 ≤ 2*π*(1/4)/(N:ℝ)))
  have hd := hv.add ((hk.pow 2).mul (Controlled.const (by positivity : 0 ≤ (2*π/(N:ℝ))⁻¹)))
  simpa only [charge,overhead,supCost,lineCost,bill,div_eq_mul_inv] using ho.add hd
end GLPrime.Dihedral
end
end
-- Dihedral.Witness
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line GLPrime.Mass
open GLPrime.Line.Series (Controlled Saving Euler count)
variable {Q : Quad f} {φ : DirichletCharacter ℂ M} {v' : ℕ → ℂ} {κ : ℕ → ℕ}
structure Witness (M k : ℕ) (φ : DirichletCharacter ℂ M) (a v' : ℕ → ℂ) : Prop where
  form : Form M k φ a
  small : (64:ℕ).factorial ∣ M
  removed : ∀ p : ℕ, p.Prime → p ∣ M → a p = 0
  prime : ∀ p : ℕ, p.Prime → ¬p ∣ M → normalized k a p = v' p
  bound : ∀ n, ‖v' n‖ ≤ 2
  support : ∀ n : ℕ, ¬n.Prime → v' n = 0
namespace Witness
variable (h : Witness M k φ a v')
include h
lemma at_removed (hp : p.Prime) (hd : p ∣ M) (hj : 0 < j) :
    normalized k a (p^j) = 0 := by
  rw [normalized,GLPrime.Local.ramified_pow h.form hp hd,h.removed _ hp hd,zero_pow hj.ne',zero_div]
lemma at_prime (p : ℕ) (hp : p.Prime) (j : ℕ) :
    ‖normalized k a (p^j)‖ ≤ j+1 := by
  by_cases hd : p ∣ M
  · rcases Nat.eq_zero_or_pos j with rfl|hj
    · simp [normalized,h.form.one]
    rw [h.at_removed hp hd hj,norm_zero]
    positivity
  rw [← HolShift.absolute,Series.abs_power h.form hp hd]
  apply Satake.P_le (HolShift.absolute_nn _ _ _)
  rw [HolShift.absolute,h.prime _ hp hd]
  exact h.bound p
lemma growth (n : ℕ) : ‖normalized k a n‖ ≤ n := by
  have ha : normalized k a 0 = 0 := by simp [normalized,h.form.zero]
  have ht := Series.divisor_bound (m:=1) ha (fun _ _ => Series.norm_mult h.form)
    (by simpa only [pow_one] using h.at_prime) n
  rw [pow_one] at ht
  exact ht.trans (Nat.cast_le.mpr (Nat.card_divisors_le_self _))
lemma euler : Euler (normalized k a) 2 := by
  have hu := Series.polynomial_euler (a:=normalized k a) (m:=1)
    (by simp [normalized,h.form.zero]) (by simp [normalized,h.form.one])
    (fun _ _ => Series.norm_mult h.form) (by simpa using h.at_prime) (by
      intro p hp ht j hj
      have hl : p < 64 := by norm_num at ht; exact_mod_cast ht
      exact h.at_removed hp ((Nat.dvd_factorial hp.pos hl.le).trans h.small) hj)
  norm_num at hu
  exact hu
lemma same (n : ℕ) (hn : n ∉ (M*1).primeFactors) : Series.selected (normalized k a) n = v' n := by
  by_cases hp : n.Prime
  · rw [Series.selected,ite_eq_left hp]
    apply h.prime _ hp
    intro hd
    apply hn
    rw [mul_one]
    exact Nat.mem_primeFactors.mpr ⟨hp,hd,h.form.level.ne'⟩
  rw [Series.selected,ite_eq_right hp,h.support _ hp]
lemma saving (hg : DM.Moderate k (exp (supCost r M k)) (series a))
    (hD : 4 ≤ D) (hd : charge r M k ≤ D) :
    Saving (normalized k a) 0 (1/D) (Series.allowance D (M*1)) := by
  have hv : 0 < D := by linarith
  refine ⟨one_div_pos.mpr hv,div_le_self zero_le_one (by linarith),
    by rw [norm_zero];exact (Real.exp_pos _).le,fun n hn => ?_⟩
  rw [zero_mul,sub_zero,count,show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff]]
  refine (Series.dyad_sum h.form.summ hg h.form.zero h.form.weight n).trans
    (mul_le_mul ?_ ?_ (by positivity) (Real.exp_pos _).le)
  · rw [mul_div_right_comm]
    refine ((mul_le_mul_of_nonneg_right (fee_exp k) (Real.exp_pos _).le).trans_eq
      (Real.exp_add _ _).symm).trans (Real.exp_le_exp.mpr (hd.trans ?_))
    exact le_mul_of_one_le_right hv.le (le_add_of_nonneg_right (Real.log_nonneg (by simp)))
  refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ?_
  linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 4) hD]
end Witness
end GLPrime.Dihedral
end
end
-- Dihedral.Levels
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line GLPrime.Mass
open GLPrime.Line.Series (Controlled Saving Euler count)
variable {Q : Quad f} {φ : DirichletCharacter ℂ M} {v' : ℕ → ℂ} {κ : ℕ → ℕ}
def Family (v : ℕ → ℕ → ℂ) :=
  ∃ M : ℕ, 0 < M ∧ ∃ κ : ℕ → ℕ, Controlled (fun m => (κ m:ℝ)) ∧
    ∀ m : ℕ, 1 ≤ m → ∃ (φ : DirichletCharacter ℂ M) (b : ℕ → ℂ), Witness M (κ m) φ b (v m)
theorem Family.flexible {v : ℕ → ℕ → ℂ} (h : Family v) :
    ∃ C : ℝ, ∃ j : ℕ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → Flexible (v m) C j m 1 := by
  obtain ⟨M,hM,κ,hκ,h⟩ := h
  obtain ⟨r,hr,hu⟩ := uniform hM
  let D := fun m => charge r M (κ m)+4
  have hc := charge_poly hr hM hκ
  have hD : Controlled D := hc.add (Controlled.const (by norm_num))
  have h₂ := Controlled.const (by norm_num : (0:ℝ) ≤ 2)
  have hv := Series.total_poly hD (Controlled.const (Real.log_natCast_nonneg M)) h₂ h₂
  obtain ⟨C,j,hC,hj⟩ := hv.2
  refine ⟨C,j,hC,fun m hm => ?_⟩
  obtain ⟨φ,a,h⟩ := h _ hm
  have hd : 4 ≤ D m := le_add_of_nonneg_left (hc.1 m)
  have he := h.saving (hu _ _ _ h.form h.growth) hd (le_add_of_nonneg_right (by norm_num))
  exact h.euler.flexible (K:=C) (j:=j) (P:=M) (q:=1) (D:=D m) he hM hd one_pos h.bound h.support h.same (hj m)
def Forms (κ : ℕ → ℕ) (v : ℕ → ℕ → ℂ) :=
  ∃ M J : ℕ, 0 < M ∧ ∀ m : ℕ, 1 ≤ m →
    ∃ (φ : DirichletCharacter ℂ M) (b : ℕ → ℂ), Form M (κ m) φ b ∧
      ∀ p : ℕ, p.Prime → J < p → normalized (κ m) b p = v m p
def raised (M J : ℕ) := M*(max J 64).factorial
lemma raised_pos (hM : 0 < M) (J : ℕ) : 0 < raised M J :=
  mul_pos hM (Nat.factorial_pos _)
lemma forms_aux {J P : ℕ} (hP : 0 < P) (h₁ : M ∣ P) (h₂ : (64:ℕ).factorial ∣ P) (hJ : J.factorial ∣ P)
    (hf : Form M l φ b)
    (hv : ∀ p : ℕ, p.Prime → J < p → normalized l b p = v' p)
    (hb : ∀ n, ‖v' n‖ ≤ 2) (hp : ∀ n : ℕ, ¬n.Prime → v' n = 0) :
    ∃ (ψ : DirichletCharacter ℂ (M*P^2)) (c : ℕ → ℂ),
      Witness (M*P^2) l ψ c v' := by
  let _ : NeZero P := ⟨hP.ne'⟩
  have h₃ : P ∣ M*P^2 := dvd_mul_of_dvd_right
    (dvd_pow_self _ (by norm_num : (2:ℕ) ≠ 0)) _
  refine ⟨_,_,DM.Exclude.form (q:=P) hf,h₂.trans h₃,?_,?_,hb,hp⟩
  · intro p hpr hd
    have ht : p ∣ P := (hpr.dvd_mul.mp hd).elim (fun h => h.trans h₁)
      hpr.dvd_of_dvd_pow
    rw [DM.Exclude.remove,DM.twist,Series.char_zero hpr ht,mul_zero]
  intro p hpr hd
  have ht : ¬p ∣ P := fun hh => hd (hh.trans h₃)
  have hj : J < p := lt_of_not_ge (fun hh => ht ((Nat.dvd_factorial hpr.pos hh).trans hJ))
  rw [normalized,DM.Exclude.value b (hpr.coprime_iff_not_dvd.mpr ht),← hv p hpr hj]
  rfl
theorem Forms.family {v : ℕ → ℕ → ℂ} (h : Forms κ v) (hκ : Controlled fun m => (κ m:ℝ))
    (hb : ∀ m n, ‖v m n‖ ≤ 2) (hp : ∀ m n : ℕ, ¬n.Prime → v m n = 0) : Family v := by
  obtain ⟨M,J,hM,h⟩ := h
  let P := raised M J
  refine ⟨M*P^2,mul_pos hM (pow_pos (raised_pos hM _) _),κ,hκ,fun m hm => ?_⟩
  obtain ⟨φ,b,hf,hv⟩ := h _ hm
  exact forms_aux (raised_pos hM J) (dvd_mul_right _ _)
    (dvd_mul_of_dvd_right (Nat.factorial_dvd_factorial (le_max_right _ _)) _)
    (dvd_mul_of_dvd_right (Nat.factorial_dvd_factorial (le_max_left _ _)) _) hf hv (hb m) (hp m)
end GLPrime.Dihedral
end
end
-- Dihedral.Bridge
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line GLPrime.Mass
open GLPrime.Line.Series (Controlled Saving Euler count)
variable {Q : Quad f} {φ : DirichletCharacter ℂ M} {v' : ℕ → ℂ} {κ : ℕ → ℕ}
def weight (k m : ℕ) : ℕ := 2*m*(k-1)+1
lemma weight_control (k : ℕ) : Controlled fun m => (weight k m:ℝ) := by
  have ht : Controlled (fun m => (m:ℝ)) := Controlled.shift.mono
    (fun _ => Nat.cast_nonneg _) (by intro m; linarith)
  have hu := ((Controlled.const (by norm_num : (0:ℝ) ≤ 2)).mul ht).mul
    (Controlled.const (Nat.cast_nonneg (α:=ℝ) (k-1)))
  simpa only [weight,Nat.cast_add,Nat.cast_one,Nat.cast_mul,Nat.cast_ofNat] using
    hu.add (Controlled.const zero_le_one)
def labels (Q : Quad f) (k : ℕ) (a : ℕ → ℂ) :=
  CM.lift Q (fun p => CM.angle (HolShift.absolute k a p))
def Lifts : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a →
    ∀ f : ℕ, ∀ Q : Quad f, Q.Supports a → Forms (weight k) (labels Q k a)
def LocalCM : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a →
    HolShift.HasCM a → ∀ p : ℕ, p.Prime → ¬p ∣ N → HolShift.absolute k a p ≤ 2
theorem Lifts.series (h : Lifts) : CM.AnalyticInput := by
  intro N k χ a hf f Q hs
  have ht : Family (labels Q k a) := (h _ _ _ _ hf _ Q hs).family
    (weight_control k) (CM.lift_le _ _) (by
      intro m p hp
      simp [labels,CM.lift,CM.modes,hp])
  exact ht.flexible
end GLPrime.Dihedral
end
end
-- Dihedral.Sample
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
def Sample (P n : ℕ) (F : ℂ → ℂ) (v : ℂ) :=
  ∃ a : ℕ → ℂ, (∀ z : ℂ, 0 < z.im → HasSum (term a z) (F (P*z))) ∧ a (P*n) = v
namespace Sample
theorem unique (h : Sample P n F v₀) (g : Sample P n G v₁)
    (he : ∀ z : ℂ, 0 < z.im → F z = G z) (hP : 0 < P) : v₀ = v₁ := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  have ht (x : ℝ) : series a (x + Complex.I) = series b (x + Complex.I) := by
    have h₁ : 0 < ((x:ℂ)+Complex.I).im := by simp
    rw [series,series,(ha _ h₁).tsum_eq,(hb _ h₁).tsum_eq]
    apply he
    simp [hP]
  have hv : conj (term a Complex.I (P*n)) = conj (term b Complex.I (P*n)) := by
    rw [← coeff_int (ha Complex.I (by simp)).summable,
      ← coeff_int (hb Complex.I (by simp)).summable]
    simp_rw [ht]
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) ((starRingEnd ℂ).injective hv)
lemma add (h : Sample P n F v₀) (g : Sample P n G v₁) :
    Sample P n (fun z => F z + G z) (v₀ + v₁) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨fun n => a n + b n,fun z hz => ?_, rfl⟩
  exact ((ha z hz).add (hb z hz)).congr_fun (by simp [term,add_mul])
lemma sub (h : Sample P n F v₀) (g : Sample P n G v₁) :
    Sample P n (fun z => F z - G z) (v₀ - v₁) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := g
  refine ⟨fun n => a n - b n,fun z hz => ?_, rfl⟩
  exact ((ha z hz).sub (hb z hz)).congr_fun (by simp [term,sub_mul])
lemma mul (h : Sample P n F v₀) (v : ℂ) :
    Sample P n (fun z => v * F z) (v * v₀) := by
  obtain ⟨a,ha,rfl⟩ := h
  refine ⟨fun n => v * a n,fun z hz => ?_, rfl⟩
  exact ((ha z hz).mul_left v).congr_fun (by simp [term,mul_assoc])
lemma shift (ha : Fourier a) (hP : 0 < P) (hs : s ∣ P) (t₀ : ℤ) (n : ℕ) :
    Sample P n (fun z => series a ((z-t₀)/s)) (a (s*n)) := by
  obtain ⟨r,rfl⟩ := hs
  have hs := Nat.pos_of_mul_pos_right hP
  have hr := Nat.pos_of_mul_pos_left hP
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have : NeZero r := ⟨hr.ne'⟩
  let d : ℝ := -(t₀:ℝ)/s
  let b (n : ℕ) := a n * osc n d
  have hb (z : ℂ) (hz : 0 < z.im) : HasSum (term b z) (series a (d+z)) := by
    have h₁ : 0 < ((d:ℂ)+z).im := by simpa
    exact (ha _ h₁).hasSum.congr_fun (fun i => by rw [shift_term];unfold b term;ring)
  have hf : Fourier b := fun z hz => (hb z hz).summable
  refine ⟨DM.stretch r b,fun z hz => ?_,?_⟩
  · have hv : ((↑(s*r):ℂ)*z-t₀)/s = d + r*z := by
      dsimp [d]
      push_cast
      field_simp
      ring
    dsimp only
    rw [hv,← (hb _ (dil_pos r hz)).tsum_eq]
    exact stretch_sum hf r hz
  · rw [mul_comm s r,mul_assoc,stretch_eq]
    have hd : osc (s*n) d = 1 := by
      rw [osc,show 2*(π:ℂ)*Complex.I*↑(s*n)*d =
        ↑(-(t₀*(n:ℤ))) * (2*π*Complex.I) by
          unfold d;push_cast;field_simp]
      simpa only [mul_assoc] using Complex.exp_int_mul_two_pi_mul_I (-(t₀*n))
    exact (congrArg (a (s*n) * ·) hd).trans (mul_one _)
lemma plain (ha : Fourier a) (hP : 0 < P) (n : ℕ) :
    Sample P n (series a) (a n) := by
  simpa using shift ha hP (one_dvd P) 0 n
end Sample
end GLPrime.Dihedral
end
end
-- Dihedral.Across
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
def across (k M : ℕ) (F : ℂ → ℂ) (z : ℂ) :=
  F (z/(M*z+1)) / (M*z+1)^k
lemma step_ne (M : ℕ) (hz : 0 < z.im) : (M:ℂ)*z+1 ≠ 0 := by
  simpa using raw_ne (by simp : (1:ℤ)*1-0*M=1) hz
lemma step_pos (M : ℕ) (hz : 0 < z.im) : 0 < (z/(M*z+1)).im := by
  simpa using raw_pos (by simp : (1:ℤ)*1-0*M=1) hz
lemma Sample.congr (h : Sample P n F v₀) (hP : 0 < P)
    (he : ∀ z : ℂ, 0 < z.im → F z = G z) :
    Sample P n G v₀ := by
  obtain ⟨b,hb,hv⟩ := h
  refine ⟨b,fun z hz => ?_,hv⟩
  rw [← he _ (by simp [hz,hP])]
  exact hb _ hz
lemma across_step (hf : Form M k φ b) (hs : 0 < s)
    (ht : (s:ℤ)*d₀-t₀*M=1) (hz : 0 < z.im) :
    across k M (fun w => series b (s*w)) z =
      (φ s * (s:ℂ)^k)⁻¹ * series b ((z-t₀)/s) := by
  have : NeZero s := ⟨hs.ne'⟩
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd := congrArg (Int.cast (R := ZMod M)) ht
  push_cast at hd
  rw [ZMod.natCast_self,mul_zero,sub_zero] at hd
  have hc : φ (d₀:ZMod M) = (φ s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul,mul_comm,hd,map_one]
  have he := congrArg (Int.cast (R := ℂ)) ht
  push_cast at he
  have h₁ : M*((z-t₀)/s)+d₀ = (M*z+1)/s := by
    field_simp
    linear_combination he
  have h₂ : (s:ℂ)*((z-t₀)/s)+t₀ = z := by field_simp;ring
  have hv := hf.modular s t₀ M d₀ ht (dvd_refl _)
    _ (shr_pos s (show 0 < (z-t₀).im by simpa))
  push_cast at hv
  rw [h₁,h₂,hc,div_div_eq_mul_div,mul_comm z,div_pow] at hv
  rw [across,← mul_div_assoc,hv,mul_inv]
  have h₃ := step_ne M hz
  field_simp
theorem across_sample (hf : Form M k φ b) (hP : 0 < P) (hs : s ∣ P)
    (hc : s.Coprime M) (n : ℕ) :
    Sample P n (across k M (fun w => series b (s*w))) ((φ s * (s:ℂ)^k)⁻¹ * b (s*n)) := by
  obtain ⟨t,d,he⟩ := special hc
  have ht := (Sample.shift hf.summ hP hs t n).mul (φ s * (s:ℂ)^k)⁻¹
  exact ht.congr hP fun z hz => (across_step hf (Nat.pos_of_dvd_of_pos hs hP) he hz).symm
end GLPrime.Dihedral
end
end
-- Dihedral.Removed
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
def raw (k p : ℕ) (φ : DirichletCharacter ℂ M) (b : ℕ → ℂ) (n : ℕ) :=
  b n - b p * ((φ p * (p:ℂ)^k)⁻¹ * b (p*n)) +
    φ p * (p:ℂ)^(k-1) * ((φ (↑(p*p:ℕ)) * (↑(p*p:ℕ):ℂ)^k)⁻¹ * b (p*p*n))
theorem dropped (hf : Form M k φ b) (hp : p.Prime) (hc : p.Coprime M)
    (hP : 0 < P) (hd : p*p ∣ P) (n : ℕ) :
    Sample P n (across k M (series (OGP.drop p b))) (raw k p φ b n) := by
  have h₁ : Sample P n (across k M (series b)) (b n) := by
    simpa using across_sample hf hP (one_dvd P) (Nat.coprime_one_left _) n
  have h₂ := (across_sample hf hP (dvd_trans (dvd_mul_right _ _) hd) hc n).mul (b p)
  have h₃ := (across_sample hf hP hd (hc.mul_left hc) n).mul (φ p * (p:ℂ)^(k-1))
  apply ((h₁.sub h₂).add h₃).congr hP
  intro z hz
  dsimp only [across]
  rw [hf.drop_series hp _ (step_pos _ hz),Form.D,add_div,sub_div,mul_div_assoc (b p),
    mul_div_assoc (φ p * (p:ℂ)^(k-1))]
def Planar (k : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ p : ℕ, p.Prime → ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, ‖normalized k a (p^j)‖ ≤ C*(j+1)
def AtCusps (k P : ℕ) (a : ℕ → ℂ) : Prop :=
  ∀ u v w d : ℤ, u*d-v*w=1 → ∃ c : ℕ → ℂ, Fourier c ∧ Planar k c ∧
    ∀ z : ℂ, 0 < z.im → series a (((u*z+v)/(w*z+d))/P) =
      (w*z+d)^k * series c (z/P)
lemma to_lower (hM : M = N*U^2) (hU : 0 < U) (hs : 0 < s)
    (hc : s.Coprime M) (hf : AtCusps k (s*U) a) :
    ∃ c : ℕ → ℂ, Planar k c ∧ ∀ n : ℕ,
      Sample (s*s) n (across k M (series a)) (((s:ℂ)^k)⁻¹ * c (s*s*n)) := by
  have : NeZero U := ⟨hU.ne'⟩
  have : NeZero s := ⟨hs.ne'⟩
  obtain ⟨t,d,ht⟩ := special hc
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hU' : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have hv : (s:ℤ)*d-(t*U)*(N*U)=1 := by rw [hM] at ht;push_cast at ht;linear_combination ht
  obtain ⟨c,hh,hl,hg⟩ := hf _ _ _ _ hv
  refine ⟨c,hl,fun n => ?_⟩
  apply ((Sample.shift hh (Nat.mul_pos hs hs) (dvd_refl _) t n).mul
    ((s:ℂ)^k)⁻¹).congr (Nat.mul_pos hs hs)
  intro z hz
  have he := congrArg (Int.cast (R := ℂ)) ht
  push_cast at he
  have h₀ : 0 < (z-t).im := by simpa
  have h₁ : (N:ℂ)*U*(U*((z-t)/s))+d = (M*z+1)/s := by
    field_simp
    rw [hM] at he ⊢
    push_cast at he ⊢
    linear_combination he
  have h₂ : (s:ℂ)*(U*((z-t)/s))+t*U = U*z := by field_simp;ring
  have h₃ : (U:ℂ)*z/((M*z+1)/s)/(s*U) = z/(M*z+1) := by
    have hh' := step_ne M hz
    field_simp
  have h₄ : (U:ℂ)*((z-t)/s)/(s*U) = (z-t)/(s*s) := by field_simp
  have h₅ := hg _ (dil_pos U (shr_pos s h₀))
  push_cast at h₅
  rw [h₁,h₂,h₃,h₄,div_pow] at h₅
  dsimp only [across]
  rw [Nat.cast_mul,h₅]
  have h₆ := step_ne M hz
  field_simp
  rw [mul_div_cancel_right₀ _ (pow_ne_zero _ (by rwa [mul_comm]))]
end GLPrime.Dihedral
end
end
-- Dihedral.Adjustment
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
def scale (k n : ℕ) := (↑((n:ℝ)^(((k:ℝ)-1)/2)):ℂ)
lemma normalized_dilate (hk : 1 ≤ k) (hs : 0 < s) (a : ℕ → ℂ) (n : ℕ) :
    (((s:ℂ)^k)⁻¹ * a (s*s*n)) / scale k n = normalized k a (s*s*n) / s := by
  have hs' : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have h : (s:ℝ)^(((k:ℝ)-1)/2)*(s:ℝ)^(((k:ℝ)-1)/2) = (s:ℝ)^(k-1) := by
    rw [← Real.rpow_add (Nat.cast_pos.mpr hs),← Real.rpow_natCast (s:ℝ) (k-1),
      Nat.cast_sub hk,Nat.cast_one]
    congr 1
    ring
  rw [normalized,Nat.cast_mul,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),
    Real.mul_rpow (by positivity) (by positivity),h,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_natCast,← div_mul_eq_div_div,show (s:ℂ)^k =
      (s:ℂ)^(k-1)*s from by rw [← pow_succ,Nat.sub_add_cancel hk]]
  unfold scale
  simp only [div_eq_mul_inv,mul_inv]
  ring
lemma raw_algebra (hp : z ≠ 0) (hw : w ≠ 0) (hc : v₀ ≠ 0)
    (a x y u : ℂ) (hr : a*x=y+v₀*w*u) :
    u - a * ((v₀*(w*z))⁻¹*x) + v₀*w * ((v₀^2*(w*z)^2)⁻¹*y) =
      (1-z⁻¹)*(u-v₀⁻¹*((w*z)⁻¹*y)) := by
  field_simp
  linear_combination -z*hr
lemma raw_eq (hf : Form M k φ b) (hp : p.Prime) (hc : p.Coprime M) (j : ℕ) :
    raw k p φ b (p^j) = (1-(p:ℂ)⁻¹)*(b (p^j) -
      (φ p)⁻¹*(((p:ℂ)^k)⁻¹ * b (p*p*p^j))) := by
  have hz : (p:ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hh : φ p ≠ 0 := (MulChar.apply_eq_zero_iff.not).mpr
    (not_not.mpr ((ZMod.isUnit_iff_coprime _ _).mpr hc))
  have hv : (p:ℂ)^k = (p:ℂ)^(k-1)*p := by
    rw [← pow_succ,Nat.sub_add_cancel (by have := hf.weight;omega)]
  rw [raw,Nat.cast_mul,map_mul,Nat.cast_mul,← sq,← sq,← pow_mul,mul_comm 2,pow_mul,hv]
  apply raw_algebra hz (pow_ne_zero _ hz) hh
  rw [show p*p*p^j = p^(j+2) by ring,show p*p^j = p^(j+1) by ring,hf.recursion hp]
  ring
lemma adjust (hf : Form M k φ b) (hp : p.Prime) (hc : p.Coprime M) (j : ℕ) :
    raw k p φ b (p^j) / scale k (p^j) =
      (1-(p:ℂ)⁻¹)*(normalized k b (p^j) -
        (φ p)⁻¹*(normalized k b (p^(j+2))/p)) := by
  rw [raw_eq hf hp hc, mul_div_assoc,sub_div,mul_div_assoc,
    normalized_dilate (by have := hf.weight;omega) hp.pos,
    show p*p*p^j = p^(j+2) by ring]
  rfl
end GLPrime.Dihedral
end
end
-- Dihedral.Tail
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
open HolShift
lemma no_tail {g : ℕ → ℝ} (hp : p.Prime)
    (ht : Tendsto (fun i : ℕ => g i ^ 2 / (p:ℝ)^i) atTop (𝓝 0))
    (hC : 0 < C) (h : ∀ j : ℕ, g j ≤ C*(j+1) + g (j+2)/p) (j : ℕ) :
    g j ≤ 4*C*(j+4) := by
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp' : (0:ℝ) < p := by linarith
  let E (i : ℕ) := g i-4*C*(i+4)
  have he (i : ℕ) : (p:ℝ)*E i ≤ E (i+2) := by
    have hv := (le_div_iff₀ hp').mp (sub_le_iff_le_add'.mpr (h i))
    dsimp only [E]
    push_cast
    have hu : 0 ≤ C*i := by positivity
    nlinarith [mul_le_mul_of_nonneg_right h₂ hu, mul_le_mul_of_nonneg_right h₂ hC.le]
  by_contra! ht'
  have h₀ : 0 < E j := sub_pos.mpr ht'
  have hu (i : ℕ) : (p:ℝ)^i * E j ≤ E (j+2*i) := by
    induction i with
    | zero => simp
    | succ i hi =>
      rw [pow_succ',mul_assoc,show j+2*(i+1)=j+2*i+2 by omega]
      exact (mul_le_mul_of_nonneg_left hi hp'.le).trans (he _)
  have hb : 0 < E j ^ 2 / (p:ℝ)^j := by positivity
  have hh : Tendsto (fun i : ℕ => j+2*i) atTop atTop :=
    tendsto_atTop_mono (fun i => by change i ≤ j+2*i;omega) tendsto_id
  obtain ⟨i,hi⟩ := ((ht.comp hh).eventually (gt_mem_nhds hb)).exists
  change g (j+2*i)^2/(p:ℝ)^(j+2*i) < E j ^2/(p:ℝ)^j at hi
  have hv : (p:ℝ)^i * E j ≤ g (j+2*i) :=
    (hu i).trans (sub_le_self _ (by positivity))
  have hw := pow_le_pow_left₀ (by positivity) hv 2
  rw [pow_add,mul_comm 2,pow_mul,← div_div,div_right_comm,div_lt_div_iff_of_pos_right
    (pow_pos hp' _),div_lt_iff₀ (by positivity)] at hi
  rw [mul_pow,mul_comm,mul_comm 2] at hw
  exact hi.not_ge hw
lemma from_linear (hf : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N)
    (hC : 0 < C) (h : ∀ j : ℕ, absolute k a (p^j) ≤ 4*C*(j+4)) :
    absolute k a p ≤ 2 := by
  by_contra! ht
  let z := absolute k a p-1
  have hz : 1 < z := by dsimp [z];linarith
  have hd' : Tendsto (fun n : ℕ => 20*C*((n:ℝ)/z^n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt 1 hz).const_mul (20*C)
  obtain ⟨n,hn,hv⟩ := ((eventually_ge_atTop 1).and (hd'.eventually
    (gt_mem_nhds zero_lt_one))).exists
  rw [← mul_div_assoc,div_lt_iff₀ (pow_pos (zero_lt_one.trans hz) _),one_mul] at hv
  have hm : z^n ≤ absolute k a (p^n) := by
    rw [Series.abs_power hf hp hd]
    exact (Satake.P_large ht _).1.trans (le_abs_self _)
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  nlinarith [hm.trans (h n)]
theorem from_error (hf : Form N k χ a) (hp : p.Prime) (hd : ¬p ∣ N)
    (hC : 0 < C) (h : ∀ j : ℕ, absolute k a (p^j) ≤ C*(j+1)+absolute k a (p^(j+2))/p) :
    absolute k a p ≤ 2 :=
  from_linear hf hp hd hC (no_tail (g:=fun j => absolute k a (p^j)) hp
    (hf.local_summable hp).tendsto_atTop_zero hC h)
end GLPrime.Dihedral
end
end
-- Dihedral.Rescue
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
open HolShift
lemma small_error (hp : p.Prime) (hs : 0 < s) (hv : ‖v₀‖ = 1)
    (h : (1-(p:ℂ)⁻¹)*(z-v₀⁻¹*(w/p)) = v₁/s) :
    ‖z‖ ≤ 2 * ‖v₁‖ + ‖w‖/p := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hs' : (1:ℝ) ≤ s := by exact_mod_cast hs
  have ht : (1:ℝ)/2 ≤ ‖1-(p:ℂ)⁻¹‖ := by
    have hh := norm_sub_norm_le (1:ℂ) (p:ℂ)⁻¹
    rw [norm_one,norm_inv,Complex.norm_natCast,← one_div] at hh
    linarith [one_div_le_one_div_of_le (by norm_num) hp']
  refine (norm_le_norm_sub_add z (v₀⁻¹*(w/p))).trans (add_le_add ?_ ?_)
  · have he := congrArg norm h
    rw [norm_mul,norm_div,Complex.norm_natCast] at he
    linarith [mul_le_mul_of_nonneg_right ht (norm_nonneg (z-v₀⁻¹*(w/p))),
      div_le_self (norm_nonneg v₁) hs']
  · rw [norm_mul,norm_inv,hv,inv_one,one_mul,norm_div,Complex.norm_natCast]
theorem at_removed (hf : Form M k φ b) (hM : M = N*U^2) (hU : 0 < U)
    (hp : p.Prime) (hc : p.Coprime M) (he : 0 < e)
    (ht : AtCusps k (p^e*U) (OGP.drop p b)) : absolute k b p ≤ 2 := by
  have hs := pow_pos hp.pos e
  have hd : p*p ∣ p^e*p^e := Nat.mul_dvd_mul (dvd_pow_self _ he.ne') (dvd_pow_self _ he.ne')
  obtain ⟨c,hl,hq⟩ := to_lower hM hU hs (hc.pow_left _) ht
  obtain ⟨C,hC,h⟩ := hl _ hp
  have hv : ‖φ p‖ = 1 := φ.unit_norm_eq_one ((ZMod.isUnit_iff_coprime _ _).mpr hc).unit
  refine from_error hf hp (hp.coprime_iff_not_dvd.mp hc)
    (C:=2*C*(e+e+1)) (by positivity) fun j => ?_
  have hx := (dropped hf hp hc (Nat.mul_pos hs hs) hd (p^j)).unique (hq _)
    (by intros;rfl) (Nat.mul_pos hs hs)
  have hy := congrArg (· / scale k (p^j)) hx
  rw [adjust hf hp hc,normalized_dilate (by have := hf.weight;omega) hs,
    ← pow_add,← pow_add] at hy
  refine (small_error hp hs hv hy).trans (add_le_add ?_ le_rfl)
  refine (mul_le_mul_of_nonneg_left (h _) (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  push_cast
  have : 0 ≤ (2*C*e*j) := by positivity
  linarith
end GLPrime.Dihedral
end
end
-- Dihedral.CuspLocal
section
noncomputable section
open Finset Filter OGP
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Dihedral
variable {N M k p q m n j l P W f : ℕ} {χ : DirichletCharacter ℂ N} {a b : ℕ → ℂ}
  {t x y r u v A B C D K H R X Y : ℝ} {z w : ℂ}
open GLPrime.Line DM
variable {U s e : ℕ} {c : ℕ → ℂ} {t₀ t₁ t₂ d₀ d₁ d₂ : ℤ}
  {F G : ℂ → ℂ} {v₀ v₁ : ℂ} {φ : DirichletCharacter ℂ M}
open HolShift (absolute)
open Mass
lemma remove_zero (h : ¬n.Coprime P) (a : ℕ → ℂ) : Exclude.remove P a n = 0 := by
  unfold Exclude.remove DM.twist
  rw [MulChar.apply_eq_zero_iff.mpr (mt (ZMod.isUnit_iff_coprime _ _).mp h),mul_zero]
lemma remove_drop (hp : p.Prime) (he : 0 < e) (a : ℕ → ℂ) (U : ℕ) :
    Exclude.remove (p^e*U) a = OGP.drop p (Exclude.remove U a) := by
  funext n
  have hh : n.Coprime (p^e*U) ↔ ¬p ∣ n ∧ n.Coprime U := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_pow_right_iff he,Nat.coprime_comm,
      hp.coprime_iff_not_dvd]
  by_cases hn : p ∣ n
  · rw [remove_zero (by simp [hh,hn]),OGP.drop,ite_eq_left hn]
  rw [OGP.drop,ite_eq_right hn]
  by_cases h : n.Coprime U
  · rw [Exclude.value a (hh.mpr ⟨hn,h⟩),Exclude.value _ h]
  rw [remove_zero (by simp [hh,h]),remove_zero h]
lemma AtCusps.planar (h : AtCusps k P b) (hP : 0 < P) (hb : Fourier b) :
    Planar k b := by
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨c,hc,hl,he⟩ := h _ _ _ _ (by norm_num : (1:ℤ)*1-0*0=1)
  have hp : (P:ℂ) ≠ 0 := by exact_mod_cast hP.ne'
  have he' (z : ℂ) (hz : 0 < z.im) : series b z = series c z := by
    simpa [mul_div_cancel_left₀ _ hp] using he _ (dil_pos P hz)
  have ht : b = c := funext fun n =>
    (Sample.plain hb (show 0 < 1 by decide) n).unique (Sample.plain hc (by decide) n) he' (by decide)
  rwa [ht]
theorem all_local (hf : Form N k χ a) (hP : 0 < P)
    (ht : AtCusps k P (Exclude.remove P a)) (hp : p.Prime) (hd : ¬p ∣ N) :
    absolute k a p ≤ 2 := by
  have hc := hp.coprime_iff_not_dvd.mpr hd
  by_cases h : p ∣ P
  · let e := P.factorization p
    let U := P / p^e
    have h₁ : 0 < e := hp.factorization_pos_of_dvd hP.ne' h
    have h₂ : 0 < U := Nat.ordCompl_pos _ hP.ne'
    have h₃ : p^e*U = P := Nat.ordProj_mul_ordCompl_eq_self P p
    have h₄ : p.Coprime U := Nat.coprime_ordCompl hp hP.ne'
    have : NeZero U := ⟨h₂.ne'⟩
    have hx : AtCusps k (p^e*U) (OGP.drop p (Exclude.remove U a)) := by
      rw [← remove_drop hp h₁,h₃]
      exact ht
    have hy := at_removed (Exclude.form (q:=U) hf) rfl h₂ hp
      (hc.mul_right (h₄.pow_right _)) h₁ hx
    rwa [absolute,normalized,Exclude.value a h₄] at hy
  have : NeZero P := ⟨hP.ne'⟩
  obtain ⟨C,hC,hv⟩ := ht.planar hP (Exclude.form (q:=P) hf).summ p hp
  apply from_linear hf hp hd hC
  intro j
  have hx := hv j
  rw [normalized,Exclude.value a ((hp.coprime_iff_not_dvd.mpr h).pow_left j)] at hx
  exact hx.trans (by nlinarith [show 0 ≤ C*j by positivity])
def Cusps : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a →
    ∀ f : ℕ, ∀ Q : Quad f, Q.Supports a →
      ∃ P : ℕ, 0 < P ∧ AtCusps k P (Exclude.remove P a)
theorem Cusps.localCM (h : Cusps) : LocalCM := by
  intro N k χ a hf hm p hp hd
  obtain ⟨f,Q,hs⟩ := supports hm
  obtain ⟨P,hP,ht⟩ := h _ _ _ _ hf _ Q hs
  exact all_local hf hP ht hp hd
end GLPrime.Dihedral
end
end
-- Registry.Lattice
section
namespace GLPrime.BaseRegistryLattice
alias zpow_negBase := zpow_neg
end GLPrime.BaseRegistryLattice
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup Matrix EisensteinSeries
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {τ : ℍ} {v u t : Fin 2 → ZMod N} {γ δ : DM.Label N}
  {A B D : DM.SL} {i : ℤ}
def lattice (τ : ℍ) (r : Fin 2 → ℤ) : ℂ := r 0 * (τ:ℂ) + r 1
lemma lattice_inj (τ : ℍ) : Function.Injective (lattice τ) := by
  intro v w h
  have hi := congrArg Complex.im h
  simp only [lattice,Complex.add_im,Complex.mul_im,Complex.intCast_im,
    Complex.intCast_re,zero_mul,add_zero] at hi
  have h₁ : v 0 = w 0 := by exact_mod_cast mul_right_cancel₀ τ.im_pos.ne' hi
  have h₂ : v 1 = w 1 := by
    rw [lattice,lattice,h₁] at h
    exact_mod_cast add_left_cancel h
  funext i
  fin_cases i <;> assumption
lemma lattice_ne {r : Fin 2 → ℤ} (τ : ℍ) (hr : (r 0).gcd (r 1) = 1) :
    lattice τ r ≠ 0 := by
  intro h
  have hh := lattice_inj τ (show lattice τ r = lattice τ 0 by simpa [lattice] using h)
  simp [hh] at hr
def atoms (τ : ℍ) (v : Fin 2 → ZMod N) (r : gammaSet N 1 v) := (lattice τ r.val)⁻¹
lemma atoms_inj (τ : ℍ) (v : Fin 2 → ZMod N) : Function.Injective (atoms τ v) :=
  fun _ _ he => Subtype.ext (lattice_inj τ (inv_injective he))
lemma atoms_sum (τ : ℍ) (v : Fin 2 → ZMod N) (n : ℕ) :
    HasSum (fun r => atoms τ v r ^ (3+n))
      (eisensteinSeries v ((3+n:ℕ):ℤ) τ) := by
  have hh := ((summable_norm_eisSummand (show 3 ≤ ((3+n:ℕ):ℤ) by omega)
    τ).of_norm.subtype (· ∈ gammaSet N 1 v)).hasSum
  exact hh.congr_fun fun r => by
    simp only [eisSummand,atoms,lattice,Function.comp_apply,GLPrime.BaseRegistryLattice.zpow_negBase,zpow_natCast,inv_pow]
def Aligned (τ : ℍ) (μ : ℂ) (v u : Fin 2 → ZMod N) :=
  ∀ m : ℕ, 3 ≤ m → eisensteinSeries v m τ = μ^m * eisensteinSeries u m τ
theorem Aligned.row (h : Aligned τ μ v u) (hμ : μ ≠ 0)
    {r : Fin 2 → ℤ} (hr : r ∈ gammaSet N 1 v) :
    ∃ s ∈ gammaSet N 1 u, lattice τ s = μ * lattice τ r := by
  let g (s : gammaSet N 1 u) := μ * atoms τ u s
  have hg : Function.Injective g :=
    fun _ _ he => atoms_inj _ _ (mul_left_cancel₀ hμ he)
  have hi : atoms τ v ⟨r,hr⟩ ≠ 0 := inv_ne_zero (lattice_ne τ hr.2)
  have hh (j : ℕ) : ∃ z, HasSum (fun r => atoms τ v r ^ (3+j)) z ∧
      HasSum (fun s => g s ^ (3+j)) z := by
    refine ⟨_,atoms_sum τ v j,?_⟩
    rw [h _ (by omega)]
    exact ((atoms_sum τ u j).mul_left _).congr_fun (fun s => mul_pow μ _ _)
  obtain ⟨s,hs⟩ := matching (atoms_inj _ _) hg hh _ hi
  refine ⟨s,s.property,?_⟩
  change μ * (lattice τ s.val)⁻¹ = (lattice τ r)⁻¹ at hs
  have hs' := lattice_ne τ s.property.2
  have hr' := lattice_ne τ hr.2
  field_simp at hs
  exact hs.symm
end GLPrime.Registry
end
end
-- Registry.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup Matrix EisensteinSeries
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {τ : ℍ} {v u t : Fin 2 → ZMod N} {γ δ : DM.Label N}
  {A B D : DM.SL} {i : ℤ}
def tracePair (γ δ : DM.Label N) : ZMod N :=
  (γ⁻¹*δ).val 0 0 + (γ⁻¹*δ).val 1 1
def Tracks (τ : ℍ) (μ : ℂ) (γ δ : DM.Label N) : Prop :=
  ∀ v : Fin 2 → ZMod N, Aligned τ μ (v ᵥ* γ.val.val) (v ᵥ* δ.val.val)
lemma Tracks.rotated (h : Tracks τ μ γ δ) (v : Fin 2 → ZMod N) :
    Aligned τ μ v (v ᵥ* (γ⁻¹*δ).val.val) := by
  have hh := h (v ᵥ* (γ⁻¹).val.val)
  rw [vecMul_vecMul,vecMul_vecMul] at hh
  change Aligned τ μ (v ᵥ* (γ⁻¹*γ).val.val) (v ᵥ* (γ⁻¹*δ).val.val) at hh
  rw [inv_mul_cancel] at hh
  change Aligned τ μ (v ᵥ* (1 : Matrix (Fin 2) (Fin 2) (ZMod N))) _ at hh
  rwa [vecMul_one] at hh
def rowA : Fin 2 → ℤ := ![1,0]
def rowB : Fin 2 → ℤ := ![0,1]
lemma Tracks.first (h : Tracks τ μ γ δ) (hμ : μ ≠ 0) :
    ∃ v : Fin 2 → ℤ, ((↑) ∘ v : Fin 2 → ZMod N) = (γ⁻¹*δ).val.val 0 ∧
      lattice τ v = μ*τ := by
  have hv : Registry.rowA ∈ gammaSet N 1 ![1,0] := by
    constructor
    · funext i;fin_cases i <;> simp [Registry.rowA]
    simp [Registry.rowA]
  obtain ⟨v,hv',he⟩ := (h.rotated _).row hμ hv
  refine ⟨v,?_,by simpa [lattice,Registry.rowA] using he⟩
  rw [hv'.1]
  funext i
  simp [vecMul,dotProduct,Fin.sum_univ_two]
lemma Tracks.second (h : Tracks τ μ γ δ) (hμ : μ ≠ 0) :
    ∃ v : Fin 2 → ℤ, ((↑) ∘ v : Fin 2 → ZMod N) = (γ⁻¹*δ).val.val 1 ∧
      lattice τ v = μ := by
  have hv : Registry.rowB ∈ gammaSet N 1 ![0,1] := by
    constructor
    · funext i;fin_cases i <;> simp [Registry.rowB]
    simp [Registry.rowB]
  obtain ⟨v,hv',he⟩ := (h.rotated _).row hμ hv
  refine ⟨v,?_,by simpa [lattice,Registry.rowB] using he⟩
  rw [hv'.1]
  funext i
  simp [vecMul,dotProduct,Fin.sum_univ_two]
theorem Tracks.one (h : Tracks τ 1 γ δ) : γ = δ := by
  obtain ⟨v,hv,he⟩ := h.first one_ne_zero
  obtain ⟨u,hu,hf⟩ := h.second one_ne_zero
  have he' : v = Registry.rowA := lattice_inj τ (by simpa [lattice,Registry.rowA] using he)
  have hf' : u = Registry.rowB := lattice_inj τ (by simpa [lattice,Registry.rowB] using hf)
  subst v u
  apply inv_mul_eq_one.mp
  refine Subtype.ext (Subtype.ext (Matrix.ext fun i j => ?_))
  change (γ⁻¹*δ).val.val i j = (1 : Matrix (Fin 2) (Fin 2) (ZMod N)) i j
  fin_cases i
  · change (γ⁻¹*δ).val.val 0 j = _
    rw [← hv]
    fin_cases j <;> simp [rowA]
  · change (γ⁻¹*δ).val.val 1 j = _
    rw [← hu]
    fin_cases j <;> simp [rowB]
theorem Tracks.trace (h : Tracks τ μ γ δ) (hμ : μ ≠ 0) :
    ∃ t : ℤ, (t:ZMod N) = tracePair γ δ ∧ (t:ℝ) = 2*μ.re := by
  obtain ⟨v,hv,he⟩ := h.first hμ
  obtain ⟨u,hu,hf⟩ := h.second hμ
  refine ⟨v 0 + u 1,?_,?_⟩
  · rw [Int.cast_add,tracePair,← hv,← hu];rfl
  have hi := congrArg Complex.im he
  have hj := congrArg Complex.im hf
  have hr := congrArg Complex.re hf
  simp only [lattice,Complex.add_im,Complex.add_re,Complex.mul_im,Complex.mul_re,
    Complex.intCast_im,Complex.intCast_re,zero_mul,add_zero,sub_zero] at hi hj hr
  apply mul_right_cancel₀ τ.im_pos.ne'
  rw [Int.cast_add]
  simp only [coe_im,coe_re] at hi hj hr
  linear_combination hi - τ.re*hj + τ.im*hr
end GLPrime.Registry
end
end
-- Registry.Separate
section
namespace GLPrime.BaseRegistrySeparate
end GLPrime.BaseRegistrySeparate
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup Matrix EisensteinSeries
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
variable {τ : ℍ} {v u t : Fin 2 → ZMod N} {γ δ : DM.Label N}
  {A B D : DM.SL} {i : ℤ}
open DM (label trans Label)
lemma trace_comm (γ δ : Label N) : tracePair γ δ = (δ*γ⁻¹).val 0 0 + (δ*γ⁻¹).val 1 1 := by
  have ht := trace_mul_comm (γ⁻¹).val.val δ.val.val
  rw [Matrix.trace,Matrix.trace,Fin.sum_univ_two,Fin.sum_univ_two] at ht
  exact ht
lemma trace_trans (γ : Label N) (i : ℤ) :
    tracePair γ (label N (trans i)*γ) = 2 := by
  rw [trace_comm,mul_inv_cancel_right]
  change (↑(trans i 0 0):ZMod N) + ↑(trans i 1 1) = 2
  simp [DM.trans_eq,one_add_one_eq_two]
theorem Tracks.rigid_pair (hN : 5 ≤ N) (h : Tracks τ μ γ δ)
    (hn : ‖μ‖ = 1) (ht : tracePair γ δ = 2) : γ = δ ∧ μ = 1 := by
  obtain ⟨t,he,hv⟩ := h.trace (norm_ne_zero_iff.mp (by rw [hn];norm_num))
  have hu : |μ.re| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq hn
  rw [abs_le] at hu
  have ha : -2 ≤ t := by exact_mod_cast (show (-2:ℝ) ≤ t by linarith)
  have hb : t ≤ 2 := by exact_mod_cast (show (t:ℝ) ≤ 2 by linarith)
  have hc : (N:ℤ) ∣ 2 - t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ N).mp (by
    rw [Int.cast_sub,he,ht,Int.cast_ofNat,sub_self])
  have hd : t = 2 := by
    by_contra h'
    have := Int.le_of_dvd (by omega : 0 < 2-t) hc
    omega
  rw [hd,Int.cast_ofNat] at hv
  have hx : μ.re = 1 := by linarith
  have hy := Complex.sq_norm_sub_sq_re μ
  have hz : μ.im = 0 := by nlinarith
  have hμ : μ = 1 := Complex.ext hx hz
  subst μ
  exact ⟨h.one,rfl⟩
end GLPrime.Registry
end
end
-- Registry.Leading
section
namespace GLPrime.BaseRegistryLeading
alias zpow_add₀Base := zpow_add₀
end GLPrime.BaseRegistryLeading
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
def qt (N : ℕ) (τ : ℍ) := Function.Periodic.qParam N τ
lemma qt_ne (N : ℕ) (τ : ℍ) : qt N τ ≠ 0 :=
  Function.Periodic.qParam_ne_zero _
lemma qt_zero [NeZero N] : Tendsto (qt N) atImInfty (𝓝 0) :=
  qParam_tendsto_atImInfty (Nat.cast_pos.mpr (NeZero.pos N))
lemma qt_hol (N : ℕ) : MDiff (qt N) := by
  exact Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe
lemma qt_avg [NeZero N] (τ : ℍ) :
    qt N τ ^ N = Function.Periodic.qParam 1 τ := by
  have hn : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  unfold qt Function.Periodic.qParam
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp
def Leading (N : ℕ) (l : ℤ) (f : ℍ → ℂ) (z : ℂ) :=
  Tendsto (fun τ => qt N τ ^ (-l) * f τ) atImInfty (𝓝 z)
namespace Leading
lemma zero : Leading N 0 f z ↔ Tendsto f atImInfty (𝓝 z) := by
  simp [Leading]
lemma const (z : ℂ) : Leading N 0 (fun _ => z) z := zero.mpr tendsto_const_nhds
lemma void (N : ℕ) (l : ℤ) : Leading N l (fun _ => 0) 0 := by
  simp [Leading]
lemma unique (a : Leading N l f z) (b : Leading N l f w) : z = w :=
  tendsto_nhds_unique a b
lemma add (a : Leading N l f z) (b : Leading N l g w) :
    Leading N l (fun τ => f τ + g τ) (z+w) := by
  simpa only [Leading,mul_add] using Tendsto.add a b
lemma sub (a : Leading N l f z) (b : Leading N l g w) :
    Leading N l (fun τ => f τ - g τ) (z-w) := by
  simpa only [Leading,mul_sub] using Tendsto.sub a b
lemma mul (a : Leading N l f z) (b : Leading N t g w) :
    Leading N (l+t) (fun τ => f τ * g τ) (z*w) := by
  apply (Tendsto.mul a b).congr
  intro τ
  dsimp
  rw [neg_add,GLPrime.BaseRegistryLeading.zpow_add₀Base (qt_ne _ _)]
  ring
lemma inv (a : Leading N l f z) (hz : z ≠ 0) :
    Leading N (-l) (fun τ => (f τ)⁻¹) z⁻¹ := by
  apply (Tendsto.inv₀ a hz).congr
  intro τ
  simp [mul_comm]
lemma prod (S : Finset ι) (u : ι → ℍ → ℂ) (v : ι → ℂ) (n : ι → ℤ)
    (h : ∀ j ∈ S, Leading N (n j) (u j) (v j)) :
    Leading N (∑ j ∈ S, n j) (fun τ => ∏ j ∈ S, u j τ) (∏ j ∈ S, v j) := by
  induction S using Finset.induction_on with
  | empty => simpa using (const (N:=N) 1)
  | @insert a S ha ih =>
    simp only [prod_insert ha,sum_insert ha]
    exact (h a (mem_insert_self _ _)).mul (ih fun i hi => h i (mem_insert_of_mem hi))
lemma before [NeZero N] (a : Leading N l f z) (hl : t < l) : Leading N t f 0 := by
  let r := (l-t).toNat
  have hr : r ≠ 0 := by unfold r;omega
  have hh : Tendsto (fun τ => qt N τ ^ r) atImInfty (𝓝 0) := by
    simpa [zero_pow hr] using (qt_zero (N:=N)).pow r
  rw [← zero_mul z]
  apply (Tendsto.mul hh a).congr
  intro τ
  rw [← mul_assoc,← zpow_natCast,← zpow_add₀ (qt_ne _ _),
    show (r:ℤ)+ -l = -t by unfold r;omega]
lemma later [NeZero N] (a : Leading N l f z) (hl : 0 < l) : IsZeroAtImInfty f :=
  zero.mp (a.before hl)
lemma scale (a : Leading N l f z) (w : ℂ) :
    Leading N l (fun τ => w*f τ) (w*z) := by simpa using (const w).mul a
lemma sum (S : Finset ι) (u : ι → ℍ → ℂ) (v : ι → ℂ)
    (h : ∀ j ∈ S, Leading N l (u j) (v j)) :
    Leading N l (fun τ => ∑ j ∈ S, u j τ) (∑ j ∈ S, v j) := by
  induction S using Finset.induction_on with
  | empty => simpa using void N l
  | @insert a S ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))
end Leading
end GLPrime.Registry
end
end
-- Registry.Advance
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
def omegaN (N : ℕ) := Complex.exp (2 * π * Complex.I / N)
lemma omega_ne (N : ℕ) : omegaN N ≠ 0 := Complex.exp_ne_zero _
lemma omega_primitive (N : ℕ) [NeZero N] : IsPrimitiveRoot (omegaN N) N :=
  Complex.isPrimitiveRoot_exp N (NeZero.ne _)
lemma omega_iff [NeZero N] (t l : ℤ) :
    omegaN N ^ t = omegaN N ^ l ↔ (t:ZMod N) = l := by
  rw [← div_eq_one_iff_eq (zpow_ne_zero _ (omega_ne _)),
    ← zpow_sub₀ (omega_ne _),(omega_primitive N).zpow_eq_one_iff_dvd,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,sub_eq_zero]
lemma qt_trans (N : ℕ) (i : ℤ) (τ : ℍ) :
    qt N ((i:ℝ) +ᵥ τ) = omegaN N ^ i * qt N τ := by
  unfold qt omegaN Function.Periodic.qParam
  rw [coe_vadd,← Complex.exp_int_mul,← Complex.exp_add]
  congr 1
  push_cast
  ring
lemma qt_period [NeZero N] (τ : ℍ) : qt N ((N:ℝ) +ᵥ τ) = qt N τ := by
  simpa [zpow_natCast,(omega_primitive N).pow_eq_one] using qt_trans N N τ
lemma hol_inv (hf : MDiff f) (he : ∀ τ, f τ ≠ 0) : MDiff (fun τ => (f τ)⁻¹) := by
  simpa [Pi.div_def] using (show MDiff (fun _ : ℍ => (1:ℂ)) from mdifferentiable_const).div hf he
lemma hol_pow (hf : MDiff f) (he : ∀ τ, f τ ≠ 0) (i : ℤ) :
    MDiff (fun τ => f τ ^ i) := by
  rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
  · simp only [zpow_natCast]
    exact hf.pow n
  simp only [zpow_neg,zpow_natCast,← inv_pow]
  exact (hol_inv hf he).pow n
lemma promote [NeZero N] (hp : ∀ τ : ℍ, f ((N:ℝ) +ᵥ τ) = f τ)
    (hd : MDiff f) (hz : IsZeroAtImInfty f) :
    ∃ c, Tendsto (fun τ => (qt N τ)⁻¹ * f τ) atImInfty (𝓝 c) := by
  have hh : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos _)
  have h₁ := periodic_comp_ofComplex hp
  have h₂ := (analyticAt_cuspFunction_zero hh h₁ hd hz.isBoundedAtImInfty).differentiableAt
  have hu := (continuousAt_dslope_same.mpr h₂).tendsto.comp (qt_zero (N:=N))
  refine ⟨_,hu.congr fun τ => ?_⟩
  dsimp only [Function.comp_apply]
  rw [dslope_of_ne _ (qt_ne N τ),slope_def_field]
  rw [hz.cuspFunction_apply_zero hh,show cuspFunction N f (qt N τ) = f τ from
    eq_cuspFunction τ hh.ne' h₁,sub_zero,sub_zero,div_eq_inv_mul]
lemma Leading.next [NeZero N] (h : Leading N l f 0) (hd : MDiff f)
    (hp : ∀ τ : ℍ, f ((N:ℝ) +ᵥ τ) = f τ) :
    ∃ z : ℂ, Leading N (l+1) f z := by
  obtain ⟨z,hz⟩ := promote (N:=N) (f:=fun τ => qt N τ ^ (-l) * f τ)
    (fun τ => by rw [qt_period,hp]) ((hol_pow (qt_hol N) (qt_ne N) _).mul hd) h
  refine ⟨z,hz.congr fun τ => ?_⟩
  rw [neg_add,zpow_add₀ (qt_ne _ _),zpow_neg_one]
  ring
lemma Leading.shift (h : Leading N l f z) (i : ℤ) :
    Leading N l (fun τ => f ((i:ℝ) +ᵥ τ)) (omegaN N ^ (i*l)*z) := by
  have ht : Tendsto (fun τ : ℍ => (i:ℝ) +ᵥ τ) atImInfty atImInfty := by
    rw [UpperHalfPlane.atImInfty, tendsto_comap_iff]
    simpa only [Function.comp_def,← coe_im,coe_vadd,Complex.add_im,Complex.ofReal_im,zero_add]
      using! (show Tendsto UpperHalfPlane.im atImInfty atTop from tendsto_comap)
  apply ((Tendsto.comp h ht).const_mul (omegaN N ^ (i*l))).congr
  intro τ
  dsimp
  rw [qt_trans,mul_zpow,zpow_mul,zpow_neg (omegaN N ^ i),
    ← mul_assoc,← mul_assoc,mul_inv_cancel₀ (zpow_ne_zero _ (zpow_ne_zero _ (omega_ne _))),one_mul]
end GLPrime.Registry
end
end
-- Registry.Scalar
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
def top (l : ℤ) (A : DM.SL) (τ : ℍ) := denom A τ ^ l
lemma top_ne (l : ℤ) (A : DM.SL) (τ : ℍ) : top l A τ ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ _)
lemma top_add (l i : ℤ) (A : DM.SL) (τ : ℍ) : top (l+i) A τ = top l A τ * top i A τ :=
  zpow_add₀ (denom_ne_zero _ _) _ _
lemma top_mul (l i : ℤ) (A : DM.SL) (τ : ℍ) : top (l*i) A τ = top l A τ ^ i :=
  zpow_mul _ _ _
lemma slash_val (h : f ∣[l] A = g) (τ : ℍ) : f (A • τ) = top l A τ * g τ := by
  have he := congrFun h τ
  rw [SL_slash_apply,zpow_neg] at he
  unfold top
  rw [← he]
  have ht := zpow_ne_zero l (denom_ne_zero A τ)
  field_simp
lemma slash_of (h : ∀ τ : ℍ, f (A • τ) = top l A τ * g τ) : f ∣[l] A = g := by
  funext τ
  rw [SL_slash_apply,h,top,zpow_neg]
  have ht := zpow_ne_zero l (denom_ne_zero A τ)
  field_simp
lemma at_trans (l : ℤ) (f : ℍ → ℂ) (i : ℤ) (τ : ℍ) :
    (f ∣[l] trans i) τ = f ((i:ℝ) +ᵥ τ) := by
  rw [SL_slash_apply,DM.trans_z]
  have hd : denom (trans i) τ = 1 := by
    change (↑(((trans i) 1 0:ℤ):ℝ):ℂ)*τ + (↑(((trans i) 1 1:ℤ):ℝ):ℂ) = 1
    rw [DM.trans_eq]
    simp
  rw [hd,one_zpow,mul_one]
lemma trans_kernel (N : ℕ) : label N (trans N) = 1 := by
  have hh := (DM.trans_iff N N 0).mpr (by simp [ZMod.natCast_self])
  simpa [DM.trans] using hh
structure Scalar (N : ℕ) (l : ℤ) (f : ℍ → ℂ) : Prop where
  hol : MDiff f
  law : ∀ A : DM.SL, label N A = 1 → f ∣[l] A = f
  bdd : ∀ A : DM.SL, IsBoundedAtImInfty (f ∣[l] A)
lemma Scalar.period (h : Scalar N l f) (τ : ℍ) : f ((N:ℝ) +ᵥ τ) = f τ := by
  simpa [at_trans] using congrFun (h.law _ (trans_kernel N)) τ
def Scalar.pack [NeZero N] (h : Scalar N l f) : ModularForm (Gamma N) l where
  toFun := f
  slash_action_eq' := by
    rintro _ ⟨γ,hγ,rfl⟩
    change f ∣[l] (γ : GL (Fin 2) ℝ) = f
    rw [← SL_slash]
    exact h.law γ (Subtype.ext (Gamma_mem'.mp hγ))
  holo' := h.hol
  bdd_at_cusps' := by
    intro c hc
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
    intro γ _
    exact h.bdd γ
lemma Scalar.negative [NeZero N] (h : Scalar N l f) (hl : l < 0) : f = 0 :=
  congrArg (fun a : ModularForm (Gamma N) l => (a : ℍ → ℂ))
    (ModularForm.isZero_of_neg_weight hl h.pack)
lemma Scalar.constant [NeZero N] (h : Scalar N 0 f) :
    ∃ c, f = Function.const ℍ c := ModularForm.eq_const_of_weight_zero h.pack
end GLPrime.Registry
end
end
-- Registry.Level
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
structure Level (l t : ℤ) (f : ℍ → ℂ) : Prop where
  hol : MDiff f
  law : ∀ A : DM.SL, f ∣[l] A = f
  lead : ∀ (N : ℕ) [NeZero N], Leading N (N*t) f 1
namespace Level
lemma mul (a : Level l t f) (b : Level i h g) :
    Level (l+i) (t+h) (fun τ => f τ * g τ) := by
  refine ⟨a.hol.mul b.hol,fun A => slash_of (fun τ => ?_),fun N _ => ?_⟩
  · rw [slash_val (a.law A),slash_val (b.law A),top_add]; ring
  rw [mul_add]
  simpa using (a.lead N).mul (b.lead N)
lemma inv (a : Level l t f) (h : ∀ τ, f τ ≠ 0) :
    Level (-l) (-t) (fun τ => (f τ)⁻¹) := by
  refine ⟨hol_inv a.hol h,fun A => slash_of (fun τ => ?_),fun N _ => ?_⟩
  · rw [slash_val (a.law A),top,top,zpow_neg,mul_inv]
  rw [mul_neg]
  simpa using (a.lead N).inv one_ne_zero
lemma one : Level 0 0 (fun _ => 1) :=
  ⟨mdifferentiable_const,fun A => slash_of fun τ => by simp [top],
    fun N _ => by rw [mul_zero];exact Leading.const _⟩
lemma pow (a : Level l t f) (n : ℕ) :
    Level (l*n) (t*n) (fun τ => f τ ^ n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [mul_add,pow_succ] using ih.mul a
lemma zpow (a : Level l t f) (h : ∀ τ, f τ ≠ 0) (i : ℤ) :
    Level (l*i) (t*i) (fun τ => f τ ^ i) := by
  rcases Int.eq_nat_or_neg i with ⟨n,rfl|rfl⟩
  · simpa using a.pow n
  simpa using (a.pow n).inv (fun τ => pow_ne_zero _ (h τ))
lemma from_mf (f : ModularForm 𝒮ℒ l) (hf : Tendsto (f : ℍ → ℂ) atImInfty (𝓝 1)) :
    Level l 0 f := by
  refine ⟨f.holo',fun A => ?_,fun N _ => by rw [mul_zero];exact Leading.zero.mpr hf⟩
  rw [SL_slash]
  exact f.slash_action_eq' _ ⟨A,rfl⟩
lemma four : Level 4 0 E₄ := from_mf _ (EisensteinSeries.tendsto_E_atImInfty (k:=4))
lemma six : Level 6 0 E₆ := from_mf _ (EisensteinSeries.tendsto_E_atImInfty (k:=6))
lemma delta : Level 12 1 discriminant := by
  refine ⟨CuspForm.discriminant.holo',fun A => ?_,fun N _ => ?_⟩
  · change (CuspForm.discriminant : ℍ → ℂ) ∣[12] A = ⇑CuspForm.discriminant
    rw [SL_slash]
    exact CuspForm.discriminant.slash_action_eq' _ ⟨A,rfl⟩
  rw [mul_one]
  apply tendsto_atImInfty_tprod_one_sub_eta_q_pow.congr
  intro τ
  rw [discriminant_eq_q_prod,zpow_neg,zpow_natCast,qt_avg,inv_mul_cancel_left₀
    (Function.Periodic.qParam_ne_zero _)]
end Level
def invariant (τ : ℍ) := E₄ τ ^ 3 * (discriminant τ)⁻¹
def differential (τ : ℍ) := E₄ τ ^ 2 * E₆ τ * (discriminant τ)⁻¹
lemma invariant_level : Level 0 (-1) invariant := by
  convert (Level.four.pow 3).mul (Level.delta.inv discriminant_ne_zero) using 1 <;> norm_num
  rfl
lemma differential_level : Level 2 (-1) differential := by
  convert ((Level.four.pow 2).mul Level.six).mul (Level.delta.inv discriminant_ne_zero)
    using 1 <;> norm_num
  rfl
end GLPrime.Registry
end
end
-- Registry.Columns
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
def Lead (N : ℕ) (t : ℤ) (F : ℍ → ι → ℂ) (v : ι → ℂ) :=
  ∀ i, Leading N t (fun τ => F τ i) (v i)
structure VectorForm (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ) (F : ℍ → ι → ℂ) : Prop where
  hol : ∀ i, MDiff (fun τ => F τ i)
  law : ∀ (A : DM.SL) (τ : ℍ),
    F (A • τ) = top l A τ • (ρ (label N A) *ᵥ F τ)
lemma hol_sum {S : Finset κ} {b : κ → ℍ → ℂ} (h : ∀ i ∈ S, MDiff (b i)) :
    MDiff (fun τ => ∑ i ∈ S, b i τ) := by
  simpa only [← Finset.sum_apply] using MDifferentiable.sum h
lemma hol_prod {S : Finset κ} {b : κ → ℍ → ℂ} (h : ∀ i ∈ S, MDiff (b i)) :
    MDiff (fun τ => ∏ i ∈ S, b i τ) := by
  simpa only [← Finset.prod_apply] using MDifferentiable.prod h
lemma limit_bdd (a : Tendsto f atImInfty (𝓝 z)) : IsBoundedAtImInfty f := by
  have h := a.norm.eventually (gt_mem_nhds (lt_add_one ‖z‖))
  obtain ⟨B,hB⟩ := atImInfty_mem _ |>.mp h
  exact isBoundedAtImInfty_iff.mpr ⟨‖z‖+1,B,fun τ ht => le_of_lt (hB τ ht)⟩
namespace VectorForm
lemma slide (h : VectorForm ρ l F) (A : DM.SL) (i : ι) :
    (fun τ => F τ i) ∣[l] A = fun τ => (ρ (label N A) *ᵥ F τ) i :=
  slash_of (fun τ => by rw [h.law];rfl)
lemma trans_eq (h : VectorForm ρ l F) (n : ℤ) (τ : ℍ) :
    F ((n:ℝ) +ᵥ τ) = ρ (label N (trans n)) *ᵥ F τ := by
  funext i
  exact (at_trans l (fun τ => F τ i) n τ).symm.trans (congrFun (h.slide _ i) τ)
lemma period (h : VectorForm ρ l F) (τ : ℍ) : F ((N:ℝ) +ᵥ τ) = F τ := by
  simpa [trans_kernel] using h.trans_eq N τ
lemma next [NeZero N] (h : VectorForm ρ l F) (a : Lead N t F 0) :
    ∃ v, Lead N (t+1) F v := by
  choose v hv using fun i => (a i).next (h.hol _) (fun τ => congrFun (h.period τ) i)
  exact ⟨v,hv⟩
lemma eig (h : VectorForm ρ l F) (a : Lead N t F v) (n : ℤ) :
    ρ (label N (trans n)) *ᵥ v = omegaN N ^ (n*t) • v := by
  funext i
  have hb := (a i).shift n
  simp only [h.trans_eq] at hb
  refine Leading.unique ?_ hb
  exact Leading.sum univ (fun j τ => ρ (label N (trans n)) i j * F τ j)
    (fun j => ρ (label N (trans n)) i j * v j) (fun j _ => (a j).scale _)
lemma times (h : VectorForm ρ l F) (b : Level s t f) :
    VectorForm ρ (s+l) (fun τ => f τ • F τ) := by
  refine ⟨fun i => b.hol.mul (h.hol i),fun A τ => ?_⟩
  rw [slash_val (b.law A),h.law,top_add,Matrix.mulVec_smul]
  simp only [smul_smul]
  congr 1
  ring
lemma combo {S : Finset κ} {G : κ → ℍ → ι → ℂ} (h : ∀ i ∈ S, VectorForm ρ l (G i)) :
    VectorForm ρ l (fun τ => ∑ i ∈ S, G i τ) := by
  constructor
  · intro i
    simp only [Finset.sum_apply]
    exact hol_sum (b:=fun j τ => G j τ i) fun j hj => (h j hj).hol i
  intro A τ
  rw [Matrix.mulVec_sum,Finset.smul_sum]
  exact sum_congr rfl fun i hi => (h _ hi).law _ _
end VectorForm
end GLPrime.Registry
end
end
-- Registry.Matrices
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
def cols (L : ι → ι → ℂ) := Matrix.of fun i j => L j i
def atPoint (U : ι → ℍ → ι → ℂ) (τ : ℍ) := cols (fun j => U j τ)
def Wt (l : ℤ) (ι : Type*) [Fintype ι] := l*(Fintype.card ι:ℤ)
lemma hol_det (h : ∀ i j, MDiff (fun τ => R τ i j)) :
    MDiff (fun τ => (R τ).det) := by
  simp only [Matrix.det_apply']
  apply hol_sum
  intro p _
  exact mdifferentiable_const.mul (hol_prod (b:=fun j τ => R τ (p j) j) (fun j _ => h _ _))
lemma packet_hol (h : ∀ j, VectorForm ρ l (U j)) : MDiff (fun τ => (atPoint U τ).det) :=
  hol_det (R:=atPoint U) fun i j => (h j).hol i
lemma packet_law (h : ∀ j, VectorForm ρ l (U j)) (A : DM.SL) (τ : ℍ) :
    atPoint U (A • τ) = top l A τ • (ρ (label N A) * atPoint U τ) := by
  ext i j
  exact congrFun ((h j).law A τ) i
lemma packet_rule (h : ∀ j, VectorForm ρ l (U j)) (A : DM.SL) (τ : ℍ) :
    (atPoint U (A • τ)).det = top (Wt l ι) A τ *
      ((ρ (label N A)).det * (atPoint U τ).det) := by
  rw [packet_law h,Matrix.det_smul,Matrix.det_mul,Wt,top_mul,zpow_natCast]
lemma packet_lead (h : ∀ j, Lead N (ν j) (U j) (L j)) :
    Leading N (∑ j, ν j) (fun τ => (atPoint U τ).det) (cols L).det := by
  simp only [Matrix.det_apply']
  apply Leading.sum
  intro p _
  exact (Leading.prod univ (fun j τ => U j τ (p j)) (fun j => L j (p j)) ν
    (fun j _ => h j _)).scale _
lemma scalar_bounded [NeZero N] {ξ : Label N → ℂ}
    (hh : MDiff f) (he : ξ 1 = 1) (hlaw : ∀ A τ, f (A • τ) = top l A τ * (ξ (label N A)*f τ))
    (ha : Leading N i f z) (hi : (l.natAbs+1:ℤ)*N ≤ i) : f = 0 := by
  let s : ℤ := -((l.natAbs:ℤ)+1)
  let g (τ : ℍ) := discriminant τ ^ s
  have hg : Level (12*s) s g := by simpa using Level.delta.zpow discriminant_ne_zero s
  have hn : 12*s+l < 0 := by unfold s;omega
  have hr (A : DM.SL) : (fun τ => g τ * f τ) ∣[12*s+l] A =
      fun τ => ξ (label N A)*(g τ * f τ) := by
    apply slash_of
    intro τ
    rw [hlaw,slash_val (hg.law A),top_add]
    ring
  have hv : 0 ≤ (N:ℤ)*s+i := by dsimp [s];rw [mul_neg,mul_comm];omega
  have hw := (hg.lead N).mul ha
  have ht : IsBoundedAtImInfty (fun τ => g τ * f τ) := by
    rcases hv.eq_or_lt with he|hh
    · rw [← he] at hw
      exact limit_bdd (Leading.zero.mp hw)
    exact (hw.later hh).isBoundedAtImInfty
  have hs : Scalar N (12*s+l) (fun τ => g τ*f τ) := by
    refine ⟨hg.hol.mul hh,fun A hA => ?_,fun A => ?_⟩
    · rw [hr,hA,he];simp
    rw [hr]
    exact (const_boundedAtFilter _ _).mul ht
  have h₀ := hs.negative hn
  funext τ
  exact (mul_eq_zero.mp (congrFun h₀ τ)).resolve_left (zpow_ne_zero _ (discriminant_ne_zero _))
def budget (N : ℕ) (ι : Type*) [Fintype ι] (l : ℤ) :=
  ((Wt l ι).natAbs+1:ℤ)*N
lemma total_lt [NeZero N] (h : ∀ j, VectorForm ρ l (U j))
    (hv : ∀ j, Lead N (ν j) (U j) (L j))
    (hd : ∃ τ, (atPoint U τ).det ≠ 0) :
    ∑ j, ν j < budget N ι l := by
  by_contra! ht
  have h₀ := scalar_bounded (ξ:=fun g => (ρ g).det) (packet_hol h)
    (by rw [map_one,Matrix.det_one]) (packet_rule h) (packet_lead hv) ht
  obtain ⟨τ,hτ⟩ := hd
  exact hτ (congrFun h₀ _)
end GLPrime.Registry
end
end
-- Registry.Optimal
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
structure Trial (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ)
    (U : ι → ℍ → ι → ℂ) (ν : ι → ℤ) (L : ι → ι → ℂ) : Prop where
  law : ∀ j, VectorForm ρ l (U j)
  lead : ∀ j, Lead N (ν j) (U j) (L j)
  free : ∃ τ, (atPoint U τ).det ≠ 0
def Eligible (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ) :=
  ∃ U ν L, Trial ρ l U ν L
structure Optimal (ρ : Label N →* Matrix ι ι ℂ) (l : ℤ)
    (U : ι → ℍ → ι → ℂ) (ν : ι → ℤ) (L : ι → ι → ℂ)
    : Prop extends Trial ρ l U ν L where
  high : ∀ U' ν' L', Trial ρ l U' ν' L' → ∑ j, ν' j ≤ ∑ j, ν j
lemma Eligible.optimize [NeZero N] (h : Eligible ρ l) : ∃ U ν L, Optimal ρ l U ν L := by
  let P (x : ℤ) := ∃ U ν L, Trial ρ l U ν L ∧ x = ∑ j, ν j
  have hb : ∃ b, ∀ z, P z → z ≤ b := by
    refine ⟨budget N ι l,fun z hz => ?_⟩
    obtain ⟨_,_,_,h,rfl⟩ := hz
    exact (total_lt h.law h.lead h.free).le
  obtain ⟨U,ν,L,h⟩ := h
  obtain ⟨x,⟨V,ν',L',g,rfl⟩,hx⟩ := Int.exists_greatest_of_bdd hb ⟨_,U,ν,L,h,rfl⟩
  exact ⟨V,ν',L',g,fun U ν L ht => hx _ ⟨U,ν,L,ht,rfl⟩⟩
omit [Fintype ι] in
lemma change_column (U : ι → ℍ → ι → ℂ) (j : ι) (F : ℍ → ι → ℂ) (τ : ℍ) :
    atPoint (Function.update U j F) τ = (atPoint U τ).updateCol j (F τ) := by
  ext i r
  by_cases h : r = j <;> simp [atPoint,cols,h]
lemma Optimal.replace (h : Optimal ρ l U ν L) (j : ι)
    (hf : VectorForm ρ l F) (hx : Lead N t F v) (ht : ν j < t) (τ : ℍ) :
    ((atPoint U τ).updateCol j (F τ)).det = 0 := by
  by_contra hc
  have ha : Trial ρ l (Function.update U j F) (Function.update ν j t) (Function.update L j v) := by
    refine ⟨fun i => ?_,fun i => ?_,τ,by rwa [change_column]⟩
    · by_cases hi : i = j
      · simpa [hi]
      simpa [hi] using h.law i
    by_cases hi : i = j
    · simpa [hi]
    simpa [hi] using h.lead i
  have hb := h.high _ _ _ ha
  have hd : ∑ i, ν i < ∑ i, Function.update ν j t i := by
    refine sum_lt_sum ?_ ⟨j,mem_univ _,by simpa⟩
    intro i _
    by_cases hi : i = j
    · simpa [hi] using ht.le
    simp [hi]
  exact hb.not_gt hd
lemma Optimal.eig (h : Optimal ρ l U ν L) (j : ι) :
    ρ (label N (trans 1)) *ᵥ L j = omegaN N ^ (ν j) • L j := by
  simpa using (h.law j).eig (h.lead j) 1
lemma change_det (A : Matrix ι ι ℂ) (j : ι) (c : ι → ℂ) :
    (A.updateCol j (A *ᵥ c)).det = c j * A.det := by
  have hh : A *ᵥ c = fun k => ∑ i, c i • A k i := by
    ext k
    simp [Matrix.mulVec,dotProduct,mul_comm]
  rw [hh,Matrix.det_updateCol_sum,smul_eq_mul]
end GLPrime.Registry
end
end
-- Registry.Frequencies
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
omit [DecidableEq ι] in
lemma cols_sum (L : ι → ι → ℂ) (v : ι → ℂ) :
    cols L *ᵥ v = ∑ j, v j • L j := by
  funext i
  simp [Matrix.mulVec,dotProduct,cols,Finset.sum_apply,mul_comm]
lemma Optimal.diagonal (h : Optimal ρ l U ν L) (c : ι → ℂ) :
    ρ (label N (trans 1)) *ᵥ (cols L *ᵥ c) =
      cols L *ᵥ fun j => omegaN N ^ (ν j) * c j := by
  rw [cols_sum,Matrix.mulVec_sum,cols_sum]
  exact sum_congr rfl fun i _ => by rw [Matrix.mulVec_smul,h.eig,smul_smul,mul_comm]
lemma Optimal.narrow (h : Optimal ρ l U ν L) {j : ι} (hc : cols L *ᵥ u = 0)
    (hj : u j ≠ 0) (S : Finset ι) :
    ∃ c : ι → ℂ, cols L *ᵥ c = 0 ∧ c j ≠ 0 ∧ ∀ i ∈ S, c i ≠ 0 →
      omegaN N ^ (ν i) = omegaN N ^ (ν j) := by
  induction S using Finset.induction_on with
  | empty => exact ⟨u,hc,hj,by simp⟩
  | @insert i S _ ih =>
    obtain ⟨c,hc,hj,hS⟩ := ih
    by_cases he : omegaN N ^ (ν i) = omegaN N ^ (ν j)
    · refine ⟨c,hc,hj,fun k hk ht => ?_⟩
      rcases mem_insert.mp hk with rfl|hk
      · exact he
      exact hS _ hk ht
    let d (k : ι) := omegaN N ^ (ν k) * c k
    let e := d - omegaN N ^ (ν i) • c
    refine ⟨e,?_,?_,?_⟩
    · have hd : cols L *ᵥ d = 0 := by unfold d;rw [← h.diagonal,hc,Matrix.mulVec_zero]
      unfold e
      rw [Matrix.mulVec_sub,hd,Matrix.mulVec_smul,hc,smul_zero,sub_zero]
    · change omegaN N ^ ν j * c j - omegaN N ^ ν i * c j ≠ 0
      rw [← sub_mul]
      exact mul_ne_zero (sub_ne_zero.mpr (Ne.symm he)) hj
    intro k hk ht
    rcases mem_insert.mp hk with rfl|hk
    · simp [e,d] at ht
    apply hS _ hk
    intro hc'
    simp [e,d,hc'] at ht
lemma Optimal.dependence [NeZero N] (h : Optimal ρ l U ν L) (hd : (cols L).det = 0) :
    ∃ (c : ι → ℂ) (j : ι), cols L *ᵥ c = 0 ∧ c j ≠ 0 ∧
      ∀ i, c i ≠ 0 → ∃ n : ℕ, ν i = ν j + (N:ℤ)*n := by
  obtain ⟨a,ha,hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  obtain ⟨c,hc,hi,hS⟩ := h.narrow hx (show a i ≠ 0 from hi) univ
  let V := univ.filter (fun j => c j ≠ 0)
  obtain ⟨j,hj,hh⟩ := V.exists_min_image ν ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have hj' := (mem_filter.mp hj).2
  refine ⟨c,j,hc,hj',fun k hk => ?_⟩
  have he : (ν k : ZMod N) = ν j := (omega_iff _ _).mp
    ((hS k (mem_univ _) hk).trans (hS j (mem_univ _) hj').symm)
  have hd : (N:ℤ) ∣ ν k - ν j :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by rw [Int.cast_sub,he,sub_self])
  have hv := hh k (mem_filter.mpr ⟨mem_univ _,hk⟩)
  obtain ⟨x,hx⟩ := hd
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_right (by rw [← hx];omega)
    (show 0 < (N:ℤ) by exact_mod_cast NeZero.pos N)
  exact ⟨x.toNat,by rw [Int.toNat_of_nonneg hx',← hx];omega⟩
end GLPrime.Registry
end
end
-- Registry.Invariant
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
def combine (r : ι → ℕ) (c : ι → ℂ) (U : ι → ℍ → ι → ℂ) (τ : ℍ) :=
  ∑ i, (c i * invariant τ ^ r i) • U i τ
lemma VectorForm.scale (h : VectorForm ρ l F) (a : ℂ) :
    VectorForm ρ l (fun τ => a • F τ) := by
  refine ⟨fun i => mdifferentiable_const.mul (h.hol i),fun A τ => ?_⟩
  rw [h.law,Matrix.mulVec_smul,smul_comm]
lemma VectorForm.mono (h : VectorForm ρ l F) (c : ℂ) (n : ℕ) :
    VectorForm ρ l (fun τ => (c * invariant τ ^ n) • F τ) := by
  simpa only [zero_mul,zero_add,← mul_smul] using
    (h.times (invariant_level.pow n)).scale c
lemma mix (h : ∀ j, VectorForm ρ l (U j)) (r : ι → ℕ) (c : ι → ℂ) :
    VectorForm ρ l (combine r c U) :=
  VectorForm.combo (G:=fun i τ => (c i * invariant τ ^ r i) • U i τ)
    fun j _ => (h j).mono _ _
omit [DecidableEq ι] in
lemma mix_eq (r : ι → ℕ) (c : ι → ℂ) (U : ι → ℍ → ι → ℂ) (τ : ℍ) :
    combine r c U τ = atPoint U τ *ᵥ (fun i => c i * invariant τ ^ r i) :=
  (cols_sum _ _).symm
omit [DecidableEq ι] in
lemma mix_lead [NeZero N] (h : ∀ i, Lead N (ν i) (U i) (L i)) (r : ι → ℕ) (c : ι → ℂ)
    (hr : ∀ i, c i ≠ 0 → ν i = t + (N:ℤ)*r i) :
    Lead N t (combine r c U) (cols L *ᵥ c) := by
  intro j
  simp only [cols_sum,combine,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply Leading.sum
  intro i _
  by_cases hc : c i = 0
  · simpa [hc] using Leading.void N t
  have ht := (((invariant_level.pow (r i)).lead N).mul (h i j)).scale (c i)
  rw [hr i hc,show (N:ℤ)*(-1*(r i:ℤ))+(t+N*r i)=t by ring] at ht
  simpa only [mul_assoc,one_mul] using ht
omit [DecidableEq ι] [Fintype ι] in
lemma pick_orders {c : ι → ℂ} (he : ∀ i, c i ≠ 0 → ∃ n : ℕ, ν i = t+(N:ℤ)*n) :
    ∃ r : ι → ℕ, ∀ i, c i ≠ 0 → ν i = t+(N:ℤ)*r i := by
  choose! r hr using he
  exact ⟨r,hr⟩
theorem Optimal.nonsingular [NeZero N] (h : Optimal ρ l U ν L) : (cols L).det ≠ 0 := by
  intro he
  obtain ⟨c,j,h₀,hc,hm⟩ := h.dependence he
  obtain ⟨r,hr⟩ := pick_orders hm
  have ha := mix_lead h.lead r c hr
  rw [h₀] at ha
  obtain ⟨v,hv⟩ := (mix h.law r c).next ha
  obtain ⟨τ,hτ⟩ := h.free
  have hd := h.replace j (mix h.law r c) hv (by omega) τ
  have hj : r j = 0 := by
    have hn : (N:ℤ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have ht : (N:ℤ)*(r j:ℤ) = 0 := by linarith [hr j hc]
    exact_mod_cast (mul_eq_zero.mp ht).resolve_left hn
  rw [mix_eq,change_det,hj,pow_zero,mul_one] at hd
  exact mul_ne_zero hc hτ hd
end GLPrime.Registry
end
end
-- Registry.Replace
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
lemma possible (A : Matrix ι ι ℂ) (h : A.det ≠ 0) (v : ι → ℂ) :
    ∃ c, A *ᵥ c = v :=
  Matrix.mulVec_surjective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h)) v
lemma cancel (A : Matrix ι ι ℂ) (h : A.det ≠ 0) :
    Function.Injective A.mulVec :=
  Matrix.mulVec_injective_iff_isUnit.mpr (A.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h))
lemma hol_extension (hh : MDiff f) (hd : MDiff g) (he : ∃ τ, f τ ≠ 0)
    (h : ∀ τ, f τ ≠ 0 → g τ = 0) : g = 0 := by
  have ht : f * g = 0 := by
    funext τ
    by_cases hv : f τ = 0 <;> simp [hv,h]
  obtain ⟨τ,hτ⟩ := he
  exact ((UpperHalfPlane.mul_eq_zero_iff hh hd).mp ht).resolve_left fun e => hτ (congrFun e τ)
lemma update_lead (h : ∀ i, Lead N (ν i) (U i) (L i)) (j : ι) (hf : Lead N t F v) :
    Leading N (∑ i, Function.update ν j t i)
      (fun τ => ((atPoint U τ).updateCol j (F τ)).det) ((cols L).updateCol j v).det := by
  have ht : ∀ i, Lead N (Function.update ν j t i) (Function.update U j F i)
      (Function.update L j v i) := by
    intro i
    by_cases hi : i = j
    · simpa [hi]
    simpa [hi] using h i
  have he : cols (Function.update L j v) = (cols L).updateCol j v := by
    ext i r
    by_cases hr : r = j <;> simp [cols,hr]
  simpa only [change_column,he] using packet_lead ht
lemma Optimal.ceiling (h : Optimal ρ l U ν L) (hf : VectorForm ρ l F)
    (hx : Lead N t F v) (j : ι) (ht : ν j < t) :
    ((cols L).updateCol j v).det = 0 := by
  have ha := update_lead h.lead j hx
  simp only [h.replace j hf hx ht] at ha
  exact ha.unique (Leading.void _ _)
lemma Optimal.high_zero (h : Optimal ρ l U ν L) (hf : VectorForm ρ l F)
    (hx : Lead N t F v) (ht : ∀ j, ν j < t) : F = 0 := by
  have ha (τ : ℍ) (hd : (atPoint U τ).det ≠ 0) : F τ = 0 := by
    obtain ⟨c,hc⟩ := possible _ hd (F τ)
    have hv : c = 0 := by
      funext j
      have hh := h.replace j hf hx (ht j) τ
      rw [← hc,change_det] at hh
      exact (mul_eq_zero.mp hh).resolve_right hd
    rw [← hc,hv,Matrix.mulVec_zero]
  funext τ i
  exact congrFun (hol_extension (packet_hol h.law) (hf.hol i) h.free
    (fun τ hd => congrFun (ha τ hd) i)) τ
lemma Optimal.relevant [NeZero N] (h : Optimal ρ l U ν L) (hf : VectorForm ρ l F)
    (hx : Lead N t F v) {c : ι → ℂ} (hc : cols L *ᵥ c = v) (j : ι) (hj : c j ≠ 0) :
    ∃ n : ℕ, ν j = t + (N:ℤ)*n := by
  have ht : t ≤ ν j := by
    by_contra! he
    have ha := h.ceiling hf hx j he
    rw [← hc,change_det] at ha
    exact mul_ne_zero hj h.nonsingular ha
  have hd := h.diagonal c
  rw [hc,hf.eig hx,one_mul,← hc,← Matrix.mulVec_smul] at hd
  have he := congrFun (cancel _ h.nonsingular hd) j
  change omegaN N ^ t * c j = omegaN N ^ ν j * c j at he
  have hu := (omega_iff _ _).mp (mul_right_cancel₀ hj he.symm)
  have hv : (N:ℤ) ∣ ν j - t := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    (by rw [Int.cast_sub,hu,sub_self])
  obtain ⟨x,hx⟩ := hv
  have hx' : 0 ≤ x := nonneg_of_mul_nonneg_right (by rw [← hx];omega)
    (show 0 < (N:ℤ) by exact_mod_cast NeZero.pos N)
  exact ⟨x.toNat,by rw [Int.toNat_of_nonneg hx',← hx];omega⟩
end GLPrime.Registry
end
end
-- Registry.Layers
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
omit [Fintype ι] [DecidableEq ι] in
lemma Lead.down [NeZero N] (a : Lead N t F v) (hl : s < t) :
    Lead N s F 0 := fun i => (a i).before hl
lemma VectorForm.sub (a : VectorForm ρ l F) (b : VectorForm ρ l G) :
    VectorForm ρ l (F-G) := by
  refine ⟨fun i => (a.hol i).sub (b.hol i),fun A τ => ?_⟩
  rw [Pi.sub_apply,a.law,b.law,Pi.sub_apply,Matrix.mulVec_sub,smul_sub]
lemma VectorForm.zero : VectorForm ρ l 0 :=
  ⟨fun _ => mdifferentiable_const,fun A τ => by rw [Pi.zero_apply,Pi.zero_apply,
    Matrix.mulVec_zero,smul_zero]⟩
def layer (ρ : Label N →* Matrix ι ι ℂ) (l t : ℤ) : Submodule ℂ (ℍ → ι → ℂ) := {
  carrier := {F | VectorForm ρ l F ∧ ∃ v, Lead N t F v}
  zero_mem' := ⟨VectorForm.zero,0,fun i => Leading.void _ _⟩
  , add_mem' := by
    rintro F G ⟨hF,v,hv⟩ ⟨hG,w,hw⟩
    refine ⟨⟨fun i => (hF.hol i).add (hG.hol i),fun A τ => ?_⟩,
      v+w,fun i => (hv _).add (hw _)⟩
    rw [Pi.add_apply,hF.law,hG.law,Pi.add_apply,Matrix.mulVec_add,smul_add]
  smul_mem' := by
    rintro c F ⟨hF,v,hv⟩
    exact ⟨hF.scale c,c • v,fun i => (hv _).scale c⟩
}
lemma layer_antitone [NeZero N] (ht : s ≤ t) : layer ρ l t ≤ layer ρ l s := by
  rcases ht.eq_or_lt with rfl|ht
  · exact le_rfl
  rintro F ⟨hf,v,hv⟩
  exact ⟨hf,0,hv.down ht⟩
def powerTerm (F : ℍ → ι → ℂ) (n : ℕ) := fun τ => invariant τ ^ n • F τ
lemma power_form (a : VectorForm ρ l F) (n : ℕ) : VectorForm ρ l (powerTerm F n) := by
  unfold powerTerm
  simpa only [one_mul] using! a.mono 1 n
omit [Fintype ι] [DecidableEq ι] in
lemma power_lead [NeZero N] (a : Lead N t F v) (n : ℕ) :
    Lead N (t-N*n) (powerTerm F n) v := by
  intro j
  have ht := ((invariant_level.pow n).lead N).mul (a j)
  rw [show (N:ℤ)*(-1*(n:ℤ))+t = t-N*n by ring,one_mul] at ht
  exact ht
def qty (N : ℕ) (t x : ℤ) := ((x-t)/(N:ℤ)+1).toNat
lemma lt_qty [NeZero N] : n < qty N t l ↔ t ≤ l-(N:ℤ)*n := by
  have hn : (0:ℤ) < N := by exact_mod_cast NeZero.pos N
  have he := Int.le_ediv_iff_mul_le hn (b:=l-t) (a:=(n:ℤ))
  unfold qty
  rw [mul_comm]
  omega
abbrev Slots (N : ℕ) (ν : ι → ℤ) (t : ℤ) := Σ j, Fin (qty N t (ν j))
def terms (N : ℕ) (ν : ι → ℤ) (U : ι → ℍ → ι → ℂ) (t : ℤ)
    (i : Slots N ν t) := powerTerm (U i.1) i.2.val
lemma Trial.contains [NeZero N] (h : Trial ρ l U ν L) (t : ℤ) (i : Slots N ν t) :
    terms N ν U t i ∈ layer ρ l t :=
  layer_antitone (lt_qty.mp i.2.isLt)
    (show powerTerm _ _ ∈ layer ρ l (ν i.1-N*i.2.val) from
      ⟨power_form (h.law i.1) _, L i.1,power_lead (h.lead i.1) _⟩)
end GLPrime.Registry
end
end
-- Registry.Generation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Registry
variable {N P k n m r j d : ℕ} {x y z w μ : ℂ} {a b : ℝ}
open UpperHalfPlane ModularForm CongruenceSubgroup
open scoped UpperHalfPlane Manifold MatrixGroups ModularForm
open DM (label Label trans)
variable {τ : ℍ} {γ δ : Label N} {A B : DM.SL} {i l t h s : ℤ}
  {f g : ℍ → ℂ} {ι κ : Type*}
open scoped Matrix
variable [Fintype ι] [DecidableEq ι]
  {ρ σ : Label N →* Matrix ι ι ℂ} {F G : ℍ → ι → ℂ} {u v : ι → ℂ}
variable {U V : ι → ℍ → ι → ℂ} {L : ι → ι → ℂ} {ν : ι → ℤ}
  {R S : ℍ → Matrix ι ι ℂ}
variable [NeZero N]
omit [DecidableEq ι] in
lemma combine_span {r : ι → ℕ} {c : ι → ℂ}
    (hr : ∀ i, c i ≠ 0 → ν i = s+(N:ℤ)*r i) (hst : t ≤ s) (U : ι → ℍ → ι → ℂ) :
    combine r c U ∈ Submodule.span ℂ (Set.range (terms N ν U t)) := by
  let B := Submodule.span ℂ (Set.range (terms N ν U t))
  have ht : combine r c U = ∑ i, c i • powerTerm (U i) (r i) := by
    funext τ
    simp only [combine,Finset.sum_apply,Pi.smul_apply,powerTerm,smul_smul]
  rw [ht]
  apply B.sum_mem
  intro i _
  by_cases hi : c i = 0
  · simp [hi]
  have hn : r i < qty N t (ν i) := lt_qty.mpr (by rw [hr i hi];omega)
  exact B.smul_mem _ (Submodule.subset_span ⟨⟨i,r i,hn⟩,rfl⟩)
theorem Optimal.span_aux (h : Optimal ρ l U ν L) (hf : VectorForm ρ l F)
    (hx : Lead N s F v) (hst : t ≤ s) (n : ℕ) (hn : ∀ j, ν j < s+n) :
    F ∈ Submodule.span ℂ (Set.range (terms N ν U t)) := by
  induction n generalizing s F v with
  | zero =>
    have hz := h.high_zero hf hx (fun j => by simpa using hn j)
    simp [hz]
  | succ n ih =>
    obtain ⟨c,hc⟩ := possible _ h.nonsingular v
    obtain ⟨r,hr⟩ := pick_orders (h.relevant hf hx hc)
    have ht := mix_lead h.lead r c hr
    rw [hc] at ht
    have hG := hf.sub (mix h.law r c)
    have hz : Lead N s (F-combine r c U) 0 :=
      fun i => by simpa only [sub_self] using! (hx i).sub (ht i)
    obtain ⟨w,hw⟩ := hG.next hz
    have ha := ih hG hw (by omega) (fun j => by have := hn j;omega)
    simpa only [sub_add_cancel] using Submodule.add_mem _ ha (combine_span hr hst U)
theorem Optimal.span (h : Optimal ρ l U ν L) (t : ℤ) :
    layer ρ l t = Submodule.span ℂ (Set.range (terms N ν U t)) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩;exact h.contains _ i))
  rintro F ⟨hf,v,hv⟩
  obtain ⟨a,ha⟩ := (Set.finite_range ν).bddAbove
  exact h.span_aux hf hv le_rfl ((a-t).toNat+1)
    fun j => by have := ha (Set.mem_range_self j);omega
end GLPrime.Registry
end
end
