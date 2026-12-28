import Conjectures.Goldbach.Ogp01AnglesTypical.Book003Local
import Conjectures.Goldbach.Ogp01AnglesTypical.Book005AngleLaw
import Conjectures.Goldbach.Ogp01AnglesTypical.Book008PrimeMass
import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleMinorArcsDirichlet
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Line.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {θ : ℕ → ℝ} {ψ : DirichletCharacter ℂ q} {k : ℕ} {ω : ℕ → ℂ}
variable {r i : ℕ} {S : Finset ℕ}
lemma reduced_bound (hq : 0 < q) (hi : i < q) (hc : i.Coprime q)
    (hu : ∀ ψ : DirichletCharacter ℂ q, ‖∑ p ∈ S, ψ p * a p‖ ≤ M) :
    ‖∑ p ∈ S.filter (fun p => p % q = i), a p‖ ≤ M := by
  let : NeZero q := ⟨hq.ne'⟩
  have hv := (ZMod.isUnit_iff_coprime i q).mpr hc
  have hq' : 0 < (q.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have he : (q.totient:ℂ) * (∑ p ∈ S.filter (fun p => p % q = i), a p) =
      ∑ ψ : DirichletCharacter ℂ q, ψ ((i:ZMod q)⁻¹) * (∑ p ∈ S, ψ p*a p) := by
    simp only [sum_filter,mul_sum,← mul_assoc]
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun p _ => ?_
    rw [← sum_mul,DirichletCharacter.sum_char_inv_mul_char_eq ℂ hv]
    simp only [ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hi,eq_comm (a:=i)]
    split <;> simp
  have hn : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  apply le_of_mul_le_mul_left _ hq'
  rw [← Complex.norm_natCast,← norm_mul,he,Complex.norm_natCast]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ M ?_).trans_eq
    (by rw [card_univ,hn,nsmul_eq_mul]))
  intro ψ _
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ψ.norm_le_one _)).trans (hu ψ)
lemma nonunit_small (hq : 0 < q) (hc : ¬i.Coprime q)
    (hp : p.Prime) (hi : p % q = i) : p ≤ q := by
  subst i
  exact Nat.le_of_dvd hq (by
    by_contra hd
    apply hc
    unfold Nat.Coprime
    rw [← Nat.gcd_rec,Nat.gcd_comm]
    exact hp.coprime_iff_not_dvd.mpr hd)
lemma nonunit_bound (hq : 0 < q) (hc : ¬i.Coprime q) (hS : ∀ p ∈ S, p.Prime)
    (hm : 0 ≤ M) (ha : ∀ p ∈ S, ‖a p‖ ≤ M) :
    ‖∑ p ∈ S.filter (fun p => p % q = i), a p‖ ≤ q*M := by
  have hs : S.filter (fun p => p % q = i) ⊆ Icc 1 q := by
    intro p hp
    obtain ⟨hp,hr⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(hS _ hp).one_le,nonunit_small hq hc (hS _ hp) hr⟩
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ M
    (fun p hp => ha _ (mem_filter.mp hp).1)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    ((card_le_card hs).trans (by simp))) hm
lemma ranges (N n : ℕ) :
    good N (n:ℝ) = (range (n+1)).filter (fun p => p.Prime ∧ ¬p ∣ N) := by
  ext p
  rw [mem_good (by positivity),Nat.cast_le,mem_filter,mem_range,Nat.lt_succ_iff]
  tauto
def rotated (θ : ℕ → ℝ) (ω : ℕ → ℂ) (m p : ℕ) :=
  ω p ^ (m % 2) * Circle.coeff θ m p
lemma rotated_sum (N n m : ℕ) (θ : ℕ → ℝ) (ω : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) :
    (∑ p ∈ good N (n:ℝ), ψ p * rotated θ ω m p) =
      ∑ p ∈ range (n+1), scalar (twist N θ ω m ψ) p := by
  rw [ranges,sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [scalar,twist]
  split
  · rename_i hp
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp.1,rotated,Circle.coeff]
    ring
  rw [mul_zero]
lemma split_bound (hq : 0 < q) (hd : r ∣ q) (hm : 0 ≤ M)
    (hω : ∀ p ∈ S, ‖ω p‖ = 1) (hp : ∀ p, ω p = ω (p % q))
    (hu : ∀ j < q, ‖∑ p ∈ S.filter (fun p => p % q = j), ω p * a p‖ ≤ M) (i : ℕ) :
    ‖∑ p ∈ S.filter (fun p => p % r = i), a p‖ ≤ q*M := by
  have hv : ∀ p ∈ S.filter (fun p => p % r = i), p % q ∈ range q :=
    fun p _ => mem_range.mpr (Nat.mod_lt p hq)
  rw [← sum_fiberwise_of_maps_to hv]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ M ?_).trans_eq
    (by rw [card_range,nsmul_eq_mul]))
  intro j hj
  by_cases h : j % r = i
  · have he : (S.filter (fun p => p % r = i)).filter (fun p => p % q = j) =
        S.filter (fun p => p % q = j) := by
      ext p
      simp only [mem_filter]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,by
        rw [← Nat.mod_mod_of_dvd p hd,t.2,h]⟩,t.2⟩⟩
    rw [he]
    rcases (S.filter (fun p => p % q = j)).eq_empty_or_nonempty with h₀|⟨p,hr⟩
    · simpa [h₀] using hm
    have hc (p) (ht : p ∈ S.filter (fun p => p % q = j)) : ω j = ω p := by
      rw [hp p,(mem_filter.mp ht).2]
    have hn : ‖ω j‖ = 1 := (congrArg norm (hc _ hr)).trans (hω _ (mem_filter.mp hr).1)
    rw [← one_mul (‖_‖),← hn,← norm_mul,mul_sum]
    refine le_trans (le_of_eq (congrArg norm (sum_congr rfl ?_))) (hu j (mem_range.mp hj))
    intro p hp'
    rw [hc p hp']
  have he : (S.filter (fun p => p % r = i)).filter (fun p => p % q = j) = ∅ := by
    refine eq_empty_of_forall_notMem fun p h₁ => h ?_
    simp only [mem_filter] at h₁
    rw [← h₁.2,Nat.mod_mod_of_dvd p hd,h₁.1.2]
  simpa [he] using hm
end GLPrime.Line
end
end

-- Line.NonCM
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {θ : ℕ → ℝ} {ψ : DirichletCharacter ℂ q} {k : ℕ} {ω : ℕ → ℂ}
open OGP OGP.Model OGP.Gain.Pairs Law.Trunc HolShift
lemma Setup.tiny (h : Setup X) (hr : Ready X) :
    limitQ X ^ 3 ≤ X / limitQ X ^ 8 := by
  rw [le_div_iff₀ (pow_pos (q_pos X) _),← pow_add]
  refine (pow_le_pow_right₀ h.lo (by decide : 3+8 ≤ 6*4)).trans ?_
  rw [pow_mul]
  refine (pow_le_pow_left₀ (by have := q_pos X;positivity) hr.upper 4).trans_eq ?_
  rw [← Real.rpow_mul_natCast (le_of_lt hr.base.pos)]
  norm_num
lemma bounded_mod (hω : Phase N ω) (hr : Ready X) (h : Setup X)
    (hb : (m:ℝ) ≤ center X^2) (hn : (n:ℝ) ≤ X)
    (hq : 0 < q) (hu : (q:ℝ) ≤ (limitQ X)^2)
    (hg : ∀ ψ : DirichletCharacter ℂ q, Good (twist N θ ω m ψ) (height X) (width X) B) :
    ∀ i < q, ‖∑ p ∈ (good N (n:ℝ)).filter (fun p => p % q = i), rotated θ ω m p‖ ≤
      X/(limitQ X)^8 := by
  intro i hi
  have hm : (m:ℝ)+1 ≤ 2*log X := by linarith only [hb,hr.yL,h.log_large]
  by_cases hc : i.Coprime q
  · refine reduced_bound hq hi hc fun ψ => ?_
    rw [rotated_sum]
    exact (hg ψ).prefix_bound h hn fun p => (twist_le _ _ _ _ _ hω p).trans hm
  refine (nonunit_bound hq hc (fun _ hp => (mem_filter.mp hp).2.1)
    (q_pos X).le ?_).trans ((mul_le_mul_of_nonneg_right hu (q_pos X).le).trans
      ((le_of_eq (pow_succ _ 2).symm).trans (h.tiny hr)))
  intro p hp
  obtain ⟨hp',hd,hpn⟩ := (mem_good (by positivity)).mp hp
  rw [rotated,norm_mul,norm_pow,hω p hp' hd,one_pow,one_mul]
  refine (Circle.coeff_X θ m hr.base ((mem_good hr.base.pos.le).mpr
    ⟨hp',hd,hpn.trans hn⟩)).trans ?_
  exact (mul_le_mul_of_nonneg_right hm hr.base.lp.le).trans
    (le_trans (by nlinarith) h.saves)
end GLPrime.Line
end
end

-- Line.Rare
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
open Real HolShift
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
def angle (x : ℝ) := 2 * arccos (x/2)
end GLPrime.Line.CM
end
end

-- Line.Polynomial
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
def P (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n+2 => x * P x (n+1) - P x n
lemma P_neg (x : ℝ) (n : ℕ) : P (-x) n = (-1:ℝ)^n * P x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P]
  | more n h₁ h₂ =>
    rw [P,P, h₁,h₂,pow_succ,pow_succ]
    ring
lemma U_cos (t : ℝ) : U 1 t = 2 * Real.cos t := by
  rw [← char_val,char,u_one]
  simp [wave,Complex.exp_re,Complex.mul_re,Complex.mul_im,two_mul]
lemma P_cos (t : ℝ) (n : ℕ) : (P (2 * Real.cos t) n:ℂ) = U n t := by
  induction n using Nat.twoStepInduction with
  | zero => simp [P]
  | one => simp [P,U_cos]
  | more n h₁ h₂ =>
    rw [P,Complex.ofReal_sub,Complex.ofReal_mul,h₁,h₂,Complex.ofReal_mul,
      Complex.ofReal_ofNat,← U_cos]
    exact (eq_sub_of_add_eq (u_step n t)).symm
lemma P_le (hx : 0 ≤ x) (hx' : x ≤ 2) (n : ℕ) : |P x n| ≤ n+1 := by
  have h := U_norm n (Real.arccos (x/2))
  rw [← P_cos,Real.cos_arccos (by linarith) (by linarith),mul_div_cancel₀ _
    (by norm_num : (2:ℝ) ≠ 0),Complex.norm_real,Real.norm_eq_abs] at h
  exact h
lemma P_large (hx : 2 < x) (n : ℕ) :
    (x-1)^n ≤ P x n ∧ (x-1) * P x n ≤ P x (n+1) := by
  have hh : 1 < x-1 := by linarith
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have hp : 0 ≤ P x n := le_trans (pow_nonneg (by linarith) _) ih.1
    have hv := (le_mul_of_one_le_left hp hh.le).trans ih.2
    constructor
    · rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left ih.1 (by linarith)) ih.2
    rw [P]
    linarith only [hv]
end GLPrime.Line.Satake
end
end

-- Line.Detector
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
open ArithmeticFunction
open scoped ArithmeticFunction
lemma bounded (ha : ∀ᶠ n in atTop, ‖a n‖ ≤ M) : ∃ H : ℝ, ∀ n : ℕ, ‖a n‖ ≤ H := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 ha
  obtain ⟨B,hB⟩ := ((Set.finite_Iio m).image fun n : ℕ => ‖a n‖).bddAbove
  refine ⟨max B M,fun n => ?_⟩
  rcases lt_or_ge n m with h|h
  · exact le_max_of_le_left (hB ⟨n,h,rfl⟩)
  exact le_max_of_le_right (hm n h)
end GLPrime.Line.Satake
end
end

-- Line.Raw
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
def term (m : ℕ) (x : ℝ) (z : ℂ) : ℂ :=
  (P x m:ℂ) * (z / (x:ℂ)) ^ (m % 2)
def sym (N k : ℕ) (a : ℕ → ℂ) (m : ℕ) (ψ : DirichletCharacter ℂ q) (p : ℕ) : ℂ :=
  if p.Prime ∧ ¬p ∣ N then term m (absolute k a p) (normalized k a p) * ψ p else 0
lemma signed (m : ℕ) (x : ℝ) (z : ℂ) :
    term m |x| (x*z) = (P x m:ℂ) * z^(m % 2) := by
  unfold term
  rcases Nat.mod_two_eq_zero_or_one m with h|h
  · rw [h,pow_zero,pow_zero]
    rcases le_total 0 x with ht|ht
    · rw [abs_of_nonneg ht]
    have he : Even m := Nat.even_iff.mpr h
    rw [abs_of_nonpos ht,P_neg,he.neg_one_pow,one_mul]
  have ho : Odd m := Nat.odd_iff.mpr h
  rw [h,pow_one,pow_one]
  rcases lt_trichotomy 0 x with ht|ht|ht
  · rw [abs_of_pos ht,mul_div_cancel_left₀ _ (by exact_mod_cast ht.ne' : (x:ℂ) ≠ 0)]
  · have hx := P_neg 0 m
    rw [ho.neg_one_pow,neg_zero] at hx
    rw [← ht,show P 0 m=0 by linarith,abs_zero]
    simp
  rw [abs_of_neg ht,P_neg,ho.neg_one_pow,Complex.ofReal_neg,div_neg,
    mul_div_cancel_left₀ _ (by exact_mod_cast ht.ne : (x:ℂ) ≠ 0)]
  push_cast
  ring
lemma sym_eq (ht : Angles k χ a ζ θ) (m : ℕ) (ψ : DirichletCharacter ℂ q) :
    sym N k a m ψ = twist N θ (fun p => ζ (χ p)) m ψ := by
  ext p
  by_cases h : p.Prime ∧ ¬p ∣ N
  · rw [sym,twist,ite_eq_left h,ite_eq_left h,ht.value h.1 h.2,
      ← (ht p h.1 h.2).2.2.2,← Complex.ofReal_ofNat,← Complex.ofReal_mul,signed,P_cos,mul_assoc]
  simp [sym,twist,h]
end GLPrime.Line.Satake
end
end

-- Series.Degree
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
def Fixed (N k : ℕ) (a : ℕ → ℂ) (m : ℕ) :=
  ∃ C : ℝ, 0 < C ∧ ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
    Flexible (sym N k a m ψ) C 0 m q
lemma prime_bound (f : Form N k χ a) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ p : ℕ, p.Prime → wt k a p ≤ H := by
  obtain ⟨Q,hQ⟩ := f.ramanujan
  have he : ∀ᶠ n in atTop, ‖selected (DM.plain k a) n‖ ≤ 4 := by
    filter_upwards [eventually_ge_atTop Q] with p hp
    rw [selected]
    split
    · rename_i ht
      have h := hQ p hp ht 1
      norm_num at h
      exact (DM.plain_bound _ _ _).trans h
    norm_num
  obtain ⟨H,hH⟩ := bounded he
  refine ⟨max H 1,le_max_right _ _,fun p hp => le_max_of_le_left ?_⟩
  have hr := hH p
  rwa [selected,ite_eq_left hp,DM.plain,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)] at hr
lemma sym_two (hp : p.Prime) (hd : ¬p ∣ N) (ψ : DirichletCharacter ℂ q) :
    sym N k a 2 ψ p = ((wt k a p:ℂ)-1)*ψ p := by
  rw [sym,ite_eq_left (And.intro hp hd),Satake.term,
    show 2 % 2=0 by decide,pow_zero,mul_one,Satake.P,Satake.P,Satake.P]
  unfold HolShift.absolute wt
  push_cast
  ring
lemma sym_two_bound (hH : 1 ≤ H) (hh : ∀ p : ℕ, p.Prime → wt k a p ≤ H)
    (N : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖sym N k a 2 ψ n‖ ≤ H+1 := by
  by_cases hv : n.Prime ∧ ¬n ∣ N
  · rw [sym_two hv.1 hv.2,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _),norm_one]
    exact add_le_add (hh _ hv.1) le_rfl
  rw [sym,ite_eq_right hv,norm_zero]
  linarith
lemma same_two (hN : N ∣ P) (hP : 0 < P) (hq : 0 < q) (ψ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n ∉ (P*q).primeFactors) :
    (selected (second k (DM.Exclude.remove P a) ψ) - selected (base P ψ)) n =
      sym N k a 2 ψ n := by
  by_cases hp : n.Prime
  · have hu : n.Coprime (P*q) := hp.coprime_iff_not_dvd.mpr fun hh =>
      hn (Nat.mem_primeFactors.mpr ⟨hp,hh,(mul_pos hP hq).ne'⟩)
    have ht := hu.of_dvd_right (dvd_mul_right _ _)
    have hd : ¬n ∣ N := hp.coprime_iff_not_dvd.mp (ht.of_dvd_right hN)
    have hv : ticket ψ n = ψ n := by
      rw [ticket]
      split
      · rename_i he
        rw [he,MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr
          (hu.of_dvd_right (dvd_mul_left _ _)))]
      rfl
    rw [Pi.sub_apply,selected,selected,ite_eq_left hp,ite_eq_left hp,second,
      DM.Exclude.wt_remove,ite_eq_left ht,hv,base_unit hu,sym_two hp hd]
    ring
  simp [selected,sym,hp]
theorem degree_two (f : Form N k χ a) (hn : ¬HolShift.HasCM a) : Fixed N k a 2 := by
  obtain ⟨P,hP,hN,hF,ht⟩ := depleted f
  let _ : NeZero P := ⟨hP.ne'⟩
  have g := DM.Exclude.form (q:=P) f
  obtain ⟨d,B,hd,hd',hB,he⟩ := second_saving g (DM.Exclude.noncm hP hn)
  obtain ⟨H,hH,hh⟩ := prime_bound f
  let C := 20*B/d+3+9034*(log P+1)+budget 1+budget 4+2*(log P+1)*(H+1+5)
  have hC : 0 < C := by
    have := Real.log_natCast_nonneg P
    have := budget_nn 1
    have := budget_nn 4
    unfold C
    positivity
  refine ⟨(2*C+4*(H+1)/d+1)/d,by positivity,fun q hq ψ => ?_⟩
  have hu := ht.second_euler g ψ
  have hz := hu.adjoint hP hF hq ψ (he q hq ψ) hB.le hd' (by
    intro hv; simp [constant,hv])
  have hv (n : ℕ) :
      ‖(selected (second k (DM.Exclude.remove P a) ψ) - selected (base P ψ)) n‖ ≤ 5 := by
    rw [Pi.sub_apply]
    exact (norm_sub_le _ _).trans ((add_le_add (hu.bounded n)
      ((base_euler hF ψ).bounded n)).trans (by norm_num))
  have hw := sym_two_bound hH hh N ψ
  have hp (n : ℕ) (h : ¬n.Prime) : sym N k a 2 ψ n = 0 := by simp [sym,h]
  exact (hz.change hd' hP hq hv hw (same_two hN hP hq ψ)).flexible hd
    (by linarith) hC.le hw hp (by rw [pow_zero,mul_one,mul_div_cancel₀ _ hd.ne'])
end GLPrime.Line.Series
end
end

-- Series.Weight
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
def gain (k m : ℕ) (i : ℕ) := exp (i/(2*(m:ℝ))) / (i:ℝ)^(((k:ℝ)-1)/2)
def axis (m : ℕ) : ℂ := (↑(1/(4*π*m:ℝ)):ℂ)*Complex.I
lemma axis_im (m : ℕ) : (axis m).im = 1/(4*π*m:ℝ) := by simp [axis]
lemma gain_cancel (k m i : ℕ) (a : ℕ → ℂ) :
    gain k m i • OGP.term a (axis m) i = normalized k a i := by
  have he : 2*(π:ℂ)*Complex.I*i*axis m = -↑((i:ℝ)/(2*m)) := by
    unfold axis
    push_cast
    rw [show 2*(π:ℂ)*Complex.I*i*(1/(4*π*m)*Complex.I) =
      (2*(π:ℂ)*i*(1/(4*π*m)))*(Complex.I*Complex.I) by ring,Complex.I_mul_I]
    have hπ : (π:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    by_cases hm : m = 0
    · simp [hm]
    have hv : (m:ℂ) ≠ 0 := by exact_mod_cast hm
    field_simp
    ring
  simp only [gain,OGP.term,he,normalized,Complex.real_smul,Complex.ofReal_div,
    Complex.ofReal_exp,Complex.exp_neg]
  have hv := Complex.exp_ne_zero (↑((i:ℝ)/(2*m)))
  rw [Complex.ofReal_div] at hv
  field_simp
lemma gain_mono (hk : 2 ≤ k) (hn : n+1 ≤ m) (hn' : 0 < n) :
    gain k m (n+1) ≤ gain k m n := by
  have hu : (0:ℝ) < n := by exact_mod_cast hn'
  have ht : (n:ℝ)+1 ≤ m := by exact_mod_cast hn
  have ht' : (0:ℝ) < m := by linarith
  have hh := Real.one_sub_inv_le_log_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
  rw [Real.log_div (by positivity) (by positivity),
    show (1:ℝ) - (((n:ℝ)+1)/n)⁻¹ = 1/(n+1:ℝ) by field_simp;ring] at hh
  have hb : (1:ℝ)/m ≤ log (n+1:ℝ) - log n :=
    (one_div_le_one_div_of_le (by positivity) ht).trans hh
  have hc := mul_le_mul hb (show (1:ℝ)/2 ≤ ((k:ℝ)-1)/2 by
    linarith [show (2:ℝ) ≤ k by exact_mod_cast hk]) (by norm_num) ((by positivity : 0 < (1:ℝ)/m).le.trans hb)
  unfold gain
  rw [Nat.cast_add,Nat.cast_one,Real.rpow_def_of_pos (by positivity),Real.rpow_def_of_pos hu,
    ← Real.exp_sub,← Real.exp_sub,Real.exp_le_exp]
  rw [add_div,show 1/(2*(m:ℝ)) = 1/m*(1/2:ℝ) by ring]
  linarith
lemma gain_le (hk : 2 ≤ k) (hm : 0 < m) :
    gain k m (m/2+1) ≤ exp 1 / ((m:ℝ)/2)^(((k:ℝ)-1)/2) := by
  have h : (m:ℝ) ≤ 2*↑(m/2+1:ℕ) := by
    exact_mod_cast (show m ≤ 2*(m/2+1) by omega)
  have hu : ((m/2+1:ℕ):ℝ) ≤ m := by exact_mod_cast (show m/2+1 ≤ m by omega)
  have hv : (2:ℝ) ≤ k := by exact_mod_cast hk
  refine div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr ?_) (by positivity)
    (Real.rpow_le_rpow (by positivity) ?_ (by linarith : 0 ≤ ((k:ℝ)-1)/2))
  · rw [div_le_iff₀ (by positivity)]
    linarith
  linarith
end GLPrime.Line.Series
end
end

-- Series.Wilton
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
open MeasureTheory
open Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly
lemma majorant_integrable (n : ℕ) :
    IntervalIntegrable (dirichletMajorant n) volume 0 1 := by
  have hd : Measurable distToInt := by
    unfold distToInt
    simp only [round_eq]
    fun_prop
  have hm : Measurable (dirichletMajorant n) := by
    unfold dirichletMajorant
    apply Measurable.ite (measurableSet_eq_fun hd measurable_const) measurable_const
    exact measurable_const.min (measurable_const.div (measurable_const.mul hd))
  refine (intervalIntegrable_const (c := (n:ℝ))).mono_fun hm.aestronglyMeasurable
    (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [Real.norm_of_nonneg (dirichletMajorant_nonneg n x),Real.norm_of_nonneg (Nat.cast_nonneg n)]
  rw [dirichletMajorant]
  split
  · exact le_rfl
  exact min_le_left _ _
lemma kernel_osc (n : ℕ) (x : ℝ) :
    ∑ i ∈ Ioc 0 n, DM.osc i x = conj (dirichletKernel n x) := by
  rw [show Ioc 0 n = Icc 1 n by ext; simp [Nat.succ_le_iff],dirichletKernel,map_sum]
  apply sum_congr rfl
  intro i _
  simp only [DM.osc,eAdd,← Complex.exp_conj,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_natCast,map_neg,map_mul,map_ofNat,Complex.conj_ofReal,
    Complex.conj_I,map_natCast]
  congr 1
  ring
lemma partial_heat (ha : DM.Fourier a) (hg : DM.Moderate k C (series a))
    (hz : 0 < z.im) (hm : 0 < m) (hn : n ≤ m) :
    ‖∑ i ∈ Ioc 0 n, OGP.term a z i‖ ≤ C/z.im^((k:ℝ)/2) * (1+log m) := by
  let g (x : ℝ) := series a (x+z)
  have hi (x : ℝ) : (x+z:ℂ).im = z.im := by simp
  have hgc : Continuous g := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    exact (hg.holo (x+z) (by rwa [hi])).continuousAt.comp (f := fun t : ℝ => t+z)
      (by fun_prop)
  have hgb (x : ℝ) : ‖g x‖ ≤ C/z.im^((k:ℝ)/2) := by
    rw [le_div_iff₀ (by positivity)]
    simpa only [g,hi] using hg.growth (x+z) (by rwa [hi])
  have he : (∫ x in (0:ℝ)..1, conj (dirichletKernel n x) * conj (g x)) =
      conj (∑ i ∈ Ioc 0 n, OGP.term a z i) := by
    simp_rw [← kernel_osc,sum_mul,map_sum]
    rw [intervalIntegral.integral_finsetSum]
    · exact sum_congr rfl (fun i _ => DM.coeff_int (ha z hz) i)
    intro i _
    apply Continuous.intervalIntegrable
    unfold DM.osc
    fun_prop
  rw [← RCLike.norm_conj (∑ i ∈ Ioc 0 n, OGP.term a z i),← he]
  have hc : 0 ≤ C/z.im^((k:ℝ)/2) := div_nonneg hg.pos.le (by positivity)
  refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)).trans ?_
  have hu : Continuous fun x => ‖conj (dirichletKernel n x) * conj (g x)‖ := by
    have := continuous_dirichletKernel n
    fun_prop
  refine le_trans (intervalIntegral.integral_mono_on (by norm_num) (hu.intervalIntegrable 0 1)
    ((majorant_integrable m).const_mul (C/z.im^((k:ℝ)/2))) ?_) ?_
  · intro x _
    rw [norm_mul,RCLike.norm_conj,RCLike.norm_conj,mul_comm]
    exact mul_le_mul (hgb x) (norm_dirichletKernel_le_majorant hn x) (norm_nonneg _) hc
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_dirichletMajorant_le hm) hc
end GLPrime.Line.Series
end
end

-- Series.Dyadic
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
def fee (k : ℕ) := 10*exp 1 * (2:ℝ)^(((k:ℝ)-1)/2) * (4*π)^((k:ℝ)/2)
lemma fee_pos (k : ℕ) : 0 < fee k := by unfold fee; positivity
lemma fee_le (hm : 0 < m) (hk : 2 ≤ k) (hC : 0 ≤ C) :
    2 * gain k m (m/2+1) * (C/(axis m).im^((k:ℝ)/2)*(1+log m)) ≤
      fee k * C * (m:ℝ)^(3/4:ℝ) := by
  have hu : (0:ℝ) < m := by exact_mod_cast hm
  have ht : 1+log m ≤ 5*(m:ℝ)^(1/4:ℝ) := by
    linarith [Real.log_natCast_le_rpow_div m (by norm_num : (0:ℝ) < 1/4),
      Real.one_le_rpow (by exact_mod_cast hm : (1:ℝ) ≤ m) (by norm_num : (0:ℝ) ≤ 1/4)]
  rw [axis_im]
  have hd := Real.log_natCast_nonneg m
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (gain_le hk hm) (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  rw [one_div,Real.inv_rpow (by positivity),div_inv_eq_mul,Real.mul_rpow (by positivity)
    hu.le,Real.div_rpow hu.le (by norm_num)]
  have he : (m:ℝ)^((k:ℝ)/2)*(m:ℝ)^(1/4:ℝ) =
      (m:ℝ)^(((k:ℝ)-1)/2)*(m:ℝ)^(3/4:ℝ) := by
    rw [← Real.rpow_add hu,← Real.rpow_add hu]
    congr 1
    ring
  unfold fee
  field_simp
  nlinarith [he]
lemma dyad (ha : DM.Fourier a) (hg : DM.Moderate k C (series a))
    (h0 : a 0 = 0) (hk : 2 ≤ k) (hm : 0 < m) :
    ‖∑ i ∈ Ioc (m/2) m, normalized k a i‖ ≤ fee k * C * (m:ℝ)^(3/4:ℝ) := by
  have hz : 0 < (axis m).im := by rw [axis_im];positivity
  simp_rw [← gain_cancel k m]
  exact (DM.abel_down _ _ (by simp [OGP.term,h0]) (by omega)
    (fun _ hn => partial_heat ha hg hz hm hn)
    (fun i _ => by unfold gain;positivity)
    (fun i hi => by rw [mem_Ioc] at hi;exact gain_mono hk (by omega) (by omega))).trans
      (fee_le hm hk hg.pos.le)
def ratio := (1/2:ℝ)^(3/4:ℝ)
lemma ratio_lt : ratio < 1 :=
  Real.rpow_lt_one (by norm_num) (by norm_num) (by norm_num)
lemma dyad_sum (ha : DM.Fourier a) (hg : DM.Moderate k C (series a))
    (h0 : a 0 = 0) (hk : 2 ≤ k) (m : ℕ) :
    ‖∑ i ∈ Ioc 0 m, normalized k a i‖ ≤ fee k * C/(1-ratio) * (m:ℝ)^(3/4:ℝ) := by
  have ht := sub_pos.mpr ratio_lt
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases Nat.eq_zero_or_pos m with rfl|hm
    · simp [show Ioc (0:ℕ) 0 = ∅ by decide,Real.zero_rpow (by norm_num : (3:ℝ)/4 ≠ 0)]
    have hv : ((m/2:ℕ):ℝ)^(3/4:ℝ) ≤ ratio * (m:ℝ)^(3/4:ℝ) := by
      rw [ratio,← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
      linarith [show (2:ℝ)*↑(m/2:ℕ) ≤ m by exact_mod_cast (show 2*(m/2) ≤ m by omega)]
    have hc : 0 ≤ fee k * C/(1-ratio) := div_nonneg (mul_nonneg (fee_pos _).le hg.pos.le) ht.le
    rw [← Ioc_union_Ioc_eq_Ioc (Nat.zero_le (m/2)) (Nat.div_le_self m 2),
      sum_union (Ioc_disjoint_Ioc_of_le le_rfl)]
    refine (norm_add_le _ _).trans ((add_le_add
      ((ih (m/2) (by omega)).trans (mul_le_mul_of_nonneg_left hv hc))
      (dyad ha hg h0 hk hm)).trans_eq ?_)
    field_simp
    ring
theorem first_saving (f : Form N k χ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Saving (first k a ψ) 0 (1/4) (B*(q+1)) := by
  obtain ⟨C,hC⟩ := DM.form_bound f
  have h := hC.pos
  have hv := fee_pos k
  have ht := sub_pos.mpr ratio_lt
  refine ⟨fee k * C/(1-ratio),by positivity,fun q hq ψ =>
    ⟨by norm_num,by norm_num,by rw [norm_zero];positivity,fun n _ => ?_⟩⟩
  let _ : NeZero q := ⟨hq.ne'⟩
  have hu : DM.Fourier a := f.summ
  have he : first k a ψ = normalized k (DM.twist a ψ) := by
    ext1 i
    rw [first,normalized,normalized,DM.twist,div_mul_eq_mul_div]
  rw [zero_mul,sub_zero,count,show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff],he,
    show (1:ℝ)-1/4 = 3/4 by norm_num]
  refine (dyad_sum (hu.twist ψ) (hC.twist hu ψ) (by simp [DM.twist,f.zero]) f.weight n).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [show fee k * (q*C) / (1-ratio) = fee k * C/(1-ratio) * q by ring]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end GLPrime.Line.Series
end
end

-- Series.First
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
lemma sym_one {n : ℕ} (hp : n.Prime) (hd : ¬n ∣ N) :
    sym N k a 1 ψ n = normalized k a n * ψ n := by
  rw [sym,ite_eq_left (And.intro hp hd),Satake.term,show 1 % 2 = 1 by decide,pow_one,Satake.P,
    HolShift.absolute]
  by_cases hu : normalized k a n = 0
  · simp [hu]
  rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu))]
lemma sym_one_bound (hH : 1 ≤ H) (hh : ∀ p : ℕ, p.Prime → wt k a p ≤ H)
    (N : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖sym N k a 1 ψ n‖ ≤ H+1 := by
  by_cases hv : n.Prime ∧ ¬n ∣ N
  · rw [sym_one hv.1 hv.2,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
    have h := hh _ hv.1
    rw [wt] at h
    nlinarith [sq_nonneg (‖normalized k a n‖-1)]
  rw [sym,ite_eq_right hv,norm_zero]
  linarith
lemma same_one (hN : N ∣ P) (hP : 0 < P) (hq : 0 < q) (ψ : DirichletCharacter ℂ q)
    (n : ℕ) (hn : n ∉ (P*q).primeFactors) :
    selected (first k (DM.Exclude.remove P a) ψ) n = sym N k a 1 ψ n := by
  by_cases hp : n.Prime
  · have hu : n.Coprime (P*q) := hp.coprime_iff_not_dvd.mpr fun hh =>
      hn (Nat.mem_primeFactors.mpr ⟨hp,hh,(mul_pos hP hq).ne'⟩)
    have ht := hu.of_dvd_right (dvd_mul_right _ _)
    have hd : ¬n ∣ N := hp.coprime_iff_not_dvd.mp (ht.of_dvd_right hN)
    rw [selected,ite_eq_left hp,first,normalized,DM.Exclude.value a ht,sym_one hp hd]
    rfl
  simp [selected,sym,hp]
end GLPrime.Line.Series
end
end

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
lemma eventual_bound (h : Form N k χ a) :
    ∀ᶠ p in atTop, p.Prime → absolute k a p ≤ 2 := by
  obtain ⟨P,hP⟩ := h.ramanujan
  filter_upwards [eventually_ge_atTop P] with p hp hv
  have ht := hP p hp hv 1
  rw [pow_one,wt] at ht
  norm_num at ht
  unfold absolute
  nlinarith [norm_nonneg (normalized k a p)]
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

end Ogp01AnglesTypicalProof
