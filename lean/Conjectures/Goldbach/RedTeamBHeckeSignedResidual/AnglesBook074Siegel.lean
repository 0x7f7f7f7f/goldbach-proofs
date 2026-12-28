import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook073TwistLog
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book074Siegel, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Axis.First
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {ξ : DirichletCharacter ℂ N} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open HolShift (HasCM absolute)
def principal (N k : ℕ) (a : ℕ → ℂ) :=
  sym N k a 4 (1:DirichletCharacter ℂ 1) + sym N k a 2 (1:DirichletCharacter ℂ 1)
lemma principal_bound (hf : Form N k ξ a) :
    ∃ H : ℝ, ∀ n, ‖principal N k a n‖ ≤ H := by
  obtain ⟨B,hB⟩ := sym_bounded hf 4 (1:DirichletCharacter ℂ 1)
  obtain ⟨D,hD⟩ := sym_bounded hf 2 (1:DirichletCharacter ℂ 1)
  exact ⟨B+D,fun n => (norm_add_le _ _).trans (add_le_add (hB n) (hD n))⟩
lemma stable_principal (hf : Form N k ξ a) (hn : ¬HasCM a) :
    Stable (principal N k a) := by
  obtain ⟨m₀,rfl,hm⟩ := Mertens.witness hf hn
  obtain ⟨H,hH⟩ := principal_bound hf
  obtain ⟨d,hd⟩ := eventually_atTop.mp (hm.and
    ((eventually_gt_atTop N).and (eventually_gt_atTop m₀.L)))
  apply (stable_packet m₀).change (S := (range d).filter Nat.Prime)
    (fun _ hh => (mem_filter.mp hh).2) (Square.packet_bound m₀ _) hH
  intro p hp
  simp only [principal,Square.packet4,Square.values,Pi.add_apply]
  by_cases hv : p.Prime
  · have hu : d ≤ p := le_of_not_gt fun h => hp (mem_filter.mpr ⟨mem_range.mpr h,hv⟩)
    obtain ⟨he,hi,hl⟩ := hd p hu
    have h₁ := Nat.not_dvd_of_pos_of_lt hf.level hi
    have h₂ := Nat.not_dvd_of_pos_of_lt m₀.form.level hl
    simp [sym,hv,h₁,h₂,absolute,normalized,he hv]
  simp [sym,hv]
lemma principal_upper (hf : Form N k ξ a) (hn : ¬HasCM a) :
    ∃ D : ℝ, 0 < D ∧ ∀ δ : ℝ, 0 < δ → δ*D ≤ 1/100 →
      Upper (Line.test δ) (fun n => -project (principal N k a) 0 n) (1/(25*δ)) := by
  obtain ⟨M,hm⟩ := principal_bound hf
  obtain ⟨C,hc,h⟩ := (stable_principal hf hn).estimate hm
    (by intro n hn;simp [principal,sym,hn])
  refine ⟨C,hc,fun δ hd hh => ?_⟩
  obtain ⟨_,hp,hp'⟩ := h 0 δ hd hh (by rw [abs_zero];positivity)
  have hu := projected (test_gt hd) hm 0
  have hv := hp.positive (x:=-_) (by rw [neg_neg];exact hu) hp'
  rw [show (4:ℝ)/(25*δ)=4*(1/(25*δ)) by ring] at hv
  exact ⟨_,by simpa only [neg_one_mul] using hu.mul (-1),by linarith only [hv]⟩
lemma majorant (hx : 0 ≤ x) (hy : x ≤ 2) :
    x ≤ 17/18 + 1/2*(x^2-1) + 1/18*(-((x^2-1)^2-1)) := by
  have hh : (x+1)^2 ≤ 9 := by nlinarith
  nlinarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg (x-1))]
lemma first_positive (ht : Angles k ξ a ζ θ) (ψ : DirichletCharacter ℂ q) (u : ℝ) (n : ℕ) :
    0 ≤ (17/18*1 + 1/2*evenAt N k a 2 n + 1/18*(-project (principal N k a) 0 n)) +
      project (sym N k a 1 ψ) u n := by
  by_cases hp : n.Prime ∧ ¬n ∣ N
  · let x := absolute k a n
    have hx : 0 ≤ x := norm_nonneg _
    have hy : x ≤ 2 := by
      unfold x
      rw [ht.value hp.1 hp.2,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      linarith [Real.abs_cos_le_one (θ n)]
    have he : project (principal N k a) 0 n = (x^2-1)^2-1 := by
      rw [show project (principal N k a) 0 n =
          evenAt N k a 4 n + evenAt N k a 2 n by
            simp only [principal,evenAt,project,Pi.add_apply,add_mul,Complex.add_re],
        even_on hp 2,even_on hp 1]
      exact (Square.p₂_sq x).trans (by rw [Square.p₂])
    rw [even_on hp 1,he,odd_on hp (by decide : 1 % 2 = 1)]
    change 0 ≤ 17/18*1 + 1/2*Satake.P x 2 + 1/18*(-((x^2-1)^2-1)) +
      x*scalarX (normalized k a n) ψ u n
    rw [Square.p₂]
    linarith only [majorant hx hy,mul_le_mul_of_nonneg_left
      (abs_le.mp (x_small (normalized k a n) ψ u hp.1)).1 hx]
  norm_num [principal,evenAt,project,sym,hp]
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Edge
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {ξ : DirichletCharacter ℂ N} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open HolShift (HasCM absolute)
theorem first_safe (hf : Form N k ξ a) (hn : ¬HasCM a) (ht : Angles k ξ a ζ θ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {q : ℕ}, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Safe (sym N k a 1 ψ) C q := by
  obtain ⟨A,hA,hW⟩ := weight_size
  obtain ⟨D,hD,hv⟩ := principal_upper hf hn
  obtain ⟨B,hB,hb⟩ := degree_two hf hn
  let C := A+B+D+1
  have hC : 1 ≤ C := by unfold C;linarith
  refine ⟨C,hC,?_⟩
  intro q hq ψ u δ hd hδ
  have hs := small_of hC hd hδ
  have hz := le_mul_of_one_le_right (zero_le_one.trans hC) (toll_base q u)
  have h₀ := hs.constant hW (by unfold C at *;linarith)
  have h₂ := hs.even hf hq (hb _ one_pos 1) hB (by unfold C;linarith)
  have hv' := hv δ hd (by
    have hh : D ≤ C*toll q u := (show D ≤ C by unfold C;linarith).trans hz
    linarith only [hδ,mul_le_mul_of_nonneg_left hh hd.le])
  have hh := ((h₀.mul (by norm_num : (0:ℝ) ≤ 17/18)).add
    (h₂.mul (by norm_num : (0:ℝ) ≤ 1/2))).add (hv'.mul (by norm_num : (0:ℝ) ≤ 1/18))
  refine ⟨_,hh.mono ?_,first_positive ht ψ u⟩
  field_simp
  linarith only [hδ]
lemma narrow (hK : 1 ≤ K) (h : Edge F t (radius C q t) K) (hC : 1 ≤ C)
    (hd : 0 < δ) (hb : δ * ((10^16*C*K) * toll q t) ≤ 1/100000000) :
    (logDeriv F (point (Line.test δ) t)).re ≤ 1/(25*δ) := by
  have hc := zero_lt_one.trans_le hC
  have ht := toll_pos q t
  have h₁ : 20*δ ≤ radius C q t := by
    rw [radius,le_div_iff₀ (by positivity)]
    nlinarith only [hb,mul_le_mul_of_nonneg_left hK
      (show 0 ≤ δ*C*toll q t by positivity)]
  have hx : |(point (Line.test δ) t).re-1| ≤ radius C q t := by
    change |Line.test δ-1| ≤ _
    rw [Line.test,add_sub_cancel_left,abs_of_pos (by positivity : 0 < 20*δ)]
    exact h₁
  have hy : |(point (Line.test δ) t).im-t| ≤ radius C q t := by
    change |t-t| ≤ _
    rw [sub_self,abs_zero]
    exact (sized hC t q).1.le
  refine (Complex.re_le_norm _).trans ((h _ hx hy).2.2.trans ?_)
  rw [radius]
  field_simp
  linarith only [hb]
theorem narrow_good (hC : 1 ≤ C) (hA : 0 < A) (hW : WeightBound A)
    (ha : ∀ i, ‖a i‖ ≤ M) (hr : Rigid a D m q) (hD : D ≤ C) (hs : Safe a C q)
    (hd : 0 < δ) (hd' : δ ≤ 1/100) (hb : δ*B ≤ 1/100000000)
    (he : ∀ t : ℝ, |t| ≤ H+1 → (10^16*C*earned A M)*toll q t ≤ B) :
    Good a H δ B := by
  obtain ⟨F,hf,_,hu⟩ := hr.extract hD
  have hK := earned_one hA ((norm_nonneg _).trans (ha 0))
  have hc := zero_lt_one.trans_le hC
  refine ⟨F,hf,hd,hd',fun t ht => (hu t).grow ?_,hb,fun t ht =>
    narrow hK (hs.edge hC ha hf hu hA hW t) hC hd
      ((mul_le_mul_of_nonneg_left (he _ ht) hd.le).trans hb)⟩
  apply le_trans _ (he _ ht)
  apply mul_le_mul_of_nonneg_right _ (toll_pos q t).le
  exact le_trans (by linarith : C ≤ 10^16*C)
    (le_mul_of_one_le_right (by positivity) hK)
end GLPrime.Eisen.Quartic.Axis
end
end

-- Axis.Progressions
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Quartic.Axis
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line GLPrime.Line.Series
open Goldbach GoldbachSubexp
open Metric
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d K : ℝ} {b c : ℕ}
  {F G : ℂ → ℂ} {a a' g : ℕ → ℂ} {f : ℕ → ℝ} {ψ : DirichletCharacter ℂ q}
open OGP
open GLPrime.Line.Satake (sym)
open Law.Trunc
variable {ξ : DirichletCharacter ℂ N} {ζ : ℂ → ℂ} {θ : ℕ → ℝ}
open HolShift (HasCM absolute)
open OGP.Gain.Pairs (center)
def Contour (N k : ℕ) (a : ℕ → ℂ) (m : ℕ) (X : ℝ) :=
  ∀ {q : ℕ}, 0 < q → (q:ℝ) ≤ limitQ X^2 →
    ∀ ψ : DirichletCharacter ℂ q,
    Good (sym N k a m ψ) (height X) (width X) (funds X)
theorem first_contour (hf : Form N k ξ a) (hn : ¬HasCM a) (ht : Angles k ξ a ζ θ) :
    ∀ᶠ X : ℝ in atTop, Contour N k a 1 X := by
  obtain ⟨A,hA,hW⟩ := weight_size
  obtain ⟨D,hD,hd⟩ := rigid_one hf
  obtain ⟨B,hB,hb⟩ := first_safe hf hn ht
  let C := B+D
  have hC : 1 ≤ C := by unfold C;linarith
  obtain ⟨H,hH,hh⟩ := prime_bound hf
  let K := 10^16*C*earned A (H+1)
  have hk : 0 < K :=
    mul_pos (mul_pos (by norm_num) (zero_lt_one.trans_le hC))
      (zero_lt_one.trans_le (earned_one hA (by linarith)))
  filter_upwards [ready hk] with X hx q hq hq' ψ
  refine narrow_good hC hA hW (sym_one_bound hH hh N ψ) (hd q hq ψ) (by unfold C;linarith)
    ((hb hq ψ).grow (by unfold C;linarith)) hx.size.width_pos hx.size.small (by linarith [hx.cap])
    (fun t hv => hx.room q t hq' (by linarith [abs_nonneg t]))
lemma phase (ht : Angles k ξ a ζ θ) : Phase N (fun p => ζ (ξ p)) := by
  intro p hp hd
  have hu := (ZMod.isUnit_iff_coprime p N).mpr (hp.coprime_iff_not_dvd.mpr hd)
  have hz : ‖ξ p‖ = 1 := ξ.unit_norm_eq_one hu.unit
  have hv : ‖ζ (ξ p)‖ ^ 2 = 1 := by rw [← norm_pow,(ht p hp hd).1,hz]
  nlinarith [norm_nonneg (ζ (ξ p))]
lemma on_progressions (ht : Angles k ξ a ζ θ) (hN : 0 < N)
    (h : Setup X) (hr : Law.Trunc.Ready X) (hNX : (N:ℝ) ≤ limitQ X)
    (hb : (m:ℝ) ≤ center X^2) (hc : Contour N k a m X) :
    Circle.OnProgressions N (Circle.coeff θ m) X (limitQ X) (X/limitQ X^6) := by
  let ω : ℕ → ℂ := fun p => ζ (ξ p)
  have hω := phase ht
  have hp (q p : ℕ) (hd : N ∣ q) : ω p = ω (p % q) :=
    congrArg (fun x => ζ (ξ x)) (by
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_mod_of_dvd p hd])
  intro q hq hu i _ n hn
  have h₀ := mul_pos hq hN
  have h₁ : ((q*N:ℕ):ℝ) ≤ limitQ X ^ 2 := by
    rw [Nat.cast_mul,sq]
    exact mul_le_mul hu hNX (by positivity) (q_pos X).le
  have h₃ (ψ : DirichletCharacter ℂ (q*N)) :
      Good (Line.twist N θ ω m ψ) (height X) (width X) (funds X) := by
    rw [show Line.twist N θ ω m ψ = _ from (Satake.sym_eq ht _ ψ).symm]
    exact hc h₀ h₁ ψ
  have h₄ := bounded_mod hω hr h hb ((Nat.le_floor_iff hr.base.pos.le).mp hn) h₀ h₁ h₃
  have h₅ : 0 ≤ X/limitQ X^8 := div_nonneg hr.base.pos.le (pow_nonneg (q_pos X).le _)
  refine (split_bound (ω:=fun p => ω p^(m % 2)) h₀ (dvd_mul_right q N) h₅
    (fun p h => ?_) (fun p => congrArg (· ^ (m % 2)) (hp _ _ (dvd_mul_left N q))) h₄ i).trans ?_
  · obtain ⟨h₆,h₇⟩ := (mem_filter.mp h).2
    rw [norm_pow,hω _ h₆ h₇,one_pow]
  · refine (mul_le_mul_of_nonneg_right h₁ h₅).trans_eq ?_
    have := q_pos X
    field_simp
theorem first_primes (hf : Form N k ξ a) (hn : ¬HasCM a) (ht : Angles k ξ a ζ θ) :
    ∀ᶠ X : ℝ in atTop,
    Circle.OnProgressions N (Circle.coeff θ 1) X (limitQ X) (X/limitQ X^6) := by
  have hu : Tendsto limitQ atTop atTop := Real.tendsto_exp_atTop.comp scale_top
  filter_upwards [first_contour hf hn ht,setup,Law.Trunc.ready,hu.eventually_ge_atTop N]
    with X hc hs hr hN
  exact on_progressions ht hf.level hs hr hN (by rw [Nat.cast_one];exact one_le_pow₀ (by linarith [hr.y])) hc
end GLPrime.Eisen.Quartic.Axis
end
end

end Ogp01AnglesFixedProof
end SignedDelta
