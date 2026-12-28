import Conjectures.Goldbach.Ogp01PrimeMass.Book003Local
import Conjectures.Goldbach.Ogp01PrimeMass.Book005AngleLaw
import Conjectures.Goldbach.Ogp01PrimeMass.Book008PrimeMass
import Conjectures.Goldbach.Ogp01PrimeMass.Book009Series
import Conjectures.Goldbach.Ogp01PrimeMass.DirichletBounds
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01PrimeMassProof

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

-- Line.Split
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Model OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
def flag (Q : Quad f) (n : ℕ) : ℝ := if Q.sigma n then 1 else 0
lemma split_pole (Q : Quad f) : Pole (flag Q) (1/2) := by
  let _ : NeZero f := ⟨Q.pos.ne'⟩
  have hu : ∀ b ∈ Q.classes 1, Pole (delta (b:ZMod f)) (f.totient:ℝ)⁻¹ := by
    intro b hb
    exact delta_pole ((ZMod.isUnit_iff_coprime _ _).mpr
      (Q.class_mem (Or.inl rfl) hb).2)
  have he : (Q.classes 1).card * (f.totient:ℝ)⁻¹ = (1:ℝ)/2 := by
    have ht := Nat.cast_pos (α:=ℝ) |>.mpr (Nat.totient_pos.mpr Q.pos)
    rw [← div_eq_mul_inv,div_eq_div_iff ht.ne' (by norm_num)]
    simpa using Q.class_card (Or.inl rfl : 1 = 1 ∨ 1 = 3)
  have hv : flag Q = fun n => ∑ b ∈ Q.classes 1, delta (b:ZMod f) n := by
    funext n
    by_cases hs : Q.sigma n
    · have hm : n % f ∈ Q.classes 1 := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ Q.pos),
        (Q.label_mod n).trans hs⟩
      rw [sum_eq_single_of_mem (n % f) hm]
      · rw [flag,ite_eq_left hs,delta,ite_eq_left (by simp)]
      intro b hb h
      refine ite_eq_right ?_
      rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (Q.class_mem (Or.inl rfl) hb).1]
      exact Ne.symm h
    rw [flag,ite_eq_right hs]
    symm
    refine sum_eq_zero fun b hb => ite_eq_right ?_
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (Q.class_mem (Or.inl rfl) hb).1]
    rintro rfl
    exact hs ((Q.label_mod n).symm.trans (mem_filter.mp hb).2)
  rw [hv,← he]
  exact pole_sum hu
def modes (Q : Quad f) (u : ℕ → ℝ) (m p : ℕ) : ℝ :=
  if p.Prime ∧ Q.sigma p then 2*Real.cos (m*u p) else 0
def lift (Q : Quad f) (u : ℕ → ℝ) (m p : ℕ) : ℂ := modes Q u m p
lemma lift_le (Q : Quad f) (u : ℕ → ℝ) (m p : ℕ) : ‖lift Q u m p‖ ≤ 2 := by
  rw [lift,Complex.norm_real,Real.norm_eq_abs,modes]
  split
  · rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact mul_le_of_le_one_right (by norm_num) (Real.abs_cos_le_one _)
  norm_num
lemma identity (x y : ℝ) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    0 ≤ 6 + 2*(2*(2*x^2-1)*(2*y^2-1)) + 4*(2*x*y) := by
  have hv (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ 1-z^2 := by nlinarith [sq_abs z,abs_nonneg z]
  nlinarith only [sq_nonneg (1+2*x*y),mul_nonneg (hv x hx) (hv y hy)]
lemma double_re (hz : ‖z‖ = 1) : (z^2).re = 2*z.re^2-1 := by
  have hv := Complex.sq_norm z
  rw [hz,Complex.normSq_apply] at hv
  rw [sq,Complex.mul_re]
  nlinarith
lemma positive (Q : Quad f) (u : ℕ → ℝ) (m : ℕ) (t : ℝ) (p : ℕ) :
    0 ≤ 6*flag Q p + 2*project (lift Q u (2*m)) (2*t) p + 4*project (lift Q u m) t p := by
  by_cases hp : p.Prime ∧ Q.sigma p
  · simp only [flag,hp.2,ite_true,project,lift,Complex.re_ofReal_mul,modes,hp,mul_one]
    rw [turn_double _ hp.1.pos,double_re (turn_unit _ hp.1.pos),Nat.cast_mul,Nat.cast_ofNat,
      mul_assoc (2:ℝ) (m:ℝ),Real.cos_two_mul]
    exact identity _ _ (Real.abs_cos_le_one _) ((Complex.abs_re_le_norm _).trans
      (turn_unit _ hp.1.pos).le)
  simp only [project,lift,Complex.re_ofReal_mul,modes,ite_eq_right hp,zero_mul,mul_zero,add_zero]
  unfold flag
  split <;> norm_num
end GLPrime.Line.CM
end
end

-- Line.SplitSums
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open GLPrime.Mass OGP.Model OGP.Gain.Pairs Law.Trunc
variable {f : ℕ} {Q : Quad f} {u : ℕ → ℝ}
open GLPrime.Mass.Layer HolShift
def Family (Q : Quad f) (u : ℕ → ℝ) :=
  ∃ C : ℝ, ∃ j : ℕ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m → Flexible (lift Q u m) C j m 1
lemma pair_good
    (hp : ∀ σ : ℝ, 1 < σ → σ ≤ 2 → Upper σ (flag Q) ((1/2)/(σ-1)+C))
    (h : Extension (lift Q u m) (H+1) B)
    (h' : Extension (lift Q u (2*m)) (2*(H+1)) B)
    (hd : 0 < δ) (hd' : δ ≤ 1/100)
    (hb : δ*B ≤ 1/100000000) (hc : δ*(6*C+2*(325500*B)) ≤ 1/100) :
    Good (lift Q u m) H δ B := by
  refine h.good (lift_le _ _ _) le_rfl hd hd' hb ?_
  intro t ht
  have hs := test_gt hd
  have hs' := test_le hd'
  have ht' : |2*t| ≤ 2*(H+1) := by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)];linarith
  have he := ((hp _ hs (by linarith)).mul (by norm_num : (0:ℝ) ≤ 6)).add
    ((h'.upper (lift_le _ _ _) hd hd' hb ht').mul (by norm_num : (0:ℝ) ≤ 2))
  refine ⟨_,he.mono ?_,positive _ _ _ _⟩
  rw [test,add_sub_cancel_left,
    show (4:ℝ)/(25*δ) = 6*((1/2)/(20*δ))+(1/100)/δ by ring,mul_add,add_assoc]
  exact add_le_add le_rfl ((le_div_iff₀' hd).mpr hc)
lemma Family.uniform (h : Family Q u) :
    ∀ᶠ X : ℝ in atTop, ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ center X^4 →
    Good (lift Q u m) (height X) (width X) (allowance X) := by
  obtain ⟨C,j,hC,hF⟩ := h
  obtain ⟨K,hK,hp⟩ := split_pole Q
  filter_upwards [setup,cost_small hC j,overhead (by positivity : 0 < 2*K)]
    with X hx hu hw m hm hm'
  have hq : ((1:ℕ):ℝ) ≤ limitQ X^2 := by simpa using one_le_pow₀ hx.lo (n:=2)
  have h₁ := (hF m hm).localize (H:=height X+1) (B:=allowance X)
    (fun t ht => hu _ _ t (by linarith [Nat.cast_nonneg (α:=ℝ) m]) hq
      (ht.trans (by linarith [hx.height_large])))
  have h₂ := (hF (2*m) (by omega)).localize (H:=2*(height X+1)) (B:=allowance X)
    (fun t ht => hu _ _ t (by push_cast;linarith [Nat.cast_nonneg (α:=ℝ) m]) hq ht)
  refine pair_good hp h₁ h₂ hx.width_pos hx.small hw.1 ?_
  have := hw.2 0 (by simp [sq_nonneg])
  push_cast at this
  linarith only [this]
lemma lift_sum (Q : Quad f) (u : ℕ → ℝ) (m n : ℕ) :
    (Prime.total (modes Q u m) n : ℂ) =
      ∑ p ∈ range (n+1), scalar (lift Q u m) p := by
  rw [Prime.total,Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · rw [Prime.mark,ite_eq_left hp,scalar,ArithmeticFunction.vonMangoldt_apply_prime hp,
      Complex.ofReal_mul,lift]
  simp [Prime.mark,hp,scalar,lift,modes]
theorem Family.moment (h : Family Q u) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 1 ≤ m → m ≤ (Layer.cutoff n)^2 →
    |Prime.total (modes Q u m) n| ≤ (n:ℝ)/(limitQ n)^8 := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually setup,
    tendsto_natCast_atTop_atTop.eventually h.uniform] with n hx hu m hm hm'
  have hb : (m:ℝ) ≤ center n ^ 4 := by
    rw [show 4=2*2 by decide,pow_mul]
    exact (show (m:ℝ) ≤ (Layer.cutoff n:ℝ)^2 by exact_mod_cast hm').trans
      (pow_le_pow_left₀ (by positivity) (Nat.floor_le (sq_nonneg _)) _)
  rw [← Real.norm_eq_abs,← Complex.norm_real,lift_sum]
  exact (hu m hm hb).prefix_bound hx le_rfl fun i => (lift_le _ _ _ _).trans
    (by linarith [hx.log_large])
end GLPrime.Line.CM
end
end

-- Line.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
def K (n : ℕ) (t : ℝ) := (char n (t/2))^2
def peak (n : ℕ) (t s : ℝ) := (K n (t-s)+K n (t+s))/2
def value (t : ℝ) := |2*Real.cos (t/2)|
lemma wave_re (t x : ℝ) : (wave t x).re = Real.cos (x*t) := by
  simp [wave,Complex.exp_re,Complex.mul_re,Complex.mul_im,mul_comm]
lemma even_step (n : ℕ) (t : ℝ) :
    char (2*(n+1)) (t/2) = char (2*n) (t/2) + 2*Real.cos (((n:ℝ)+1)*t) := by
  have h : wave (t/2) 1 * wave (t/2) (-1) = 1 := by rw [wave_mul];simp [wave]
  rw [char,show 2*(n+1) = 2*n+1+1 by omega,u_up,u_down,mul_add,← mul_assoc,h,one_mul,
    wave_mul,Complex.add_re,Complex.add_re,wave_re,wave_re,char]
  push_cast
  rw [show (1+(2*n+1:ℝ))*(t/2) = (n+1)*t by ring,
    show (-(2*(n:ℝ)+1)-1)*(t/2) = -((n+1)*t) by ring,Real.cos_neg]
  ring
lemma even_char (n : ℕ) (t : ℝ) :
    char (2*n) (t/2) = 1 + ∑ j ∈ range n, 2 * Real.cos ((j+1:ℝ)*t) := by
  induction n with
  | zero => simp [char]
  | succ n ih => rw [even_step,ih,sum_range_succ,add_assoc]
lemma K_sum (n : ℕ) (t : ℝ) :
    K n t = (n:ℝ)+1 + ∑ i ∈ range n, ∑ j ∈ range (i+1), 2*Real.cos ((j+1:ℝ)*t) := by
  rw [K,square]
  simp only [even_char,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  ring
lemma peak_sum (n : ℕ) (t s : ℝ) :
    peak n t s = (n:ℝ)+1 + ∑ i ∈ range n, ∑ j ∈ range (i+1),
      2*Real.cos ((j+1:ℝ)*t)*Real.cos ((j+1:ℝ)*s) := by
  rw [peak,K_sum,K_sum,add_add_add_comm,add_div,← sum_add_distrib,sum_div]
  refine congrArg₂ (· + ·) (by ring) (sum_congr rfl fun i _ => ?_)
  rw [← sum_add_distrib,sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sub,mul_add,Real.cos_sub,Real.cos_add]
  ring
lemma peak_nn (n : ℕ) (t s : ℝ) : 0 ≤ peak n t s := by unfold peak K; positivity
lemma value_pos (t : ℝ) : 0 ≤ value t := abs_nonneg _
lemma value_shift (t s : ℝ) : value t ≤ value s + 2 * |Real.sin ((t-s)/2)| := by
  rw [value,value,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  conv_lhs => rw [show t/2 = s/2+(t-s)/2 by ring,Real.cos_add]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
lemma value_delta (t s : ℝ) : |value t-value s| ≤ 2 * |Real.sin ((t-s)/2)| := by
  have h := value_shift s t
  rw [show (s-t)/2 = -((t-s)/2) by ring,Real.sin_neg,abs_neg] at h
  exact abs_le.mpr ⟨by linarith,by linarith [value_shift t s]⟩
lemma kernel_error (hM : 0 < M) (n : ℕ) (t s : ℝ) :
    M*|value t-value s| *K n (t-s) ≤ K n (t-s) + M^2 := by
  have hb : |Real.sin ((t-s)/2)|^2*K n (t-s) ≤ 1 := by
    rw [sq_abs,K,← mul_pow,char,U_real,Vaaler.U_sin]
    nlinarith [sq_abs (Real.sin (((n+1:ℕ):ℝ)*((t-s)/2))),
      Real.abs_sin_le_one (((n+1:ℕ):ℝ)*((t-s)/2)),abs_nonneg (Real.sin (((n+1:ℕ):ℝ)*((t-s)/2)))]
  have hn : 0 ≤ K n (t-s) := sq_nonneg _
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (value_delta _ _) hM.le) hn) ?_
  nlinarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg M),
    mul_nonneg hn (sq_nonneg (1-M*|Real.sin ((t-s)/2)|))]
lemma peak_error (hM : 0 < M) (n : ℕ) (t s : ℝ) :
    M*|value t-value s| *peak n t s ≤ peak n t s + M^2 := by
  have h := kernel_error hM n t (-s)
  rw [show value (-s) = value s by simp [value,neg_div],sub_neg_eq_add] at h
  unfold peak
  linarith only [h,kernel_error hM n t s]
end GLPrime.Line.CM
end
end

-- Line.Cosine
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.CM
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Real MeasureTheory
variable {g : ℝ → ℝ}
def mix (g : ℝ → ℝ) (j : ℕ) := ∫ s in 0..π, cos ((j+1:ℝ)*s)*g s
def poly (n : ℕ) (t : ℝ) (b : ℕ → ℝ) :=
  ∑ i ∈ range n, ∑ j ∈ range (i+1), 2*cos ((j+1:ℝ)*t)*b j
lemma K_cont (n : ℕ) : Continuous (K n) := by
  simp_rw [show K n = fun t => _ from funext (K_sum n)]
  fun_prop
lemma peak_cont (n : ℕ) (t : ℝ) : Continuous (peak n t) := by
  unfold peak
  have := K_cont n
  fun_prop
lemma value_cont : Continuous value := by unfold value;fun_prop
lemma integrate (n : ℕ) (t : ℝ) (hg : Continuous g) :
    (∫ s in 0..π, peak n t s*g s) =
      (n+1:ℝ)*(∫ s in 0..π, g s) + poly n t (mix g) := by
  let f (j : ℕ) (s : ℝ) := 2*cos ((j+1:ℝ)*t)*cos ((j+1:ℝ)*s)*g s
  let h (i : ℕ) (s : ℝ) := ∑ j ∈ range (i+1), f j s
  have hf (j) : Continuous (f j) := by unfold f; fun_prop
  have hh (i) : Continuous (h i) := by unfold h;fun_prop
  have he (s) : peak n t s*g s = (n+1:ℝ)*g s + ∑ i ∈ range n, h i s := by
    simp only [peak_sum,add_mul,sum_mul,h,f]
  simp_rw [he]
  rw [intervalIntegral.integral_add ((hg.const_mul _).intervalIntegrable ..)
    ((continuous_finsetSum _ (fun i _ => hh i)).intervalIntegrable ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_finsetSum (f:=h)
      (fun i _ => (hh i).intervalIntegrable ..),poly]
  refine congrArg (_ + ·) (sum_congr rfl fun i _ => ?_)
  rw [intervalIntegral.integral_finsetSum (f:=f) (fun j _ => (hf j).intervalIntegrable ..)]
  refine sum_congr rfl fun j _ => ?_
  simp only [f,mul_assoc,mix,intervalIntegral.integral_const_mul]
lemma constant (n : ℕ) (t : ℝ) :
    (∫ s in 0..π, peak n t s) = (n+1:ℝ)*π := by
  have h (j) : mix (fun _ => 1) j = 0 := by
    simp only [mix,mul_one]
    rw [intervalIntegral.integral_comp_mul_left _ (by positivity : (j+1:ℝ) ≠ 0),
      integral_cos,mul_zero,sin_zero,← Nat.cast_add_one,sin_nat_mul_pi]
    simp
  simpa [poly,h] using integrate n t (g:=fun _ => 1) continuous_const
lemma average : (∫ s in 0..π, value s) = 4 := by
  have he (s : ℝ) (hs : s ∈ Set.uIcc 0 π) : value s = 2*cos ((1/2:ℝ)*s) := by
    rw [Set.uIcc_of_le pi_pos.le] at hs
    rw [value,show (1/2:ℝ)*s = s/2 by ring]
    exact abs_of_nonneg (mul_nonneg (by norm_num)
      (cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos,hs.1],by linarith [hs.2]⟩))
  rw [intervalIntegral.integral_congr he,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left _ (by norm_num : (1/2:ℝ) ≠ 0),integral_cos,
    show (1/2:ℝ)*π = π/2 by ring,sin_pi_div_two,mul_zero,sin_zero]
  norm_num
lemma mix_le (j : ℕ) : |mix value j| ≤ 4 := by
  have hg := value_cont
  rw [mix]
  refine (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans ?_
  rw [← average]
  refine intervalIntegral.integral_mono_on pi_pos.le
    ((show Continuous fun s => |cos ((j+1:ℝ)*s)*value s| by fun_prop).intervalIntegrable ..)
    (hg.intervalIntegrable ..) (fun s _ => ?_)
  rw [abs_mul,abs_of_nonneg (value_pos s)]
  exact mul_le_of_le_one_left (value_pos s) (abs_cos_le_one _)
lemma approximation (hM : 0 < M) (n : ℕ) (t : ℝ) :
    |M*((n+1:ℝ)*π*value t - ((n+1:ℝ)*4 + poly n t (mix value)))| ≤
      ((n+1:ℝ) + M^2)*π := by
  have hk := peak_cont n t
  have hv := value_cont
  let f (s : ℝ) := M*(peak n t s*value t-peak n t s*value s)
  have hf : Continuous f := by unfold f; fun_prop
  have he : (∫ s in 0..π, f s) = M*((n+1:ℝ)*π*value t - ((n+1:ℝ)*4 +
      poly n t (mix value))) := by
    unfold f
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub ((show Continuous fun x => peak n t x*value t by fun_prop).intervalIntegrable ..)
        ((show Continuous fun x => peak n t x*value x by fun_prop).intervalIntegrable ..),intervalIntegral.integral_mul_const,
      constant,integrate n t hv,average]
  rw [← he]
  refine (intervalIntegral.abs_integral_le_integral_abs pi_pos.le).trans
    ((intervalIntegral.integral_mono_on pi_pos.le (hf.abs.intervalIntegrable ..)
      ((show Continuous fun x => peak n t x + M^2 by fun_prop).intervalIntegrable ..) ?_).trans_eq ?_)
  · intro s _
    rw [show f s = M*(value t-value s)*peak n t s by unfold f;ring,abs_mul,abs_mul,
      abs_of_pos hM,abs_of_nonneg (peak_nn _ _ _)]
    exact peak_error hM n t s
  rw [intervalIntegral.integral_add (hk.intervalIntegrable ..) intervalIntegrable_const,
    constant,intervalIntegral.integral_const,sub_zero,smul_eq_mul]
  ring
end GLPrime.Line.CM
end
end

-- Line.Sampling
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
open Real HolShift GLPrime.Mass.Layer
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
def sample (Q : Quad f) (u : ℕ → ℝ) (n : ℕ) (g : ℝ → ℝ) :=
  ∑ p ∈ range (n+1), Prime.mark p*flag Q p*g (u p)
def count (Q : Quad f) (n : ℕ) := Prime.total (flag Q) n
lemma positive_weight (Q : Quad f) (p : ℕ) : 0 ≤ Prime.mark p*flag Q p := by
  refine mul_nonneg (Prime.mark_nn _) ?_
  unfold flag
  split <;> simp
lemma count_le (Q : Quad f) (n : ℕ) : count Q n ≤ Prime.theta n := by
  unfold count Prime.theta Prime.total
  refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (Prime.mark_nn _)
  change flag Q p ≤ 1
  unfold flag
  split <;> simp
lemma sample_const (c : ℝ) : sample Q u n (fun _ => c) = count Q n * c :=
  (sum_mul ..).symm
lemma sample_sub (g g' : ℝ → ℝ) :
    sample Q u n (fun t => g t - g' t) = sample Q u n g - sample Q u n g' := by
  simp only [sample,mul_sub,sum_sub_distrib]
lemma sample_add (g g' : ℝ → ℝ) :
    sample Q u n (fun t => g t + g' t) = sample Q u n g + sample Q u n g' := by
  simp only [sample,mul_add,sum_add_distrib]
lemma sample_mul (c : ℝ) (g : ℝ → ℝ) :
    sample Q u n (fun t => c * g t) = c * sample Q u n g := by
  simp only [sample,mul_sum,mul_left_comm c]
lemma sample_bounded (hc : 0 ≤ c) (h : ∀ t, |g t| ≤ c) :
    |sample Q u n g| ≤ Prime.theta n*c := by
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_right (count_le Q n) hc))
  unfold count Prime.total
  rw [sum_mul]
  refine sum_le_sum fun p _ => ?_
  have hv := positive_weight Q p
  rw [abs_mul,abs_of_nonneg hv]
  exact mul_le_mul_of_nonneg_left (h _) hv
lemma sample_mode (Q : Quad f) (u : ℕ → ℝ) (n j : ℕ) (c : ℝ) :
    sample Q u n (fun t => 2*cos ((j+1:ℝ)*t)*c) =
      Prime.total (modes Q u (j+1)) n * c := by
  rw [sample,Prime.total,sum_mul]
  refine sum_congr rfl fun p _ => ?_
  by_cases hp : p.Prime
  · by_cases hs : Q.sigma p <;> simp [modes,flag,hs,hp,mul_assoc]
  simp [Prime.mark,hp]
lemma sample_poly (Q : Quad f) (u : ℕ → ℝ) (n k : ℕ) (b : ℕ → ℝ) :
    sample Q u n (fun t => poly k t b) =
      ∑ i ∈ range k, ∑ j ∈ range (i+1), Prime.total (modes Q u (j+1)) n * b j := by
  simp only [← sample_mode Q u n,sample,poly,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm
def Accuracy (Q : Quad f) (u : ℕ → ℝ) (n k : ℕ) (A : ℝ) :=
  ∀ m : ℕ, 1 ≤ m → m ≤ k → |Prime.total (modes Q u m) n| ≤ A
lemma Accuracy.bound (h : Accuracy Q u n k A) (ha : 0 ≤ A) (hb : ∀ i, |b' i| ≤ 4) :
    |sample Q u n (fun t => poly k t b')| ≤ k^2*(A*4) := by
  rw [sample_poly,sq,mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans
    ((sum_le_card_nsmul _ _ (k*(A*4)) ?_).trans_eq (by rw [card_range,nsmul_eq_mul]))
  intro i hi
  have hk : i+1 ≤ k := mem_range.mp hi
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (A*4) ?_).trans ?_)
  · intro j hj
    rw [abs_mul]
    exact mul_le_mul (h _ (by omega) (le_trans (mem_range.mp hj) hk)) (hb _) (abs_nonneg _) ha
  rw [card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk) (by positivity)
def Accurate (Q : Quad f) (u : ℕ → ℝ) (n k : ℕ) :=
  ∀ b : ℕ → ℝ, (∀ i, |b i| ≤ 4) →
    |sample Q u n (fun t => poly k t b)| ≤ Prime.theta n
lemma Family.accurate (h : Family Q u) :
    ∀ᶠ n : ℕ in atTop, ∀ k ≤ (cutoff n)^2, Accurate Q u n k := by
  filter_upwards [h.moment,Prime.pnt (by norm_num : (0:ℝ)<1/2),
    tendsto_natCast_atTop_atTop.eventually ready,
    tendsto_natCast_atTop_atTop.eventually setup] with n hu hp hr hx k hk b hb
  have hd := q_pos n
  have ha : Accuracy Q u n k (n / limitQ n^8) :=
    fun m hm hm' => hu m hm (hm'.trans hk)
  have hc : (cutoff n:ℝ) ≤ log n := (Nat.floor_le (sq_nonneg _)).trans hr.yL
  have hl : (k:ℝ) ≤ log n^2 := (show (k:ℝ) ≤ (cutoff n:ℝ)^2 by exact_mod_cast hk).trans
    (pow_le_pow_left₀ (by positivity) hc _)
  have hs : 8*(k:ℝ)^2 ≤ limitQ n ^ 8 := by
    have he : 4*(k:ℝ) ≤ limitQ n := (by linarith : 4*(k:ℝ) ≤ 4*log n^2).trans hx.saves
    exact le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) k] : 8*(k:ℝ)^2 ≤ limitQ n ^ 2)
      (pow_le_pow_right₀ hx.lo (by decide))
  refine (ha.bound (by positivity) hb).trans (le_trans ?_
    (by linarith [(abs_le.mp hp).1] : (n:ℝ)/2 ≤ Prime.theta n))
  rw [show (k:ℝ)^2*(n/limitQ n ^ 8 * 4) = (n/2)*(8*(k:ℝ)^2/limitQ n ^ 8) by ring]
  exact mul_le_of_le_one_right (by positivity) ((div_le_one (by positivity)).mpr hs)
end GLPrime.Line.CM
end
end

-- Line.Mean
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
open Real HolShift GLPrime.Mass.Layer
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
lemma Accurate.mean (hk : 1 ≤ k) (h : Accurate Q u n (k^2)) :
    |(k:ℝ)*(sample Q u n value - (4/π)*count Q n)| ≤ 3 * Prime.theta n := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk₀ := zero_lt_one.trans_le hk'
  let T := Prime.theta n
  have ht : 0 ≤ T := tot_nn _
  let l := k^2
  have hl : (k:ℝ) ≤ (l:ℝ)+1 := by unfold l;push_cast;nlinarith
  have he := h (mix value) mix_le
  let A := sample Q u n (fun t => poly l t (mix value))
  let B := sample Q u n value
  let W := count Q n
  have hs : |(k:ℝ)*(((l:ℝ)+1)*π*B - (W*((l+1:ℝ)*4) + A))| ≤
      T*(((l:ℝ)+1+(k:ℝ)^2)*π) := by
    have hm := sample_bounded (Q:=Q) (n:=n) (u:=u) (by positivity)
      (approximation hk₀ l)
    rw [sample_mul,sample_sub,sample_mul,sample_add,sample_const] at hm
    exact hm
  have hv : |(k:ℝ)*A| ≤ T*(((l:ℝ)+1)*π) := by
    rw [abs_mul,abs_of_pos hk₀,mul_comm]
    exact mul_le_mul he (hl.trans (le_mul_of_one_le_right (by positivity)
      (by linarith [pi_gt_three]))) hk₀.le ht
  have hw := (abs_add_le _ _).trans (add_le_add hs hv)
  have hd : ((l:ℝ)+1+(k:ℝ)^2)*π ≤ 2*((l:ℝ)+1)*π := by
    unfold l
    push_cast
    linarith [pi_pos]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((l:ℝ)+1)*π)
  conv_lhs => rw [← abs_of_pos (by positivity : 0 < ((l:ℝ)+1)*π),← abs_mul]
  have hu : ((l:ℝ)+1)*π*(k*(B-4/π*W)) =
      k*(((l:ℝ)+1)*π*B - (W*((l+1:ℝ)*4)+A)) + k*A := by
    field_simp
    ring
  rw [hu]
  exact hw.trans (by change _ ≤ _ * (3*T);linarith [mul_le_mul_of_nonneg_left hd ht])
open GLPrime.Law GLPrime.Law.AP
lemma theta_accuracy :
    ∀ᶠ n : ℕ in atTop, |Prime.theta n - n| ≤ (n:ℝ)^(3/4:ℝ) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually progressions,
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1]
    with n hh hs
  have he : line (valid 1 (n:ℝ) 0) 1 0 = OGP.Model.primes n := by
    ext p
    rw [line,mem_filter,Mass.Plain.valid_one (by positivity),OGP.Model.mem_primes (by positivity)]
    simp [Nat.mod_one]
  have hs' : (1:ℝ) ≤ √(n:ℝ) := hs
  have hv := hh 1 0 one_pos (by simpa only [Nat.cast_one] using hs') (by simp)
    1 one_pos (by simpa only [Nat.cast_one] using hs') 0 one_pos (n:ℝ) (by positivity) le_rfl
  rw [he] at hv
  rw [tot_eq]
  simpa [amount,primary,density,logwt] using hv
lemma count_error (Q : Quad f) : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    |count Q n - Prime.theta n/2| ≤ C*(n:ℝ)^(3/4:ℝ) := by
  obtain ⟨C,hC,hc⟩ := Q.theta_error (Or.inl rfl : 1=1 ∨ 1=3)
  refine ⟨C+1,by positivity,?_⟩
  filter_upwards [hc,theta_accuracy] with n h h'
  have he : count Q n =
      ∑ p ∈ (Icc 2 n).filter (fun p => p.Prime ∧ min p (Q.label p) = 1), log p := by
    rw [count,Prime.total_eq,OGP.Model.primes,Nat.floor_natCast,sum_filter,sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p.Prime
    · by_cases he : Q.label p = 1 <;> simp [hp,flag,Quad.sigma,Q.min_eq hp,he,hp.ne_zero]
    simp [hp]
  rw [he]
  exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1,(abs_le.mp h').2,abs_nonneg (Prime.theta n-n)],
    by linarith [(abs_le.mp h).2,(abs_le.mp h').1,abs_nonneg (Prime.theta n-n)]⟩
lemma split_accurate (Q : Quad f) :
    ∀ᶠ n : ℕ in atTop, |(cutoff n:ℝ)*(count Q n-Prime.theta n/2)| ≤ Prime.theta n := by
  obtain ⟨C,hC,hc⟩ := count_error Q
  filter_upwards [hc,tendsto_natCast_atTop_atTop.eventually setup,
    tendsto_natCast_atTop_atTop.eventually ready,Prime.pnt (by norm_num : (0:ℝ)<1/2),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop C]
    with n he hx hr hp hl
  have hg : (cutoff n:ℝ) ≤ log n := (Nat.floor_le (sq_nonneg _)).trans hr.yL
  have hv := mul_le_mul hg (show C ≤ log n from hl) hC.le hr.base.lp.le
  have hu : 2*((cutoff n:ℝ)*C) ≤ limitQ n ^ 6 := by
    refine le_trans ?_ (hx.saves.trans hr.inc)
    nlinarith only [hv,sq_nonneg (log n)]
  have hw : limitQ n ^ 6 * (n:ℝ)^(3/4:ℝ) ≤ n :=
    (le_div_iff₀' (pow_pos (q_pos n) _)).mp hr.savings
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hu (by positivity : 0 ≤ (n:ℝ)^(3/4:ℝ)),hw,
    (abs_le.mp hp).1]
theorem Family.first (h : Family Q u) : ∀ᶠ n : ℕ in atTop,
    |(cutoff n:ℝ)*(sample Q u n value - (2/π)*Prime.theta n)| ≤ 5*Prime.theta n := by
  filter_upwards [h.accurate,cutoff_size,split_accurate Q] with n he hx hp
  have h₁ := (he _ le_rfl).mean (le_trans (by decide) hx.2.1)
  have h₂ := mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 4/π)
  have ht := (abs_add_le _ _).trans (add_le_add h₁ (show
    |4/π*(cutoff n*(count Q n-Prime.theta n/2))| ≤ 4/π*Prime.theta n by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 4/π)]
      exact h₂))
  refine le_trans (le_of_eq (congrArg abs (by ring))) (ht.trans ?_)
  linarith [mul_le_mul_of_nonneg_right (show 4/π ≤ (1:ℝ)+1 from
    (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_three])) (tot_nn n)]
end GLPrime.Line.CM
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
open Real HolShift GLPrime.Mass.Layer
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
def angle (x : ℝ) := 2 * arccos (x/2)
lemma detect (k : ℕ) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ x, 0 ≤ x → x < c →
    ((k:ℝ)+1)^2/4 ≤ peak k (angle x) π := by
  let g (x : ℝ) := peak k (angle x) π
  have hg : Continuous g := by
    have := K_cont k
    unfold g peak angle
    fun_prop
  have hv : ((k:ℝ)+1)^2/4 < g 0 := by
    have he : K k 0 = ((k:ℝ)+1)^2 := by simp [K,char,U]
    have hn : 0 ≤ K k (π+π) := sq_nonneg _
    have ht : angle 0 = π := by simp [angle,arccos_zero];ring
    change _ < peak k (angle 0) π
    rw [ht,peak,sub_self,he]
    nlinarith [Nat.cast_nonneg (α:=ℝ) k]
  obtain ⟨d,hd,hd'⟩ := Metric.eventually_nhds_iff.mp
    (hg.continuousAt.eventually (lt_mem_nhds hv))
  refine ⟨min d 1,lt_min hd one_pos,min_le_right _ _,fun x hx hx' => ?_⟩
  have hh : dist x 0 < d := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hx]
    exact hx'.trans_le (min_le_left _ _)
  exact (hd' hh).le
lemma Accurate.peak_bound (h : Accurate Q u n k) :
    sample Q u n (fun t => peak k t π) ≤ ((k:ℝ)+2)*Prime.theta n := by
  let b (j : ℕ) := cos ((j+1:ℝ)*π)
  have hv := le_trans (le_abs_self _) (h b fun i => (abs_cos_le_one _).trans (by norm_num))
  have he (t : ℝ) : peak k t π = (k+1:ℝ)+poly k t b := peak_sum _ _ _
  simp_rw [he]
  rw [sample_add,sample_const]
  nlinarith only [hv,mul_le_mul_of_nonneg_right (count_le Q n) (by positivity : 0 ≤ (k+1:ℝ))]
lemma detection (hF : ∀ p, 0 ≤ u p) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ n : ℕ, ∀ Q : Quad f,
    ((k:ℝ)+1)^2/4 * Prime.total (Abel.bad Q.sigma u c) n ≤
      sample Q (fun p => angle (u p)) n (fun t => peak k t π) := by
  obtain ⟨c,hc,hc',hd⟩ := detect k
  refine ⟨c,hc,hc',fun n Q => ?_⟩
  rw [sample,Prime.total,mul_sum]
  refine sum_le_sum fun p _ => ?_
  unfold Abel.bad
  split
  · rename_i hp
    rw [flag,ite_eq_left hp.1,mul_one,mul_comm]
    exact mul_le_mul_of_nonneg_left (hd _ (hF _) hp.2) (Prime.mark_nn _)
  rw [mul_zero,mul_zero]
  exact mul_nonneg (positive_weight _ _) (peak_nn _ _ _)
lemma cutoff_large (k : ℕ) : ∀ᶠ n : ℕ in atTop, k ≤ (cutoff n)^2 := by
  filter_upwards [cutoff_size,OGP.Gain.Pairs.centers.eventually_ge_atTop ((k:ℝ)+1)]
    with n hx hy
  have hu : k ≤ cutoff n := Nat.le_floor (by nlinarith [Nat.cast_nonneg (α:=ℝ) k])
  exact hu.trans (le_self_pow₀ (le_trans (by decide) hx.2.1) (by decide))
theorem Family.few (h : Family Q (fun p => angle (u p))) (hF : ∀ p, 0 ≤ u p) :
    Abel.Few Q.sigma u := by
  intro α hα
  obtain ⟨k,hk⟩ := exists_nat_gt (8/α)
  obtain ⟨c,hc,hc',hd⟩ := detection (f:=f) hF k
  refine ⟨c,hc,hc',?_⟩
  filter_upwards [h.accurate,cutoff_large k] with n hu hh
  apply le_of_mul_le_mul_left _ (by positivity : 0 < ((k:ℝ)+1)^2/4)
  refine ((hd n Q).trans (hu _ hh).peak_bound).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (tot_nn _)
  have hv := (div_lt_iff₀ hα).mp hk
  nlinarith [mul_le_mul_of_nonneg_left hv.le (by positivity : 0 ≤ (k:ℝ)+1),
    Nat.cast_nonneg (α:=ℝ) k]
end GLPrime.Line.CM
end
end

-- Line.CM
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
open Real HolShift GLPrime.Mass.Layer
variable {k l r : ℕ} {g g' : ℝ → ℝ} {c : ℝ} {b' : ℕ → ℝ}
open OGP
variable {χ : DirichletCharacter ℂ N}
def AnalyticInput : Prop := ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ),
  Form N k χ a → ∀ f : ℕ, ∀ Q : Quad f, Q.Supports a →
    Family Q (fun p => angle (absolute k a p))
lemma value_angle (hx : 0 ≤ x) (hx' : x ≤ 2) : value (angle x) = x := by
  rw [value,angle,mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0),
    cos_arccos (by linarith) (by linarith),mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),
    abs_of_nonneg hx]
lemma finite_difference (h : Form N k χ a) (hs : Q.Supports a) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n →
      Prime.total (absolute k a) n - sample Q (fun p => angle (absolute k a p)) n value =
      Prime.total (absolute k a) M - sample Q (fun p => angle (absolute k a p)) M value := by
  obtain ⟨P,hP⟩ := h.ramanujan
  obtain ⟨D,hD⟩ := hs
  refine ⟨max P D,fun n hn => ?_⟩
  rw [Prime.total,sample,Prime.total,sample,← sum_sub_distrib,← sum_sub_distrib]
  symm
  refine sum_subset (range_mono (Nat.add_le_add_right hn _)) ?_
  intro p _ hp
  have h₁ : max P D < p := by simp at hp; omega
  by_cases hv : p.Prime
  · by_cases he : Q.sigma p
    · have hb : absolute k a p ≤ 2 := by
        have ht := hP p ((le_max_left _ _).trans h₁.le) hv 1
        rw [pow_one,wt] at ht
        norm_num at ht
        unfold absolute
        nlinarith [norm_nonneg (normalized k a p)]
      rw [flag,ite_eq_left he,mul_one,value_angle (absolute_nn _ _ _) hb,sub_self]
    rw [flag,ite_eq_right he,mul_zero,zero_mul,absolute,OGP.normalized,
      hD _ ((le_max_right _ _).trans_lt h₁) hv he]
    simp
  simp [Prime.mark,hv]
lemma Family.mean (h : Form N k χ a) (hs : Q.Supports a)
    (he : Family Q (fun p => angle (absolute k a p))) :
    ∀ᶠ n : ℕ in atTop, |Prime.total (absolute k a) n-2/π*Prime.theta n| ≤
      12/(center n)^2 * Prime.theta n := by
  obtain ⟨D,hD⟩ := finite_difference h hs
  let w := fun p => angle (absolute k a p)
  let c := Prime.total (absolute k a) D - sample Q w D value
  filter_upwards [he.first,cutoff_size,absorb_const |c| (abs_nonneg _),
    eventually_ge_atTop D] with n hv hn hc hd
  have hk : 0 < (cutoff n:ℝ) := Nat.cast_pos.mpr (by have := hn.2.1;omega)
  have hb : |(cutoff n:ℝ)*(Prime.total (absolute k a) n-2/π*Prime.theta n)| ≤
      6 * Prime.theta n := by
    have hr : |(cutoff n:ℝ)*(Prime.total (absolute k a) n - sample Q w n value)| ≤
        Prime.theta n := by
      rw [hD n hd,abs_mul,abs_of_pos hk]
      exact hc
    refine le_trans (le_of_eq (congrArg abs (by unfold w;ring)))
      ((abs_add_le _ _).trans ((add_le_add hr hv).trans_eq (by ring)))
  rw [abs_mul,abs_of_pos hk] at hb
  have ht := mul_le_mul_of_nonneg_right hn.2.2
    (abs_nonneg (Prime.total (absolute k a) n-2/π*Prime.theta n))
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ (pow_pos hn.1 _)]
  linarith only [ht,hb]
theorem AnalyticInput.primes (h : AnalyticInput) : CMInput := by
  intro N k χ a hf f Q hs
  have he := h N k χ a hf f Q hs
  refine ⟨⟨12,by norm_num,?_⟩,⟨12,by norm_num,?_⟩,he.few (absolute_nn _ _)⟩
  · filter_upwards [he.mean hf hs] with n hn
    refine le_trans (le_of_eq ?_) (neg_le_abs _ |>.trans hn)
    simp only [Prime.theta,Prime.total,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (2/π),neg_sub]
  filter_upwards [he.mean hf hs] with n hn
  refine le_trans (le_of_eq ?_) ((le_abs_self _).trans hn)
  simp only [Prime.theta,Prime.total,mul_sub,sum_sub_distrib,mul_sum,mul_left_comm (2/π)]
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
open Conjectures.Goldbach.Wooley1992WaringProblemGkLogLogBound.WaringCircleAssembly DirichletBounds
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
    ((intervalIntegrable_dirichletMajorant m).const_mul (C/z.im^((k:ℝ)/2))) ?_) ?_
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

end Ogp01PrimeMassProof
