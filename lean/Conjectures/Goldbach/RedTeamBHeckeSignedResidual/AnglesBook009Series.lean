import Mathlib
import Conjectures.Goldbach.RedTeamBHeckeSignedResidual.AnglesBook008PrimeMass
-- SPDX-License-Identifier: Apache-2.0

/- Adapted from Conjectures.Goldbach.Ogp01AnglesFixed.Book009Series, goldbach-proofs (Apache-2.0).
The namespace and imports have been changed for compatibility. -/
namespace SignedDelta
namespace Ogp01AnglesFixedProof

-- Series.Inverse
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open Metric Goldbach GoldbachSubexp
section
open Set Complex
lemma normalized_log {g : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hg : AnalyticOnNhd ℂ g (ball (0 : ℂ) R))
    (hg0 : ∀ z ∈ ball (0 : ℂ) R, g z ≠ 0) :
    ∃ J : ℂ → ℂ, J 0 = 0 ∧
      (∀ z ∈ ball (0 : ℂ) R, HasDerivAt J (logDeriv g z) z) ∧
      (∀ z ∈ ball (0 : ℂ) R, (J z).re = Real.log ‖g z‖ - Real.log ‖g 0‖) := by
  let U : Set ℂ := ball 0 R
  have hLog : DifferentiableOn ℂ (logDeriv g) U := by
    intro z hz
    change DifferentiableWithinAt ℂ (fun w => deriv g w / g w) U z
    exact ((hg z hz).deriv.differentiableAt.div (hg z hz).differentiableAt
      (hg0 z hz)).differentiableWithinAt
  obtain ⟨J, hJ0, hJ⟩ := hLog.isExactOn_ball.with_val_at 0 0
  refine ⟨J, hJ0, hJ, ?_⟩
  let k : ℂ → ℂ := fun z => exp (-J z) * g z
  have hk (z : ℂ) (hz : z ∈ U) : HasDerivAt k 0 z := by
    have hD := (hJ z hz).neg.cexp.mul (hg z hz).differentiableAt.hasDerivAt
    convert hD using 1
    simp only [logDeriv_apply]
    field_simp [hg0 z hz]
    norm_num
  have hc : (0 : ℂ) ∈ U := mem_ball_self hR
  have hConst : EqOn k (fun _ => g 0) U := by
    refine isOpen_ball.eqOn_of_deriv_eq (convex_ball _ _).isPreconnected
      (fun z hz => (hk z hz).differentiableAt.differentiableWithinAt) (differentiableOn_const (g 0))
      ?_ hc (by simp [k, hJ0])
    intro z hz
    rw [(hk z hz).deriv, deriv_const]
  intro z hz
  have hAt := hConst hz
  change exp (-J z) * g z = g 0 at hAt
  have hExp : exp (J z) * g 0 = g z := by
    rw [← hAt, ← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul]
  have hNorm := congrArg norm hExp
  rw [norm_mul, norm_exp] at hNorm
  have hLn := congrArg Real.log hNorm
  rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.mpr (hg0 0 hc)), Real.log_exp] at hLn
  linarith
end
lemma lower_ball (hF : AnalyticOnNhd ℂ F (ball 0 (7/5)))
    (h₀ : ∀ z ∈ ball (0:ℂ) (7/5), F z ≠ 0)
    (hB : 0 < B)
    (hb : ∀ z ∈ ball (0:ℂ) (7/5), ‖F z‖ ≤ exp B * ‖F 0‖)
    (hz : ‖z‖ ≤ 9/8) : ‖F 0‖ ≤ exp (10*B)*‖F z‖ := by
  have hr : (0:ℝ) < 7/5 := by norm_num
  obtain ⟨J,hJ,h₁,h₂⟩ := normalized_log hr hF h₀
  have hs := mem_ball_zero_iff.mpr (hz.trans_lt (by norm_num : (9:ℝ)/8 < 7/5))
  have h₃ : DifferentiableOn ℂ J (ball 0 (7/5)) :=
    fun w hw => (h₁ w hw).differentiableAt.differentiableWithinAt
  have hx := norm_pos_iff.mpr (h₀ _ (mem_ball_self hr))
  have hv : Set.MapsTo J (ball 0 (7/5)) {w | w.re ≤ B} := by
    intro w hw
    change (J w).re ≤ B
    have he := Real.log_le_log (norm_pos_iff.mpr (h₀ w hw)) (hb w hw)
    rw [Real.log_mul (Real.exp_pos _).ne' hx.ne',Real.log_exp] at he
    rw [h₂ w hw]
    linarith
  have hu := Complex.borelCaratheodory_zero hB h₃ hv hr hs hJ
  have hy : ‖J z‖ ≤ 10*B := by
    refine hu.trans ((div_le_iff₀ (by linarith)).mpr ?_)
    nlinarith
  have ht := (abs_le.mp ((Complex.abs_re_le_norm _).trans hy)).1
  rw [h₂ z hs] at ht
  have hn := norm_pos_iff.mpr (h₀ z hs)
  apply (Real.log_le_log_iff hx (mul_pos (Real.exp_pos _) hn)).mp
  rw [Real.log_mul (Real.exp_pos _).ne' hn.ne',Real.log_exp]
  linarith
variable [NeZero q]
lemma nonzero (ψ : DirichletCharacter ℂ q) (hs : 1/2 < s.re) : regularizedL ψ s ≠ 0 :=
  fun he => hs.ne' (regularizedL_zero_line ψ grh_goldbach (by linarith) he)
lemma reg_bound (ψ : DirichletCharacter ℂ q) (t : ℝ) (hz : z ∈ ball (0:ℂ) (7/5)) :
    ‖regularizedL ψ (point 2 t+z)‖ ≤ exp (903*toll q t)*‖regularizedL ψ (point 2 t)‖ := by
  have h₀ : (point 2 t).re = 2 := rfl
  have hn := mem_ball_zero_iff.mp hz
  have hh := Complex.abs_re_le_norm z
  have hs : 1/8 ≤ (point 2 t+z).re := by rw [Complex.add_re,h₀];linarith [(abs_le.mp hh).1]
  have hi := GoldbachGrhGrowth.norm_regularizedLFunction_le ψ hs
  have hu : ‖regularizedL ψ (point 2 t+z)‖ ≤ 25*q*(1+‖point 2 t+z‖)^2 := by
    by_cases he : ψ = 1 <;> simpa [regularizedL,he] using hi
  have hx : 1+‖point 2 t+z‖ ≤ 3 * (2+|t|) := by
    have ht := Complex.norm_le_abs_re_add_abs_im (point 2 t)
    rw [h₀,show (point 2 t).im=t from rfl,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
    linarith [norm_add_le (point 2 t) z,abs_nonneg t]
  have he : 900*q*(2+|t|)^2 ≤ exp (903*toll q t) := by
    refine (mul_le_mul (mul_le_mul (const_exp (by norm_num : (0:ℝ) ≤ 900) q t)
      ((le_add_of_nonneg_right one_pos.le).trans (q_exp q t)) (Nat.cast_nonneg _) (by positivity))
      (pow_le_pow_left₀ (by positivity) (t_exp q t) 2) (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_add]
    push_cast
    congr 1
    ring
  refine hu.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 2)
    (by positivity)).trans ?_)
  exact le_trans (le_of_eq (by ring)) (mul_le_mul he (norm_regularizedL_anchor ψ t)
    (by norm_num) (by positivity))
lemma inverse_covered (ψ : DirichletCharacter ℂ q) (hd : d ≤ 1/4) :
    Covered (regularizedL ψ)⁻¹ d 9034 q := by
  intro s hs
  have hl := hs.1
  have ht := hs.2
  let c := point 2 s.im
  let F := fun z => regularizedL ψ (c+z)
  have ha : AnalyticAt ℂ (regularizedL ψ) s := analytic_regularizedL ψ _ trivial
  have hn := nonzero ψ (by linarith : 1/2 < s.re)
  refine ⟨ha.inv hn,?_⟩
  have hb (z : ℂ) (hz : z ∈ ball (0:ℂ) (7/5)) : F z ≠ 0 := by
    apply nonzero
    rw [Complex.add_re,show c.re = 2 from rfl]
    linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1,mem_ball_zero_iff.mp hz]
  have hz : ‖s-c‖ ≤ 9/8 := by
    change ‖point s.re s.im - point 2 s.im‖ ≤ _
    rw [point_sub,Complex.norm_real,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr ht)]
    linarith
  have hv := lower_ball (F:=F)
    (fun _ _ => (analytic_regularizedL ψ _ trivial).comp
      (analyticAt_const.add analyticAt_id)) hb
    (by have := toll_pos q s.im; positivity : 0 < 903*toll q s.im)
    (fun z h => by simpa [F,c] using reg_bound ψ s.im h) hz
  simp only [F,add_zero,add_sub_cancel] at hv
  rw [Pi.inv_apply,norm_inv,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr hn)]
  have ht' := const_exp (by norm_num : (0:ℝ) ≤ 4) q s.im
  rw [show 9034*toll q s.im = 4*toll q s.im + 10*(903*toll q s.im) by ring,Real.exp_add,mul_assoc]
  exact le_trans (le_of_eq (by norm_num)) (mul_le_mul ht'
    ((norm_regularizedL_anchor ψ s.im).trans hv) (by norm_num) (by positivity))
end GLPrime.Line.Series
end
end

-- Series.Ordinary
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line.Series
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {d' r u' v' E L K : ℝ} {c : ℂ} {G : ℂ → ℂ} {ψ : DirichletCharacter ℂ q}
open Goldbach
variable {P : ℕ} {φ : DirichletCharacter ℂ P}
def inflated (P : ℕ) (ψ : DirichletCharacter ℂ q) :=
  DirichletCharacter.changeLevel (dvd_mul_left q P) ψ
def base (P : ℕ) (ψ : DirichletCharacter ℂ q) (n : ℕ) := inflated P ψ n
lemma base_unit (h : n.Coprime (P*q)) (ψ : DirichletCharacter ℂ q) :
    base P ψ n = ψ n := by
  have hu := (ZMod.isUnit_iff_coprime n (P*q)).mpr h
  rw [base,inflated,← hu.unit_spec,DirichletCharacter.changeLevel_eq_cast_of_dvd,
    hu.unit_spec,ZMod.cast_natCast (dvd_mul_left _ _)]
lemma char_zero (hp : p.Prime) (hd : p ∣ q) (ψ : DirichletCharacter ℂ q) :
    ψ p = 0 :=
  ψ.map_nonunit (mt (ZMod.isUnit_iff_coprime p q).mp
    (fun he => hp.coprime_iff_not_dvd.mp he hd))
lemma base_euler (hP : (16:ℕ).factorial ∣ P) (ψ : DirichletCharacter ℂ q) :
    Euler (base P ψ) 1 := by
  have ht : 2 ∣ P*q := dvd_mul_of_dvd_left
    ((Nat.dvd_factorial (by decide) (by decide : 2 ≤ 16)).trans hP) q
  refine ⟨le_rfl,?_,?_,?_,?_,?_,fun s hs => bounded_sum
    (fun n => (inflated P ψ).norm_le_one n) hs⟩
  · apply MulChar.map_nonunit
    rw [ZMod.isUnit_iff_coprime,Nat.coprime_zero_left]
    intro he
    rw [he] at ht
    exact absurd ht (by decide)
  · simp [base]
  · intro m n _
    simp [base]
  · intro p _ j
    rw [one_pow]
    exact (inflated P ψ).norm_le_one _
  intro p hp hl j hj
  norm_num at hl
  have hd : p ≤ 16 := hl.le
  have hv := dvd_mul_of_dvd_left ((Nat.dvd_factorial hp.pos hd).trans hP) q
  rw [base,Nat.cast_pow,map_pow,char_zero hp hv,zero_pow hj.ne']
lemma base_eq (ψ : DirichletCharacter ℂ q)
    [NeZero (P*q)] (hs : 1 < s.re) :
    regularizedL (inflated P ψ) s =
    factor (decide (ψ = 1)) s * LSeries (base P ψ) s := by
  have hh : inflated P ψ = 1 ↔ ψ = 1 :=
    DirichletCharacter.changeLevel_eq_one_iff _
  have hz : s ≠ 1 := fun hu => by simp [hu] at hs
  rw [show LSeries (base P ψ) s = DirichletCharacter.LFunction (inflated P ψ) s from
    ((inflated P ψ).LFunction_eq_LSeries hs).symm]
  by_cases he : ψ = 1
  · rw [regularizedL,ite_eq_left (hh.mpr he),hh.mpr he,
      DirichletCharacter.LFunctionTrivChar₁,Function.update_of_ne hz]
    simp [factor,he]
  rw [regularizedL,ite_eq_right (mt hh.mp he)]
  simp [factor,he]
lemma base_inverse (hP : 0 < P) (ψ : DirichletCharacter ℂ q) [NeZero (P*q)] (hd : d ≤ 1/4) :
    Covered (regularizedL (inflated P ψ))⁻¹ d (9034*(log P+1)) q := by
  intro s hs
  obtain ⟨ha,hb⟩ := inverse_covered (inflated P ψ) hd s hs
  refine ⟨ha,hb.trans (Real.exp_le_exp.mpr ?_)⟩
  have ht : log (((P*q:ℕ):ℝ)+1) ≤ log P + log (q+1) := by
    rw [← Real.log_mul (by positivity) (by positivity)]
    exact Real.log_le_log (by positivity) (by
      rw [Nat.cast_mul];linarith [show (1:ℝ) ≤ P by exact_mod_cast hP])
  have hu := le_mul_of_one_le_right (Real.log_natCast_nonneg P) (toll_base q s.im)
  unfold toll at hu ⊢
  linarith
lemma Euler.adjoint (h : Euler a A) (hP : 0 < P) (h₀ : (16:ℕ).factorial ∣ P)
    (hq : 0 < q) (ψ : DirichletCharacter ℂ q) (hS : Saving a c d (B*(q+1)))
    (hB : 0 ≤ B) (hd : d ≤ 1/4) (he : ψ ≠ 1 → c = 0) :
    Model (selected a - selected (base P ψ)) d
      (20*B/d+3+9034*(log P+1)+budget 1+budget A) q := by
  let _ : NeZero (P*q) := ⟨(mul_pos hP hq).ne'⟩
  exact h.denom (e:=decide (ψ=1)) (base_euler h₀ ψ) hS hB hd
    (fun ht => he (of_decide_eq_false ht)) (base_inverse hP ψ hd)
    (fun _ hs => base_eq ψ hs)
end GLPrime.Line.Series
end
end

-- Series.GoodForm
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
def Tame (k : ℕ) (a : ℕ → ℂ) :=
  ∀ p : ℕ, p.Prime → ∀ j : ℕ, wt k a (p^j) ≤ (j+1:ℝ)^2 ∧
    (p < 256 → 0 < j → a (p^j) = 0)
lemma depleted (f : Form N k χ a) :
    ∃ P : ℕ, 0 < P ∧ N ∣ P ∧ (16:ℕ).factorial ∣ P ∧ Tame k (DM.Exclude.remove P a) := by
  obtain ⟨D,hD⟩ := f.ramanujan
  let M := max D 256
  let P := N * ((16:ℕ).factorial*M.factorial)
  have hP : 0 < P := mul_pos f.level (mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
  have _ : NeZero P := ⟨hP.ne'⟩
  refine ⟨P,hP,dvd_mul_right _ _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,?_⟩
  intro p hp j
  by_cases hj : j = 0
  · rw [hj,pow_zero,(DM.Exclude.form f (q:=P)).one_wt]
    simp
  by_cases hu : p < M
  · have ht : p ∣ P := dvd_mul_of_dvd_right
      (dvd_mul_of_dvd_right (Nat.dvd_factorial hp.pos hu.le) _) _
    have hv : DM.Exclude.remove P a (p^j) = 0 := by
      rw [DM.Exclude.remove,DM.twist,Nat.cast_pow,map_pow,char_zero hp ht,
        zero_pow hj,mul_zero]
    refine ⟨?_,fun _ _ => hv⟩
    simp only [wt,normalized,hv,zero_div,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  have hh : D ≤ p ∧ 256 ≤ p := max_le_iff.mp (le_of_not_gt hu)
  rw [DM.Exclude.wt_remove]
  refine ⟨?_,fun h => (h.not_ge hh.2).elim⟩
  split
  · exact hD _ hh.1 hp _
  positivity
lemma abs_conv (f : Form N k χ a) (hb : ∀ n, ‖b n‖ ≤ 1+wt k a n) (hs : 1 < s.re) :
    LSeriesSummable b s := by
  obtain ⟨B,hB,hu⟩ := f.wave.mean
  apply LSeriesSummable_of_sum_norm_bigO _ zero_le_one hs
  refine Asymptotics.isBigO_iff.mpr ⟨1+B,?_⟩
  filter_upwards with n
  rw [Real.norm_of_nonneg (sum_nonneg (fun _ _ => norm_nonneg _)),Real.rpow_one,
    Real.norm_of_nonneg (Nat.cast_nonneg n),show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff]]
  refine (sum_le_sum (fun i _ => hb i)).trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ioc,Nat.sub_zero,add_mul,one_mul]
  exact add_le_add le_rfl (hu n)
def first (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  normalized k a n * ψ n
def ticket (ψ : DirichletCharacter ℂ q) (n : ℕ) : ℂ := if ψ = 1 then 1 else ψ n
def second (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  (wt k a n:ℂ) * ticket ψ n
lemma ticket_le (ψ : DirichletCharacter ℂ q) (n : ℕ) : ‖ticket ψ n‖ ≤ 1 := by
  rw [ticket];split
  · simp
  exact ψ.norm_le_one _
lemma second_le (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    ‖second k a ψ n‖ ≤ wt k a n := by
  rw [second,norm_mul,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
  exact mul_le_of_le_one_right (wt_nonneg _) (ticket_le ψ _)
lemma tame_pow (j : ℕ) : ((j:ℝ)+1)^2 ≤ (4:ℝ)^j := by
  rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,mul_comm,pow_mul]
  exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast
    (show j+1 ≤ 2^j from Nat.lt_two_pow_self)) _
lemma Tame.second_euler (h : Tame k a) (f : Form N k χ a) (ψ : DirichletCharacter ℂ q) :
    Euler (second k a ψ) 4 := by
  refine ⟨by norm_num,by simp [second,f.zero_wt],by simp [second,f.one_wt,ticket],
    ?_,?_,?_,fun s hs => abs_conv f (fun n =>
      (second_le _ _ ψ _).trans (le_add_of_nonneg_left zero_le_one)) hs⟩
  · intro m n hc
    by_cases he : ψ = 1
    · simp [second,ticket,he,f.mul_wt _ _ hc]
    simp only [second,ticket,ite_eq_right he,Nat.cast_mul,map_mul,
      f.mul_wt m n hc,Complex.ofReal_mul]
    ring
  · intro p hp j
    exact (second_le _ _ _ _).trans ((h _ hp j).1.trans (tame_pow _))
  intro p hp ht j hj
  norm_num at ht
  simp [second,wt,normalized,(h _ hp j).2 ht hj]
lemma Tame.first_euler (h : Tame k a) (f : Form N k χ a) (ψ : DirichletCharacter ℂ q) :
    Euler (first k a ψ) 4 := by
  refine ⟨by norm_num,by simp [first,normalized,f.zero],by simp [first,normalized,f.one],
    ?_,?_,?_,fun s hs => abs_conv f (fun n => ?_) hs⟩
  · intro m n hc
    rw [first,first,first,normalized,normalized,normalized,f.mul _ _ hc,Nat.cast_mul,
      Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),Complex.ofReal_mul,map_mul]
    ring
  · intro p hp j
    rw [first,norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans ?_
    refine (le_of_sq_le_sq (h _ hp j).1 (by positivity)).trans ?_
    exact le_trans (by nlinarith [Nat.cast_nonneg (α:=ℝ) j]) (tame_pow j)
  · intro p hp ht j hj
    norm_num at ht
    simp [first,normalized,(h _ hp j).2 ht hj]
  rw [first,norm_mul,wt]
  exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (by
    nlinarith [sq_nonneg (‖normalized k a n‖-1/2)])
end GLPrime.Line.Series
end
end

-- Series.Square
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
def constant (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) : ℝ :=
  if ψ = 1 then DM.mass k a else 0
lemma shift_eq (k : ℕ) (a : ℕ → ℂ) (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    count (second k a ψ) n - (constant k a ψ:ℂ)*n =
      ∑ i ∈ Ioc 0 n, (second k a ψ i - constant k a ψ) := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,Nat.card_Ioc,Nat.sub_zero,count,
    show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff],mul_comm]
lemma second_uniform (f : Form N k χ a) :
    ∃ L : ℝ, 0 < L ∧ ∀ {q : ℕ} (ψ : DirichletCharacter ℂ q),
      ‖(constant k a ψ:ℂ)‖ ≤ L ∧ ∀ n : ℕ,
        ‖count (second k a ψ) n - (constant k a ψ:ℂ)*n‖ ≤ L*n := by
  obtain ⟨B,hB,h⟩ := f.wave.mean
  have hp := DM.mass_pos f
  refine ⟨B+DM.mass k a,by positivity,?_⟩
  intro q ψ
  have hv : constant k a ψ ∈ Set.Icc 0 (DM.mass k a) := by
    rw [constant];split <;> simp [hp.le]
  refine ⟨by rw [Complex.norm_real,Real.norm_of_nonneg hv.1];linarith [hv.2],fun n => ?_⟩
  rw [shift_eq]
  exact DM.absolute_prefix h (second_le _ _ _) hv n
lemma second_range (f : Form N k χ a) (hn : ¬HolShift.HasCM a) :
    ∃ (B : ℝ) (e : ℕ), 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ n : ℕ, T^e ≤ n →
    ∀ q : ℕ, 0 < q → (q:ℝ) ≤ T → ∀ ψ : DirichletCharacter ℂ q,
      ‖count (second k a ψ) n - (constant k a ψ:ℂ)*n‖ ≤ B*n/T := by
  obtain ⟨B,e,hB,h⟩ := DM.effective_range f hn
  refine ⟨B,e,hB,?_⟩
  filter_upwards [h] with T hT n he q hq ht ψ
  let _ : NeZero q := ⟨hq.ne'⟩
  obtain ⟨h₁,h₂⟩ := hT _ he
  rw [shift_eq]
  by_cases hh : ψ = 1
  · simpa only [second,constant,ticket,ite_eq_left hh,mul_one,DM.plain] using h₁ n le_rfl
  have hs : star ψ ≠ 1 := fun h' => hh (by simpa using congrArg star h')
  have hu := h₂ q (star ψ) hs ht n le_rfl
  simpa [DM.twisted,DM.plain,MulChar.star_apply,Complex.star_def,
    second,ticket,constant,hh] using hu
lemma second_saving (f : Form N k χ a) (hn : ¬HolShift.HasCM a) :
    ∃ (d B : ℝ), 0 < d ∧ d ≤ 1/4 ∧ 0 < B ∧
      ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
        Saving (second k a ψ) (constant k a ψ) d (B*(q+1)) := by
  obtain ⟨L,hL,h⟩ := second_uniform f
  obtain ⟨A,e,hA,h₁⟩ := second_range f hn
  obtain ⟨R,hR⟩ := eventually_atTop.mp (h₁.and (eventually_ge_atTop 1))
  have hR' := (hR R le_rfl).2
  let d := 1/((e:ℝ)+4)
  have hd : 0 < d := by unfold d;positivity
  have hd' : d ≤ 1/4 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by simp)
  let B := A+L*R
  have hB : 0 < B := by unfold B;positivity
  refine ⟨d,B,hd,hd',hB,?_⟩
  intro q hq ψ
  have h₀ : B ≤ B*(q+1) := le_mul_of_one_le_right hB.le (by simp)
  have hr : L*R ≤ B := by unfold B;linarith
  have hl : L ≤ B := (le_mul_of_one_le_right hL.le hR').trans hr
  refine ⟨hd,by linarith,((h ψ).1.trans hl).trans h₀,?_⟩
  intro n hn'
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn'
  have hx' := zero_lt_one.trans_le hx
  let T := (n:ℝ)^d
  have ht : 0 < T := by unfold T;positivity
  rw [Real.rpow_sub hx',Real.rpow_one,← mul_div_assoc,le_div_iff₀ ht]
  by_cases hu : R ≤ T ∧ q ≤ T
  · have he : T^e ≤ n := by
      change ((n:ℝ)^d)^e ≤ n
      rw [← Real.rpow_mul_natCast hx'.le]
      exact Real.rpow_le_self_of_one_le hx (by unfold d;field_simp;linarith)
    have ha := (hR T hu.1).1 n he q hq hu.2 ψ
    exact ((le_div_iff₀ ht).mp ha).trans (mul_le_mul_of_nonneg_right
      (le_trans (by unfold B;nlinarith : A ≤ B) h₀) hx'.le)
  refine (mul_le_mul_of_nonneg_right ((h ψ).2 n) ht.le).trans ?_
  rw [mul_right_comm L]
  refine mul_le_mul_of_nonneg_right ?_ hx'.le
  by_cases hy : R ≤ T
  · exact (mul_le_mul hl (le_trans (le_of_not_ge (fun hv => hu ⟨hy,hv⟩))
      (le_add_of_nonneg_right one_pos.le)) ht.le hB.le)
  exact ((mul_le_mul_of_nonneg_left (le_of_not_ge hy) hL.le).trans hr).trans h₀
end GLPrime.Line.Series
end
end

-- Line.Trapezoid
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex Set MeasureTheory Goldbach
open scoped Interval
lemma right_tail {f : ℝ → ℂ} (hh : 0 < H) (hf : Integrable f)
    (hb : ∀ t : ℝ, H < t → ‖f t‖ ≤ M / t^2) :
    ‖∫ t in Ioi H, f t‖ ≤ M/H := by
  have he := integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hh
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on hf.norm.integrableOn (he.const_mul M) measurableSet_Ioi ?_).trans_eq ?_)
  · intro t ht
    rw [Real.rpow_neg (hh.trans ht).le,Real.rpow_two,← div_eq_mul_inv]
    exact hb t ht
  rw [integral_const_mul,integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ)< -1) hh,
    show (-2:ℝ)+1= -1 by norm_num,Real.rpow_neg hh.le,Real.rpow_one]
  ring
lemma truncated {f : ℝ → ℂ} (hh : 0 < H) (hf : Integrable f)
    (hb : ∀ t : ℝ, H < |t| → ‖f t‖ ≤ M / t^2) :
    ‖∫ t, f t‖ ≤ ‖∫ t in -H..H, f t‖ + 2*(M/H) := by
  have h₁ := right_tail hh hf (M:=M) (fun t ht => hb t (ht.trans_le (le_abs_self _)))
  have h₂ : ‖∫ t in Iic (-H), f t‖ ≤ M/H := by
    rw [← integral_comp_neg_Ioi]
    apply right_tail hh hf.comp_neg
    intro t ht
    simpa only [neg_sq] using hb (-t) (by rw [abs_neg];exact ht.trans_le (le_abs_self _))
  have h₃ := integral_add_compl (measurableSet_Iic (a:=-H)) hf
  rw [compl_Iic,← intervalIntegral.integral_interval_add_Ioi (b:=H)
    hf.integrableOn hf.integrableOn] at h₃
  rw [← h₃]
  exact (norm_add_le _ _).trans ((add_le_add h₂ ((norm_add_le _ _).trans
    (add_le_add le_rfl h₁))).trans_eq (by ring))
lemma vertical_eq (hx : x ≤ y) (hh : 0 ≤ H)
    (ha : ∀ s : ℂ, x ≤ s.re → s.re ≤ y → |s.im| ≤ H → AnalyticAt ℂ F s) :
    (∫ t in -H..H, F (point y t)) = (∫ t in -H..H, F (point x t)) +
      I * ((∫ t in x..y, F (point t (-H))) - ∫ t in x..y, F (point t H)) := by
  have hd : -H ≤ H := by linarith
  have he : rectBoundaryIntegral F x y (-H) H = 2 * (Real.pi:ℂ) * I * 0 := by
    simpa only [sum_empty] using
      rectBoundaryIntegral_eq_sum_residues hx hd F F ∅ (fun _ => 0) (by simp)
        (fun z hz => (ha _ hz.1.1 hz.1.2 (abs_le.mpr hz.2)).continuousAt.continuousWithinAt)
        (fun z hz => (ha _ hz.1.1.1.le hz.1.1.2.le
          (abs_le.mpr ⟨hz.1.2.1.le,hz.1.2.2.le⟩)).differentiableAt)
        (by intro z _;simp)
  simpa only [point_eq,mul_zero,add_zero,Complex.ofReal_neg] using
    right_vertical_integral_of_rect he
lemma contour (hx : x ≤ y) (hw : y-x ≤ 1) (hh : 0 < H) (hb : 0 ≤ B)
    (ha : ∀ s : ℂ, x ≤ s.re → s.re ≤ y → |s.im| ≤ H → AnalyticAt ℂ F s)
    (hl : ∀ s : ℂ, s.re = x → |s.im| ≤ H → ‖F s‖ ≤ A)
    (he : ∀ s : ℂ, x ≤ s.re → s.re ≤ y → |s.im| = H → ‖F s‖ ≤ B) :
    ‖∫ t in -H..H, F (point y t)‖ ≤ 2*H*A + 2*B := by
  have h₁ : ‖∫ t in -H..H, F (point x t)‖ ≤ 2*H*A := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (f:=fun t => F (point x t)) (C:=A) ?_).trans_eq ?_
    · intro t ht
      rw [uIoc_of_le (by linarith : -H ≤ H)] at ht
      exact hl _ rfl (abs_le.mpr ⟨ht.1.le,ht.2⟩)
    · rw [abs_of_nonneg (by linarith : 0 ≤ H- -H)]
      ring
  have h₂ (t : ℝ) (ht : |t| = H) : ‖∫ u in x..y, F (point u t)‖ ≤ B := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C:=B)
      (f:=fun u => F (point u t)) ?_).trans (mul_le_of_le_one_right hb ?_)
    · intro u hu
      rw [uIoc_of_le hx] at hu
      exact he _ hu.1.le hu.2 ht
    rwa [abs_of_nonneg (sub_nonneg.mpr hx)]
  rw [vertical_eq hx hh.le ha]
  refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
  rw [norm_mul,norm_I,one_mul,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h₂ _ (by simp [hh.le])) (h₂ _ (abs_of_pos hh)))
end GLPrime.Line
end
end

-- Line.Integral
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open Complex MeasureTheory GoldbachSmoothing
lemma tail_kernel (hx : 0 < x) (hh : 0 < h) (hX : x+h ≤ X)
    (hs : 0 < σ) (ht : 0 < |t|) :
    ‖kernel x h (point σ t)‖ ≤ (2*X^(σ+1)/h)/t^2 := by
  have h1 : 0 < σ+1 := by linarith
  have hn : |t| ≤ ‖point σ t‖ := abs_im_le_norm _
  have hn' : |t| ≤ ‖point σ t+1‖ := by simpa [point] using abs_im_le_norm (point σ t+1)
  refine (norm_kernel_le_tail hx hh).trans ?_
  have hX₀ := lt_of_lt_of_le (by positivity : 0 < x+h) hX
  have hden : h * |t| * |t| ≤ h*‖point σ t‖*‖point σ t+1‖ :=
    mul_le_mul (mul_le_mul_of_nonneg_left hn hh.le) hn' ht.le (by positivity)
  refine (div_le_div_of_nonneg_right (add_le_add
    (Real.rpow_le_rpow (by positivity) hX h1.le)
    (Real.rpow_le_rpow hx.le (by linarith : x ≤ X) h1.le)) (by positivity)).trans ?_
  rw [← two_mul]
  refine (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*X^(σ+1)) (by positivity) hden).trans_eq ?_
  rw [mul_assoc h,← sq,sq_abs]
  ring
def expense (X h σ δ H M : ℝ) :=
  2*H*(M*(X^(1-δ)/(1/2:ℝ))) + 2*(M*(X^σ/H)) + 2*(M*(2*X^(σ+1)/h)/H)
lemma integral_bound (hx : 0 < x) (hh : 0 < h) (hX : x+h ≤ X) (hx' : 1 ≤ X)
    (hσ : 1 < σ) (hσ' : σ ≤ 1+δ) (hH : 0 < H) (hM : 0 ≤ M)
    (hr : Region F H δ B) (hB : 326000*B/δ ≤ M)
    (hb : ∀ t : ℝ, ‖logDeriv F (point σ t)‖ ≤ M)
    (hi : Integrable fun t : ℝ => -logDeriv F (point σ t) * kernel x h (point σ t)) :
    ‖∫ t : ℝ, -logDeriv F (point σ t) * kernel x h (point σ t)‖ ≤ expense X h σ δ H M := by
  have hX₀ := zero_lt_one.trans_le hx'
  have hl : 1/2 ≤ 1-δ := by linarith [hr.small]
  let g : ℂ → ℂ := fun s => -logDeriv F s * kernel x h s
  have hu (t : ℝ) (ht : H < |t|) : ‖g (point σ t)‖ ≤ M*(2*X^(σ+1)/h)/t^2 := by
    rw [show g (point σ t) = -logDeriv F (point σ t) * kernel x h (point σ t) from rfl,
      norm_mul,norm_neg,mul_div_assoc]
    exact mul_le_mul (hb _) (tail_kernel hx hh hX (by linarith) (hH.trans ht))
      (norm_nonneg _) hM
  refine (truncated hH hi hu).trans (add_le_add ?_ le_rfl)
  apply contour (F:=g) (x:=1-δ) (by linarith [hr.pos]) (by linarith [hr.small]) hH
    (show 0 ≤ M*(X^σ/H) by positivity)
  · intro s hs hs' ht
    exact (hr.est hs (hs'.trans hσ') ht).1.mul
      (kernel_analytic hx hh _ (by change 0 < s.re;linarith))
  · intro s hs ht
    have ha := (hr.est hs.ge (by linarith [hr.pos]) ht).2.trans hB
    have hz : 0 < s.re := by linarith
    unfold g
    rw [norm_mul,norm_neg]
    refine mul_le_mul ha ((norm_kernel_le hx hh hz).trans ?_) (norm_nonneg _) hM
    refine (div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hX hz.le)
      (norm_nonneg s)).trans ?_
    rw [hs]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (le_trans (by linarith : 1/2 ≤ s.re) (re_le_norm s))
  · intro s hs hs' ht
    have ha := (hr.est hs (hs'.trans hσ') ht.le).2.trans hB
    have hz : 0 < s.re := by linarith
    unfold g
    rw [norm_mul,norm_neg]
    refine mul_le_mul ha ((norm_kernel_le hx hh hz).trans ?_) (norm_nonneg _) hM
    refine (div_le_div_of_nonneg_right ((Real.rpow_le_rpow (by positivity) hX hz.le).trans
      (Real.rpow_le_rpow_of_exponent_le hx' hs')) (norm_nonneg s)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hH (ht.ge.trans (abs_im_le_norm s))
end GLPrime.Line
end
end

-- Line.Sharp
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open MeasureTheory GoldbachSmoothing ArithmeticFunction
open scoped ArithmeticFunction
lemma scalar_bound (hA : 0 ≤ A) (ha : ∀ n : ℕ, ‖a n‖ ≤ A) (hX : 1 ≤ X) (hn : (n:ℝ) ≤ X) :
    ‖scalar a n‖ ≤ A*log X := by
  by_cases he : n = 0
  · simpa only [he,scalar,ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,norm_zero] using
      (mul_nonneg hA (Real.log_nonneg hX))
  have hu := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he)) hn
  rw [scalar,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg vonMangoldt_nonneg,
    mul_comm]
  exact mul_le_mul (ha _) (vonMangoldt_le_log.trans hu) vonMangoldt_nonneg hA
lemma sharp (hh : 0 < h) (hX : (n:ℝ)+h ≤ X) (hx : 1 ≤ X)
    (hσ : 1 < σ) (hσ' : σ ≤ 1+δ) (hH : 0 < H) (hM : 0 ≤ M)
    (ha : ∀ n : ℕ, ‖a n‖ ≤ A) (hg : Good a H δ B) (hB : 326000*B/δ ≤ M)
    (hw : (∑' n, weight σ n) * A ≤ M) :
    ‖∑ i ∈ range (n+1), scalar a i‖ ≤ expense X h σ δ H M + h*(A*log X) := by
  have hA := (norm_nonneg _).trans (ha 0)
  have hl := Real.log_nonneg hx
  have hx₀ := zero_lt_one.trans_le hx
  by_cases hn : n = 0
  · simp only [hn,zero_add,sum_range_one,scalar,ArithmeticFunction.map_zero,Complex.ofReal_zero,zero_mul,norm_zero]
    unfold expense
    positivity
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  obtain ⟨F,hf,hr⟩ := hg.witness
  have hσ₂ : σ ≤ 5/4 := by linarith [hr.small]
  have hσ₀ := zero_lt_one.trans hσ
  have he : (fun t : ℝ => LSeries (scalar a) ((σ:ℂ)+t*Complex.I) *
      kernel n h ((σ:ℂ)+t*Complex.I)) = fun t : ℝ =>
        -logDeriv F (point σ t) * kernel n h (point σ t) := by
    funext t
    rw [← point_eq,hf _ hσ hσ₂]
  have hAbs : Summable fun n => ‖LSeries.term (scalar a) (σ:ℂ) n‖ := by
    simpa only [point_eq,Complex.ofReal_zero,zero_mul,add_zero] using terms_summable hσ ha 0
  have hi := integrable_LSeries_mul_kernel _ hn' hh hσ₀ hAbs
  rw [he] at hi
  have hv (t : ℝ) : ‖logDeriv F (point σ t)‖ ≤ M := by
    rw [← norm_neg,hf _ hσ hσ₂]
    exact (series_le hσ ha t).trans hw
  have hu := integral_bound hn' hh hX hx hσ hσ' hH hM hr hB hv hi
  have he₀ : scalar a 0 = 0 := by simp [scalar]
  have hs := cutoff_tsum_eq_vertical (scalar a) he₀ hn' hh hσ₀ hAbs
  rw [he] at hs
  have h₁ := norm_cutoff_sub_sharp (scalar a) n hh (mul_nonneg hA hl)
    fun _ H => scalar_bound hA ha hx (H.trans hX)
  refine le_trans (norm_le_norm_sub_add (∑ i ∈ range (n+1), scalar a i)
    (∑' i, scalar a i * cutoff n h i)) ?_
  rw [norm_sub_rev,add_comm]
  refine add_le_add ?_ h₁
  rw [hs,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 1/(2*π))]
  exact le_trans (mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_one (by positivity : 0 < 2*π)).mpr (by linarith [Real.pi_gt_three]))) hu
end GLPrime.Line
end
end

-- AngleLaw.Rect
section
noncomputable section
open Finset Filter OGP.Model HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {S P : Finset ℕ} {Z X : ℝ} {d n p j M : ℕ} {h : ℤ} {z : ℂ}
def smallPrimes (X : ℝ) := primes (cap X)
def powerSum (P : Finset ℕ) (n : ℕ) := ∑ p ∈ P, n.factorization p
def diff (z : ℂ) : ℕ → ℂ
  | 0 => 1
  | j+1 => (z-1)*z^j
def weight (P : Finset ℕ) (z : ℂ) (d : ℕ) := profile P (fun _ => diff z) d
def sumOn (S : Finset ℕ) (h : ℤ) (w : ℕ → ℂ) (d : ℕ) :=
  ∑ p ∈ S.filter (fun p => d ∣ hop h p), w p
lemma primes_small (X : ℝ) : PrimeSet (smallPrimes X) := primeSet_primes _
lemma cap_pos (X : ℝ) : 0 < cap X := Real.exp_pos _
lemma prime_bound (hp : p ∈ smallPrimes X) : (p:ℝ) ≤ cap X :=
  ((mem_primes (cap_pos X).le).mp hp).2
lemma power_eq (X : ℝ) (n : ℕ) : truncated X n = powerSum (smallPrimes X) n := by
  have hs : n.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ cap X) ⊆ smallPrimes X := by
    intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    exact (mem_primes (cap_pos X).le).mpr ⟨(Nat.mem_primeFactors.mp ha).1,hb⟩
  unfold truncated powerSum
  apply sum_subset hs
  intro p hp hm
  by_contra hn
  exact hm (mem_filter.mpr ⟨by rwa [← Nat.support_factorization,Finsupp.mem_support_iff],prime_bound hp⟩)
lemma smooth_size (h : smooth (smallPrimes X) d) :
    (d:ℝ) ≤ cap X ^ powerSum (smallPrimes X) d := by
  have he : ∏ p ∈ smallPrimes X, (p:ℝ)^(d.factorization p) = d := by
    exact_mod_cast small_eq h
  rw [← he,powerSum,← prod_pow_eq_pow_sum]
  exact prod_le_prod₀ (fun _ _ => by positivity)
    fun _ hp => pow_le_pow_left₀ (by positivity) (prime_bound hp) _
lemma telescope (z : ℂ) (m : ℕ) : (∑ j ∈ range (m+1), diff z j) = z^m := by
  induction m with
  | zero => simp [diff]
  | succ m ih =>
    rw [sum_range_succ,ih,diff,pow_succ]
    ring
lemma divisor_box (hs : PrimeSet P) (hn : 0 < n) (hm : n ≤ M) :
    (rectangle P M).filter (· ∣ n) = OGP.Model.divisors P n := by
  ext d
  rw [mem_filter,OGP.Model.divisors_eq hs hn,rectangle,mem_numbers hs,mem_numbers hs]
  simp only [mem_range,Nat.lt_succ_iff]
  constructor
  · exact fun h => ⟨h.1.1,(h.1.1.le hn).mp h.2⟩
  rintro ⟨hd,he⟩
  exact ⟨⟨hd,fun p hp => lt_of_le_of_lt (he p hp) ((Nat.factorization_lt p hn.ne').trans_le hm)⟩,
    (hd.le hn).mpr he⟩
lemma at_number (z : ℂ) (X : ℝ) (hn : 0 < n) (hm : n ≤ M) :
    z^truncated X n =
      ∑ d ∈ rectangle (smallPrimes X) M, if d ∣ n then weight (smallPrimes X) z d else 0 := by
  rw [power_eq,powerSum,← prod_pow_eq_pow_sum,← sum_filter,
    divisor_box (primes_small X) hn hm,OGP.Model.divisors_eq (primes_small X) hn]
  unfold weight
  rw [euler (primes_small X)]
  simp only [telescope]
lemma expansion (X : ℝ) (h : ℤ) (z : ℂ) (w : ℕ → ℂ) (hs : S ⊆ link h M) :
    cf S w (translated h (truncated X)) z =
    ∑ d ∈ rectangle (smallPrimes X) M, weight (smallPrimes X) z d * sumOn S h w d := by
  simp only [cf,translated,sumOn,sum_filter,mul_sum]
  rw [sum_comm (s:=rectangle _ _)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hn,hm⟩ := (link_mem.mp (hs hp)).2
  rw [at_number z X hn hm,mul_sum]
  refine sum_congr rfl fun d _ => ?_
  split <;> simp [mul_comm]
lemma valid_link (hx : 1 ≤ X) (hh : (h.natAbs:ℝ) ≤ X) (N : ℕ) :
    valid N X h ⊆ link h (extent X) := by
  intro p hp
  obtain ⟨hp,_,ha,hb⟩ := (mem_valid (zero_le_one.trans hx)).mp hp
  have hc : hop h p ≤ p+h.natAbs := by unfold hop;omega
  rw [link_mem]
  refine ⟨⟨hp.pos,Nat.cast_le.mp (ha.trans (ext_bounds hx).1)⟩,by unfold hop;omega,?_⟩
  refine hc.trans (Nat.le_floor ?_)
  push_cast
  linarith
lemma mass_bound {Y : ℝ} {w : ℕ → ℂ} (hs : S ⊆ link h M) (hd : 0 < d)
    (hy : 0 ≤ Y) (hw : ∀ p ∈ S, ‖w p‖ ≤ Y) :
    ‖sumOn S h w d‖ ≤ M*(1/(d:ℝ))*Y := by
  let T := (Icc 1 M).filter fun n => d ∣ n
  have ht : S.filter (fun p => d ∣ hop h p) ⊆ (link h M).filter fun p => hop h p ∈ T := by
    intro p hp
    obtain ⟨hp,hf⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hs hp,mem_filter.mpr ⟨link_right (hs hp),hf⟩⟩
  have hu := (card_le_card ht).trans (link_count h M T)
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ Y
    (fun _ hp => hw _ (mem_filter.mp hp).1)).trans ?_)
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hu).trans (multiples_card hd M)) hy
end GLPrime.Law.Trunc
end
end

-- AngleLaw.Density
section
noncomputable section
open Finset Filter OGP.Model HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {S P : Finset ℕ} {X : ℝ} {d e n p j M : ℕ} {h : ℤ} {z : ℂ}
def rho (h : ℤ) (d : ℕ) : ℝ := if d.Coprime h.natAbs then (d.totient:ℝ)⁻¹ else 0
lemma residue_lt (hd : 0 < d) (h : ℤ) : residue d h < d := by
  have hl := Int.emod_lt_of_pos (-h) (by omega : (0:ℤ)<d)
  unfold residue
  omega
lemma res_dvd (hd : 0 < d) (he : e ∣ d) (h : ℤ) : e ∣ residue d h ↔ e ∣ h.natAbs := by
  rw [← Int.natCast_dvd_natCast,← cast_dvd_shift]
  exact ((residue_ok hd h).of_dvd (Int.natCast_dvd_natCast.mpr he)).dvd_iff.trans dvd_neg
lemma res_coprime (hd : 0 < d) (h : ℤ) : (residue d h).Coprime d ↔ d.Coprime h.natAbs := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.coprime_iff_gcd_eq_one,← Nat.dvd_one,← Nat.dvd_one]
  constructor
  · intro hu
    have hv := (res_dvd hd (Nat.gcd_dvd_left d h.natAbs) h).mpr (Nat.gcd_dvd_right _ _)
    exact (Nat.dvd_gcd hv (Nat.gcd_dvd_left _ _)).trans hu
  intro hu
  have hv := (res_dvd hd (Nat.gcd_dvd_right (residue d h) d) h).mp (Nat.gcd_dvd_left _ _)
  exact (Nat.dvd_gcd (Nat.gcd_dvd_right _ _) hv).trans hu
lemma rho_eq (hd : 0 < d) (h : ℤ) : AP.density d (residue d h) = rho h d := by
  simp only [AP.density,rho,res_coprime hd]
lemma rho_nn (h : ℤ) (d : ℕ) : 0 ≤ rho h d := by unfold rho;positivity
lemma rho_le (h : ℤ) (d : ℕ) : rho h d ≤ (d.totient:ℝ)⁻¹ := by
  unfold rho
  split <;> first | exact le_rfl | positivity
lemma one_rho (h : ℤ) : rho h 1 = 1 := by simp [rho]
lemma rho_mul (h : ℤ) (hd : d.Coprime e) : rho h (d*e) = rho h d * rho h e := by
  unfold rho
  rw [Nat.totient_mul hd,Nat.cast_mul,mul_inv]
  by_cases a : d.Coprime h.natAbs
  · by_cases b : e.Coprime h.natAbs
    · rw [ite_eq_left (Nat.coprime_mul_iff_left.mpr ⟨a,b⟩),ite_eq_left a,ite_eq_left b]
    · rw [ite_eq_right (mt (fun hc => (Nat.coprime_mul_iff_left.mp hc).2) b),ite_eq_right b,mul_zero]
  rw [ite_eq_right (mt (fun hc => (Nat.coprime_mul_iff_left.mp hc).1) a),ite_eq_right a,zero_mul]
lemma line_eq (hs : S ⊆ link h M) (hd : 0 < d) (w : ℕ → ℂ) :
    sumOn S h w d = ∑ p ∈ AP.line S d (residue d h), w p := by
  refine sum_congr (filter_congr fun p hp => ?_) fun _ _ => rfl
  rw [residue_hop hd (hs hp),Nat.ModEq,Nat.mod_eq_of_lt (residue_lt hd _)]
lemma multiplicative_profile {R : Type*} [CommMonoid R] (b : ℕ → R)
    (h₁ : b 1 = 1)
    (h₂ : ∀ a c : ℕ, a.Coprime c → b (a*c) = b a * b c)
    (hs : PrimeSet P) (hd : smooth P d) :
    b d = profile P (fun p j => b (p^j)) d := by
  have he (n : ℕ) : b (small P n) = profile P (fun p j => b (p^j)) n := by
    clear hd
    induction P using Finset.induction_on with
    | empty => simp [small,profile,h₁]
    | @insert p P hp ih =>
      have ht := hs.sub (subset_insert _ _)
      have hc := small_coprime_out ht (hs _ (mem_insert_self _ _)) hp n
      rw [profile,prod_insert hp,← show b (small P n) =
        ∏ q ∈ P, b (q^(n.factorization q)) from ih ht,small,small,prod_insert hp]
      exact h₂ _ _ (hc.pow_left _)
  simpa only [small_eq hd] using he d
lemma totient_profile (hs : PrimeSet P) (hd : smooth P d) :
    d.totient = profile P (fun p j => (p^j).totient) d :=
  multiplicative_profile Nat.totient Nat.totient_one (fun _ _ he => Nat.totient_mul he) hs hd
lemma rho_profile (hs : PrimeSet P) (hd : smooth P d) (h : ℤ) :
    rho h d = profile P (fun p j => rho h (p^j)) d :=
  multiplicative_profile _ (one_rho h) (fun _ _ he => rho_mul h he) hs hd
def factor (h : ℤ) (z : ℂ) (M p : ℕ) : ℂ :=
  ∑ j ∈ range M, diff z j * rho h (p^j)
def eulerModel (h : ℤ) (z : ℂ) (P : Finset ℕ) (M : ℕ) :=
  ∏ p ∈ P, factor h z M p
lemma model_sum (h : ℤ) (z : ℂ) (hs : PrimeSet P) (M : ℕ) :
    (∑ d ∈ rectangle P M, weight P z d * rho h d) = eulerModel h z P M := by
  refine Eq.trans ?_ (euler hs (fun p j => diff z j * (rho h (p^j):ℂ))
    (fun _ => range M))
  refine sum_congr rfl fun d hd => ?_
  have hv := rho_profile hs (rect_smooth hs hd) h
  rw [weight,hv,profile,profile,profile,prod_mul_distrib,Complex.ofReal_prod]
end GLPrime.Law.Trunc
end
end

-- AngleLaw.Tilt
section
noncomputable section
open Finset Filter OGP.Model
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {P S : Finset ℕ} {p j M n : ℕ} {z : ℂ}
def tilt : ℝ := 4/3
def costAt (z : ℂ) (p j : ℕ) :=
  ‖diff z j‖ * tilt^j / (p^j).totient
def charge (P : Finset ℕ) (z : ℂ) (n : ℕ) :=
  ‖weight P z n‖ * tilt^(powerSum P n) / n.totient
lemma tilt_big : 1 < tilt := by norm_num [tilt]
lemma tilt_pos : 0 < tilt := zero_lt_one.trans tilt_big
lemma geometric {g : ℕ → ℝ} (hg : 0 ≤ g 0)
    (hs : ∀ i, g (i+1) ≤ (2/3)*g i) (m : ℕ) :
    (∑ i ∈ range m, g i) ≤ 3*g 0 := by
  induction m with
  | zero => rw [sum_range_zero];positivity
  | succ m hi =>
    rw [sum_range_succ']
    have hh := sum_le_sum (s:=range m) fun i _ => hs i
    rw [← mul_sum] at hh
    linarith
lemma diff_norm (hz : ‖z‖ = 1) (i : ℕ) : ‖diff z (i+1)‖ = ‖z-1‖ := by
  rw [diff,norm_mul,norm_pow,hz,one_pow,mul_one]
lemma unit_bound (hz : ‖z‖ = 1) : ‖z-1‖ ≤ 2 := by
  exact (norm_sub_le _ _).trans_eq (by rw [hz,norm_one,one_add_one_eq_two])
lemma cost_nn (z : ℂ) (p j : ℕ) : 0 ≤ costAt z p j := by
  have := tilt_pos
  unfold costAt
  positivity
lemma p_large (hp : p.Prime) : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
lemma phi_power (hp : p.Prime) (n : ℕ) :
    ((p^(n+1)).totient:ℝ) = (p:ℝ)^n * (p-1:ℝ) := by
  rw [Nat.totient_prime_pow_succ hp,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hp.one_le,Nat.cast_one]
lemma cost_step (hp : p.Prime) (hz : ‖z‖ = 1) (i : ℕ) :
    costAt z p (i+1+1) ≤ 2/3 * costAt z p (i+1) := by
  have hv := p_large hp
  have ht : 0 < (p:ℝ) := by linarith
  have hc : tilt/(p:ℝ) ≤ 2/3 := by rw [tilt,div_le_iff₀ ht]; linarith
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc (cost_nn z p (i+1)))
  rw [costAt,costAt,diff_norm hz,diff_norm hz,phi_power hp,phi_power hp,pow_succ tilt (i+1),
    pow_succ (p:ℝ) i]
  simp only [div_eq_mul_inv,mul_inv]
  ring
lemma one_cost (hp : p.Prime) (hz : ‖z‖ = 1) :
    3*costAt z p 1 ≤ 16/p := by
  have hv := p_large hp
  have ht : 0 < (p:ℝ) := by linarith
  have hw : 0 < (p:ℝ)-1 := by linarith
  change 3*costAt z p (0+1) ≤ _
  rw [costAt,diff_norm hz,phi_power hp,pow_zero,one_mul,tilt,pow_one]
  field_simp
  nlinarith only [hv,mul_le_mul_of_nonneg_right (unit_bound hz) ht.le]
lemma finite_cost (hp : p.Prime) (hz : ‖z‖ = 1) (M : ℕ) :
    ∑ j ∈ range M, costAt z p j ≤ exp (16/(p:ℝ)) := by
  cases M with
  | zero => simp [Real.exp_nonneg]
  | succ M =>
    rw [sum_range_succ',show costAt z p 0 = 1 by simp [costAt,diff]]
    have h := geometric (g:=fun j => costAt z p (j+1)) (cost_nn _ _ _) (cost_step hp hz) M
    exact (add_le_add (h.trans (one_cost hp hz)) le_rfl).trans (Real.add_one_le_exp _)
lemma charge_profile (hs : PrimeSet P) (hd : smooth P n) (z : ℂ) :
    charge P z n = profile P (costAt z) n := by
  rw [charge,weight,profile,norm_prod,powerSum,← prod_pow_eq_pow_sum,totient_profile hs hd,
    profile,Nat.cast_prod,profile]
  simp only [costAt,prod_div_distrib,prod_mul_distrib]
theorem rankin (hs : PrimeSet P) (ht : ∀ n ∈ S, smooth P n) (hz : ‖z‖ = 1) :
    (∑ n ∈ S, charge P z n) ≤ exp (16 * unionMass plain P) := by
  have e := euler_bound (A:=costAt z) (W:=fun p => exp (16/p)) hs ht
    (fun p _ j => cost_nn _ _ _) (fun p hp M => finite_cost (hs _ hp) hz M)
  refine le_trans (le_of_eq (sum_congr rfl fun n hn => charge_profile hs (ht n hn) z))
    (e.trans_eq ?_)
  rw [unionMass,mul_sum,Real.exp_sum]
  simp [plain,div_eq_mul_inv]
end GLPrime.Law.Trunc
end
end

-- AngleLaw.Levels
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {X L : ℝ} {p d : ℕ}
def limitQ (X : ℝ) := exp (log X^(1/3:ℝ))
lemma q_pos (X : ℝ) : 0 < limitQ X := Real.exp_pos _
lemma cap_top : Tendsto cap atTop atTop :=
  Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop
    (by norm_num : (0:ℝ)<1/4)).comp Real.tendsto_log_atTop)
lemma cap_center (hl : 0 < log X) : center (cap X) = center X / 4 := by
  rw [center,cap,Real.log_exp,Real.log_rpow hl,center]
  ring
lemma harmonic_cap :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ X : ℝ in atTop,
      |unionMass plain (smallPrimes X) - center X / 4| ≤ C := by
  obtain ⟨C,hC,h⟩ := plain_mertens
  refine ⟨C,hC,?_⟩
  filter_upwards [cap_top.eventually h,Real.tendsto_log_atTop.eventually_gt_atTop 0]
    with X hu hl
  rw [cap_center hl] at hu
  exact hu
lemma cap_rank :
    ∀ᶠ X : ℝ in atTop, ∀ z : ℂ, ‖z‖ = 1 → ∀ M : ℕ,
    (∑ d ∈ rectangle (smallPrimes X) M, charge (smallPrimes X) z d) ≤ log X ^ (16:ℕ) := by
  obtain ⟨C,_,h⟩ := harmonic_cap
  filter_upwards [h,OGP.Gain.Pairs.center_top.eventually_ge_atTop (2*C),
    Real.tendsto_log_atTop.eventually_gt_atTop 0] with X hx hc hl z hz M
  refine (rankin (primes_small X) (fun _ hd => rect_smooth (primes_small X) hd) hz).trans ?_
  have hv : unionMass plain (smallPrimes X) ≤ center X := by linarith [(abs_le.mp hx).2]
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ)≤16))).trans_eq ?_
  rw [center,show (16:ℝ)=↑(16:ℕ) by norm_num,Real.exp_nat_mul,Real.exp_log hl]
lemma q_high : ∀ᶠ X : ℝ in atTop, log X ^ (32:ℕ) ≤ limitQ X := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    OGP.Gain.Pairs.center_top.eventually_ge_atTop 32,
    Real.tendsto_log_atTop.eventually (log_power_small (by norm_num : (0:ℝ)<1/3) 2)]
    with X hl hy hk
  rw [limitQ,← Real.rpow_natCast,Real.rpow_def_of_pos hl]
  apply Real.exp_le_exp.mpr
  change center X ^ (2:ℕ) ≤ _ at hk
  change center X * _ ≤ _
  push_cast
  nlinarith
lemma q_low : ∀ᶠ X : ℝ in atTop, limitQ X ^ (6:ℕ) ≤ X^(1/4:ℝ) := by
  filter_upwards [eventually_gt_atTop (0:ℝ),Real.tendsto_log_atTop.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop 24]
    with X hx hl hh
  change 24 ≤ log X ^ (2/3:ℝ) at hh
  rw [limitQ,← Real.exp_nat_mul,Real.rpow_def_of_pos hx]
  apply Real.exp_le_exp.mpr
  have he := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hl.le (1/3:ℝ))
  rw [← Real.rpow_add hl,show (2:ℝ)/3+1/3=1 by norm_num,Real.rpow_one] at he
  push_cast
  linarith
lemma length_q :
    ∀ᶠ X : ℝ in atTop, ∀ d, smooth (smallPrimes X) d → limitQ X < d →
      (center X)^2 < (powerSum (smallPrimes X) d:ℝ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    Real.tendsto_log_atTop.eventually (log_power_small (by norm_num : (0:ℝ)<1/12) 2)]
    with X hl hu d hd hr
  have hv := hr.trans_le (smooth_size hd)
  rw [limitQ,cap,← Real.exp_nat_mul,Real.exp_lt_exp] at hv
  by_contra! hn
  refine hv.not_ge ((mul_le_mul_of_nonneg_right (hn.trans hu)
    (Real.rpow_nonneg hl.le (1/4:ℝ))).trans_eq ?_)
  rw [← Real.rpow_add hl,show (1:ℝ)/12+1/4=1/3 by norm_num]
lemma long_charge :
    ∀ᶠ X : ℝ in atTop, ∀ d, smooth (smallPrimes X) d → limitQ X < d →
      log X ^ (25:ℕ) ≤ tilt ^ (powerSum (smallPrimes X) d) := by
  have ht := Real.log_pos tilt_big
  filter_upwards [length_q,Real.tendsto_log_atTop.eventually_gt_atTop 0,
    OGP.Gain.Pairs.center_top.eventually_ge_atTop (25/log tilt)]
    with X hs hl hy d hd hh
  have hv := hs d hd hh
  have hc := (by positivity : 0 < 25/log tilt).trans_le hy
  rw [div_le_iff₀ ht] at hy
  rw [← Real.log_le_log_iff (pow_pos hl _) (pow_pos tilt_pos _),Real.log_pow,Real.log_pow]
  change (↑(25:ℕ):ℝ) * center X ≤ _
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hy hc.le,mul_le_mul_of_nonneg_right hv.le ht.le]
structure Ready (X : ℝ) : Prop where
  base : Circle.Large X
  y : 2 ≤ center X
  yL : center X ^ (2:ℕ) ≤ log X
  upper : limitQ X ^ (6:ℕ) ≤ X^(1/4:ℝ)
  lower : log X ^ (32:ℕ) ≤ limitQ X
  long : ∀ d, smooth (smallPrimes X) d → limitQ X < d →
      log X ^ (25:ℕ) ≤ tilt ^ (powerSum (smallPrimes X) d)
  total : ∀ z : ℂ, ‖z‖ = 1 → ∀ M : ℕ,
    (∑ d ∈ rectangle (smallPrimes X) M, charge (smallPrimes X) z d) ≤ log X ^ (16:ℕ)
lemma ready : ∀ᶠ X : ℝ in atTop, Ready X := by
  filter_upwards [Circle.large,OGP.Gain.Pairs.center_top.eventually_ge_atTop 2,
    below_log_inner,q_low,q_high,long_charge,cap_rank] with X hx hy he ha hb hc hd
  exact ⟨hx,hy,he,ha,hb,hc,hd⟩
  where
  below_log_inner : ∀ᶠ X : ℝ in atTop, center X ^ (2:ℕ) ≤ log X := by
    filter_upwards [Real.tendsto_log_atTop.eventually (log_power_small one_pos 2)] with X h
    rw [Real.rpow_one] at h
    exact h
lemma Ready.lo (hr : Ready X) : 2 ≤ limitQ X := by
  exact (by linarith [hr.base.height] : 2 ≤ log X).trans
    ((le_self_pow₀ hr.base.lo (by decide)).trans hr.lower)
lemma Ready.inc (hr : Ready X) : limitQ X ≤ limitQ X ^ (6:ℕ) :=
  le_self_pow₀ (by linarith [hr.lo]) (by decide)
lemma Ready.short (hr : Ready X) : limitQ X ≤ √X :=
  (hr.inc.trans hr.upper).trans (by rw [Real.sqrt_eq_rpow]
                                    exact Real.rpow_le_rpow_of_exponent_le
                                      (by linarith [hr.base.base]) (by norm_num))
lemma Ready.savings (hr : Ready X) :
    X^(3/4:ℝ) ≤ X / limitQ X ^ (6:ℕ) := by
  rw [le_div_iff₀ (pow_pos (q_pos X) _)]
  exact (mul_le_mul_of_nonneg_left hr.upper (Real.rpow_nonneg hr.base.pos.le _)).trans_eq
    (by rw [← Real.rpow_add hr.base.pos,show (3:ℝ)/4+1/4 = 1 by norm_num,Real.rpow_one])
end GLPrime.Law.Trunc
end
end

-- Line.Scale
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP.Model OGP.Gain.Pairs Law.Trunc
def scale (X : ℝ) := (log X)^(1/3:ℝ)
def width (X : ℝ) := 100*scale X / log X
def right (X : ℝ) := 1+1/log X
def height (X : ℝ) := (limitQ X)^40
def smooth (X : ℝ) := X/(limitQ X)^12
lemma scale_top : Tendsto scale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/3)).comp Real.tendsto_log_atTop
lemma width_small : ∀ᶠ X : ℝ in atTop, width X ≤ 1/100 := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<2/3) |>.comp
      Real.tendsto_log_atTop).eventually_ge_atTop 10000] with X hl ht
  change (10000:ℝ) ≤ log X^(2/3:ℝ) at ht
  rw [width,le_div_iff₀' (by norm_num),← mul_div_assoc,div_le_iff₀ hl]
  have h := mul_le_mul_of_nonneg_right ht (by unfold scale; positivity : 0 ≤ scale X)
  unfold scale at h ⊢
  rw [← Real.rpow_add hl,show (2:ℝ)/3+1/3=1 by ring,Real.rpow_one] at h
  linarith only [h]
structure Setup (X : ℝ) : Prop where
  large : 1 < X
  log_large : 100 ≤ log X
  main : 1 ≤ scale X
  small : width X ≤ 1/100
  saving : log X ^ (32:ℕ) ≤ limitQ X
  starts : (∑' n, weight (right X) n) ≤ 2*log X
lemma setup : ∀ᶠ X : ℝ in atTop, Setup X := by
  obtain ⟨C,_,hc⟩ := weight_size
  filter_upwards [eventually_gt_atTop 1,Real.tendsto_log_atTop.eventually_ge_atTop 100,
    scale_top.eventually_ge_atTop 1,width_small,q_high,Real.tendsto_log_atTop.eventually_ge_atTop C]
    with X hx h₁ h₂ h₃ h₄ h₅
  refine ⟨hx,h₁,h₂,h₃,h₄,?_⟩
  have hl := Real.log_pos hx
  have he : 1/log X ≤ 1 := (div_le_one hl).mpr (by linarith)
  refine (hc (right X) (by unfold right;exact lt_add_of_pos_right _ (by positivity))
    (by unfold right;linarith)).trans ?_
  rw [right,add_sub_cancel_left,one_div_one_div]
  linarith
lemma Setup.saves (h : Setup X) : 4*log X^2 ≤ limitQ X := by
  refine le_trans ?_ ((pow_le_pow_right₀ (by linarith [h.log_large] : 1 ≤ log X)
    (by decide : 3 ≤ 32)).trans h.saving)
  rw [pow_succ (log X) 2,mul_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [h.log_large]) (sq_nonneg _)
lemma Setup.big (h : Setup X) : 1000 ≤ limitQ X := by
  exact le_trans (by nlinarith [h.log_large]) h.saves
lemma Setup.lo (h : Setup X) : 1 ≤ limitQ X := by linarith [h.big]
lemma Setup.width_pos (h : Setup X) : 0 < width X :=
  div_pos (mul_pos (by norm_num) (zero_lt_one.trans_le h.main)) (Real.log_pos h.large)
lemma Setup.right_gt (h : Setup X) : 1 < right X :=
  lt_add_of_pos_right _ (div_pos one_pos (Real.log_pos h.large))
lemma Setup.right_le (h : Setup X) : right X ≤ 5/4 := by
  have hh : 1/log X ≤ 1/4 := div_le_div_of_nonneg_left zero_le_one (by norm_num)
    (by linarith [h.log_large])
  unfold right
  linarith
lemma Setup.right_thin (h : Setup X) : right X ≤ 1+width X := by
  rw [right,width,add_le_add_iff_left]
  exact div_le_div_of_nonneg_right (by linarith [h.main]) (Real.log_pos h.large).le
lemma Setup.room (h : Setup X) (hb : width X * B ≤ 1/100000000) :
    326000*B/width X ≤ limitQ X := by
  have hd := h.width_pos
  have he : 1/width X ≤ log X := by
    rw [div_le_iff₀' hd,width]
    field_simp [(Real.log_pos h.large).ne']
    linarith [h.main]
  refine le_trans ?_ h.saves
  have hu := pow_le_pow_left₀ (by positivity) he 2
  refine le_trans ?_ (le_trans hu (by nlinarith [sq_nonneg (log X)]))
  field_simp
  nlinarith only [hb]
lemma Setup.left_edge (h : Setup X) :
    (2*X)^(1-width X) ≤ 2*X/(limitQ X)^100 := by
  have hx := zero_lt_one.trans h.large
  rw [Real.mul_rpow (by norm_num) hx.le,Real.rpow_sub hx,Real.rpow_one,← mul_div_assoc]
  have he : X^(width X) = (limitQ X)^100 := by
    rw [Real.rpow_def_of_pos hx,limitQ,← Real.exp_nat_mul,width,mul_div_cancel₀ _ (Real.log_pos h.large).ne']
    norm_num [scale]
  rw [he]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_right (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (sub_le_self 1 h.width_pos.le)) hx.le
lemma Setup.right_edge (h : Setup X) : (2*X)^(right X) ≤ 12*X := by
  have hx := zero_lt_one.trans h.large
  have hl := Real.log_pos h.large
  rw [Real.mul_rpow (by norm_num) hx.le]
  have hr : (2:ℝ)^(right X) ≤ 4 := by
    have hh := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (h.right_le.trans (by norm_num : (5:ℝ)/4 ≤ 2))
    norm_num at hh
    exact hh
  have he : X^(right X) ≤ X*3 := by
    rw [right,Real.rpow_add hx,Real.rpow_one,Real.rpow_def_of_pos hx,
      mul_one_div_cancel hl.ne']
    exact mul_le_mul_of_nonneg_left (by linarith [Real.exp_one_lt_d9]) hx.le
  exact (mul_le_mul hr he (by positivity) (by norm_num)).trans_eq (by ring)
end GLPrime.Line
end
end

-- Line.Spend
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP.Gain.Pairs Law.Trunc
lemma power_cost (hD : 1000 ≤ D) (hM : M ≤ 1000) {k l : ℕ} (h : k < l) :
    D^k*M ≤ D^l := by
  have hd : 1 ≤ D := by linarith
  refine le_trans ?_ (pow_le_pow_right₀ hd h)
  rw [pow_succ]
  exact mul_le_mul_of_nonneg_left (hM.trans hD) (pow_nonneg (zero_le_one.trans hd) _)
lemma Setup.expense_le (h : Setup X) :
    expense (2*X) (smooth X) (right X) (width X) (height X) (limitQ X) ≤
      3*(X/(limitQ X)^9) := by
  let D := limitQ X
  have hD : 1000 ≤ D := h.big
  have hd : 0 < D := q_pos X
  have hx := zero_lt_one.trans h.large
  have hu : (2*X)^(right X+1) ≤ 24*X^2 := by
    rw [Real.rpow_add (by positivity),Real.rpow_one]
    exact (mul_le_mul_of_nonneg_right h.right_edge (by positivity : 0 ≤ 2*X)).trans_eq (by ring)
  have h₁ : 2*(D^40)*(D*((2*X)^(1-width X)/(1/2:ℝ))) ≤ X/D^9 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h.left_edge (by norm_num : (0:ℝ) ≤ 1/2))
      hd.le) (by positivity : 0 ≤ 2*D^40)) ?_
    change 2*D^40*(D*(2*X/D^100/(1/2:ℝ))) ≤ _
    field_simp
    nlinarith only [power_cost hD (by norm_num : (8:ℝ) ≤ 1000) (by decide : 0 < 50),
      power_cost hD (by norm_num : (8:ℝ) ≤ 1000) (by decide : 50 < 100)]
  have h₂ : 2*(D*((2*X)^(right X)/(D^40))) ≤ X/D^9 := by
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right h.right_edge (by positivity : 0 ≤ D^40))
      hd.le) (by norm_num : (0:ℝ) ≤ 2)) ?_
    field_simp
    nlinarith only [power_cost hD (by norm_num : (24:ℝ) ≤ 1000) (by decide : 0 < 30),
      power_cost hD (by norm_num : (24:ℝ) ≤ 1000) (by decide : 10 < 40)]
  have h₃ : 2*(D*(2*(2*X)^(right X+1)/(X/D^12))/(D^40)) ≤ X/D^9 := by
    refine le_trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 2))
        (by positivity : 0 ≤ X/D^12)) hd.le) (by positivity : 0 ≤ D^40))
      (by norm_num : (0:ℝ) ≤ 2)) ?_
    field_simp
    nlinarith only [power_cost hD (by norm_num : (96:ℝ) ≤ 1000) (by decide : 0 < 18),
      power_cost hD (by norm_num : (96:ℝ) ≤ 1000) (by decide : 22 < 40)]
  exact (add_le_add (add_le_add h₁ h₂) h₃).trans_eq (by change _ = 3 * (X/D^9);ring)
theorem Good.prefix_bound (h : Setup X) (hn : (n:ℝ) ≤ X)
    (ha : ∀ i : ℕ, ‖a i‖ ≤ 2*log X)
    (hg : Good a (height X) (width X) B) :
    ‖∑ i ∈ range (n+1), scalar a i‖ ≤ X/(limitQ X)^8 := by
  have hx := zero_lt_one.trans h.large
  have hl := Real.log_pos h.large
  have hd := q_pos X
  have hh : n + smooth X ≤ 2*X := by
    have ht : smooth X ≤ X := div_le_self hx.le (one_le_pow₀ h.lo)
    linarith
  have he := hg.witness.choose_spec.2.relative
  have hw : (∑' n, weight (right X) n) * (2*log X) ≤ limitQ X :=
    (mul_le_mul_of_nonneg_right h.starts (by positivity)).trans (le_trans (by ring_nf;exact le_rfl)
      h.saves)
  have hs := sharp (by unfold smooth; positivity : 0 < smooth X) hh
    (by linarith [h.large] : 1 ≤ 2*X) h.right_gt h.right_thin (by unfold height; positivity)
    hd.le ha hg (h.room he) hw
  have hu : 2*log X * log (2*X) ≤ limitQ X := by
    refine le_trans ?_ h.saves
    rw [Real.log_mul (by norm_num) hx.ne']
    nlinarith [mul_le_mul_of_nonneg_left (show log 2 ≤ log X by
      linarith [h.log_large,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]) hl.le]
  refine hs.trans ((add_le_add h.expense_le (mul_le_mul_of_nonneg_left hu
    (by unfold smooth;positivity : 0 ≤ smooth X))).trans ?_)
  have hs' : smooth X * limitQ X ≤ X/limitQ X^9 := by
    rw [smooth]
    field_simp
    nlinarith [one_le_pow₀ h.lo (n:=2)]
  refine (add_le_add le_rfl hs').trans ?_
  rw [show 3*(X/limitQ X^9)+X/limitQ X^9 = 4*X/limitQ X^9 by ring]
  field_simp
  linarith only [h.big]
end GLPrime.Line
end
end

-- Line.Growth
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
open OGP.Model OGP.Gain.Pairs Law.Trunc
def allowance (X : ℝ) := (log X)^(1/2:ℝ)
lemma pay (A : ℝ) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, A * center X ^ j ≤ log X^(1/6:ℝ) := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0,
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/12)).comp
      Real.tendsto_log_atTop).eventually_ge_atTop A,
    Real.tendsto_log_atTop.eventually (log_power_small (by norm_num : (0:ℝ)<1/12) j),
    OGP.Gain.Pairs.center_top.eventually_ge_atTop 0] with X hl ht hu hc
  change A ≤ log X^(1/12:ℝ) at ht
  change center X^j ≤ _ at hu
  refine (mul_le_mul ht hu (by positivity) (by positivity)).trans_eq ?_
  rw [← Real.rpow_add hl,show (1:ℝ)/12+1/12=1/6 by norm_num]
lemma Setup.height_large (h : Setup X) : 1 ≤ height X := one_le_pow₀ h.lo
lemma Setup.log_cost (h : Setup X) (hq : (q:ℝ) ≤ limitQ X^2) (ht : |t| ≤ 2*(height X+1)) :
    1 + log (q+1) + log (2+|t|) ≤ 60*scale X := by
  have hq' := Real.log_le_log (by positivity : 0 < (q:ℝ)+1)
    (show (q:ℝ)+1 ≤ 2*limitQ X^2 by nlinarith [h.lo])
  have ht' := Real.log_le_log (by positivity : 0 < 2+|t|)
    (show 2+|t| ≤ 6*height X by linarith [h.height_large])
  have he : log (limitQ X) = scale X := Real.log_exp _
  rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (pow_ne_zero _ (q_pos X).ne'),Real.log_pow,he] at hq'
  push_cast at hq'
  rw [height,Real.log_mul (by norm_num : (6:ℝ) ≠ 0) (pow_ne_zero _ (q_pos X).ne'),
    Real.log_pow,he] at ht'
  push_cast at ht'
  linarith only [hq',ht',h.main,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2),
    Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<6)]
lemma cost_small (hC : 0 < C) (j : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ (m q : ℕ) (t : ℝ), (m:ℝ) ≤ 4*center X^4 → (q:ℝ) ≤ limitQ X^2 →
      |t| ≤ 2*(height X+1) → cost C j m q t ≤ allowance X := by
  filter_upwards [setup,OGP.Gain.Pairs.center_top.eventually_ge_atTop 1,
    pay (C*5^j*60) (4*j)] with X hx hy hp m q t hm hq ht
  have hl := Real.log_pos hx.large
  have hr := zero_lt_one.trans_le hx.main
  have hm' : (m:ℝ)+1 ≤ 5*center X^4 := by linarith [one_le_pow₀ hy (n:=4)]
  have hu := pow_le_pow_left₀ (by positivity) hm' j
  refine le_trans (b:=C*(5*center X^4)^j*(60*scale X)) ?_ ?_
  · refine le_trans (mul_le_mul_of_nonneg_left (hx.log_cost hq ht)
      (by positivity : 0 ≤ C*((m:ℝ)+1)^j)) ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hC.le) (by positivity)
  rw [mul_pow,← pow_mul,show C*(5^j*center X^(4*j))*(60*scale X) =
    (C*5^j*60*center X^(4*j))*scale X by ring]
  refine (mul_le_mul_of_nonneg_right hp hr.le).trans_eq ?_
  rw [scale,← Real.rpow_add hl,show (1:ℝ)/6+1/3=1/2 by norm_num,allowance]
lemma overhead (hC : 0 < C) :
    ∀ᶠ X : ℝ in atTop, width X * allowance X ≤ 1/100000000 ∧
      ∀ m : ℕ, (m:ℝ) ≤ center X^2 →
      width X*(3*C+(2+5*m)*(325500*allowance X)) ≤ 1/100 := by
  filter_upwards [setup,OGP.Gain.Pairs.center_top.eventually_ge_atTop 1,
    pay (10000000000*(3*C+7*325500)) 2] with X hx hy hp
  have hl : 1 ≤ log X := by linarith [hx.log_large]
  have ha : 1 ≤ allowance X := Real.one_le_rpow hl (by norm_num)
  have hr := Real.log_pos hx.large
  have hw := hx.width_pos
  have h₁ : 1 ≤ center X^2 := one_le_pow₀ hy
  have h₂ : 1 ≤ center X^2 * allowance X := one_le_mul_of_one_le_of_one_le h₁ ha
  have h : width X * ((3*C+7*325500)*(center X^2 * allowance X)) ≤ 1/100000000 := by
    have hu := mul_le_mul_of_nonneg_right hp (by positivity :
      0 ≤ log X^(1/3:ℝ)*log X^(1/2:ℝ))
    conv_rhs at hu =>
      rw [← mul_assoc,← Real.rpow_add hr,← Real.rpow_add hr,
        show (1:ℝ)/6+1/3+1/2=1 by norm_num,Real.rpow_one]
    rw [width,div_mul_eq_mul_div,div_le_div_iff₀ hr (by norm_num)]
    unfold scale allowance
    linarith only [hu]
  constructor
  · refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.le) h
    refine le_trans (le_mul_of_one_le_left (by linarith) h₁) ?_
    exact le_mul_of_one_le_left (by linarith) (by linarith)
  · intro m hm
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hw.le) (h.trans (by norm_num))
    rw [add_mul _ (7*325500)]
    refine add_le_add (le_mul_of_one_le_right (by positivity) h₂) ?_
    have h₃ : 2+5*(m:ℝ) ≤ 7*center X^2 := by linarith
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 325500*allowance X)).trans_eq ?_
    ring
end GLPrime.Line
end
end

-- Line.Tensor
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {i k : ℕ}
def wave (t x : ℝ) := Complex.exp (Complex.I * t * (x:ℂ))
lemma wave_mul (t x y : ℝ) : wave t x * wave t y = wave t (x+y) := by
  unfold wave
  rw [← Complex.exp_add,Complex.ofReal_add,mul_add]
lemma u_sum (m : ℕ) (t : ℝ) :
    U m t = ∑ i ∈ range (m+1), wave t ((m:ℝ)-2*i) := by
  simp [U,wave]
lemma u_up (m : ℕ) (t : ℝ) :
    U (m+1) t = wave t 1 * U m t + wave t (-(m:ℝ)-1) := by
  rw [u_sum,sum_range_succ,u_sum,mul_sum]
  simp only [wave_mul]
  push_cast
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun i _ => congrArg (wave t) ?_
    ring
  · exact congrArg (wave t) (by ring)
lemma u_one (t : ℝ) : U 1 t = wave t 1 + wave t (-1) := by
  simpa using u_up 0 t
lemma u_step (m : ℕ) (t : ℝ) :
    U (m+2) t + U m t = U 1 t * U (m+1) t := by
  have h : wave t (-1)*wave t 1 = 1 := by rw [wave_mul];simp [wave]
  have hv : wave t (-(↑(m+1):ℝ)-1) = wave t (-1)*wave t (-(m:ℝ)-1) := by
    rw [wave_mul];push_cast;congr 1;ring
  rw [u_one,u_up (m+1),hv,u_up m]
  linear_combination -(U m t)*h
def char (m : ℕ) (t : ℝ) := (U m t).re
lemma char_val (m : ℕ) (t : ℝ) : (char m t:ℂ) = U m t := by
  suffices h : (U m t).im = 0 from Complex.ext rfl h.symm
  induction m using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [u_one]
    simp [wave,Complex.exp_im,Complex.mul_re,Complex.mul_im]
  | more m h₁ h₂ =>
    have h : (U 1 t).im = 0 := by
      rw [u_one]
      simp [wave,Complex.exp_im,Complex.mul_re,Complex.mul_im]
    rw [eq_sub_of_add_eq (u_step m t)]
    simp [h,h₁,h₂,Complex.mul_im]
end GLPrime.Line
end
end

-- Line.Positive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
open Real (log exp)
namespace GLPrime.Line
variable {X Y x y t σ η δ ρ u v h M A B C D H T R d : ℝ} {p q N m n j : ℕ}
  {F : ℂ → ℂ} {z s w : ℂ} {a b : ℕ → ℂ}
variable {θ : ℕ → ℝ} {ψ : DirichletCharacter ℂ q} {k : ℕ} {ω : ℕ → ℂ}
def Phase (N : ℕ) (ω : ℕ → ℂ) := ∀ p : ℕ, p.Prime → ¬p ∣ N → ‖ω p‖ = 1
def twist (N : ℕ) (θ : ℕ → ℝ) (ω : ℕ → ℂ) (m : ℕ) (ψ : DirichletCharacter ℂ q) (p : ℕ) : ℂ :=
  if p.Prime ∧ ¬p ∣ N then U m (θ p) * (ω p ^ (m % 2) * ψ p) else 0
lemma twist_le (N : ℕ) (θ : ℕ → ℝ) (ω : ℕ → ℂ) (m : ℕ) (ψ : DirichletCharacter ℂ q) (hω : Phase N ω) (p : ℕ) :
    ‖twist N θ ω m ψ p‖ ≤ (m:ℝ)+1 := by
  unfold twist
  split
  · rename_i hp
    rw [norm_mul,norm_mul,norm_pow,hω _ hp.1 hp.2,one_pow,one_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (U_norm _ _)
  rw [norm_zero];positivity
end GLPrime.Line
end
end

-- AngleLaw.Compare
section
noncomputable section
open Finset Filter OGP.Gain.Pairs OGP.Model HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {X : ℝ} {d N : ℕ} {h : ℤ} {w : ℕ → ℂ} {A z : ℂ} {S : Finset ℕ}
structure Sample (S : Finset ℕ) (w : ℕ → ℂ) (X : ℝ) (h : ℤ) (A : ℂ) : Prop where
  support : S ⊆ link h (extent X)
  norm : ‖A‖ ≤ 1
  size : ∀ p ∈ S, ‖w p‖ ≤ log X ^ (2:ℕ) / X
  error : ∀ d : ℕ, 0 < d → d ≤ limitQ X →
    ‖sumOn S h w d - A*rho h d‖ ≤ 2/limitQ X ^ (6:ℕ)
lemma Sample.crude (s : Sample S w X h A) (hr : Ready X) (hd : 0 < d) :
    ‖sumOn S h w d - A*rho h d‖ ≤ (2*log X^2+1)/(d.totient:ℝ) := by
  have hx := hr.base.pos
  have ht := Nat.totient_pos.mpr hd
  rw [add_div,one_div]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (mass_bound s.support hd (by positivity) s.size).trans ?_
    have hh : (extent X:ℝ)*(1/(d:ℝ)) ≤ 2*X * (1/(d.totient:ℝ)) :=
      mul_le_mul hr.base.HX (one_div_le_one_div_of_le (by positivity)
        (Nat.cast_le.mpr (Nat.totient_le _))) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ log X^2/X)).trans_eq
      (by field_simp)
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (rho_nn _ _)]
  exact (mul_le_of_le_one_left (rho_nn _ _) s.norm).trans (rho_le _ _)
lemma Sample.short (s : Sample S w X h A) (hr : Ready X)
    (hd : 0 < d) (he : (d:ℝ) ≤ limitQ X) :
    ‖sumOn S h w d - A*rho h d‖ * d.totient * log X ^ (20:ℕ) ≤
      tilt ^ (powerSum (smallPrimes X) d) := by
  have h₁ : (d.totient:ℝ) ≤ limitQ X := (Nat.cast_le.mpr (Nat.totient_le _)).trans he
  have h₂ : log X ^ (20:ℕ) ≤ limitQ X :=
    (pow_le_pow_right₀ hr.base.lo (by decide : 20 ≤ 32)).trans hr.lower
  have hQ := q_pos X
  have h₃ := hr.lo
  refine le_trans ?_ (one_le_pow₀ tilt_big.le)
  have hb : (2/limitQ X^(6:ℕ))*limitQ X*limitQ X ≤ 1 := by
    have hv : 2 ≤ limitQ X^4 := h₃.trans (le_self_pow₀ (by linarith) (by decide))
    field_simp
    exact hv
  refine le_trans ?_ hb
  exact mul_le_mul (mul_le_mul (s.error d hd he) h₁ (by positivity) (by positivity))
    h₂ (by positivity) (by positivity)
lemma Sample.long (s : Sample S w X h A) (hr : Ready X)
    (hd : smooth (smallPrimes X) d) (he : limitQ X < d) :
    ‖sumOn S h w d - A*rho h d‖ * d.totient * log X ^ (20:ℕ) ≤
      tilt ^ (powerSum (smallPrimes X) d) := by
  have ht := Nat.totient_pos.mpr hd.1
  have hu := (le_div_iff₀ (Nat.cast_pos.mpr ht)).mp (s.crude hr hd.1)
  refine (mul_le_mul_of_nonneg_right hu (by positivity)).trans (le_trans ?_ (hr.long d hd he))
  have hb : 2*log X^2+1 ≤ log X^5 := by
    have hx : 3 ≤ log X^3 :=
      (by linarith [hr.base.height] : 3 ≤ log X).trans (le_self_pow₀ hr.base.lo (by decide))
    linarith only [mul_le_mul_of_nonneg_right hx (sq_nonneg (log X)),
      one_le_pow₀ (n:=2) hr.base.lo]
  exact (mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ log X^20)).trans_eq (by ring)
lemma Sample.price (s : Sample S w X h A) (hr : Ready X) (z : ℂ)
    (hd : smooth (smallPrimes X) d) :
    ‖weight (smallPrimes X) z d * (sumOn S h w d - A*rho h d)‖ ≤
      charge (smallPrimes X) z d / log X ^ (20:ℕ) := by
  have ht := Nat.totient_pos.mpr hd.1
  have hl := hr.base.lp
  have hu : ‖sumOn S h w d - A*rho h d‖ * d.totient * log X ^ (20:ℕ) ≤
      tilt ^ powerSum (smallPrimes X) d := by
    rcases le_or_gt (d:ℝ) (limitQ X) with hu|hu
    · exact s.short hr hd.1 hu
    exact s.long hr hd hu
  rw [norm_mul,charge,le_div_iff₀ (by positivity),le_div_iff₀ (by positivity)]
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hu
    (norm_nonneg (weight (smallPrimes X) z d)))
theorem Sample.compare (s : Sample S w X h A) (hr : Ready X) (hz : ‖z‖ = 1) :
    ‖cf S w (translated h (truncated X)) z - A * eulerModel h z (smallPrimes X) (extent X)‖
      ≤ 1/center X^2 := by
  have hl := hr.base.lp
  have hy := hr.y
  rw [expansion X h z w s.support,← model_sum h z (primes_small X),mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (le_trans (sum_le_sum (g:=fun d =>
    charge (smallPrimes X) z d / log X ^ (20:ℕ)) ?_) ?_)
  · intro d hd
    rw [mul_left_comm A,← mul_sub]
    exact s.price hr z (rect_smooth (primes_small X) hd)
  rw [← sum_div]
  refine (div_le_div_of_nonneg_right (hr.total z hz _) (by positivity)).trans ?_
  have hu : center X^2 ≤ log X^4 :=
    hr.yL.trans (le_self_pow₀ hr.base.lo (by decide))
  rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos (by linarith : 0 < center X))]
  exact (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ log X^16)).trans_eq (by ring)
end GLPrime.Law.Trunc
end
end

-- AngleLaw.Conclude
section
noncomputable section
open Finset Filter OGP OGP.Gain.Pairs
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law
variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    {ζ : ℂ → ℂ} {θ : ℕ → ℝ} {X y : ℝ}
theorem fixed (hr : Angles k χ a ζ θ)
    (h₀ : ∀ h : ℤ, h ≠ 0 → FixedMain N h)
    (h₁ : ∀ h : ℤ, h ≠ 0 → FixedMoments N θ h) : Fixed N θ := by
  intro h hh
  obtain ⟨K,hK,hJ⟩ := joint_bound
  obtain ⟨C,hC,hc⟩ := h₀ h hh
  have hg : ∀ᶠ X : ℝ in atTop,
      Joint N θ X h (truncated X) (center X/4) ((K+C)/center X) := by
    filter_upwards [eventually_gt_atTop (0:ℝ),center_top.eventually_ge_atTop 2,
      Circle.total_bound,hc,h₁ h hh] with X hx hy hp hm he J j hJo hj
    rw [output_eq,add_div,mul_div_assoc]
    exact hJ hx hy (hp N) (valid_sub _ _ _) (fun _ ht => hr.range (valid_sub _ _ _ ht))
      hm he J j hJo hj
  obtain ⟨X₀,hX⟩ := eventually_atTop.1 hg
  exact ⟨K+C,X₀,by positivity,hX⟩
end GLPrime.Law
end
end

-- AngleLaw.Fixed
section
noncomputable section
open Finset Filter OGP OGP.Gain.Pairs HolShift
open scoped Real Classical
namespace GLPrime.Law
def FixedInput : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a → ¬HasCM a →
    ∀ (ζ : ℂ → ℂ) (θ : ℕ → ℝ), Angles k χ a ζ θ →
      ∀ h : ℤ, h ≠ 0 → FixedMoments N θ h
theorem fixed_reduction (h₀ : ∀ N : ℕ, 0 < N → ∀ h : ℤ, h ≠ 0 → FixedMain N h)
    (h₁ : FixedInput) : (
by
  classical
  exact
    let cusp := fun (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ) =>
      let t := fun (z : ℂ) (n : ℕ) => a n * Complex.exp (2*Real.pi*Complex.I*n*z)
      let F := fun z => ∑' n, t z n
      a 0 = 0 ∧ a 1 = 1 ∧ (∀ z : ℂ, 0 < z.im → Summable (t z)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 0 < z.im → ‖F z‖ * z.im^((k : ℝ)/2) ≤ C) ∧
      (∀ u v w d : ℤ, u*d-v*w=1 → (N : ℤ) ∣ w → ∀ z : ℂ, 0 < z.im →
        F ((u*z+v)/(w*z+d)) = χ (d : ZMod N) * (w*z+d)^k * F z) ∧
      (∀ m n : ℕ, 0 < m → 0 < n → a m * a n =
        ∑ r ∈ (Nat.gcd m n).divisors, χ r * (r : ℂ)^(k-1) * a (m*n/(r^2)))
    let cm := fun (a : ℕ → ℂ) => ∃ q : ℕ, 1 ≤ q ∧ ∃ ψ : DirichletCharacter ℂ q, ψ ≠ 1 ∧ ψ^2 = 1 ∧
      ∃ M : ℕ, ∀ p : ℕ, M ≤ p → Nat.Prime p → a p * ψ p = a p
    let coef := fun (k : ℕ) (a : ℕ → ℂ) (n : ℕ) => a n / Complex.ofReal (Real.rpow n (((k : ℝ)-1)/2))
    ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), 0 < N → 2 ≤ k → cusp N k χ a →
    ¬ cm a →
    ∀ (ζ : ℂ → ℂ) (θ : ℕ → ℝ),
    (∀ p : ℕ, Nat.Prime p → ¬ p ∣ N → ζ (χ p)^2 = χ p ∧ 0 ≤ θ p ∧ θ p ≤ Real.pi ∧
      (2 : ℂ) * Real.cos (θ p) * ζ (χ p) = coef k a p) →
    let ST := fun J : Set ℝ => (∫ x in J, (2/Real.pi)*(Real.sin x)^2)
    ∀ h : ℤ, h ≠ 0 → ∃ C X₀ : ℝ, 0 < C ∧ ∀ X : ℝ, X₀ ≤ X →
    let y := Real.log (Real.log X)
    let v := y/4
    let A := fun n : ℕ => ∑ p ∈ n.primeFactors.filter (fun p : ℕ => (p : ℝ) ≤ Real.exp (Real.log X ^ (1/4 : ℝ))), n.factorization p
    ∀ (J : Set ℝ) (j : ℤ), Set.OrdConnected J → J ⊆ Set.Icc 0 Real.pi →
    let P := (Finset.Icc 2 ⌊X⌋₊).filter (fun p : ℕ => Nat.Prime p ∧ ¬ p ∣ N ∧ θ p ∈ J ∧ 0 < (p : ℤ)+h ∧ (A ((p : ℤ)+h).toNat : ℤ) = j)
    |(∑ p ∈ P, Real.log p)/X - ST J * Real.exp (-((j : ℝ)-v)^2/(2*v))/Real.sqrt (2*Real.pi*v)| ≤ C/y
) := by
  classical
  dsimp only
  intro N k χ a hN hk hf hcm ζ θ hr
  obtain ⟨h₀',h₁',h₂,h₃,h₄,h₅⟩ := hf
  have f : Form N k χ a := ⟨hN,hk,h₀',h₁',h₂,h₃,h₄,h₅⟩
  exact fixed hr (h₀ N hN) (h₁ N k χ a f hcm ζ θ hr)
end GLPrime.Law
end
end

-- AngleLaw.Broad
section
noncomputable section
open Finset Filter OGP OGP.Gain.Pairs OGP.Model HolShift
open scoped Real Classical
open Real (log exp)
namespace GLPrime.Law.Trunc
variable {X : ℝ} {d N m H : ℕ} {h : ℤ} {w : ℕ → ℂ} {θ : ℕ → ℝ}
def Wide (N : ℕ) (θ : ℕ → ℝ) (X : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → (m:ℝ) ≤ center X^2 →
    Circle.OnProgressions N (Circle.coeff θ m) X (limitQ X) (X/limitQ X ^ (6:ℕ))
def Broad (N : ℕ) (θ : ℕ → ℝ) : Prop := ∀ᶠ X : ℝ in atTop, Wide N θ X
def Input : Prop :=
  ∀ (N k : ℕ) (χ : DirichletCharacter ℂ N) (a : ℕ → ℂ), Form N k χ a → ¬HasCM a →
    ∀ (ζ : ℂ → ℂ) (θ : ℕ → ℝ), Angles k χ a ζ θ → Broad N θ
lemma valid_eq (N : ℕ) (X : ℝ) (h : ℤ) :
    valid N X h = good N X \ good N ((-h).toNat:ℝ) := by
  ext p
  rw [valid,mem_filter,Finset.mem_sdiff]
  refine and_congr_right fun hp => ?_
  obtain ⟨hr,hd⟩ := (mem_filter.mp hp).2
  rw [mem_good (by positivity),Nat.cast_le]
  have := hr.pos
  constructor
  · rintro hlt ⟨_,_,hc⟩
    omega
  intro hu
  have hh : ¬p ≤ (-h).toNat := fun ht => hu ⟨hr,hd,ht⟩
  omega
lemma line_diff (N : ℕ) (h : ℤ) (X : ℝ) (d b : ℕ)
    (hx : 0 ≤ X) (hh : (h.natAbs:ℝ) ≤ X) (w : ℕ → ℂ) :
    (∑ p ∈ AP.line (valid N X h) d b, w p) =
    (∑ p ∈ AP.line (good N ⌊X⌋₊) d b, w p) -
    ∑ p ∈ AP.line (good N ((-h).toNat:ℝ)) d b, w p := by
  have hv : good N ((-h).toNat:ℝ) ⊆ good N X := by
    intro p hp
    obtain ⟨ha,hb,hc⟩ := (mem_good (by positivity)).mp hp
    exact (mem_good hx).mpr ⟨ha,hb,hc.trans
      ((Nat.cast_le.mpr (by omega : (-h).toNat ≤ h.natAbs)).trans hh)⟩
  rw [Circle.good_floor,valid_eq,← sum_sdiff_eq_sub
    (show AP.line (good N ((-h).toNat:ℝ)) d b ⊆ AP.line (good N X) d b from
      filter_subset_filter _ hv)]
  refine sum_congr ?_ fun _ _ => rfl
  ext p
  simp only [AP.line,Finset.mem_sdiff,mem_filter]
  tauto
lemma Wide.valid_bound (he : Wide N θ X) (hr : Ready X) (hh : (h.natAbs:ℝ) ≤ X)
    (hm : 1 ≤ m) (hb : (m:ℝ) ≤ center X)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ limitQ X) :
    ‖sumOn (valid N X h) h (Circle.coeff θ m) d‖ ≤ 2*(X/limitQ X ^ (6:ℕ)) := by
  rw [line_eq (valid_link (by linarith [hr.base.base]) hh _) hd,
    line_diff _ _ _ _ _ hr.base.pos.le hh,two_mul]
  have hu := he m hm (hb.trans (le_self_pow₀ (by linarith [hr.y]) (by decide))) d hd hd'
    _ (residue_lt hd h)
  have hs : (-h).toNat ≤ ⌊X⌋₊ := Nat.le_floor
    ((Nat.cast_le.mpr (by omega : (-h).toNat ≤ h.natAbs)).trans hh)
  exact (norm_sub_le _ _).trans (add_le_add (hu _ le_rfl) (hu _ hs))
lemma Wide.sample (he : Wide N θ X) (hr : Ready X) (hh : (h.natAbs:ℝ) ≤ X)
    (hm : 1 ≤ m) (hb : (m:ℝ) ≤ center X) :
    Sample (valid N X h) (fun p => Circle.coeff θ m p / X) X h 0 := by
  have hx := hr.base.pos
  have hl := hr.base.lp
  refine ⟨valid_link (by linarith [hr.base.base]) hh _,by simp,?_,?_⟩
  · intro p hp
    rw [norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
    have hv : (m:ℝ)+1 ≤ log X := by nlinarith only [hb,hr.y,hr.yL]
    refine div_le_div_of_nonneg_right ((Circle.coeff_X θ m hr.base (valid_sub _ _ _ hp)).trans ?_)
      hx.le
    rw [sq]
    exact mul_le_mul_of_nonneg_right hv hl.le
  have hQ := q_pos X
  intro d hd hd'
  rw [sumOn,← sum_div,zero_mul,sub_zero,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]
  exact (div_le_div_of_nonneg_right (he.valid_bound hr hh hm hb hd hd') hx.le).trans_eq
    (by field_simp)
lemma Wide.moments (he : Wide N θ X) (hr : Ready X) (hh : (h.natAbs:ℝ) ≤ X) :
    Moments (valid N X h) (translated h (truncated X)) θ X (center X) := by
  intro m hm hb j
  have hs := he.sample hr hh hm hb
  have hv := coeff_uniform (S:=valid N X h) (w:=fun p => Circle.coeff θ m p / X)
    (F:=translated h (truncated X)) (B:=1/center X^2)
    (fun z hz => by simpa only [zero_mul,sub_zero] using hs.compare hr hz) j
  have hx := hr.base.pos
  rw [atom,← sum_div,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le,
    div_le_iff₀ hx] at hv
  exact hv.trans_eq (by ring)
theorem Broad.fixed (he : Broad N θ) (h : ℤ) : FixedMoments N θ h := by
  filter_upwards [he,ready,eventually_ge_atTop (h.natAbs:ℝ)]
    with X hu hr hh
  exact hu.moments hr hh
theorem Input.fixed (he : Input) : FixedInput :=
  fun N k χ a f hc ζ θ ht h _ => (he N k χ a f hc ζ θ ht).fixed h
end GLPrime.Law.Trunc
end
end

end Ogp01AnglesFixedProof
end SignedDelta
