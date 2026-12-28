import Conjectures.Goldbach.Ogp01AnglesTypical.Book009Series
import Conjectures.Goldbach.Ogp01AnglesTypical.Book010Line
import Conjectures.Goldbach.Ogp01AnglesTypical.Book017Hecke
import Conjectures.Goldbach.Ogp01AnglesTypical.Book023Adjoint
import Conjectures.Goldbach.Ogp01AnglesTypical.Book024General
import Conjectures.NegMoments.ExpsumUniformGrhClosure
-- SPDX-License-Identifier: Apache-2.0

namespace Ogp01AnglesTypicalProof

-- Delta.Error
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
variable (M : Modulus B p Q)
variable {b : ZMod Q} {D E : ℝ}
include M
lemma gauss_bound (hc : χ.FactorsThrough B) : ‖gauss χ‖ ≤ B := by
  let _ : Fact (1 < Q) := ⟨M.prime.one_lt.trans_le (Nat.le_of_dvd (NeZero.pos _) M.aux)⟩
  have hh : ¬p ∣ (1:ZMod Q).val := by rw [ZMod.val_one,Nat.dvd_one];exact M.prime.ne_one
  have h := lower_gauss M hc hh
  simpa [phaseSum,gauss,gaussSum,mul_comm] using h
lemma row_bound (hd : ¬p ∣ b.val) (hc : χ.FactorsThrough B) :
    ‖row b χ‖ ≤ (B:ℝ)^2 := by
  have hi : χ⁻¹.FactorsThrough B := by
    obtain ⟨h,η,rfl⟩ := hc
    exact ⟨h,η⁻¹,(map_inv _ η).symm⟩
  rw [row,norm_mul,sq]
  exact mul_le_mul (lower_gauss M hi hd) (gauss_bound M hi)
    (norm_nonneg _) (Nat.cast_nonneg _)
lemma lifts_card :
    (univ.filter (fun α : DirichletCharacter ℂ Q => α.FactorsThrough B)).card ≤ B := by
  let _ : NeZero B := ⟨M.base_pos.ne'⟩
  have h : univ.filter (fun α : DirichletCharacter ℂ Q => α.FactorsThrough B) ⊆
      univ.image (DirichletCharacter.changeLevel (R:=ℂ) M.base) := by
    intro α hα
    obtain ⟨h,η,rfl⟩ := (mem_filter.mp hα).2
    exact mem_image.mpr ⟨η,mem_univ _,rfl⟩
  have hn : Fintype.card (DirichletCharacter ℂ B) = B.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ B
  exact (card_le_card h).trans (card_image_le.trans (by rw [card_univ,hn];exact Nat.totient_le _))
def price (B Q : ℕ) (D E : ℝ) := (B:ℝ) * ((B:ℝ)^2 * D + Real.sqrt Q * B * E)
lemma discrepancy (h : N ∣ Q) (ξ : DirichletCharacter ℂ N)
    (hd : ¬p ∣ b.val) (F G : DirichletCharacter ℂ Q → ℂ)
    (hf : ∀ χ, ‖F χ‖ ≤ D) (hg : ∀ χ, ‖G χ‖ ≤ E)
    (hr : ∀ χ, χ.IsPrimitive → F χ = omega χ h ξ * G χ) :
    ‖(∑ χ, row b χ * F χ) - ∑ χ, reflected b h ξ χ * G χ‖ ≤ price B Q D E := by
  have hD := (norm_nonneg _).trans (hf 1)
  have hE := (norm_nonneg _).trans (hg 1)
  rw [← sum_sub_distrib,← sum_filter_of_ne (p:=fun χ : DirichletCharacter ℂ Q =>
    χ.FactorsThrough B) (by
      intro χ _ hn
      by_cases hc : χ.IsPrimitive
      · exact (hn (by rw [hr χ hc,← mul_assoc,row_reflect _ _ hc,sub_self])).elim
      apply lower_level M hc
      intro hv
      have hi : gauss χ⁻¹ = 0 := by
        rw [← norm_eq_zero]
        exact (DirichletCharacter.norm_gaussSum_inv (χ:=χ) stdAddChar).trans (norm_eq_zero.mpr hv)
      exact hn (by rw [row,hi,mul_zero,zero_mul,reflected,hv,mul_zero,mul_zero,zero_mul,sub_self]))]
  apply (norm_sum_le _ _).trans
  refine (sum_le_card_nsmul _ _ ((B:ℝ)^2 * D + Real.sqrt Q * B * E) ?_).trans ?_
  · intro χ hχ
    have hc := (mem_filter.mp hχ).2
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul (row_bound M hd hc) (hf χ) (norm_nonneg _) (by positivity)
    rw [norm_mul]
    exact mul_le_mul ((reflected_norm h ξ b).trans (mul_le_mul_of_nonneg_left
      (gauss_bound M hc) (Real.sqrt_nonneg _))) (hg χ) (norm_nonneg _) (by positivity)
  rw [nsmul_eq_mul,price]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast lifts_card M) (by positivity)
end GLPrime.Eisen.Delta
end
end

-- Delta.Series
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
variable {f : ℕ → ℂ} {G : Bool → ℕ → ℂ} {D E H : ℝ}
def twist (f : ℕ → ℂ) (χ : DirichletCharacter ℂ Q) := ∑' n, f n * χ n
def direct (b : ZMod Q) (f : ℕ → ℂ) :=
  ∑' n, f n * (mask (n:ZMod Q) * back b n)
def series (b : ZMod Q) (f : ℕ → ℂ) := ∑' n, f n * out b n
def hyp (b : ZMod Q) (χ : DirichletCharacter ℂ Q) := χ b * gauss χ
omit [NeZero Q] in
lemma twist_sum (χ : DirichletCharacter ℂ Q) (hf : Summable f) :
    Summable fun n => f n * χ n := by
  apply Summable.of_norm_bounded hf.norm
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (χ.norm_le_one _)
lemma direct_eq (b : ZMod Q) (hf : Summable f) :
    (∑ χ, row b χ * twist f χ) = phi Q * direct b f := by
  simp only [twist,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun χ _ => (twist_sum χ hf).mul_left (row b χ)),
    direct,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, mul_comm (phi Q),mul_assoc,← row_eq,mul_sum]
  exact sum_congr rfl (fun χ _ => by ring)
lemma series_eq (b : ZMod Q) (hf : Summable f) :
    (∑ χ, hyp b χ * twist f χ⁻¹) = phi Q * series b f := by
  simp only [twist,← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun χ _ => (twist_sum χ⁻¹ hf).mul_left (hyp b χ)),
    series,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← mul_assoc, mul_comm (phi Q),mul_assoc,← out_eq,mul_sum]
  exact sum_congr rfl (fun χ _ => by rw [hyp];ring)
def pair (b : ZMod Q) (G : Bool → ℕ → ℂ) :=
  (series b (G true) + series (-b) (G true)) / 2 +
  Complex.I * ((series b (G false) - series (-b) (G false)) / 2)
theorem split_twist (b : ZMod Q) (h : N ∣ Q) (ξ : DirichletCharacter ℂ N)
    (G : Bool → ℕ → ℂ) (χ : DirichletCharacter ℂ Q) :
    reflected b h ξ χ * twist (G (parity χ)) χ⁻¹ =
      scalar h ξ * ((hyp b χ * twist (G true) χ⁻¹ + hyp (-b) χ * twist (G true) χ⁻¹) / 2 +
        Complex.I * ((hyp b χ * twist (G false) χ⁻¹ - hyp (-b) χ * twist (G false) χ⁻¹) / 2)) := by
  rcases χ.even_or_odd with hh | hh
  · have he := hh.eval_neg χ b
    simp only [reflected,hyp,unitRoot,parity,decide_eq_true hh,ite_true,pow_zero,he]
    ring
  have he := hh.eval_neg χ b
  simp only [reflected,hyp,unitRoot,parity,decide_eq_false hh.not_even,Bool.false_eq_true,
    ite_false,pow_one,he]
  ring
theorem reflected_eq (b : ZMod Q) (h : N ∣ Q) (ξ : DirichletCharacter ℂ N)
    (hg : ∀ v, Summable (G v)) :
    (∑ χ, reflected b h ξ χ * twist (G (parity χ)) χ⁻¹) =
      scalar h ξ * (phi Q * pair b G) := by
  simp_rw [split_twist]
  rw [← mul_sum,sum_add_distrib,← sum_div,sum_add_distrib,← mul_sum,← sum_div,sum_sub_distrib,
    series_eq _ (hg true),series_eq _ (hg true),series_eq _ (hg false),series_eq _ (hg false),pair]
  ring
lemma pair_le (b : ZMod Q) (hs : ∀ v, ‖series b (G v)‖ ≤ H)
    (hs' : ∀ v, ‖series (-b) (G v)‖ ≤ H) :
    ‖pair b G‖ ≤ 2*H := by
  rw [pair]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,Complex.norm_I,one_mul,norm_div,norm_div,Complex.norm_ofNat]
  linarith [norm_add_le (series b (G true)) (series (-b) (G true)),
    norm_sub_le (series b (G false)) (series (-b) (G false)),hs true,hs false,hs' true,hs' false]
end GLPrime.Eisen.Delta
end
end

-- Delta.Apply
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Delta
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss phaseSum gauss_shift gauss_product gauss_ne square_neg)
open Adjoint (parity params A mark conductor)
open Zag (omega)
variable [NeZero Q] {B : ℕ} {ξ : DirichletCharacter ℂ N}
variable {f : ℕ → ℂ} {G : Bool → ℕ → ℂ} {D E H : ℝ}
open GLPrime.Smooth.Smoothed
variable (l : ℕ) (g : ℕ → ℂ)
def terms (T : ℂ → ℂ) (x t : ℝ) (n : ℕ) :=
  A l g n * sample T x t n
def base (x t : ℝ) := terms l g (fun _ => 1) x t
def dualAt (y t : ℝ) (v : Bool) := terms l g (transform (params l v)) y t
omit [NeZero Q] in
lemma twist_terms (χ : DirichletCharacter ℂ Q) (T : ℂ → ℂ) (x t : ℝ) :
    twist (terms l g T x t) χ = sumAt T (mark χ (A l g)) x t := by
  apply tsum_congr
  intro n
  rw [terms,mark,mul_right_comm]
lemma terms_sum (hg : Form N l ξ g) {T : ℂ → ℂ} (hT : Strip T) (x t : ℝ) :
    Summable (terms l g T x t) := by
  refine sumAt_summable hT ?_ (Adjoint.A_plain_sum l g hg (by norm_num)) x t
  exact LSeries.convolution_map_zero _ _
lemma base_sum (hg : Form N l ξ g) (x t : ℝ) : Summable (base l g x t) :=
  terms_sum l g hg one_strip x t
lemma dualAt_sum (hg : Form N l ξ g) (y t : ℝ) (v : Bool) :
    Summable (dualAt l g y t v) :=
  terms_sum l g hg (strip_transform _ (Adjoint.params_bound l v)) y t
theorem smooth_compare (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q)
    (M : Modulus B p Q) {b : ZMod Q} (hd : ¬p ∣ b.val) (x t : ℝ)
    (hf : ∀ χ : DirichletCharacter ℂ Q, ‖twist (base l g x t) χ‖ ≤ D)
    (hk : ∀ v, ∀ χ : DirichletCharacter ℂ Q, ‖twist (dualAt l g (conductor Q-x) (-t) v) χ‖ ≤ E) :
    ‖phi Q * direct b (base l g x t) -
      scalar h ξ * (phi Q * pair b (dualAt l g (conductor Q-x) (-t)))‖ ≤ price B Q D E := by
  have hq : 1 < Q := M.prime.one_lt.trans_le (Nat.le_of_dvd (NeZero.pos _) M.aux)
  let _ : Nontrivial (ZMod Q) := ZMod.nontrivial_iff.mpr hq.ne'
  rw [← direct_eq _ (base_sum l g hg _ _),← reflected_eq _ _ _ (dualAt_sum l g hg _ _)]
  refine discrepancy M h ξ hd _ _ hf (fun χ => hk _ _) ?_
  intro χ hc
  rw [base,dualAt,twist_terms,twist_terms]
  have h₁ := M.even.trans M.base
  exact Adjoint.smoothed χ l g hg h h₂ hc
    (nonquad hc h₁) x t
theorem transformed (hg : Form N l ξ g) (h : N ∣ Q) (h₂ : N^2 ∣ Q)
    (M : Modulus B p Q) {b : ZMod Q} (hd : ¬p ∣ b.val) (x t : ℝ)
    (hf : ∀ χ : DirichletCharacter ℂ Q, ‖twist (base l g x t) χ‖ ≤ D)
    (hk : ∀ v, ∀ χ : DirichletCharacter ℂ Q, ‖twist (dualAt l g (conductor Q-x) (-t) v) χ‖ ≤ E)
    (hs : ∀ v, ‖series b (dualAt l g (conductor Q-x) (-t) v)‖ ≤ H)
    (hs' : ∀ v, ‖series (-b) (dualAt l g (conductor Q-x) (-t) v)‖ ≤ H) :
    Q.totient * ‖direct b (base l g x t)‖ ≤ price B Q D E + Real.sqrt Q * (Q.totient * (2*H)) := by
  have he := smooth_compare l g hg h h₂ M hd x t hf hk
  have hu : ‖phi Q‖ = Q.totient := Complex.norm_natCast _
  rw [← hu,← norm_mul]
  refine (norm_le_norm_sub_add _ _).trans (add_le_add he ?_)
  rw [norm_mul,norm_mul,scalar_norm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (pair_le b hs hs') (norm_nonneg _))
    (Real.sqrt_nonneg _)
end GLPrime.Eisen.Delta
end
end

-- Periodic.Hyperbola
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
lemma counted (f : ℕ → ℂ) (n : ℕ) : count f n = ∑ m ∈ Ioc 0 n, f m := by
  rw [count,show Icc 1 n = Ioc 0 n by ext; simp [Nat.succ_le_iff]]
def short (f g : ℕ → ℂ) (n : ℕ) :=
  ∑ m ∈ Ioc 0 (Nat.sqrt n), f m * count g (n/m)
lemma short_eq (f g : ℕ → ℂ) (n : ℕ) :
    short f g n = ∑ i ∈ Ioc 0 n, ∑ j ∈ Ioc 0 n,
      if i ≤ Nat.sqrt n ∧ i*j ≤ n then f i*g j else 0 := by
  have he : Ioc 0 (Nat.sqrt n) = (Ioc 0 n).filter (· ≤ Nat.sqrt n) := by
    ext i
    simp only [mem_Ioc,mem_filter]
    have := Nat.sqrt_le_self n
    omega
  rw [short,he,sum_filter]
  refine sum_congr rfl fun i hi => ?_
  rw [counted,← GLPrime.Law.Mean.nested n (mem_Ioc.mp hi).1 g,mul_sum]
  by_cases h : i ≤ Nat.sqrt n <;> simp [h]
lemma square_eq (f g : ℕ → ℂ) (n : ℕ) :
    count f (Nat.sqrt n) * count g (Nat.sqrt n) =
      ∑ i ∈ Ioc 0 n, ∑ j ∈ Ioc 0 n, if i ≤ Nat.sqrt n ∧ j ≤ Nat.sqrt n then f i * g j else 0 := by
  have he : Ioc 0 (Nat.sqrt n) = (Ioc 0 n).filter (· ≤ Nat.sqrt n) := by
    ext i
    simp only [mem_Ioc,mem_filter]
    have := Nat.sqrt_le_self n
    omega
  rw [counted,counted,he,sum_filter,sum_filter,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i ≤ Nat.sqrt n <;> simp [h]
lemma hyperbola (f g : ℕ → ℂ) (n : ℕ) :
    count (LSeries.convolution (f) (g)) n = short f g n + short g f n - count f (Nat.sqrt n) * count g (Nat.sqrt n) := by
  rw [counted,LSeries.convolution_def,short_eq,short_eq,square_eq,sum_comm (f:=fun i j =>
    if i ≤ Nat.sqrt n ∧ i*j ≤ n then g i*f j else 0),← sum_add_distrib,← sum_sub_distrib]
  refine (Gain.conv_grid (H:=n) le_rfl (fun i j => f i*g j)).trans ?_
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_comm j i,mul_comm (g j)]
  by_cases h : i ≤ Nat.sqrt n
  · by_cases h' : j ≤ Nat.sqrt n
    · have he : i*j ≤ n := (Nat.mul_le_mul h h').trans (Nat.sqrt_le _)
      simp [h,h',he]
    simp [h,h']
  by_cases h' : j ≤ Nat.sqrt n
  · simp [h,h']
  have he : ¬i*j ≤ n := not_le.mpr ((Nat.lt_succ_sqrt n).trans_le
    (Nat.mul_le_mul (Nat.lt_of_not_ge h) (Nat.lt_of_not_ge h')))
  simp [h,h',he]
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Savings
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
def Fast (f : ℕ → ℂ) (η D : ℝ) :=
  ∀ n : ℕ, 0 < n → ‖count f n‖ ≤ D*(n:ℝ)^(1-η)
def Envelope (f : ℕ → ℂ) (η K : ℝ) :=
  ∀ n : ℕ, (∑ m ∈ Ioc 0 n, ‖f m‖ / (m:ℝ)^(1+η/2)) ≤ K
lemma small_ratio (hη : 0 < η) (h' : η ≤ 1) (hm : m ∈ Ioc 0 (Nat.sqrt n)) :
    ((n/m:ℕ):ℝ)^(1-η) ≤ (n:ℝ)^(1-η/4) / (m:ℝ)^(1+η/2) := by
  obtain ⟨hm,hle⟩ := mem_Ioc.mp hm
  have hn : 0 < n := (hm.trans_le hle).trans_le (Nat.sqrt_le_self n)
  have hh : (m:ℝ)^2 ≤ n := by exact_mod_cast Nat.le_sqrt'.mp hle
  have hv : ((n/m:ℕ):ℝ) ≤ n/(m:ℝ) := by
    exact (le_div_iff₀ (by positivity)).mpr (by exact_mod_cast Nat.div_mul_le_self n m)
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hv (sub_nonneg.mpr h')).trans ?_
  rw [Real.div_rpow (by positivity) (by positivity),le_div_iff₀ (by positivity),
    div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hs : (1+η/2) = ((2:ℕ):ℝ)*(3*η/4)+(1-η) := by norm_num;ring
  rw [hs,Real.rpow_add (by positivity : 0 < (m:ℝ)),Real.rpow_natCast_mul (by positivity),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have ht := Real.rpow_le_rpow (by positivity) hh (by positivity : 0 ≤ 3*η/4)
  exact (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)^(1-η))).trans_eq
    (by rw [← Real.rpow_add (by positivity)];congr 1;ring)
lemma short_bound (hη : 0 < η) (h' : η ≤ 1) (hD : 0 ≤ D)
    (hf : Envelope f η K) (hg : Fast g η D) (n : ℕ) :
    ‖short f g n‖ ≤ K*(D*(n:ℝ)^(1-η/4)) := by
  rw [short]
  apply (norm_sum_le _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf (Nat.sqrt n)) (by positivity))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  have hp := (mem_Ioc.mp hi).1
  have hh : i ≤ n := (mem_Ioc.mp hi).2.trans (Nat.sqrt_le_self n)
  rw [norm_mul]
  refine mul_le_mul_of_nonneg_left ((hg (n/i) (Nat.div_pos hh hp)).trans
    (mul_le_mul_of_nonneg_left (small_ratio hη h' hi) hD)) (norm_nonneg _) |>.trans_eq ?_
  ring
lemma common_bound (hη : 0 < η) (h' : η ≤ 1) (hD : 0 ≤ D)
    (hf : Fast f η D) (hg : Fast g η E) (hn : 0 < n) (hE : 0 ≤ E) :
    ‖count f (Nat.sqrt n) * count g (Nat.sqrt n)‖ ≤ D*E*(n:ℝ)^(1-η/4) := by
  rw [norm_mul]
  have hh := Nat.sqrt_pos.mpr hn
  refine (mul_le_mul (hf _ hh) (hg _ hh) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm,← Real.mul_rpow (by positivity) (by positivity)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact (Real.rpow_le_rpow (by positivity) (show (Nat.sqrt n:ℝ)*Nat.sqrt n ≤ n by
    exact_mod_cast Nat.sqrt_le n) (sub_nonneg.mpr h')).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by linarith))
lemma conv_bound (hη : 0 < η) (h' : η ≤ 1) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : Fast f η D) (hg : Fast g η E) (hf' : Envelope f η K) (hg' : Envelope g η R) :
    Fast (LSeries.convolution (f) (g)) (η/4) (K*E+R*D+D*E) := by
  intro n hn
  rw [hyperbola,add_mul,add_mul,mul_assoc K,mul_assoc R]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (short_bound hη h' hE hf' hg n) (short_bound hη h' hD hg' hf n)))
    (common_bound hη h' hD hf hg hn hE))
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Additive
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open scoped ZMod
variable [NeZero q]
def hat (F : ZMod q → ℂ) (u : ZMod q) := 𝓕 F u / q
theorem invert (F : ZMod q → ℂ) (n : ZMod q) :
    (∑ u : ZMod q, hat F u * stdAddChar (n*u)) = F n := by
  have h := congrFun (ZMod.dft_dft F) (-n)
  simp only [ZMod.dft_apply (𝓕 F),mul_neg,neg_neg,smul_eq_mul] at h
  rw [show (∑ u : ZMod q, hat F u * stdAddChar (n*u)) =
    (∑ u : ZMod q, stdAddChar (u*n) * 𝓕 F u) / q by
    rw [sum_div]
    exact sum_congr rfl (fun u _ => by rw [hat,mul_comm u n];ring)]
  rw [h,mul_div_cancel_left₀ _ (by exact_mod_cast NeZero.ne q : (q:ℂ) ≠ 0)]
theorem hat_le (F : ZMod q → ℂ) (h : ∀ u, ‖F u‖ ≤ K) (u : ZMod q) :
    ‖hat F u‖ ≤ K := by
  have hq : 0 < (q:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  rw [hat,norm_div,Complex.norm_natCast,div_le_iff₀ hq,ZMod.dft_apply]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ K ?_).trans_eq ?_)
  · intro v _
    rw [smul_eq_mul,norm_mul,Delta.norm_e,one_mul]
    exact h v
  rw [card_univ,ZMod.card,nsmul_eq_mul,mul_comm]
lemma finite_bound (F : ZMod q → ℂ) (h : ∀ u, ‖F u‖ ≤ 1)
    (f : ℕ → ℂ) (S : Finset ℕ) (hu : ∀ u : ZMod q,
    ‖∑ n ∈ S, f n * stdAddChar ((n:ZMod q)*u)‖ ≤ D) :
    ‖∑ n ∈ S, f n * F n‖ ≤ q * D := by
  have he : (∑ n ∈ S, f n * F n) =
      ∑ u : ZMod q, hat F u * ∑ n ∈ S, f n * stdAddChar ((n:ZMod q)*u) := by
    simp_rw [mul_sum]
    rw [sum_comm (s:=univ)]
    exact sum_congr rfl (fun n _ => by
      rw [← invert F n,mul_sum]
      exact sum_congr rfl (fun u _ => by ring))
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ D ?_).trans_eq ?_)
  · intro u _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hat_le F h _)).trans (hu u)
  rw [card_univ,ZMod.card,nsmul_eq_mul]
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Liouville
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GoldbachSubexp
open ArithmeticFunction (liouville)
def smallTwist (χ : DirichletCharacter ℂ q) (n : ℕ) := liu n * ticket χ n
lemma liu_phase [NeZero q] (u : ZMod q) (n : ℕ) :
    liu n * stdAddChar ((n:ZMod q)*u) =
      ((liouville n:ℝ):ℂ) * Complex.exp (2*Real.pi*Complex.I * (((n:ℝ)*(u.val/q:ℝ):ℝ):ℂ)) := by
  have ht := ZMod.stdAddChar_coe (N:=q) ((n:ℤ)*u.val)
  rw [Int.cast_mul,Int.cast_natCast,Int.cast_natCast,ZMod.natCast_zmod_val] at ht
  rw [ht,liu]
  push_cast
  congr 2
  ring
lemma liu_power :
    ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, ∀ [NeZero q], ∀ u : ZMod q, ∀ n : ℕ, 0 < n →
      ‖∑ i ∈ Icc 1 n, liu i * stdAddChar ((i:ZMod q)*u)‖ ≤ D*(n:ℝ)^(1-(1/8:ℝ)) := by
  obtain ⟨D,T,hD,_,he⟩ := Conjectures.NegMoments.ExpsumUniformGrhClosure grh_goldbach
  have hh := (isLittleO_log_rpow_rpow_atTop (3/4:ℝ)
    (by norm_num : (0:ℝ) < 1/8)).bound zero_lt_one
  obtain ⟨Y,hY⟩ := eventually_atTop.mp (hh.and ((eventually_ge_atTop T).and (eventually_ge_atTop 1)))
  have hp := (hY Y le_rfl).2.2
  refine ⟨max Y D,lt_max_of_lt_right hD,?_⟩
  intro q hq u n hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  by_cases h : Y ≤ n
  · obtain ⟨hm,hnT,_⟩ := hY n h
    simp only [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn') _),
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),one_mul] at hm
    have hb := (he n (u.val/q) hnT).2
    rw [Nat.floor_natCast] at hb
    simp_rw [liu_phase]
    refine hb.trans ?_
    rw [mul_assoc]
    refine (mul_le_mul (le_max_right Y D) (mul_le_mul_of_nonneg_left hm (by positivity))
      (mul_nonneg (by positivity) (Real.rpow_nonneg (Real.log_nonneg hn') _)) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by positivity)]
    norm_num
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro i _
    rw [norm_mul,Delta.norm_e,mul_one]
    exact Adjoint.liu_norm i
  rw [Nat.card_Icc,Nat.add_sub_cancel,nsmul_eq_mul,mul_one]
  exact ((le_of_not_ge h).trans (le_max_left _ _)).trans
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hn' (by norm_num)))
lemma liu_ticket : ∃ D : ℝ, 0 < D ∧ ∀ q : ℕ, 0 < q → ∀ χ : DirichletCharacter ℂ q,
    Fast (smallTwist χ) (1/8) ((q:ℝ)*D) := by
  obtain ⟨D,hD,h⟩ := liu_power
  refine ⟨D,hD,?_⟩
  intro q hq χ n hn
  let _ : NeZero q := ⟨hq.ne'⟩
  let F : ZMod q → ℂ := fun x => if χ = 1 then 1 else χ x
  have hv (x) : ‖F x‖ ≤ 1 := by
    dsimp [F]
    split
    · simp
    exact χ.norm_le_one x
  rw [count,mul_assoc]
  exact finite_bound F hv liu _ (fun u => h q u n hn)
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Center
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open Adjoint (squareIndicator)
variable (k : ℕ) (f : ℕ → ℂ)
def centered (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  second k f ψ n - (constant k f ψ:ℂ)
def adj (ψ : DirichletCharacter ℂ q) (n : ℕ) :=
  A k f n * ticket ψ n
lemma ticket_mul (ψ : DirichletCharacter ℂ q) (m n : ℕ) :
    ticket ψ (m*n) = ticket ψ m * ticket ψ n := by
  by_cases h : ψ = 1 <;> simp [ticket,h]
lemma adj_conv (ψ : DirichletCharacter ℂ q) :
    adj k f ψ = LSeries.convolution (smallTwist ψ) (second k f ψ) := by
  funext n
  simp only [adj,A,LSeries.convolution_def,sum_mul,smallTwist,second,weights]
  refine sum_congr rfl fun ⟨i,j⟩ hi => ?_
  have he : i*j = n := (Nat.mem_divisorsAntidiagonal.mp hi).1
  rw [← he,ticket_mul]
  ring
lemma square_sum (n : ℕ) :
    (∑ d ∈ n.divisorsAntidiagonal, liu d.1) = (squareIndicator n:ℂ) := by
  rw [Nat.sum_divisorsAntidiagonal (fun i _ => liu i),← Adjoint.liouville_zeta,
    ArithmeticFunction.coe_mul_zeta_apply,Int.cast_sum]
  rfl
lemma adj_centered (ψ : DirichletCharacter ℂ q) (n : ℕ) :
    adj k f ψ n = (LSeries.convolution (smallTwist ψ) (centered k f ψ)) n +
      (constant k f ψ:ℂ)*(squareIndicator n:ℂ) := by
  rw [adj_conv,LSeries.convolution_def,LSeries.convolution_def]
  simp only [centered,mul_sub,sum_sub_distrib,← sum_mul]
  rw [sub_add_eq_add_sub,eq_sub_iff_add_eq,add_right_inj]
  by_cases h : ψ = 1
  · simp only [smallTwist,ticket,h,ite_true,mul_one,square_sum]
    ring
  simp [constant,h]
lemma square_bound (n : ℕ) :
    ‖∑ i ∈ Icc 1 n, (squareIndicator i:ℂ)‖ ≤ (Nat.sqrt n:ℝ) := by
  let s := (Icc 1 n).filter IsSquare
  have he : (∑ i ∈ Icc 1 n, (squareIndicator i:ℂ)) = s.card := by
    rw [show (s.card:ℂ) = ∑ _i ∈ s, (1:ℂ) by simp]
    dsimp [s]
    rw [sum_filter]
    refine sum_congr rfl fun i hi => ?_
    rw [Adjoint.squareIndicator_apply (Nat.ne_of_gt (mem_Icc.mp hi).1)]
    split <;> simp_all
  have hs : s ⊆ (Icc 1 (Nat.sqrt n)).image (fun i => i*i) := by
    intro i hi
    obtain ⟨hi,v,hv⟩ := mem_filter.mp hi
    rw [mem_Icc,hv] at hi
    exact mem_image.mpr ⟨v,mem_Icc.mpr
      ⟨Nat.pos_of_mul_pos_left hi.1,Nat.le_sqrt.mpr hi.2⟩,hv.symm⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hh
  rw [he,Complex.norm_natCast]
  exact_mod_cast hh
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Absolute
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
lemma Fast.weaken (hf : Fast f η D) (hD : 0 ≤ D) (hd : ρ ≤ η) (hh : D ≤ E) :
    Fast f ρ E := by
  intro n hn
  exact (hf n hn).trans (mul_le_mul hh (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
    (by linarith)) (by positivity) (hD.trans hh))
lemma envelope_exists (hf : Form N k ξ f) (hη : 0 < η) (hD : 1 ≤ D) :
    ∃ K : ℝ, 0 < K ∧ ∀ g : ℕ → ℂ,
      (∀ n, ‖g n‖ ≤ D * (1+wt k f n)) → Envelope g η K := by
  let W (n : ℕ) := ((1+wt k f n:ℝ):ℂ)
  have hw (n : ℕ) : ‖W n‖ = 1+wt k f n := by
    rw [Complex.norm_real,Real.norm_of_nonneg (by have := wt_nonneg (k:=k) (a:=f) n;positivity)]
  let s : ℂ := ((1+η/2:ℝ):ℂ)
  have hs : 1 < s.re := by rw [Complex.ofReal_re];linarith
  have hv := (abs_conv hf (fun i => (hw i).le) hs).norm
  have hp : 0 ≤ ∑' i, ‖LSeries.term W s i‖ := tsum_nonneg (fun i => norm_nonneg (LSeries.term W s i))
  refine ⟨D*(∑' i, ‖LSeries.term W s i‖)+1,by positivity,fun g hg n => ?_⟩
  refine le_trans ?_ (le_add_of_nonneg_right zero_le_one)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hv.sum_le_tsum (Ioc 0 n) (fun i _ => norm_nonneg _)) (by linarith : 0 ≤ D))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [LSeries.norm_term_eq,ite_eq_right (mem_Ioc.mp hi).1.ne',hw,← mul_div_assoc,
    show s.re = 1+η/2 from Complex.ofReal_re _]
  exact div_le_div_of_nonneg_right (hg i) (by positivity)
lemma constant_le (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ q) :
    ‖(constant k f ψ:ℂ)‖ ≤ DM.mass k f := by
  have hh := DM.mass_pos hf
  rw [constant]
  split <;> simp [hh.le,abs_of_nonneg]
lemma envelopes (hf : Form N k ξ f) (hη : 0 < η) :
    ∃ K : ℝ, 0 < K ∧ ∀ q : ℕ, ∀ ψ : DirichletCharacter ℂ q,
      Envelope (smallTwist ψ) η K ∧ Envelope (centered k f ψ) η K := by
  have hp := DM.mass_pos hf
  obtain ⟨K,hK,h⟩ := envelope_exists hf hη (show 1 ≤ DM.mass k f + 1 by linarith)
  refine ⟨K,hK,fun q ψ => ⟨h _ (fun n => ?_),h _ (fun n => ?_)⟩⟩
  · rw [smallTwist,norm_mul]
    refine ((mul_le_of_le_one_right (norm_nonneg _) (ticket_le ψ n)).trans (Adjoint.liu_norm n)).trans ?_
    exact one_le_mul_of_one_le_of_one_le (by linarith) (le_add_of_nonneg_right (wt_nonneg _))
  rw [centered]
  refine (norm_sub_le _ _).trans ((add_le_add (second_le _ _ _ _) (constant_le hf ψ)).trans ?_)
  nlinarith [wt_nonneg (k:=k) (a:=f) n]
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Tickets
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
lemma centered_fast (ψ : DirichletCharacter ℂ q)
    (hs : Saving (second k f ψ) (constant k f ψ) η D) :
    Fast (centered k f ψ) η D := by
  intro n hn
  rw [show count (centered k f ψ) n =
    count (second k f ψ) n - (constant k f ψ:ℂ)*n by
    rw [GLPrime.Line.Series.shift_eq,counted];rfl]
  exact hs.bound n hn
lemma attach_squares (hf : Form N k ξ f) (ψ : DirichletCharacter ℂ q)
    (hη : η ≤ 1/2) (hh : Fast (LSeries.convolution (smallTwist ψ) (centered k f ψ)) η D) :
    Fast (adj k f ψ) η (D+DM.mass k f) := by
  intro n hn
  have he : count (adj k f ψ) n =
      count (LSeries.convolution (smallTwist ψ) (centered k f ψ)) n +
      (constant k f ψ:ℂ) * ∑ i ∈ Icc 1 n, (Adjoint.squareIndicator i:ℂ) := by
    simp_rw [count,adj_centered,sum_add_distrib,← mul_sum]
  rw [he,add_mul]
  refine (norm_add_le _ _).trans (add_le_add (hh n hn) ?_)
  rw [norm_mul]
  refine mul_le_mul (constant_le hf ψ) ((square_bound n).trans ?_) (norm_nonneg _) (DM.mass_pos hf).le
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : 1 ≤ (n:ℝ)) (by linarith : 1/2 ≤ 1-η))
  rw [← Real.sqrt_eq_rpow,Real.le_sqrt (by positivity) (by positivity)]
  exact_mod_cast Nat.sqrt_le' n
lemma tickets (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ η D : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 0 < D ∧
      ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
        Fast (adj k f ψ) η (D*(q:ℝ)^2) := by
  obtain ⟨R,hR,h⟩ := liu_ticket
  obtain ⟨ρ,E,hρ,_,hE,h'⟩ := second_saving hf hn
  let η := min ρ (1/8)
  have hη : 0 < η := by dsimp [η];positivity
  have hv : η ≤ 1/8 := min_le_right _ _
  obtain ⟨K,hK,ha⟩ := envelopes hf hη
  have hp := DM.mass_pos hf
  refine ⟨η/4,K*(E*2)+K*R+R*(E*2)+DM.mass k f,by positivity,by linarith,by positivity,?_⟩
  intro q hq ψ
  have hq' : 1 ≤ (q:ℝ) := by exact_mod_cast hq
  have hq'' : (q:ℝ) ≤ (q:ℝ)^2 := by nlinarith
  have ht := (h q hq ψ).weaken (by positivity) hv (le_refl _)
  have hu := (centered_fast ψ (h' q hq ψ)).weaken (by positivity : 0 ≤ E*(q+1))
    (min_le_left ρ (1/8)) (show E*(q+1) ≤ E*2*q by nlinarith)
  have hb := conv_bound hη (by linarith) (by positivity) (by positivity) ht hu
    (ha q ψ).1 (ha q ψ).2
  refine (attach_squares hf ψ (by linarith) hb).weaken (by positivity) le_rfl ?_
  have h₁ := mul_le_mul_of_nonneg_left hq'' (by positivity : 0 ≤ K*(E*2)+K*R)
  have h₂ := mul_le_mul_of_nonneg_left (hq'.trans hq'') hp.le
  linarith
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Local
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
open ArithmeticFunction (liouville_apply liouville_apply_mul liouville_apply_one
  cardFactors_apply_prime_pow IsMultiplicative)
open GLPrime.Line.Series (normalized_rec abs_power prime_bound)
open GLPrime.Line.Satake (P)
variable (k : ℕ) (f : ℕ → ℂ) (hf : Form N k ξ f)
def liuFun : ArithmeticFunction ℂ := ⟨liu,by simp [liu]⟩
def weightFun (hf : Form N k ξ f) : ArithmeticFunction ℂ := ⟨weights k f,by simp [weights,hf.zero_wt]⟩
lemma liuFun_mul : IsMultiplicative liuFun := by
  refine ⟨by simp [liuFun,liu,liouville_apply_one],fun {m n} _ => ?_⟩
  simp [liuFun,liu,liouville_apply_mul]
include hf
lemma weightFun_mul : IsMultiplicative (weightFun k f hf) := by
  refine ⟨by simp [weightFun,weights,hf.one_wt],fun {m n} h => ?_⟩
  simp [weightFun,weights,hf.mul_wt _ _ h]
lemma A_af : A k f = ⇑(liuFun * weightFun k f hf) :=
  ArithmeticFunction.coe_mul liuFun (weightFun k f hf)
lemma A_mul (hm : m.Coprime n) : A k f (m*n) = A k f m * A k f n := by
  rw [A_af k f hf]
  exact (liuFun_mul.mul (weightFun_mul k f hf)).map_mul_of_coprime hm
lemma A_one : A k f 1 = 1 := by
  rw [A_af k f hf]
  exact (liuFun_mul.mul (weightFun_mul k f hf)).1
omit hf in
lemma liu_prime (hp : p.Prime) : liu p = -1 := by
  have hh : ArithmeticFunction.cardFactors p = 1 := by simpa using (cardFactors_apply_prime_pow hp : ArithmeticFunction.cardFactors (p^1) = 1)
  rw [liu,liouville_apply hp.ne_zero,hh]
  norm_num
omit hf in
lemma A_step (hp : p.Prime) (j : ℕ) :
    A k f (p^(j+1)) = weights k f (p^(j+1)) - A k f (p^j) := by
  simp only [A,LSeries.convolution_def,
    Nat.sum_divisorsAntidiagonal (fun i j => liu i * weights k f j),Nat.sum_divisors_prime_pow hp]
  rw [sum_range_succ',pow_zero,Nat.div_one,show liu 1 = 1 by simp [liu,liouville_apply_one],
    one_mul,sub_eq_add_neg,add_comm,← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [pow_succ,pow_succ,Nat.mul_div_mul_right _ _ hp.pos,show liu (p^i*p) = liu (p^i)*liu p by
    simp [liu,liouville_apply_mul],liu_prime hp]
  ring
lemma wt_good (hp : p.Prime) (h : ¬p ∣ N) (j : ℕ) :
    weights k f (p^j) = ((GLPrime.Line.Satake.P (HolShift.absolute k f p) j : ℂ))^2 := by
  change (↑((HolShift.absolute k f (p^j))^2):ℂ) = _
  rw [abs_power hf hp h, sq_abs, Complex.ofReal_pow]
lemma wt_bad (hp : p.Prime) (h : p ∣ N) (j : ℕ) :
    weights k f (p^(j+1)) = weights k f p * weights k f (p^j) := by
  cases j with
  | zero => simp [weights,hf.one_wt]
  | succ i =>
    have he : ξ p = 0 := MulChar.map_nonunit _ (by
      rw [ZMod.isUnit_iff_coprime,hp.coprime_iff_not_dvd];exact not_not.mpr h)
    simp [weights,wt,normalized_rec hf hp,he,mul_pow]
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Recurrence
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
open ArithmeticFunction (liouville_apply liouville_apply_mul liouville_apply_one
  cardFactors_apply_prime_pow IsMultiplicative)
open GLPrime.Line.Series (normalized_rec abs_power prime_bound)
variable (k : ℕ) (f : ℕ → ℂ) (hf : Form N k ξ f)
def a₁ (p : ℕ) := weights k f p - 1
def a₂ (N p : ℕ) := if p ∣ N then weights k f p else -a₁ k f p
def a₃ (N p : ℕ) : ℂ := if p ∣ N then 0 else 1
include hf
lemma wt_second (hp : p.Prime) :
    weights k f (p^2) = a₁ k f p * weights k f p + a₂ k f N p := by
  by_cases h : p ∣ N
  · rw [wt_bad k f hf hp h 1,pow_one,a₁,a₂,ite_eq_left h];ring
  have hw := wt_good k f hf hp h 1
  rw [pow_one] at hw
  rw [wt_good k f hf hp h,a₂,ite_eq_right h,a₁,hw]
  simp only [GLPrime.Line.Satake.P,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  ring
lemma wt_recur (hp : p.Prime) (j : ℕ) :
    weights k f (p^(j+3)) = a₁ k f p * weights k f (p^(j+2)) +
      a₂ k f N p * weights k f (p^(j+1)) + a₃ N p * weights k f (p^j) := by
  by_cases h : p ∣ N
  · rw [wt_bad k f hf hp h (j+2),wt_bad k f hf hp h (j+1),
      a₂,a₃,a₁,ite_eq_left h,ite_eq_left h];ring
  have hw := wt_good k f hf hp h 1
  rw [pow_one] at hw
  simp only [a₂,a₃,a₁,ite_eq_right h,wt_good k f hf hp h,hw]
  simp only [GLPrime.Line.Satake.P]
  push_cast
  ring
lemma A_prime (hp : p.Prime) : A k f p = a₁ k f p := by
  simpa only [a₁,Nat.zero_add,pow_one,pow_zero,A_one k f hf] using A_step k f hp 0
lemma A_two (hp : p.Prime) :
    A k f (p^2) = a₁ k f p * A k f p + a₂ k f N p := by
  rw [A_step k f hp 1,pow_one,wt_second k f hf hp,A_prime k f hf hp,a₁]
  ring
omit hf in
lemma wt_pair (hp : p.Prime) (j : ℕ) :
    weights k f (p^(j+1)) = A k f (p^(j+1)) + A k f (p^j) :=
  (sub_eq_iff_eq_add.mp (A_step k f hp j).symm)
lemma A_recur (hp : p.Prime) (j : ℕ) :
    A k f (p^(j+3)) = a₁ k f p * A k f (p^(j+2)) +
      a₂ k f N p * A k f (p^(j+1)) + a₃ N p * A k f (p^j) := by
  induction j with
  | zero =>
    rw [A_step k f hp 2,wt_recur k f hf hp 0,wt_pair k f hp 1,wt_pair k f hp 0,
      pow_zero,pow_one,show weights k f 1 = 1 by simp [weights,hf.one_wt],A_one k f hf]
    linear_combination -(A_two k f hf hp)
  | succ j ih =>
    rw [A_step k f hp (j.succ+2),wt_recur k f hf hp j.succ,wt_pair k f hp (j+2),
      wt_pair k f hp (j+1),wt_pair k f hp j]
    linear_combination -ih
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Dilation
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
open ArithmeticFunction (liouville_apply liouville_apply_mul liouville_apply_one
  cardFactors_apply_prime_pow IsMultiplicative)
open GLPrime.Line.Series (normalized_rec abs_power prime_bound)
variable (k : ℕ) (f : ℕ → ℂ) (hf : Form N k ξ f)
def cut (g : ℕ → ℂ) (d n : ℕ) := if d ∣ n then g (n/d) else 0
def Cubic (g : ℕ → ℂ) (K : ℝ) :=
  ∀ p : ℕ, p.Prime → ∃ a b c : ℂ, ‖a‖ ≤ K ∧ ‖b‖ ≤ K ∧ ‖c‖ ≤ K ∧
    ∀ n : ℕ, 0 < n → g (p*n) = a * g n + b * cut g p n + c * cut g (p^2) n
lemma cut_dvd (g : ℕ → ℂ) {d : ℕ} (hd : 0 < d) (n : ℕ) : cut g d (d*n) = g n := by
  rw [cut,ite_eq_left (dvd_mul_right _ _),Nat.mul_div_cancel_left _ hd]
include hf
lemma A_dilation (hp : p.Prime) (hn : 0 < n) :
    A k f (p*n) = a₁ k f p * A k f n + a₂ k f N p * cut (A k f) p n +
      a₃ N p * cut (A k f) (p^2) n := by
  obtain ⟨j,v,hv,rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' p hp.ne_one
  have hc := hp.coprime_iff_not_dvd.mpr hv
  match j with
  | 0 =>
    have hh : ¬ p^2 ∣ v := mt (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0))) hv
    rw [pow_zero,one_mul,A_mul k f hf hc,A_prime k f hf hp,cut,cut,ite_eq_right hv,ite_eq_right hh]
    ring
  | 1 =>
    have hh : ¬ p^2 ∣ p*v := by rw [sq,Nat.mul_dvd_mul_iff_left hp.pos];exact hv
    rw [pow_one,← mul_assoc,← sq,A_mul k f hf (hc.pow_left 2),A_two k f hf hp,
      A_mul k f hf hc,cut_dvd _ hp.pos,cut,ite_eq_right hh]
    ring
  | j+2 =>
    have hs : cut (A k f) p (p^(j+2)*v) = A k f (p^(j+1)*v) := by
      rw [pow_succ' p (j+1),mul_assoc,cut_dvd _ hp.pos]
    have ht : cut (A k f) (p^2) (p^(j+2)*v) = A k f (p^j*v) := by
      rw [show p^(j+2) = p^2*p^j by rw [pow_add,mul_comm],mul_assoc,cut_dvd _ (pow_pos hp.pos 2)]
    rw [hs,ht,← mul_assoc,← pow_succ',A_mul k f hf (hc.pow_left (j+3)),
      A_mul k f hf (hc.pow_left (j+2)),A_mul k f hf (hc.pow_left (j+1)),
      A_mul k f hf (hc.pow_left j),A_recur k f hf hp]
    ring
lemma A_cubic : ∃ K : ℝ, 1 ≤ K ∧ Cubic (A k f) K := by
  obtain ⟨H,hH,h⟩ := prime_bound hf
  refine ⟨H+1,by linarith,fun p hp => ⟨a₁ k f p,a₂ k f N p,a₃ N p,?_,?_,?_,fun n hn =>
    A_dilation k f hf hp hn⟩⟩
  · rw [a₁,weights]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _),norm_one]
    exact add_le_add_left (h p hp) _
  · have hw : ‖weights k f p‖ ≤ H := by
      rw [weights,Complex.norm_real,Real.norm_of_nonneg (wt_nonneg _)]
      exact h p hp
    rw [a₂,a₁]
    split
    · linarith
    rw [norm_neg]
    exact (norm_sub_le _ _).trans (by rw [norm_one];linarith)
  rw [a₃]
  split <;> simp <;> linarith
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
variable [NeZero q] (F : ZMod q → ℂ)
def hatM (ψ : DirichletCharacter ℂ q) :=
  (∑ u : (ZMod q)ˣ, F u * ψ ((u:ZMod q)⁻¹)) / (q.totient:ℂ)
def proj (u : ZMod q) :=
  ∑ ψ : DirichletCharacter ℂ q, hatM F ψ * (if ψ = 1 then 1 else ψ u)
lemma hatM_bound (hF : ∀ u, ‖F u‖ ≤ 1) (ψ : DirichletCharacter ℂ q) : ‖hatM F ψ‖ ≤ 1 := by
  have hq := Nat.totient_pos.mpr (NeZero.pos q)
  rw [hatM,norm_div,Complex.norm_natCast,div_le_iff₀ (by positivity),one_mul]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ (1:ℝ) ?_).trans_eq ?_)
  · intro u _
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (ψ.norm_le_one _)).trans (hF _)
  simp [ZMod.card_units_eq_totient]
lemma proj_eq (u : ZMod q) (hu : IsUnit u) : proj F u = F u := by
  have hq : (q.totient:ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos q)).ne'
  have h (ψ : DirichletCharacter ℂ q) : (if ψ = 1 then 1 else ψ u) = ψ u := by
    split
    · subst ψ;rw [MulChar.one_apply hu]
    rfl
  simp only [proj,h,hatM,div_mul_eq_mul_div,← sum_div,sum_mul,mul_assoc]
  rw [div_eq_iff hq,sum_comm]
  simp_rw [← mul_sum,DirichletCharacter.sum_char_inv_mul_char_eq ℂ (Units.isUnit _)]
  rw [sum_eq_single hu.unit]
  · rw [IsUnit.unit_spec,ite_eq_left rfl]
  · intro v _ hv
    rw [ite_eq_right (show (v:ZMod q) ≠ u from fun h => hv (Units.ext h)),mul_zero]
  simp
lemma proj_bound (hF : ∀ u, ‖F u‖ ≤ 1) (u : ZMod q) : ‖proj F u‖ ≤ 1 := by
  by_cases hu : IsUnit u
  · rw [proj_eq F u hu]
    exact hF _
  rw [proj,sum_eq_single (1:DirichletCharacter ℂ q)]
  · rw [ite_eq_left rfl,mul_one]
    exact hatM_bound F hF _
  · intro ψ _ h
    rw [ite_eq_right h,MulChar.map_nonunit _ hu,mul_zero]
  simp
def evaluate (f : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Ioc 0 n, f i * F i
lemma proj_bound_sum (hF : ∀ u, ‖F u‖ ≤ 1) (n : ℕ) (hD : 0 ≤ D)
    (h : ∀ ψ : DirichletCharacter ℂ q, ‖count (fun i => f i * ticket ψ i) n‖ ≤ D) :
    ‖evaluate (proj F) f n‖ ≤ (q:ℝ)*D := by
  have he : evaluate (proj F) f n =
      ∑ ψ : DirichletCharacter ℂ q, hatM F ψ * count (fun i => f i * ticket ψ i) n := by
    simp only [evaluate,proj,counted,ticket,mul_sum]
    rw [sum_comm (s:=univ)]
    refine sum_congr rfl fun i _ => ?_
    exact sum_congr rfl fun ψ _ => by ring
  have hn : Fintype.card (DirichletCharacter ℂ q) = q.totient := by
    simpa only [Nat.card_eq_fintype_card] using
      DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ q
  rw [he]
  refine (norm_sum_le _ _).trans ((sum_le_card_nsmul _ _ D ?_).trans ?_)
  · intro ψ _
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hatM_bound F hF ψ)).trans (h ψ)
  rw [card_univ,hn,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.totient_le q) hD
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Partition
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
variable [NeZero q] (F : ZMod q → ℂ)
def first (x : ZMod q) := (x.val.gcd q).minFac
def part (p : ℕ) (x : ZMod q) : ℂ :=
  if first x = p then (F x - proj F x)/2 else 0
lemma part_bound (hF : ∀ u, ‖F u‖ ≤ 1) (p : ℕ) (x : ZMod q) : ‖part F p x‖ ≤ 1 := by
  rw [part]
  split
  · rw [norm_div,Complex.norm_ofNat]
    linarith [norm_sub_le (F x) (proj F x),proj_bound F hF x,hF x]
  simp
omit [NeZero q] in
lemma first_nat (n : ℕ) : first (n:ZMod q) = (n.gcd q).minFac := by
  rw [first,ZMod.val_natCast,(Nat.mod_modEq n q).gcd_eq]
lemma part_unit (x : ZMod q) (hx : IsUnit x) (p : ℕ) : part F p x = 0 := by
  simp [part,proj_eq F x hx]
lemma partition (n : ℕ) : F n = proj F n + 2 * ∑ p ∈ q.primeFactors, part F p n := by
  by_cases hu : IsUnit (n:ZMod q)
  · simp [proj_eq F n hu,part_unit F _ hu]
  have hg : n.gcd q ≠ 1 := by
    rwa [ZMod.isUnit_iff_coprime,Nat.coprime_iff_gcd_eq_one] at hu
  have hi : first (n:ZMod q) ∈ q.primeFactors := by
    rw [first_nat]
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hg,
      (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _),NeZero.ne _⟩
  simp only [part,sum_ite_eq,ite_eq_left hi]
  ring
def multiple (p : ℕ) (f : ℕ → ℂ) (n : ℕ) :=
  ∑ i ∈ Ioc 0 (n/p), f (p*i) * part F p (p*i:ℕ)
lemma multiple_eq (hp : 0 < p) (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, f i * part F p i) = multiple F p f n := by
  rw [← sum_filter_of_ne (p:=fun i => p ∣ i) (by
    intro i _ h
    have he : first (i:ZMod q) = p := by
      by_contra he
      exact h (by simp [part,he])
    rw [← he,first_nat]
    exact (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _))]
  exact DM.Mark.sum_multiples hp n (fun m _ => f m * part F p m)
lemma split_sum (f : ℕ → ℂ) (n : ℕ) :
    evaluate F f n = evaluate (proj F) f n + 2 * ∑ p ∈ q.primeFactors, multiple F p f n := by
  calc
    _ = ∑ i ∈ Ioc 0 n, (f i * proj F i + 2 * ∑ p ∈ q.primeFactors, f i * part F p i) := by
      refine sum_congr rfl fun i _ => ?_
      rw [← mul_sum,partition F i]
      ring
    _ = _ := by
      rw [sum_add_distrib,← mul_sum,sum_comm (t:=q.primeFactors)]
      refine congrArg (evaluate (proj F) f n + 2 * ·) (sum_congr rfl fun p hp => ?_)
      exact multiple_eq F (Nat.prime_of_mem_primeFactors hp).pos f n
def pull (p d : ℕ) (x : ZMod (q/p)) := part F p (p*(d*x.val):ℕ)
lemma pull_nat (hp : p ∣ q) (d i : ℕ) :
    pull F p d i = part F p (p*(d*i):ℕ) := by
  rw [pull,ZMod.val_natCast]
  have h := ((Nat.mod_modEq i (q/p)).mul_left d).mul_left' p
  rw [Nat.mul_div_cancel' hp] at h
  rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr h]
end GLPrime.Eisen.Periodic
end
end

-- Periodic.Recover
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
open GLPrime.Line.Series (abs_conv ticket_le second_le)
variable [NeZero q] (F : ZMod q → ℂ)
def Uniform (f : ℕ → ℂ) (q : ℕ) (η D : ℝ) :=
  ∀ G : ZMod q → ℂ, (∀ u, ‖G u‖ ≤ 1) → ∀ n : ℕ, ‖evaluate G f n‖ ≤ D*(n:ℝ)^(1-η)
lemma sum_cut (f : ℕ → ℂ) (hp : p ∣ q) (hd : 0 < d) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, cut f d i * part F p (p*i:ℕ)) = evaluate (pull F p d) f (n/d) := by
  simp only [cut,ite_mul,zero_mul,← sum_filter]
  rw [DM.Mark.sum_multiples hd n (fun i m => f m * part F p (p*i:ℕ))]
  simp only [evaluate,pull_nat F hp]
lemma reduce_multiple (hp : p.Prime) (hpq : p ∣ q) (hk : 1 ≤ K) (hf : Cubic f K)
    (hD : 0 ≤ D) (hη : η ≤ 1) (hF : ∀ u, ‖F u‖ ≤ 1)
    (hi : Uniform f (q/p) η D) (n : ℕ) :
    ‖multiple F p f n‖ ≤ 3*K*(D*(n:ℝ)^(1-η)) := by
  obtain ⟨a,b,c,ha,hb,hc,h⟩ := hf p hp
  have he : multiple F p f n =
      a * evaluate (pull F p 1) f (n/p/1) + b * evaluate (pull F p p) f (n/p/p) +
        c * evaluate (pull F p (p^2)) f (n/p/p^2) := by
    rw [← sum_cut F f hpq (by decide : 0 < 1),← sum_cut F f hpq hp.pos,
      ← sum_cut F f hpq (pow_pos hp.pos 2),mul_sum,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [h _ (mem_Ioc.mp hi).1,show cut f 1 i = f i by simp [cut]]
    ring
  have hbnd (d : ℕ) (z : ℂ) (hz : ‖z‖ ≤ K) :
      ‖z * evaluate (pull F p d) f (n/p/d)‖ ≤ K * (D*(n:ℝ)^(1-η)) := by
    rw [norm_mul]
    have hu : ∀ u, ‖pull F p d u‖ ≤ 1 := fun u => part_bound F hF p _
    refine mul_le_mul hz ((hi _ hu _).trans ?_) (norm_nonneg _) (by linarith)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast ((Nat.div_le_self (n/p) d).trans (Nat.div_le_self n p)))
      (sub_nonneg.mpr hη)) hD
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (hbnd _ a ha) (hbnd _ b hb))) (hbnd _ c hc)).trans_eq ?_)
  ring
omit [NeZero q] in
lemma scale_step (K : ℝ) (hK : 0 < K) :
    ∃ j : ℕ, 3 ≤ j ∧ ∀ q : ℕ, 12*K*(∑ p ∈ q.primeFactors, ((q/p:ℕ):ℝ)^j) ≤ (q:ℝ)^j := by
  let U := ∑' i : ℕ, 1/(i:ℝ)^2
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (12*K*U) (by norm_num : (1:ℝ) < 2)
  refine ⟨m+3,by omega,fun q => ?_⟩
  have he : (∑ p ∈ q.primeFactors, ((q/p:ℕ):ℝ)^(m+3)) ≤
      (q:ℝ)^(m+3) / 2^m * ∑ p ∈ q.primeFactors, 1/(p:ℝ)^2 := by
    rw [mul_sum]
    refine sum_le_sum fun p hp => ?_
    obtain ⟨hp,hpq,_⟩ := Nat.mem_primeFactors.mp hp
    have hq : (q:ℝ) = (p:ℝ) * ((q/p:ℕ):ℝ) := by exact_mod_cast (Nat.mul_div_cancel' hpq).symm
    have hv : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    rw [hq,mul_pow]
    have hh : (2:ℝ)^m * (p:ℝ)^2 ≤ (p:ℝ)^(m+3) := by
      rw [pow_add]
      exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hv _)
        (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ p) (by decide)) (by positivity) (by positivity)
    have hp' : 0 < (p:ℝ) := by linarith
    field_simp
    nlinarith [mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ ((q/p:ℕ):ℝ)^(m+3))]
  have ht : (∑ p ∈ q.primeFactors, 1/(p:ℝ)^2) ≤ U :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < (2:ℕ))).sum_le_tsum _
      (fun i _ => by positivity)
  refine (mul_le_mul_of_nonneg_left (he.trans (mul_le_mul_of_nonneg_left ht (by positivity)))
    (by positivity : 0 ≤ 12*K)).trans ?_
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hm.le (by positivity : 0 ≤ (q:ℝ)^(m+3))]
end GLPrime.Eisen.Periodic
end
end

-- Periodic.AP
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Periodic
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Line.Series (count Saving ticket second second_saving constant)
open OGP
open Adjoint (A mark liu weights)
variable {ξ : DirichletCharacter ℂ N} {f g : ℕ → ℂ}
variable {X Y T D E R H K c η ε ρ : ℝ}
lemma of_character_sums (hη : η ≤ 1) (hD : 0 < D) (hK : 1 ≤ K)
    (hf : Cubic f K)
    (h : ∀ q : ℕ, 0 < q → ∀ ψ : DirichletCharacter ℂ q,
      Fast (fun n => f n * ticket ψ n) η (D*(q:ℝ)^2)) :
    ∃ j : ℕ, ∀ q : ℕ, 0 < q → Uniform f q η (2*D*(q:ℝ)^j) := by
  obtain ⟨j,hj,hj'⟩ := scale_step K (by linarith)
  refine ⟨j,fun q => ?_⟩
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hq F hF n
    let _ : NeZero q := ⟨hq.ne'⟩
    by_cases hn : n = 0
    · rw [hn,evaluate]
      simp only [Ioc_self,sum_empty,norm_zero]
      positivity
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    have hu : ‖evaluate (proj F) f n‖ ≤ D*(q:ℝ)^j*(n:ℝ)^(1-η) := by
      refine (proj_bound_sum F hF n (by positivity : 0 ≤ D*(q:ℝ)^2*(n:ℝ)^(1-η))
        (fun ψ => h q hq ψ n hp)).trans ?_
      have hh := pow_le_pow_right₀ (by exact_mod_cast hq : (1:ℝ) ≤ q) hj
      have hv : (q:ℝ)^3 ≤ (q:ℝ)^j := hh
      nlinarith [mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ D*(n:ℝ)^(1-η))]
    have hm : 2 * ‖∑ p ∈ q.primeFactors, multiple F p f n‖ ≤
        D*(q:ℝ)^j*(n:ℝ)^(1-η) := by
      let V := (3*K)*(2*D)*(n:ℝ)^(1-η)
      have hs : ‖∑ p ∈ q.primeFactors, multiple F p f n‖ ≤
          V * ∑ p ∈ q.primeFactors, ((q/p:ℕ):ℝ)^j := by
        rw [mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)
        obtain ⟨hp,hpq,_⟩ := Nat.mem_primeFactors.mp hp
        have hq' := Nat.div_pos (Nat.le_of_dvd hq hpq) hp.pos
        refine (reduce_multiple F hp hpq hK hf (by positivity) hη hF
          (ih _ (Nat.div_lt_self hq hp.one_lt) hq') n).trans_eq ?_
        dsimp [V]
        ring
      refine (mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      dsimp [V]
      nlinarith [mul_le_mul_of_nonneg_right (hj' q) (by positivity : 0 ≤ D*(n:ℝ)^(1-η))]
    rw [split_sum]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,Complex.norm_ofNat]
    linarith
theorem periodic (hf : Form N k ξ f) (hn : ¬HolShift.HasCM f) :
    ∃ (η D : ℝ) (j : ℕ), 0 < η ∧ η ≤ 1/4 ∧ 0 < D ∧
      ∀ q : ℕ, 0 < q → Uniform (A k f) q η (D*(q:ℝ)^j) := by
  obtain ⟨η,D,hη,hη',hD,h⟩ := tickets hf hn
  obtain ⟨K,hK,hc⟩ := A_cubic k f hf
  obtain ⟨j,hj⟩ := of_character_sums (by linarith : η ≤ 1) hD hK hc h
  exact ⟨η,2*D,j,hη,hη',by positivity,hj⟩
end GLPrime.Eisen.Periodic
end
end

-- Smooth.KernelLipschitz
section
namespace GLPrime.Smooth.Dual
open Complex MeasureTheory Set Smoothed
open scoped ComplexConjugate
noncomputable section
theorem wave_lipschitz (t x y : ℝ) :
    ‖wave t x - wave t y‖ ≤ |t| * |x-y| := by
  rw [← Real.norm_eq_abs (x-y)]
  apply (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f':=fun z => wave t z * (t*I)) (fun z _ => (wave_diff t z).hasDerivWithinAt)
    _ (mem_univ y) (mem_univ x)
  intro z _
  rw [norm_mul,wave_norm,one_mul,norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
theorem line_packet (F : ℂ → ℂ) (x t v : ℝ) :
    Smoothed.packet F x t (line 0 v) =
      wave (v+t) x * (gauss v * F (line 0 v+t*I)) := by
  rw [Smoothed.packet,Smoothed.bump,wave,gauss,ofReal_exp,← mul_assoc,← exp_add]
  congr 2
  unfold line
  push_cast
  rw [zero_add,mul_pow,I_sq]
  ring
variable {d : ℕ} (a : Fin d → ℕ)
theorem line_change (x y t v : ℝ) :
    ‖Smoothed.packet (transform a) x t (line 0 v) -
        Smoothed.packet (transform a) y t (line 0 v)‖ ≤
      (1+|t|) * |x-y| * majorant 1 v := by
  have h : ‖transform a (line 0 v+t*I)‖ ≤ 1 := by
    simpa using transform_mid a (line 0 v+t*I) (by simp)
  have h₁ : |v+t| ≤ (1+|t|)*(1+|v|) := by
    nlinarith [abs_add_le v t,mul_nonneg (abs_nonneg t) (abs_nonneg v)]
  rw [line_packet,line_packet,← sub_mul,norm_mul,norm_mul,
    Complex.norm_of_nonneg (gauss_pos _).le]
  apply (mul_le_mul ((wave_lipschitz _ _ _).trans
    (mul_le_mul_of_nonneg_right h₁ (abs_nonneg _)))
    (mul_le_of_le_one_right (gauss_pos _).le h)
      (mul_nonneg (gauss_pos _).le (norm_nonneg _)) (by positivity)).trans_eq
  rw [majorant,pow_one]; ring
theorem kernel_change {D : ℕ} (ha : ∀ i, a i ≤ 24*D) (x y t : ℝ) :
    ‖kernel (transform a) x t - kernel (transform a) y t‖ ≤
      (1+|t|) * |x-y| * momentCost 1 := by
  have h₀ : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have h := strip_transform a ha
  rw [kernel,kernel,verticalInt,verticalInt,← integral_sub (h.integrable x t h₀)
    (h.integrable y t h₀),momentCost,← integral_const_mul]
  exact norm_integral_le_of_norm_le ((majorant_int _).const_mul _) (.of_forall (line_change a x y t))
theorem product_change {x x' y y' : ℂ} :
    ‖x*y - x'*y'‖ ≤ ‖x‖ * ‖y-y'‖ + ‖x-x'‖ * ‖y'‖ := by
  rw [show x*y - x'*y' = x*(y-y')+(x-x')*y' by ring,← norm_mul,← norm_mul]
  exact norm_add_le _ _
theorem log_dist {y z : ℝ} (hy : 0 < y) (hz : y ≤ z) :
    y * |Real.log y-Real.log z| ≤ |y-z| := by
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hy hz)),
    abs_of_nonpos (sub_nonpos.mpr hz),neg_sub,neg_sub,← Real.log_div (hy.trans_le hz).ne' hy.ne']
  apply (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
    (div_pos (hy.trans_le hz) hy)) hy.le).trans_eq
  field_simp
end
end GLPrime.Smooth.Dual
end

-- Osc.Abel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
lemma by_parts (f W : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Ioc 0 n, f i * W i) =
      count f n * W (n+1) + ∑ i ∈ Ioc 0 n, count f i * (W i - W (i+1)) := by
  induction n with
  | zero => simp [counted,Ioc_self]
  | succ n ih =>
    have he : count f (n+1) = count f n + f (n+1) := by
      rw [counted,counted,sum_Ioc_succ_top (Nat.zero_le n)]
    rw [sum_Ioc_succ_top (Nat.zero_le n),sum_Ioc_succ_top (Nat.zero_le n),ih,he]
    ring
def cost (η : ℝ) := 1 + ∑' i : ℕ, (i:ℝ)^(-1-η/2)
lemma cost_pos (η : ℝ) : 0 < cost η := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg fun i => by positivity)
lemma point_bound {i : ℕ} (h₀ : 0 < η) (hη : η ≤ 1/4) (hi : i ∈ Ioc 0 n) :
    (i:ℝ)^(1-η) * ((i:ℝ)^(-(1/2):ℝ)/i) ≤
      (n:ℝ)^(1/2-η/2) * (i:ℝ)^(-1-η/2) := by
  have hp : 0 < (i:ℝ) := by exact_mod_cast (mem_Ioc.mp hi).1
  have hv := Real.rpow_le_rpow hp.le (by exact_mod_cast (mem_Ioc.mp hi).2 : (i:ℝ) ≤ n)
    (by linarith : 0 ≤ 1/2-η/2)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hv (by positivity))
  rw [← mul_div_assoc,← Real.rpow_add hp,← Real.rpow_add hp,div_le_iff₀ hp,← Real.rpow_add_one hp.ne']
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (mem_Ioc.mp hi).1 : 1 ≤ (i:ℝ))
  linarith
lemma abel (hη : 0 < η) (hη' : η ≤ 1/4) (hD : 0 ≤ D) (hK : 0 ≤ K) (hf : Fast f η D)
    (hw : 0 < n → ‖w' (n+1)‖ ≤ K * (n:ℝ)^(-(1/2):ℝ))
    (hv : ∀ i ∈ Ioc 0 n, ‖w' i-w' (i+1)‖ ≤ K * ((i:ℝ)^(-(1/2):ℝ)/i)) :
    ‖∑ i ∈ Ioc 0 n, f i * w' i‖ ≤ D*K*(n:ℝ)^(1/2-η/2)*cost η := by
  by_cases hn : n = 0
  · rw [hn,Ioc_self,sum_empty,norm_zero]
    have := cost_pos η
    positivity
  have hp : 0 < n := Nat.pos_of_ne_zero hn
  rw [by_parts,cost,mul_add,mul_one]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    refine (mul_le_mul (hf n hp) (hw hp) (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_mul_mul_comm,← Real.rpow_add (by positivity : 0 < (n:ℝ))]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) (by linarith)) (by positivity)
  refine (norm_sum_le _ _).trans ?_
  have hs := Real.summable_nat_rpow.mpr (by linarith : -1-η/2 < -1)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum (Ioc 0 n) (fun i _ => by positivity)) (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun i hi => ?_
  rw [norm_mul]
  refine (mul_le_mul (hf i (mem_Ioc.mp hi).1) (hv i hi) (norm_nonneg _) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, mul_assoc (D*K)]
  exact mul_le_mul_of_nonneg_left (point_bound hη hη' hi) (by positivity)
end GLPrime.Eisen.Osc
end
end

-- Osc.Change
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Osc
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open GLPrime.Smooth GLPrime.Smooth.Smoothed GLPrime.Smooth.Dual
open GLPrime.Line.Series (count)
open OGP
open Adjoint (A params conductor)
open Periodic (Uniform Fast evaluate counted)
variable {ξ : DirichletCharacter ℂ N} {f g w' : ℕ → ℂ}
variable {X Y T D E R H K B U M c η ε ρ θ : ℝ}
theorem norm_raw (hn : 0 < n) :
    ‖raw n‖ = (n:ℝ)^(-(1/2):ℝ) := by
  rw [raw,Complex.norm_exp,Complex.div_ofNat_re,Complex.neg_re,Complex.ofReal_re,
    Real.rpow_def_of_pos (by positivity : 0 < (n:ℝ))]
  congr 1
  ring
lemma log_step (hn : 0 < n) : |Real.log n - Real.log (n+1:ℕ)| ≤ 1/(n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [le_div_iff₀ hp,mul_comm]
  refine (log_dist hp (by simp : (n:ℝ) ≤ ((n+1:ℕ):ℝ))).trans ?_
  simp
lemma raw_step (hn : 0 < n) :
    ‖raw n - raw (n+1)‖ ≤ (n:ℝ)^(-(1/2):ℝ)/n := by
  let d := (-Real.log n / 2) - (-Real.log (n+1:ℕ) / 2)
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 ≤ d := by
    dsimp [d];linarith [Real.log_le_log hp (by simp : (n:ℝ) ≤ ((n+1:ℕ):ℝ))]
  have hh : d ≤ 1/(n:ℝ) := by
    have hle := (neg_le_abs (Real.log n - Real.log (n+1:ℕ))).trans (log_step hn)
    exact le_trans (show d ≤ -(Real.log n - Real.log (n+1:ℕ)) by unfold d at hd ⊢;linarith) hle
  have he : raw (n+1) = raw n * (Real.exp (-d):ℂ) := by
    rw [raw,raw,Complex.ofReal_exp,← Complex.exp_add]
    congr 1
    dsimp [d]
    push_cast
    ring
  rw [he,← mul_one_sub,norm_mul,norm_raw hn,← Complex.ofReal_one,← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hd))),
    div_eq_mul_one_div _ (n:ℝ)]
  exact mul_le_mul_of_nonneg_left ((show 1 - Real.exp (-d) ≤ d by linarith [Real.add_one_le_exp (-d)]).trans hh) (by positivity)
def phase (l : ℕ) (v : Bool) (y t θ : ℝ) (n : ℕ) :=
  kernel (transform (params l v)) (y-Real.log n) t * wave θ n
def osc (l : ℕ) (v : Bool) (y t θ : ℝ) (n : ℕ) :=
  raw n * phase l v y t θ n
def variation (t θ H : ℝ) :=
  (1+|θ| * H) * momentCost 0 + (1+|t|)*momentCost 1
variable (l : ℕ) (v : Bool) (y t θ : ℝ)
lemma variation_le (hH : 0 ≤ H) : momentCost 0 ≤ variation t θ H := by
  rw [variation,add_mul,one_mul]
  have := momentCost_nn 0
  have := momentCost_nn 1
  exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
lemma phase_norm (n : ℕ) : ‖phase l v y t θ n‖ ≤ momentCost 0 := by
  rw [phase,norm_mul,wave_norm,mul_one]
  exact kernel_mid _ _ _
lemma phase_step (hn : 0 < n) (hH : (n:ℝ) ≤ H) :
    ‖phase l v y t θ n - phase l v y t θ (n+1)‖ ≤
      (|θ| * H * momentCost 0 + (1+|t|)*momentCost 1)/n := by
  rw [phase,phase]
  refine product_change.trans ?_
  rw [wave_norm,mul_one,add_div]
  refine add_le_add ?_ ?_
  · have hv : ‖wave θ n - wave θ (n+1:ℕ)‖ ≤ |θ| :=
      (wave_lipschitz θ _ _).trans (by simp)
    refine (mul_le_mul (kernel_mid _ _ _) hv (norm_nonneg _) (momentCost_nn 0)).trans ?_
    rw [le_div_iff₀ (by positivity)]
    have := momentCost_nn 0
    exact le_trans (le_of_eq (by ring : momentCost 0 * |θ| * n = |θ| * n * momentCost 0))
      (by gcongr)
  refine (kernel_change _ (Adjoint.params_bound l v) _ _ t).trans ?_
  rw [sub_sub_sub_cancel_left,abs_sub_comm,mul_right_comm]
  have := momentCost_nn 1
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (log_step hn) (by positivity)
end GLPrime.Eisen.Osc
end
end

-- Climb.Spacing
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def major (δ : ℝ) (j : ℕ) := 4 / (((j+1:ℕ):ℝ)^(2-δ))
lemma major_pos (δ : ℝ) (j : ℕ) : 0 < major δ j := by unfold major;positivity
lemma major_sum (hu : δ < 1) : Summable (major δ) :=
  ((summable_nat_add_iff 1).mpr <|
    Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2-δ)).mul_left 4 |>.congr
    (fun _ => by simp only [major,mul_one_div])
lemma row_major (hq : 0 < q) (hv : 0 < n)
    (h₀ : 0 ≤ δ) (hu : δ < 1) (_hc : 0 ≤ C) (hy : 0 ≤ Y) (hy₁ : Y ≤ C)
    (hy₂ : Y*n ≤ C*q) :
    Y^2*(n:ℝ)^δ ≤ C^2*(q:ℝ)^δ * major δ (n/q) := by
  have hp : (0:ℝ) < q := by positivity
  have hn : (0:ℝ) < n := by positivity
  by_cases ht : n < q
  · rw [major,Nat.div_eq_of_lt ht,zero_add,Nat.cast_one,Real.one_rpow,div_one]
    exact le_trans (mul_le_mul (pow_le_pow_left₀ hy hy₁ _) (Real.rpow_le_rpow hn.le
      (by exact_mod_cast ht.le : (n:ℝ) ≤ q) h₀) (by positivity) (by positivity))
        (le_mul_of_one_le_right (by positivity) (by norm_num))
  have hi : ((n/q+1:ℕ):ℝ)*q ≤ 2*n := by
    have hh := Nat.div_mul_le_self n q
    exact_mod_cast (show (n/q+1)*q ≤ 2*n by rw [add_mul,one_mul];omega)
  have ht' : ((n/q+1:ℕ):ℝ) ≤ 2*((n:ℝ)/q) := by rw [← mul_div_assoc,le_div_iff₀ hp];exact hi
  have hz := Real.rpow_le_rpow (by positivity) ht' (show 0 ≤ 2-δ by linarith)
  have h₂ : (2:ℝ)^(2-δ) ≤ 4 := by
    simpa using (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show 2-δ ≤ 2 by linarith)).trans_eq (by norm_num : (2:ℝ)^(2:ℝ) = 4)
  rw [Real.mul_rpow (by norm_num) (by positivity),Real.div_rpow hn.le hp.le] at hz
  rw [major,← mul_div_assoc,le_div_iff₀ (by positivity)]
  refine (mul_le_mul_of_nonneg_left (hz.trans (mul_le_mul_of_nonneg_right h₂
    (by positivity))) (by positivity : 0 ≤ Y^2*(n:ℝ)^δ)).trans ?_
  rw [Real.rpow_sub hn,Real.rpow_sub hp]
  norm_num
  have he := pow_le_pow_left₀ (by positivity) hy₂ 2
  rw [mul_pow,mul_pow] at he
  field_simp
  nlinarith
lemma row_sum (hu : δ < 1) (r : ℕ) (hs : ∀ n ∈ S, n % q = r) :
    ∑ n ∈ S, major δ (n/q) ≤ ∑' j, major δ j := by
  have hi : Set.InjOn (fun n : ℕ => n/q) S := by
    intro n hn k hk he
    have hv := Nat.mod_add_div n q
    rw [hs _ hn,show n/q = k/q from he,← hs _ hk,Nat.mod_add_div] at hv
    exact hv.symm
  rw [← sum_image hi]
  exact (major_sum hu).sum_le_tsum _ (fun j _ => (major_pos _ _).le)
end GLPrime.Eisen.Climb
end
end

-- Climb.Rows
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def row (q : ℕ) (v : ℕ → ℂ) (n k : ℕ) :=
  if n ≡ k [MOD q] then ‖v n‖*‖v k‖ else 0
def halfRow (q : ℕ) (δ : ℝ) (h : ℕ → ℝ) (n k : ℕ) :=
  if n ≡ k [MOD q] then h n * major δ (k/q) else 0
lemma half_bound (hu : δ < 1) (hh : ∀ n ∈ S, 0 ≤ h n) :
    ∑ n ∈ S, ∑ k ∈ S, halfRow q δ h n k ≤
      (∑ n ∈ S, h n) * ∑' j, major δ j := by
  rw [sum_mul]
  apply sum_le_sum
  intro n hn
  rw [show (∑ k ∈ S, halfRow q δ h n k) =
    h n * ∑ k ∈ S.filter (fun k => n ≡ k [MOD q]), major δ (k/q) by
      rw [mul_sum,sum_filter];rfl]
  exact mul_le_mul_of_nonneg_left (row_sum hu (n % q)
    (fun k hk => ((mem_filter.mp hk).2 : n ≡ k [MOD q]).symm)) (hh _ hn)
lemma coupled (hv : ∀ n ∈ S, ‖v n‖^2 ≤ K * (h n * major δ (n/q)))
    (hK : 0 ≤ K) (hh : ∀ n ∈ S, 0 ≤ h n) (hn : n ∈ S) (hk : k ∈ S) :
    2 * row q v n k ≤ K * (halfRow q δ h n k + halfRow q δ h k n) := by
  unfold row halfRow
  by_cases he : n ≡ k [MOD q]
  · rw [ite_eq_left he,ite_eq_left he,ite_eq_left he.symm]
    have hp := hh _ hn
    have ht := hh _ hk
    have hu := major_pos δ (k/q)
    have hl := major_pos δ (n/q)
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,mul_pow]
    have he := mul_le_mul (hv _ hn) (hv _ hk) (sq_nonneg _) (by positivity)
    nlinarith only [he,sq_nonneg (K*(h n * major δ (k/q) - h k * major δ (n/q)))]
  simp [he,mt Nat.ModEq.symm he]
lemma rows_bound (hu : δ < 1) (hv : ∀ n ∈ S, ‖v n‖^2 ≤ K * (h n * major δ (n/q)))
    (hK : 0 ≤ K) (hh : ∀ n ∈ S, 0 ≤ h n) :
    ∑ n ∈ S, ∑ k ∈ S, row q v n k ≤ K * ((∑ n ∈ S, h n) * ∑' j, major δ j) := by
  have he := sum_le_sum fun n hn => sum_le_sum fun k hk => coupled hv hK hh hn hk
  simp only [← mul_sum,sum_add_distrib] at he
  rw [sum_comm (f:=fun i j => halfRow q δ h j i)] at he
  linarith only [he,mul_le_mul_of_nonneg_left (half_bound (q:=q) hu hh) hK]
end GLPrime.Eisen.Climb
end
end

-- Climb.Projection
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (q : ℕ) [NeZero q]
def part (v : ℕ → ℂ) (S : Finset ℕ) (ψ : DirichletCharacter ℂ q) :=
  ∑ n ∈ S, ψ n * v n
omit [NeZero q] in
lemma part_prod (ψ : DirichletCharacter ℂ q) :
    conj (part q v S ψ) * part q v S ψ =
      ∑ n ∈ S, ∑ k ∈ S, conj (ψ n)*ψ k*(conj (v n)*v k) := by
  rw [part,map_sum,sum_mul]
  refine sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [map_mul]
  ring
lemma projection (v : ℕ → ℂ) (S : Finset ℕ) :
    ∑ ψ : DirichletCharacter ℂ q, ‖part q v S ψ‖^2 ≤
      q.totient * ∑ n ∈ S, ∑ k ∈ S, row q v n k := by
  have he : ∑ ψ : DirichletCharacter ℂ q, ‖part q v S ψ‖^2 =
      ‖∑ ψ : DirichletCharacter ℂ q, conj (part q v S ψ) * part q v S ψ‖ := by
    simp_rw [Complex.conj_mul',← Complex.ofReal_pow,← Complex.ofReal_sum,Complex.norm_real,
      Real.norm_of_nonneg (sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [he]
  simp_rw [part_prod]
  rw [sum_comm,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [sum_comm,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [← sum_mul,orthogonal,row]
  by_cases he : n.Coprime q ∧ n ≡ k [MOD q]
  · rw [ite_eq_left he,ite_eq_left he.2,norm_mul,norm_mul,Complex.norm_conj,Complex.norm_natCast]
  rw [ite_eq_right he,zero_mul,norm_zero]
  split <;> positivity
lemma count_chars : (univ : Finset (DirichletCharacter ℂ q)).card = q.totient := by
  rw [card_univ,← Nat.card_eq_fintype_card,
    DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
lemma projected_part (hu : δ < 1) (hv : ∀ n ∈ S, ‖v n‖^2 ≤ K * (h n * major δ (n/q)))
    (hK : 0 ≤ K) (hh : ∀ n ∈ S, 0 ≤ h n) (he : ∑ n ∈ S, h n ≤ E) :
    ∑ ψ : DirichletCharacter ℂ q, ‖part q v S ψ‖ ≤
      q.totient * √(K*(E*∑' j, major δ j)) := by
  have hq : 0 ≤ (q.totient:ℝ) := by positivity
  have hs := (sum_nonneg hh).trans he
  have ht : 0 ≤ ∑' j, major δ j := tsum_nonneg (fun j => (major_pos δ j).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq (q.totient:ℝ),mul_assoc]
  refine sq_sum_le_card_mul_sum_sq.trans ?_
  rw [count_chars]
  refine mul_le_mul_of_nonneg_left ((projection q v S).trans
    (mul_le_mul_of_nonneg_left ((rows_bound hu hv hK hh).trans ?_) hq)) hq
  gcongr
end GLPrime.Eisen.Climb
end
end

-- Climb.Spectrum
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
def weight (δ : ℝ) (f : ℕ → ℂ) (n : ℕ) := ‖f n‖^2/(n:ℝ)^(1+δ)
def Energy (δ : ℝ) (f : ℕ → ℂ) := Summable (weight δ f)
def mass (δ : ℝ) (f : ℕ → ℂ) := ∑' n, weight δ f n
lemma weight_nn (δ : ℝ) (f : ℕ → ℂ) (n : ℕ) : 0 ≤ weight δ f n := by
  unfold weight;positivity
lemma mass_nn (δ : ℝ) (f : ℕ → ℂ) : 0 ≤ mass δ f := tsum_nonneg (weight_nn δ f)
def total (δ : ℝ) (f : ℕ → ℂ) := √(mass δ f * ∑' j, major δ j)
lemma total_nn (δ : ℝ) (f : ℕ → ℂ) : 0 ≤ total δ f := Real.sqrt_nonneg _
lemma row_entry (h₀ : 0 ≤ δ) (hu : δ < 1) (hq : 0 < q) (hc : 0 ≤ C) (hf : f 0 = 0)
    (hv : ‖v n‖ ≤ C) (hw : ‖v n‖*n ≤ C*q) :
    ‖f n * (raw n * v n)‖^2 ≤ C^2 * (q:ℝ)^δ * (weight δ f n * major δ (n/q)) := by
  by_cases hn : n = 0
  · rw [hn,hf,zero_mul,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (mul_nonneg (weight_nn ..) (major_pos ..).le)
  have ht := Nat.pos_of_ne_zero hn
  have hp : 0 < (n:ℝ) := by positivity
  have he := row_major hq ht h₀ hu hc (norm_nonneg (v n)) hv hw
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left he (weight_nn δ f n)).trans_eq (by ring))
  rw [weight,norm_mul,norm_mul,Osc.norm_raw ht,mul_pow,mul_pow,← Real.rpow_mul_natCast hp.le,
    show (-(1/2:ℝ))*(↑(2:ℕ):ℝ) = -1 by norm_num,Real.rpow_neg_one,Real.rpow_add hp,Real.rpow_one]
  apply le_of_eq
  field_simp
variable (q : ℕ) [NeZero q]
lemma spectral (h₀ : 0 ≤ δ) (hu : δ < 1) (he : Energy δ f) (hc : 0 ≤ C) (hf : f 0 = 0)
    (hv : ∀ n, ‖v n‖ ≤ C) (hw : ∀ n : ℕ, ‖v n‖*n ≤ C*q)
    (ht : Summable (fun n => f n * (raw n * v n))) :
    ∑ ψ : DirichletCharacter ℂ q, ‖spectrum q ψ (fun n => f n * (raw n * v n))‖ ≤
      q.totient * (C*(q:ℝ)^(δ/2)*total δ f) := by
  have hd (ψ : DirichletCharacter ℂ q) :
      Tendsto (fun S => part q (fun n => f n * (raw n * v n)) S ψ)
        atTop (𝓝 (spectrum q ψ (fun n => f n * (raw n * v n)))) :=
    (marked_sum ψ ht).hasSum
  refine le_of_tendsto (tendsto_finsetSum _ (fun ψ _ => (hd ψ).norm)) ?_
  filter_upwards with S
  refine (projected_part q hu (fun n _ => row_entry h₀ hu (NeZero.pos q) hc hf (hv n) (hw n))
    (by positivity) (fun n _ => weight_nn δ f n)
    ((show Summable (weight δ f) from he).sum_le_tsum S (fun n _ => weight_nn δ f n))).trans_eq ?_
  rw [Real.sqrt_mul (by positivity : 0 ≤ C^2*(q:ℝ)^δ),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hc,Real.sqrt_eq_rpow,← Real.rpow_mul (by positivity),mul_one_div]
  rfl
end GLPrime.Eisen.Climb
end
end

-- Climb.Kernel
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
def Bound (k : ℕ) (C : ℝ) : Prop :=
  momentCost 0 ≤ C ∧ ∀ i : Bool, ∀ u : ℝ,
    ‖kernel (transform (params k i)) u 0‖ ≤ C * exp u
lemma bound (k : ℕ) : ∃ C, 0 < C ∧ Bound k C := by
  obtain ⟨D,hD,hd⟩ := kernel_right _ (Adjoint.params_bound k true)
  obtain ⟨E,hE,he⟩ := kernel_right _ (Adjoint.params_bound k false)
  have ht := momentCost_nn 0
  refine ⟨momentCost 0+D+E+1,by positivity,by linarith,fun i u => ?_⟩
  cases i
  · exact (by simpa using he u 0 : ‖kernel (transform (params k false)) u 0‖ ≤ E * exp u).trans
      (by gcongr;linarith)
  exact (by simpa using hd u 0 : ‖kernel (transform (params k true)) u 0‖ ≤ D * exp u).trans
    (by gcongr;linarith)
def inverseWeight (B q k m : ℕ) (i : Bool) (n : ℕ) :=
  kernel (transform (params k i)) (conductor (B*q)-log m-log n) 0
variable {k}
omit [NeZero B] [NeZero q] in
lemma Bound.initial (hc : Bound k C) (i : Bool) {W : ℝ} (hW : C ≤ W) (n : ℕ) :
    ‖inverseWeight B q k m i n‖ ≤ W := (kernel_mid _ _ _).trans (hc.1.trans hW)
lemma Bound.final (hc : Bound k C) (hC : 0 ≤ C) (hm : 0 < m) (i : Bool) {W : ℝ}
    (hW : C*(B:ℝ)^3*((q:ℝ)^2/m) ≤ W) (n : ℕ) :
    ‖inverseWeight B q k m i n‖ * n ≤ W*q := by
  have hq : 0 < (q:ℝ) := by exact_mod_cast NeZero.pos q
  have hB : 0 < (B:ℝ) := by exact_mod_cast NeZero.pos B
  have hv : 0 ≤ W := le_trans (by positivity) hW
  by_cases hn : n = 0
  · simp only [hn,Nat.cast_zero,mul_zero];positivity
  refine (mul_le_mul_of_nonneg_right (hc.2 i _) (Nat.cast_nonneg n)).trans
    (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hW hq.le))
  rw [Real.exp_sub,Real.exp_log (by positivity : (0:ℝ) < n),Real.exp_sub,
    Real.exp_log (by positivity : (0:ℝ) < m),Adjoint.conductor,show (3:ℝ) = (↑(3:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_log (by rw [Nat.cast_mul];positivity : (0:ℝ) < (B*q:ℕ)),Nat.cast_mul]
  field_simp
end GLPrime.Eisen.Climb
end
end

-- Climb.Pair
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
def forward (m : ℕ) (n : ℕ) :=
  mark β (A k f) n * sample (fun _ => 1) (log m) 0 n
def backward (q m : ℕ) (i : Bool) (n : ℕ) :=
  mark β⁻¹ (A k f) n * (raw n * inverseWeight B q k m i n)
omit [NeZero B] in
lemma forward_sum (hf : Form N k ξ f) (m : ℕ) : Summable (forward β k f m) :=
  sumAt_summable one_strip (Adjoint.mark_zero β k f)
    (Adjoint.A_sum β k f hf (by norm_num)) _ _
omit [NeZero B] in
lemma backward_sum (hf : Form N k ξ f) (q m : ℕ) (i : Bool) :
    Summable (backward β k f q m i) :=
  sumAt_summable (strip_transform _ (Adjoint.params_bound k i)) (Adjoint.mark_zero β⁻¹ k f)
    (Adjoint.A_sum β⁻¹ k f hf (by norm_num)) (Adjoint.conductor (B*q)-log m) 0
lemma switch (hf : Form N k ξ f) (hb : Base N B β)
    (h : q.Prime) (hc : B.Coprime q) (hv : ψ ≠ 1) (m : ℕ) :
    ‖spectrum q ψ (forward β k f m)‖ =
      ‖spectrum q ψ⁻¹ (backward β k f q m (Adjoint.parity (combine (β,ψ))))‖ := by
  have ht : 1 < B*q := h.one_lt.trans_le (Nat.le_mul_of_pos_left _ (NeZero.pos B))
  let _ : Fact (1 < B*q) := ⟨ht⟩
  obtain ⟨hp,hu⟩ := hb.partner h hc hv
  have h₂ := hb.level.trans (B.dvd_mul_right q)
  have h₁ := (dvd_pow_self N (by decide : 2 ≠ 0)).trans h₂
  have he := Adjoint.smoothed (combine (β,ψ)) k f hf h₁ h₂ hp hu (log m) 0
  have hi : (combine (β,ψ))⁻¹ = combine (β⁻¹,ψ⁻¹) := by simp [combine,mul_comm]
  have hh := congrArg norm he
  rw [norm_mul,Zag.norm_omega _ _ _ hp,one_mul,neg_zero,hi] at hh
  refine Eq.trans ?_ (hh.trans ?_)
  · unfold Quartic.spectrum sumAt
    apply congrArg norm
    refine tsum_congr fun n => ?_
    simp only [mark,combine_nat,forward]
    ring
  unfold Quartic.spectrum sumAt
  apply congrArg norm
  refine tsum_congr fun n => ?_
  simp only [mark,combine_nat,backward,inverseWeight,sample]
  ring
end GLPrime.Eisen.Climb
end
end

-- Climb.Average
section
noncomputable section
open Finset Filter
open scoped Real Classical Topology ComplexConjugate
namespace GLPrime.Eisen.Climb
variable {N Q q P k n m r j d e p : ℕ} {x y z w s : ℂ} {a b : ℝ}
  {χ ν : DirichletCharacter ℂ Q} {t u : ℤ}
open ZMod (stdAddChar)
open OGP
open Rankin (gauss gauss_ne)
open DirichletCharacter
open General (combine combine_nat)
variable {B : ℕ} [NeZero B] [NeZero q] [NeZero Q]
  {β : DirichletCharacter ℂ B} {ψ : DirichletCharacter ℂ q} {ξ : DirichletCharacter ℂ N}
open Real (log exp)
open GLPrime.Smooth GLPrime.Smooth.Smoothed
open Adjoint (params A mark conductor)
open Quartic (spectrum orthogonal marked_sum)
variable {f g v : ℕ → ℂ} {h : ℕ → ℝ} {S : Finset ℕ}
variable {X Y T D E R H K U M C c η ε ρ θ δ : ℝ}
variable (β : DirichletCharacter ℂ B) (k : ℕ) (f : ℕ → ℂ)
lemma back_average (hf : Form N k ξ f) (hm : 0 < m) (i : Bool)
    (h₀ : 0 ≤ δ) (hu : δ < 1) (he : Energy δ (mark β⁻¹ (A k f)))
    (hC : 0 ≤ C) (hc : Bound k C) (hw : C ≤ H)
    (hw' : C*(B:ℝ)^3*((q:ℝ)^2/m) ≤ H) :
    ∑ ψ : DirichletCharacter ℂ q, ‖spectrum q ψ⁻¹ (backward β k f q m i)‖ ≤
      q.totient * (H*(q:ℝ)^(δ/2)*total δ (mark β⁻¹ (A k f))) := by
  refine (Equiv.sum_comp (Equiv.inv (DirichletCharacter ℂ q)) (fun ψ =>
    ‖spectrum q ψ (backward β k f q m i)‖)).le.trans ?_
  exact spectral q h₀ hu he (hC.trans hw) (Adjoint.mark_zero _ _ _)
    (hc.initial i hw) (hc.final hC hm i hw') (backward_sum β k f hf _ _ _)
def Other (q : ℕ) [NeZero q] (v : ℕ → ℂ) :=
  ∑ ψ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖spectrum q ψ v‖
lemma front_average (hf : Form N k ξ f) (hb : Base N B β)
    (h : q.Prime) (ht : B.Coprime q) (hm : 0 < m)
    (h₀ : 0 ≤ δ) (hu : δ < 1) (he : Energy δ (mark β⁻¹ (A k f)))
    (hC : 0 ≤ C) (hc : Bound k C) (hw : C ≤ H)
    (hw' : C*(B:ℝ)^3*((q:ℝ)^2/m) ≤ H) :
    Other q (forward β k f m) ≤
      q.totient * (2*(H*(q:ℝ)^(δ/2)*total δ (mark β⁻¹ (A k f)))) := by
  let F (i : Bool) (ψ : DirichletCharacter ℂ q) := ‖spectrum q ψ⁻¹ (backward β k f q m i)‖
  refine le_trans (b := ∑ ψ, (F true ψ + F false ψ)) ?_ ?_
  · refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset 1 univ)
      (by intros;unfold F;positivity))
    unfold Other
    apply sum_le_sum
    intro ψ hψ
    rw [switch β k f hf hb h ht (mem_erase.mp hψ).1]
    cases Adjoint.parity (combine (β,ψ))
    · exact le_add_of_nonneg_left (norm_nonneg _)
    exact le_add_of_nonneg_right (norm_nonneg _)
  rw [sum_add_distrib,two_mul,mul_add]
  exact add_le_add (back_average β k f hf hm true h₀ hu he hC hc hw hw')
    (back_average β k f hf hm false h₀ hu he hC hc hw hw')
end GLPrime.Eisen.Climb
end
end

end Ogp01AnglesTypicalProof
