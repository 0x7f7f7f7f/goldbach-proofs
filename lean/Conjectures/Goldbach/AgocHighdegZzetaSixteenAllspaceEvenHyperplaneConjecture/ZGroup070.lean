import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup026
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup032
import Conjectures.Goldbach.AgocHighdegZzetaSixteenAllspaceEvenHyperplaneConjecture.ZGroup069

-- SPDX-License-Identifier: Apache-2.0

section
-- DriftLift
/- Adapted from @zhengjieji, Seven, Part028 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/

open Seven

section
open Finset Filter Real CMGold
open scoped Classical ComplexConjugate BigOperators
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.ConeSelection

section
variable {G : Type*} [AddCommGroup G] [Fintype G]

def bandSupport (f : G → ℂ) (B : ℝ) : Prop :=
  ∃ W : Finset (AddChar G ℂ), (W.card:ℝ) ≤ B ∧ ∀ ξ ∉ W, fiberFourier f ξ = 0

lemma bandSupport.mono {f : G → ℂ} {B C : ℝ} (h : bandSupport f B) (hc : B ≤ C) :
    bandSupport f C := by
  obtain ⟨W,hW,h⟩ := h
  exact ⟨W,hW.trans hc,h⟩

lemma bandSupport_one : bandSupport (fun _ : G => 1) 1 := by
  refine ⟨{0},by simp,?_⟩
  intro ξ hξ
  simpa [fiberFourier] using AddChar.sum_eq_zero_iff_ne_zero.mpr
    (show ξ ≠ 0 by simpa using hξ)

lemma bandSupport.mul {f g : G → ℂ} {B C : ℝ} (hf : bandSupport f B)
    (hg : bandSupport g C) : bandSupport (fun x => f x * g x) (B*C) := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  refine ⟨(U ×ˢ V).image fun z => z.1+z.2,?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_product,Nat.cast_mul]
    exact mul_le_mul hU hV (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans hU)
  intro ξ hξ
  rw [product_transform]
  refine expect_eq_zero fun χ _ => ?_
  by_cases hx : χ ∈ U
  · have hy : ξ-χ ∉ V := fun hz => hξ (mem_image.mpr
      ⟨(χ,ξ-χ),mem_product.mpr ⟨hx,hz⟩,show χ+(ξ-χ)=ξ by abel⟩)
    rw [hv _ hy,mul_zero]
  rw [hu _ hx,zero_mul]

lemma bandSupport.sub {f g : G → ℂ} {B C : ℝ} (hf : bandSupport f B)
    (hg : bandSupport g C) : bandSupport (fun x => f x - g x) (B+C) := by
  obtain ⟨U,hU,hu⟩ := hf
  obtain ⟨V,hV,hv⟩ := hg
  refine ⟨U ∪ V,?_,?_⟩
  · refine (Nat.cast_le.mpr (card_union_le _ _)).trans ?_
    rw [Nat.cast_add]
    exact add_le_add hU hV
  intro ξ hξ
  have h : fiberFourier f ξ = 0 := hu _ (fun h => hξ (mem_union_left _ h))
  have h' : fiberFourier g ξ = 0 := hv _ (fun h => hξ (mem_union_right _ h))
  have he : fiberFourier (fun x => f x-g x) ξ = fiberFourier f ξ - fiberFourier g ξ := by
    simp only [fiberFourier,sub_mul,sum_sub_distrib]
  rw [he,h,h',sub_self]

lemma bandSupport.flag {H : Type*} [AddCommGroup H] [Fintype H]
    (p : G →+ H) (a : H) :
    bandSupport (fun x : G => if p x = a then 1 else 0) (Fintype.card H) := by
  refine ⟨(univ : Finset (AddChar H ℂ)).image (fun χ => χ.compAddMonoidHom p),?_,?_⟩
  · refine (Nat.cast_le.mpr card_image_le).trans ?_
    rw [card_univ,AddChar.card_eq]
  intro ξ hξ
  have he (x : G) : (if p x = a then (1:ℂ) else 0) = 𝔼 χ : AddChar H ℂ, χ (a-p x) := by
    simp only [AddChar.expect_apply_eq_ite, sub_eq_zero,(eq_comm : p x = a ↔ a = p x)]
  have hm (χ : AddChar H ℂ) (x : G) : χ (a-p x) * ξ x =
      χ a * (ξ - χ.compAddMonoidHom p) x := by
    rw [AddChar.sub_apply,sub_eq_add_neg a,AddChar.map_add_eq_mul,
      AddChar.compAddMonoidHom_apply,map_neg p]
    ring
  simp only [fiberFourier,he,expect_mul,hm]
  rw [← expect_sum_comm]
  refine expect_eq_zero fun χ _ => ?_
  rw [← mul_sum, AddChar.sum_eq_zero_iff_ne_zero.mpr (show ξ - χ.compAddMonoidHom p ≠ 0 from
    sub_ne_zero.mpr (fun h => hξ (mem_image.mpr ⟨χ,mem_univ _,h.symm⟩))),mul_zero]

end


variable {N : ℕ} [Fintype (Γ N)] {k : ℕ} {A : Finset (Ideal O)}

def preBad (N : ℕ) (P : Ideal O) (b : O) (x : Γ N) :=
  ∃ y : O, gridMap N y = x ∧ y+b ∈ P

omit [Fintype (Γ N)] in
lemma preBad_iff {P : Ideal O} (h : principalGrid N ≤ P) (b : O) (x : Γ N) :
    preBad N P b x ↔ (Ideal.Quotient.factor h) x = -Ideal.Quotient.mk P b := by
  constructor
  · rintro ⟨y,rfl,hy⟩
    change Ideal.Quotient.mk P y = -Ideal.Quotient.mk P b
    rwa [eq_neg_iff_add_eq_zero,← map_add,Ideal.Quotient.eq_zero_iff_mem]
  obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective x
  intro he
  refine ⟨y,rfl,?_⟩
  change Ideal.Quotient.mk P y = -Ideal.Quotient.mk P b at he
  rwa [← Ideal.Quotient.eq_zero_iff_mem,map_add,← eq_neg_iff_add_eq_zero]

lemma preBad_spec {P : Ideal O} (hp : Prime P) (h : principalGrid N ≤ P) (b : O) :
    bandSupport (fun x => if preBad N P b x then 1 else 0) P.absNorm := by
  let _ : Fintype (O ⧸ P) := @Fintype.ofFinite _ ((Ideal.absNorm_ne_zero_iff P).mp
    (CMGold.absNorm_pos hp.ne_zero).ne')
  have he : (fun x => if preBad N P b x then (1:ℂ) else 0) =
      (fun x => if (Ideal.Quotient.factor h).toAddMonoidHom x = -Ideal.Quotient.mk P b
        then 1 else 0) := by
    funext x
    simp only [preBad_iff h]
    rfl
  rw [he,Ideal.absNorm_apply,Submodule.cardQuot_apply,Nat.card_eq_fintype_card]
  exact bandSupport.flag _ _

def preFactor (N : ℕ) (A : Finset (Ideal O)) (b : O) (x : Γ N) : ℂ :=
  1 - ∑ P ∈ A, if preBad N P b x then 1 else 0

lemma preFactor_support (b : O)
    (hp : ∀ P ∈ A, Prime P ∧ principalGrid N ≤ P) :
    bandSupport (preFactor N A b) (1 + ∑ P ∈ A, (P.absNorm:ℝ)) := by
  induction A using Finset.induction_on with
  | empty =>
    rw [show preFactor N ∅ b = fun _ => 1 by funext; simp [preFactor],sum_empty,add_zero]
    exact bandSupport_one
  | @insert P A hP ih =>
    have h₀ := hp P (mem_insert_self _ _)
    have he : preFactor N (insert P A) b = fun x =>
        preFactor N A b x - if preBad N P b x then 1 else 0 := by
      funext x
      rw [preFactor,preFactor,sum_insert hP]
      ring
    rw [he,sum_insert hP, add_comm (P.absNorm:ℝ),← add_assoc]
    exact (ih (fun Q hQ => hp Q (mem_insert_of_mem hQ))).sub (preBad_spec h₀.1 h₀.2 b)

omit [Fintype (Γ N)] in
lemma preFactor_card (A : Finset (Ideal O)) (b : O) (x : Γ N) :
    preFactor N A b x = ((1 - ((A.filter (fun P => preBad N P b x)).card:ℝ) : ℝ):ℂ) := by
  simp [preFactor]

omit [Fintype (Γ N)] in
lemma preFactor_norm (A : Finset (Ideal O)) (b : O) (x : Γ N) :
    ‖preFactor N A b x‖ ≤ A.card + (1:ℝ) := by
  rw [preFactor_card,Complex.norm_real, Real.norm_eq_abs]
  have hh : ((A.filter (fun P => preBad N P b x)).card:ℝ) ≤ A.card :=
    Nat.cast_le.mpr (card_filter_le _ _)
  have hp := Nat.cast_nonneg (α:=ℝ) (A.filter (fun P => preBad N P b x)).card
  exact abs_le.mpr ⟨by linarith,by linarith⟩


lemma preFactor_budget {R : ℝ} (hR : 0 ≤ R) (b : O)
    (hc : (A.card:ℝ) + 1 ≤ exp (2*R))
    (hp : ∀ P ∈ A, Prime P ∧ principalGrid N ≤ P ∧ log (P.absNorm:ℝ) ≤ R) :
    bandSupport (preFactor N A b) (exp (4*R)) := by
  apply (preFactor_support b (fun P hP => ⟨(hp P hP).1,(hp P hP).2.1⟩)).mono
  have h₁ : (∑ P ∈ A, (P.absNorm:ℝ)) ≤ A.card * exp R := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun P hP => ?_
    have hN : 0 < (P.absNorm:ℝ) := by exact_mod_cast CMGold.absNorm_pos (hp P hP).1.ne_zero
    exact (log_le_iff_le_exp hN).mp (hp P hP).2.2
  have he := mul_le_mul_of_nonneg_right hc (exp_pos R).le
  rw [add_mul,one_mul,← exp_add] at he
  exact le_trans (by linarith only [h₁,he,one_le_exp hR] :
    1 + ∑ P ∈ A, (P.absNorm:ℝ) ≤ exp (2*R+R)) (exp_le_exp.mpr (by linarith))

def preProduct (N k : ℕ) (A : ℕ → Finset (Ideal O)) (b : O) (x : Γ N) : ℂ :=
  ∏ a ∈ range k, preFactor N (A a) b x

variable {A' : ℕ → Finset (Ideal O)} {R : ℕ → ℝ}

lemma preProduct_support (b : O)
    (h : ∀ a < k, 0 ≤ R a ∧ ((A' a).card:ℝ)+1 ≤ exp (2*R a) ∧
      ∀ P ∈ A' a, Prime P ∧ principalGrid N ≤ P ∧ log (P.absNorm:ℝ) ≤ R a) :
    bandSupport (preProduct N k A' b) (exp (∑ a ∈ range k, 4 * R a)) := by
  induction k with
  | zero =>
    rw [show preProduct N 0 A' b = fun _ => 1 by funext; simp [preProduct],range_zero,
      sum_empty,Real.exp_zero]
    exact bandSupport_one
  | succ k ih =>
    have hk := h k (Nat.lt_succ_self _)
    have he : preProduct N (k+1) A' b = fun x =>
        preProduct N k A' b x * preFactor N (A' k) b x := by
      funext x
      exact prod_range_succ _ _
    rw [he,sum_range_succ,exp_add]
    exact (ih (fun a ha => h a (by omega))).mul
      (preFactor_budget hk.1 b hk.2.1 hk.2.2)

omit [Fintype (Γ N)] in
lemma preProduct_bound (b : O)
    (h : ∀ a < k, 0 ≤ R a ∧ ((A' a).card:ℝ)+1 ≤ exp (2*R a)) (x : Γ N) :
    ‖preProduct N k A' b x‖ ≤ exp (∑ a ∈ range k, 4 * R a) := by
  rw [preProduct,norm_prod,Real.exp_sum]
  refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun a ha => ?_
  have he := h a (mem_range.mp ha)
  exact (preFactor_norm _ _ _).trans (he.2.trans (exp_le_exp.mpr (by linarith only [he.1])))

omit [Fintype (Γ N)] in
lemma preBad_grid {P : Ideal O} (h : principalGrid N ≤ P) (b y : O) :
    preBad N P b (gridMap N y) ↔ y+b ∈ P := by
  rw [preBad_iff h]
  change Ideal.Quotient.mk P y = -Ideal.Quotient.mk P b ↔ _
  rw [eq_neg_iff_add_eq_zero,← map_add,Ideal.Quotient.eq_zero_iff_mem]

omit [Fintype (Γ N)] in
lemma preFactor_grid (h : ∀ P ∈ A, principalGrid N ≤ P) (b y : O) :
    preFactor N A b (gridMap N y) =
      ((1 - ((A.filter (fun P => y+b ∈ P)).card:ℝ) : ℝ):ℂ) := by
  have he : A.filter (fun P => preBad N P b (gridMap N y)) = A.filter (fun P => y+b ∈ P) :=
    filter_congr fun P hP => preBad_grid (h P hP) b y
  rw [preFactor_card,he]

end Aux
end
end Sixteen
end

-- PreLift
section
open Finset Filter Real CMGold
open scoped Classical
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.ConeSelection

variable {k n N : ℕ} {A : ℕ → Finset (Ideal O)} {R : ℕ → ℝ}

lemma pre_grid (hn : 0 < n) (hp : ∀ a < k, ∀ P ∈ A a, Prime P) :
    ∃ (N : ℕ) (_ : Fintype (Γ N)), n ≤ N ∧ principalGrid N ≤ principalGrid n ∧
      ∀ a < k, ∀ P ∈ A a, principalGrid N ≤ P := by
  let Q := ∏ a ∈ range k, ∏ P ∈ A a, P
  let I := principalGrid n * Q
  have hI : 0 < I.absNorm := by
    rw [show I = principalGrid n * Q by rfl,map_mul,principal_grid_norm]
    refine Nat.mul_pos (pow_pos hn _) (CMGold.absNorm_pos ?_)
    exact prod_ne_zero_iff.mpr fun a ha => prod_ne_zero_iff.mpr fun P hP =>
      (hp a (mem_range.mp ha) P hP).ne_zero
  obtain ⟨N,hN,_,hi,hf⟩ := principal_grid_choose I hI (Nat.cast_nonneg (α:=ℝ) n)
  refine ⟨N,Fintype.ofFinite _,Nat.cast_le.mp hN.le,hi.trans Ideal.mul_le_left,?_⟩
  intro a ha P hP
  apply (hi.trans Ideal.mul_le_right).trans
  unfold Q
  rw [← prod_erase_mul _ _ (mem_range.mpr ha)]
  apply Ideal.mul_le_right.trans
  rw [← prod_erase_mul _ _ hP]
  exact Ideal.mul_le_right

variable {m : ℕ} {z : O} {ε δ c C t : ℝ} (q : FiberShell m z ε δ c C t)

lemma pre_product_unchanged (hc : 0 ≤ c) (j : Fin 4)
    (hp : ∀ a < k, ∀ P ∈ A a, Prime P ∧ principalGrid N ≤ P ∧
      (P.absNorm:ℝ) < (c*(8*scaleT t))^8) (x : Γ N) :
    preProduct N k A (shiftedPosition z q.b₀ j) x * q.slideSource N j x =
      q.slideSource N j x := by
  by_cases hx : q.F N j x = 0
  · simp [slideSource,hx]
  suffices preProduct N k A (shiftedPosition z q.b₀ j) x = 1 from by rw [this,one_mul]
  obtain ⟨y,hy,he⟩ := exists_ne_zero_of_sum_ne_zero hx
  change (if gridMap N y = x then q.P j y else 0) ≠ 0 at he
  split at he
  · rename_i heq
    have hh : y ∈ q.hits j := mem_filter.mpr ⟨hy,he⟩
    rw [← heq,preProduct]
    refine prod_eq_one fun a ha => ?_
    have h₀ := hp a (mem_range.mp ha)
    rw [preFactor_grid (fun P hP => (h₀ P hP).2.1)]
    have hz : (A a).filter (fun P => y+shiftedPosition z q.b₀ j ∈ P) = ∅ := by
      exact filter_eq_empty_iff.mpr fun P hP =>
        q.selPrime_avoids hc (h₀ P hP).1 (h₀ P hP).2.2 j hh
    simp [hz]
  contradiction

lemma pre_product_cell (j : Fin 4) (d : ℕ) (hn : gridSide δ (scaleT t) + 4*d < N)
    (hp : ∀ a < k, ∀ P ∈ A a, principalGrid N ≤ P)
    (x : Γ N) (hx : x ∈ (slideCell (gridSide δ (scaleT t)) (d+d) q.n).image (gridMap N)) :
    preProduct N k A (shiftedPosition z q.b₀ j) x =
      ((∏ a ∈ range k, (1-((q.selLarge N d (A a) j x).card:ℝ)) : ℝ):ℂ) := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  rw [preProduct,Complex.ofReal_prod]
  refine prod_congr rfl fun a ha => ?_
  rw [q.selLarge_val hn (A a) j hy,preFactor_grid (hp a (mem_range.mp ha))]


set_option maxRecDepth 4096 in
lemma pre_late (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, 100000 ≤ t^100 ∧ t^100/2 ≤ log (scaleT t:ℝ) ∧
      exp (highK t * log (t^100)) < (c * (8*scaleT t))^8 := by
  filter_upwards [ready_width hc, scaleT_log,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually (eventually_ge_atTop (100000:ℝ)),
    ((tendsto_exp_div_pow_atTop 2).comp scale_log_top).eventually
      (eventually_ge_atTop 800000)] with t he hs hl ht hh
  have h₀ : 0 < log (t^100) := by linarith only [hl,high_log t]
  change 800000 ≤ exp (log (t^100)) / (log (t^100))^2 at hh
  rw [exp_log (by linarith),le_div_iff₀ (by positivity)] at hh
  refine ⟨ht,hs.2.1,lt_of_le_of_lt (exp_le_exp.mpr ?_) he⟩
  have hk := mul_le_mul_of_nonneg_right (highK_bounds hl).2.2 h₀.le
  linarith only [hk,hh,h₀]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1250000 in
theorem pre_lift [Mobile.Reach] (hc : 0 < c) :
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t) (g : Mobile.Scope q)
      (j : Fin 4) (k : ℕ) (A : ℕ → Finset (Ideal O)) (R : ℕ → ℝ),
      (∀ a < k, 0 ≤ R a ∧ ((A a).card:ℝ)+1 ≤ exp (2*R a) ∧
        ∀ P ∈ A a, Prime P ∧ log (P.absNorm:ℝ) ≤ R a) →
      (∑ a ∈ range k, 4 * R a) ≤ highK t * log (t^100) →
      ∃ (N : ℕ) (_ : Fintype (Γ N)), g.n ≤ N ∧ principalGrid N ≤ principalGrid g.n ∧
      ∃ W : Finset (AddChar (Γ N) ℂ), (W.card:ℝ) ≤ (t^100)^(highK t) ∧
      ∃ J : Γ N → ℂ, (∀ x, J x * q.slideSource N j x = q.slideSource N j x) ∧
        (∀ ξ ∉ W, fiberFourier J ξ = 0) ∧
        (∀ x, ‖J x‖ ≤ exp (highK t * log (t^100))) ∧
        ∀ x ∈ (slideCell (gridSide δ (scaleT t))
          (Mobile.cover t+Mobile.cover t) q.n).image (gridMap N),
          J x = ((∏ a ∈ range k,
            (1-((q.selLarge N (Mobile.cover t) (A a) j x).card:ℝ)) : ℝ):ℂ) := by
  filter_upwards [pre_late hc] with t ht q g j k A R ha hsum
  obtain ⟨h₁,h₂,h₃⟩ := ht
  obtain ⟨N,hN,hn,hn',hP⟩ := pre_grid (Nat.zero_le _ |>.trans_lt g.grid) (A:=A) (k:=k)
    (fun a h P hp => ((ha a h).2.2 P hp).1)
  let b := shiftedPosition z q.b₀ j
  obtain ⟨W,hW,hJ⟩ := preProduct_support (N:=N) (k:=k) (A':=A) (R:=R) b
    (fun a h => ⟨(ha a h).1,(ha a h).2.1,fun P hp =>
      ⟨((ha a h).2.2 P hp).1,hP a h P hp,((ha a h).2.2 P hp).2⟩⟩)
  refine ⟨N,hN,hn,hn',W,?_,preProduct N k A b,?_,hJ,?_,?_⟩
  · refine (hW.trans (exp_le_exp.mpr hsum)).trans_eq ?_
    rw [exp_nat_mul,exp_log (by linarith only [h₁])]
  · refine pre_product_unchanged q hc.le j ?_
    intro a h P hp
    obtain ⟨hh,hlog⟩ := (ha a h).2.2 P hp
    have hx : 4*R a ≤ ∑ u ∈ range k, 4*R u :=
      single_le_sum (fun u hu => mul_nonneg (by norm_num) (ha u (mem_range.mp hu)).1)
        (mem_range.mpr h)
    refine ⟨hh,hP a h P hp,lt_of_le_of_lt ?_ h₃⟩
    rw [← exp_log (by exact_mod_cast CMGold.absNorm_pos hh.ne_zero : (0:ℝ) < P.absNorm),
      exp_le_exp]
    exact hlog.trans ((by linarith only [(ha a h).1,hx] :
      R a ≤ ∑ u ∈ range k, 4*R u).trans hsum)
  · exact fun x => (preProduct_bound (k:=k) (A':=A) (R:=R) b
      (fun a h => ⟨(ha a h).1,(ha a h).2.1⟩) x).trans (exp_le_exp.mpr hsum)
  exact pre_product_cell q j (Mobile.cover t)
    (g.grid.trans_le hn) hP

end Aux
end
end Sixteen
end

-- PreRange
section
open Filter Real Finset
open scoped Classical
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.ConeSelection

def preBase : ℝ := exp (10000 * log 2)

lemma preBase_eq : preBase = (2:ℝ)^10000 := by
  have h (n : ℕ) : exp (n * log 2) = (2:ℝ)^n := by
    rw [exp_nat_mul, exp_log (by norm_num)]
  exact h 10000

lemma preBase_one : 1 < preBase := by
  apply one_lt_exp_iff.mpr
  exact mul_pos (by norm_num) (log_pos (by norm_num))

lemma stepLog_eq (i : ℕ) : stepLog i = preBase ^ i := rfl

lemma stepLog_top : Tendsto stepLog atTop atTop := by
  rw [show stepLog = fun i => preBase ^ i from funext stepLog_eq]
  exact tendsto_pow_atTop_atTop_of_one_lt preBase_one

private lemma pre_power_exp (k : ℕ) (D r : ℝ) (hr : 0 < r) :
    ∀ᶠ x : ℝ in atTop, D*x^k ≤ exp (r*x) := by
  filter_upwards [((tendsto_exp_div_pow_atTop k).comp (tendsto_id.const_mul_atTop hr)).eventually
    (eventually_ge_atTop (D/r^k)),eventually_gt_atTop (0:ℝ)] with x hx hx'
  change D/r^k ≤ exp (r*x)/(r*x)^k at hx
  rwa [le_div_iff₀ (by positivity),mul_pow,← mul_assoc,div_mul_cancel₀ _ (by positivity)] at hx

private lemma pre_fourth {a : ℝ} (ha : 0 < a) :
    exp ((1/4) * log (1/a)) = 1 / sqrt (sqrt a) := by
  apply (pow_left_inj₀ (exp_pos _).le (by positivity) (by decide : 4 ≠ 0)).mp
  rw [← exp_nat_mul, Nat.cast_ofNat, show 4*((1:ℝ)/4 * log (1/a)) = log (1/a) by ring,
    exp_log (by positivity),div_pow,one_pow,show 4 = 2*2 by rfl,pow_mul,sq_sqrt (by positivity),
    sq_sqrt ha.le]

private lemma pre_argument {t a : ℝ} (ht : 10 ≤ log t)
    (ha : midCut t/10 ≤ a) :
    0 < a ∧ log (1/a) ≤ 500 * log (log (t^100)) := by
  have ht' : 0 < log t := by linarith
  rw [midCut,highWidth,← pow_mul,← one_div,div_div] at ha
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hh : 1/a ≤ (log t)^(10*40) * 10 := by
    rw [div_le_iff₀ ha',mul_comm]
    exact (div_le_iff₀ (by positivity)).mp ha
  have hy := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by norm_num),log_pow] at hy
  have hu := log_le_log ht' (show log t ≤ log (t^100) by rw [high_log]; linarith)
  have hw := log_le_log (by norm_num) ht
  rw [show ((10*40:ℕ):ℝ) = 400 by norm_num] at hy
  exact ⟨ha',by linarith only [hy,hu,hw,log_nonneg (by norm_num : (1:ℝ) ≤ 10)]⟩

private theorem pre_lower :
    ∀ᶠ l₀ : ℕ in atTop, ∃ L : ℝ, 0 < L ∧ ∀ᶠ t : ℝ in atTop,
      ∀ a, midCut t / 10 ≤ a → a ≤ 1 → ∃ l : ℕ, l₀ ≤ l ∧
        1/(⌈exp ((2:ℝ)^l)⌉₊:ℝ) ≤ a ∧ stepLog l ≤ log (t^100) ∧
        stepLog l ≤ L / sqrt (sqrt a) := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp
    ((pre_power_exp 10000 preBase (1/4) (by norm_num)).and
      (pre_power_exp 10000 preBase (1/500) (by norm_num)))
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop R)] with l₀ hl
  let v := (2:ℝ)^l₀
  have hv : 1 ≤ v := one_le_pow₀ (by norm_num)
  let L := exp ((1/4)*v)
  have hL : 1 ≤ L := one_le_exp (by linarith)
  refine ⟨L,zero_lt_one.trans_le hL,?_⟩
  filter_upwards [tendsto_log_atTop.eventually (eventually_ge_atTop 10),
    (tendsto_log_atTop.comp scale_log_top).eventually (eventually_ge_atTop v)] with t ht hh a ha hu
  obtain ⟨ha',hay⟩ := pre_argument ht ha
  let y := max v (log (1/a))
  have hy : v ≤ y := le_max_left _ _
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near (hv.trans hy) (by norm_num : (1:ℝ)<2)
  have h₁ : l₀ ≤ n+1 := le_of_not_gt fun h =>
    hn'.not_ge ((pow_le_pow_right₀ (by norm_num) h.le).trans hy)
  have h₂ : 1/a ≤ (⌈exp ((2:ℝ)^(n+1))⌉₊:ℝ) :=
    ((log_le_iff_le_exp (by positivity)).mp
      ((le_max_right v _).trans hn'.le)).trans (Nat.le_ceil _)
  have hc := (show 0 < 1/a by positivity).trans_le h₂
  have he : stepLog (n+1) ≤ preBase * y^10000 := by
    rw [stepLog_pow,pow_succ' (2:ℝ) n,mul_pow,← preBase_eq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn _)
      (zero_lt_one.trans preBase_one).le
  obtain ⟨h₃,h₄⟩ := hR y (hl.trans hy)
  refine ⟨n+1,h₁,?_,(he.trans h₄).trans ?_,(he.trans h₃).trans ?_⟩
  · rw [div_le_iff₀ hc,mul_comm,← div_le_iff₀ ha']
    exact h₂
  · have hx : 0 < log (t^100) := by rw [high_log]; linarith
    apply (le_log_iff_exp_le hx).mp
    change v ≤ log (log (t^100)) at hh
    have h₅ : y ≤ 500 * log (log (t^100)) := max_le (by linarith) hay
    linarith
  · rcases max_choice v (log (1/a)) with h | h
    · change y = v at h
      rw [h]
      exact le_div_self (zero_le_one.trans hL) (by positivity)
        (sqrt_le_one.mpr (sqrt_le_one.mpr hu))
    · change y = log (1/a) at h
      rw [h,pre_fourth ha']
      exact div_le_div_of_nonneg_right hL (by positivity)

def prePad (D : ℝ) := 8000000 * (D * preBase)

private lemma pre_within {D t : ℝ} (hD : 1 ≤ D)
    (hx : 1 ≤ log t) (ht : D * preBase ≤ log (t^100)) :
    ∃ u : ℕ, log (t^100) < stepLog u ∧ D * stepLog u ≤ highK t * log (t^100) ∧
      stepLog u ≤ log (t^100)^2 ∧ highStart t ≤ prePad D * stepLog u := by
  let b := log (t^100)
  have hb : 1 ≤ b := by unfold b; rw [high_log]; linarith only [hx]
  have hb' : 0 < b := zero_lt_one.trans_le hb
  have hd := zero_lt_one.trans_le hD
  have hd' : D ≤ b := (le_mul_of_one_le_right hd.le preBase_one.le).trans ht
  have he : 1 ≤ b^2 / D := (one_le_div hd).mpr (hd'.trans (le_self_pow₀ hb (by decide)))
  obtain ⟨u,hu,hu'⟩ := exists_nat_pow_near he preBase_one
  rw [le_div_iff₀' hd] at hu
  rw [pow_succ' preBase u,div_lt_iff₀' hd,← mul_assoc] at hu'
  simp only [stepLog_eq]
  have hp : 0 < preBase ^ u := pow_pos (zero_lt_one.trans preBase_one) _
  obtain ⟨_,h₁,h₂⟩ := highK_bounds hx
  change 4*b ≤ _ at h₁
  change _ ≤ 8*b at h₂
  refine ⟨u,?_,hu.trans ?_,(le_mul_of_one_le_left hp.le hD).trans hu,?_⟩
  · by_contra! hn
    have h₃ := mul_le_mul ht hn hp.le hb'.le
    exact hu'.not_ge (h₃.trans_eq (sq b).symm)
  · rw [sq]
    exact mul_le_mul_of_nonneg_right (by change b ≤ _; linarith only [h₁,hb]) hb'.le
  · change 1000000 * (highK t:ℝ) * b ≤ _
    have h₃ : (highK t:ℝ) ≤ 8*b := by linarith only [h₂]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃
      (show (0:ℝ) ≤ 1000000 by norm_num)) hb'.le).trans ?_
    rw [prePad,mul_assoc (8000000:ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hu'.le (show (0:ℝ) ≤ 8000000 by norm_num))
    exact le_of_eq (by ring)

theorem pre_range {D : ℝ} (hD : 1 ≤ D) :
    ∀ᶠ l₀ : ℕ in atTop, ∃ L : ℝ, 0 < L ∧ ∀ᶠ t : ℝ in atTop,
      ∀ a, midCut t / 10 ≤ a → a ≤ 1 → ∃ l u : ℕ, l₀ ≤ l ∧ l < u ∧
        1/(⌈exp ((2:ℝ)^l)⌉₊:ℝ) ≤ a ∧ D * stepLog u ≤ highK t * log (t^100) ∧
        stepLog u ≤ log (t^100)^2 ∧ 10 * highK t * log (t^100) ≤ exp ((2:ℝ)^u) ∧
        stepLog l ≤ L / sqrt (sqrt a) ∧ log (t^100) < stepLog u ∧
        highStart t ≤ prePad D * stepLog u := by
  obtain ⟨R,hR⟩ := eventually_atTop.mp (pre_power_exp 10000 (prePad D) 1 zero_lt_one)
  filter_upwards [pre_lower,(tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
    (eventually_ge_atTop R)] with l₀ hl hr
  obtain ⟨L,hL,he⟩ := hl
  refine ⟨L,hL,?_⟩
  filter_upwards [he,tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    scale_log_top.eventually (eventually_ge_atTop (D * preBase))] with t hl' ht hd a ha hu
  have hlow := hl' a ha hu
  have htop := pre_within hD ht hd
  simp only [stepLog_eq] at hlow htop ⊢
  obtain ⟨l,hl₀,hla,hlt,hll⟩ := hlow
  obtain ⟨u,h₁,h₂,h₃,h₄⟩ := htop
  have hlu : l < u := lt_of_not_ge fun hn =>
    h₁.not_ge ((pow_le_pow_right₀ preBase_one.le hn).trans hlt)
  have hh : R ≤ (2:ℝ)^u := hr.trans (pow_le_pow_right₀ (by norm_num) (hl₀.trans hlu.le))
  have hs := hR _ hh
  rw [one_mul,← stepLog_pow,stepLog_eq] at hs
  have hv := h₄.trans hs
  refine ⟨l,u,hl₀,hlu,hla,h₂,h₃,le_trans ?_ hv,hll,h₁,h₄⟩
  have hp : 0 ≤ log (t^100) := by rw [high_log]; linarith only [ht]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num)
    (Nat.cast_nonneg _)) hp

end Aux
end
end Sixteen
end

-- PreDensity
section
open NumberField CMGold Finset Filter Real
open scoped Classical
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.ConeSelection

private lemma density_factor {P : Ideal O} (hp : Prime P) : 0 ≤ 1-1/(P.absNorm:ℝ) := by
  have ht : (1:ℝ) < P.absNorm := by exact_mod_cast two_le_absNorm_of_prime hp
  exact sub_nonneg.mpr ((one_div_le_one_div_of_le zero_lt_one ht.le).trans (by simp))

lemma density_restrict {G B U : Finset (Ideal O)} (hp : ∀ P ∈ U, Prime P)
    (hg : G ⊆ U) (hb : B ⊆ U) {w : ℝ} (hw : primeDensity G ≤ w * primeDensity U) :
    primeDensity (G ∩ B) ≤ w * primeDensity B := by
  have hj := primeDensity_pos (A:=G ∩ B) fun _ h => hp _ (hg (mem_inter.mp h).1)
  have hm : primeDensity U ≤ primeDensity (G ∪ B) :=
    prod_le_prod_of_subset_of_le_one₀ (union_subset hg hb)
      (fun P h => density_factor (hp P h)) (fun _ _ _ => sub_le_self _ (by positivity))
  apply le_of_mul_le_mul_left _ (primeDensity_pos hp)
  calc
    _ ≤ primeDensity (G ∪ B) * primeDensity (G ∩ B) := mul_le_mul_of_nonneg_right hm hj.le
    _ = primeDensity G * primeDensity B := by rw [primeDensity,primeDensity,prod_union_inter]; rfl
    _ ≤ w * primeDensity U * primeDensity B := mul_le_mul_of_nonneg_right hw
      (primeDensity_pos fun _ h => hp _ (hb h)).le
    _ = _ := by ring

lemma band_density_bound {B R r s : ℝ} (h : BandAverage B R)
    (hr : 0 < r) (hr' : R ≤ r) (hs : r ≤ s) :
    s * primeDensity (oneDegreeBand K r s) ≤ exp B * r := by
  have hp : 0 < s := hr.trans_le hs
  have he : primeDensity (oneDegreeBand K r s) ≤ exp (-(bandSum r s)) := by
    rw [bandSum,← sum_neg_distrib,Real.exp_sum]
    apply Finset.prod_le_prod₀
    · exact fun I hi => density_factor (prime_of_prime_norm K ((mem_oneDegreeBand K).mp hi).1)
    · intro I _
      rw [sub_eq_neg_add]
      exact add_one_le_exp _
  have hl := (abs_le.mp (h _ hr' _ hs)).1
  have hu : -bandSum r s ≤ B - log (s/r) := by linarith only [hl]
  refine (mul_le_mul_of_nonneg_left (he.trans (exp_le_exp.mpr hu)) hp.le).trans_eq ?_
  rw [exp_sub,exp_log (by positivity)]
  field_simp

lemma band_sel_bound {r s : ℝ} (hs : 0 < s) :
    oneDegreeBand K r (s/2) ⊆ selPrimes ⌊exp s⌋₊ := by
  intro P hP
  obtain ⟨h,_,hu⟩ := (mem_oneDegreeBand K).mp hP
  exact selPrimes_mem.mpr ⟨prime_of_prime_norm K h,Nat.le_floor (hu.trans
    (exp_le_exp.mpr (by linarith only [hs])))⟩

lemma band_sel_range {r s : ℝ} (hs : 0 < s) {P : Ideal O}
    (hp : P ∈ oneDegreeBand K r (s/2)) :
    r ≤ log (P.absNorm:ℝ) ∧ log (P.absNorm:ℝ) < s := by
  obtain ⟨_,h₁,h₂⟩ := (mem_oneDegreeBand K).mp hp
  have hn := (exp_pos _).trans h₁
  exact ⟨((lt_log_iff_exp_lt hn).mpr h₁).le,((log_le_iff_le_exp hn).mpr h₂).trans_lt
    (by linarith only [hs])⟩

lemma step_mass_bound {B R : ℝ} (h : BandAverage B R)
    {J : Finset (Ideal O)} (hj : ∀ P ∈ J, P.absNorm.Prime)
    {i : ℕ} (hi : R ≤ stepLog i/2) :
    stepMass (stepBand J i) ≤ B + log (2*preBase) := by
  have hx : 0 < preBase ^ i := pow_pos (zero_lt_one.trans preBase_one) _
  have hs : stepBand J i ⊆ oneDegreeBand K (preBase^i/2) (preBase^(i+1)) := by
    intro P hP
    have hw := stepBand_mem.mp hP
    simp only [stepLog_eq] at hw
    obtain ⟨hJ,h₁,h₂⟩ := hw
    have hp := hj P hJ
    have hn : (0:ℝ) < P.absNorm := Nat.cast_pos.mpr hp.pos
    exact (mem_oneDegreeBand K).mpr ⟨hp,(lt_log_iff_exp_lt hn).mp
      (lt_of_lt_of_le (half_lt_self hx) h₁),(log_le_iff_le_exp hn).mp h₂.le⟩
  refine (stepMass_mono hs).trans ?_
  rw [stepLog_eq] at hi
  have he : preBase^i/2 ≤ preBase^(i+1) := (half_lt_self hx).le.trans
    (pow_le_pow_right₀ preBase_one.le (Nat.le_succ _))
  have h₃ := (abs_le.mp (h _ hi _ he)).2
  have h₄ : preBase^(i+1)/(preBase^i/2) = 2*preBase := by rw [pow_succ]; field_simp
  rw [h₄] at h₃
  exact sub_le_iff_le_add.mp h₃

set_option maxRecDepth 4096 in
lemma pre_level (m : ℕ) (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ s : ℝ, log (t^100) < s →
      (frozenLevel m).absNorm ≤ ⌊exp s⌋₊ ∧
      ∀ p ∈ shellSplit m z (scaleT t), p ≤ ⌊exp s⌋₊ := by
  filter_upwards [WedgeGrid.selLog_bounds,scaleT_log,eventually_ge_atTop 1,
    (tendsto_pow_atTop (by decide : 100 ≠ 0)).eventually
      (eventually_ge_atTop ((frozenLevel m).absNorm:ℝ))] with t hl ht ht' hw s hs
  have h₀ : 1 ≤ t^100 := one_le_pow₀ ht'
  have hh : t^100 < exp s := (log_lt_iff_lt_exp (pow_pos (zero_lt_one.trans_le ht') _)).mp hs
  refine ⟨Nat.le_floor (hw.trans hh.le),?_⟩
  simp [shellSplit]

def preTax : ℝ := 9 * dedekindZeta_residue K

lemma preTax_pos : 0 < preTax := mul_pos (by norm_num) (dedekindZeta_residue_pos K)

theorem pre_restrict :
    ∀ᶠ Y : ℕ in atTop, ∀ (z : O) {ε δ c C : ℝ}, ∀ᶠ t : ℝ in atTop,
      ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (s : ℝ), 0 < s → log (t^100) < s →
        ∀ r, primeDensity (q.selGood ⌊exp s⌋₊ ∩ oneDegreeBand K r (s/2)) ≤
          (preTax * q.density * t^100) * primeDensity (oneDegreeBand K r (s/2)) := by
  filter_upwards [selGood_density] with Y hy z ε δ c C
  filter_upwards [pre_level (freezeStep Y) z,WedgeGrid.selLog_bounds,scaleT_log]
    with t hl hh ht q s hs hts r
  let M := ⌊exp s⌋₊
  have hq := q.density_pos ht.1
  have hk := dedekindZeta_residue_pos K
  have hp := primeDensity_pos (selPrimes_prime M)
  refine density_restrict (selPrimes_prime M)
    (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).1) (band_sel_bound hs) ?_
  obtain ⟨hw,hw'⟩ := hl s hts
  have hn : 0 < WedgeGrid.selLog t := by
    have h : 0 < log (shellX (scaleT t):ℝ) := by
      apply log_pos
      have hx : 1 < shellX (scaleT t) := one_lt_pow₀ (by
        have := ht.1
        omega) (by decide)
      exact_mod_cast hx
    exact h
  have he := q.selSmall_normalization hw hw'
  change primeDensity (q.selSmall M) / (dedekindZeta_residue K * WedgeGrid.selLog t *
    primeDensity (selPrimes M)) = q.density at he
  rw [div_eq_iff (by positivity)] at he
  apply (hy q M).trans
  rw [he]
  have h₁ : 1.001 * WedgeGrid.selLog t ≤ 9 * t^100 := by
    linarith only [hh.2.1,show 0 ≤ t^100 by positivity]
  refine le_trans (b := 1.001 * WedgeGrid.selLog t *
    (dedekindZeta_residue K * q.density * primeDensity (selPrimes M))) ?_ ?_
  · exact le_of_eq (by ring)
  apply (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans
  unfold preTax
  exact le_of_eq (by ring)

end Aux
end
end Sixteen
end

-- PreChoice
section
open NumberField CMGold Finset Filter Real
open scoped Classical
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.ConeSelection

private lemma pre_price {s b h d j p a B r g L t : ℝ}
    (hs : 0 < s) (hd : 0 ≤ d) (hj : 0 ≤ j) (hp : 0 ≤ p)
    (hh : h ≤ d*s) (hn : j ≤ (g * p * t^100) * b) (hg : 0 ≤ g)
    (hm : s/2*b ≤ exp B * r) (hl : r ≤ L / sqrt (sqrt a)) :
    h*j ≤ (2*d*g*exp B*L) / sqrt (sqrt a) * p * t^100 := by
  calc
    _ ≤ d*s * ((g * p * t^100) * b) := mul_le_mul hh hn hj (mul_nonneg hd hs.le)
    _ = (2*d*g*p*t^100) * (s/2*b) := by ring
    _ ≤ (2*d*g*p*t^100) * (exp B * (L / sqrt (sqrt a))) :=
      mul_le_mul_of_nonneg_left
        (hm.trans (mul_le_mul_of_nonneg_left hl (exp_pos _).le)) (by positivity)
    _ = _ := by ring

theorem pre_layers_eventually :
    ∃ B : ℝ, 0 < B ∧ ∀ D : ℝ, 1 ≤ D → ∀ᶠ l₀ : ℕ in atTop,
      ∃ E : ℝ, 0 < E ∧ ∀ᶠ Y : ℕ in atTop, ∀ {z : O},
        ∀ {ε δ c C : ℝ}, ∀ᶠ t : ℝ in atTop,
          ∀ (q : FiberShell (freezeStep Y) z ε δ c C t) (a : ℝ),
            midCut t / 10 ≤ a → a ≤ 1 → ∃ (l u : ℕ) (J : Finset (Ideal O)),
              l₀ ≤ l ∧ l ≤ u ∧ 1/(⌈exp ((2:ℝ)^l)⌉₊:ℝ) ≤ a ∧
              D * stepLog u ≤ highK t * log (t^100) ∧ stepLog u ≤ (log (t^100))^2 ∧
              10 * highK t * log (t^100) ≤ exp ((2:ℝ)^u) ∧
              J ⊆ q.selGood ⌊exp (stepLog u)⌋₊ ∧
              (∀ P ∈ J, stepLog l ≤ log (P.absNorm:ℝ) ∧ log (P.absNorm:ℝ) < stepLog u) ∧
              (∀ i ∈ Ico l u, stepMass (stepBand J i) ≤ B) ∧
              highStart t * primeDensity J ≤ E / sqrt (sqrt a) * q.density * t^100 := by
  obtain ⟨B,hB,h⟩ := band_average_top
  obtain ⟨t₀,h₀⟩ := h.exists
  let R := highStart t₀
  have hR : BandAverage B R := h₀
  have hx := preBase_one
  have hb : 0 < preBase := zero_lt_one.trans hx
  refine ⟨B + log (2*preBase), by
    exact add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hB)
      (log_nonneg (by linarith only [hx])),?_⟩
  intro D hD
  have hd : 0 < prePad D := by
    have := zero_lt_one.trans_le hD
    unfold prePad
    positivity
  filter_upwards [pre_range hD,(tendsto_pow_atTop_atTop_of_one_lt preBase_one).eventually
    (eventually_ge_atTop (2*R))] with l₀ hl₀ hlR
  obtain ⟨L,hL,hL'⟩ := hl₀
  have hg := preTax_pos
  refine ⟨2*prePad D*preTax*exp B*L,by positivity,?_⟩
  filter_upwards [pre_restrict] with Y hy z ε δ c C
  filter_upwards [hy z (ε:=ε) (δ:=δ) (c:=c) (C:=C),hL',scaleT_log] with t hq ht ht' q a ha ha'
  have hf := ht a ha ha'
  simp only [stepLog_eq] at hf ⊢
  obtain ⟨l,u,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉⟩ := hf
  let s := preBase^u
  let r := preBase^l
  let M := ⌊exp s⌋₊
  let J := q.selGood M ∩ oneDegreeBand K r (s/2)
  have hs : 0 < s := pow_pos hb _
  have hr : 0 < r := pow_pos hb _
  have hl : 2*R ≤ r := hlR.trans (pow_le_pow_right₀ hx.le h₁)
  have hlim : R ≤ r := by linarith only [hl,hr]
  have hmid : r ≤ s/2 := by
    have hgrow := stepLog_grow l
    simp only [stepLog_eq] at hgrow
    have hsu : preBase^(l+1) ≤ s := pow_le_pow_right₀ hx.le (Nat.succ_le_iff.mpr h₂)
    unfold r at *
    linarith only [hr,hgrow,hsu]
  have hj : J ⊆ q.selGood M := inter_subset_left
  have hp : ∀ P ∈ J, Prime P := fun P hP => (q.selGood_properties (hj hP)).1
  refine ⟨l,u,J,h₁,h₂.le,h₃,h₄,h₅,h₆,hj,
    fun _ hP => band_sel_range hs (mem_inter.mp hP).2,?_,?_⟩
  · intro i hi
    refine step_mass_bound hR (fun P hP =>
      ((mem_oneDegreeBand K).mp (mem_inter.mp hP).2).1) ?_
    rw [stepLog_eq]
    have hu : 2*R ≤ preBase^i :=
      hl.trans (pow_le_pow_right₀ hx.le (mem_Ico.mp hi).1)
    linarith only [hu]
  exact pre_price hs hd.le (primeDensity_pos hp).le
    (q.density_pos ht'.1).le h₉ (hq q s hs h₈ r) hg.le
    (band_density_bound hR hr hlim hmid) h₇

end Aux
end
end Sixteen
end

end

section
-- DriftFinish
/- Adapted from @zhengjieji, Seven, Part028 (108bb05fa).
   Licensed under the Apache License, Version 2.0.
   https://www.apache.org/licenses/LICENSE-2.0
   Modified for conductor 16, degree eight and four positions. -/

open Seven
section
open scoped Classical
open Finset Real Filter
/- Adapted for conductor 16 from the Goldbach community's conductor 20 proof,
   AntoQuarticCyclotomicTwentyAllspaceUniversalConjecture (commit d6fe13e96, Apache-2.0),
   https://github.com/CGandGameEngineLearner/goldbach-proofs .
   This file also credits the sources used by that proof. -/
namespace Sixteen
noncomputable section
namespace Aux
open Sixteen.Mobile
variable [Reach]

open Sixteen.ConeSelection Sixteen.WedgeGrid
namespace Sift

variable {m : ℕ} {z : O} {ε δ c C t : ℝ}
def OnPlane (q : FiberShell m (home z) ε δ c C t) (g : Scope q) (D : ℝ) : Prop :=
  ∀ a, midCut t / 10 ≤ a → a ≤ 1 → ∀ i j : Fin 4, i ≠ j → ∀ k : Fin 4,
    ∃ (N : ℕ) (_ : Fintype (Γ N)), g.n ≤ N ∧ principalGrid N ≤ principalGrid g.n ∧
    ∃ W : Finset (AddChar (Γ N) ℂ), (W.card:ℝ) ≤ (t^100)^(highK t) ∧
    ∃ J : Γ N → ℂ, (∀ x, J x * q.slideSource N k x = q.slideSource N k x) ∧
      (∀ ξ ∉ W, fiberFourier J ξ = 0) ∧
      highStart t * (∑ x, ‖J x * moveGate q N i j k a x‖^2) ≤
        D / sqrt (sqrt a) * q.density * t^100 * ((∑ x, ‖moveGate q N i j k a x‖^2) +
          q.density * totalMass (q.F N))


open CMGold
def Last : Prop :=
  ∃ E : ℝ, 0 < E ∧ ∀ᶠ Y : ℕ in atTop,
    ∀ {ε δ c C : ℝ}, 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
    ∀ᶠ t : ℝ in atTop, ∀ {z : O}, z ≠ 0 → nrm z ≤ Y → Light (freezeStep Y) z t →
    ∀ (q : FiberShell (freezeStep Y) (home z) ε δ c C t)
      (g : Scope q), OnPlane q g E

lemma stepW_compare {l i : ℕ} (h : l ≤ i) : 1/(stepW i:ℝ) ≤ 1/(stepW l:ℝ) := by
  have hh : stepW l ≤ stepW i := Nat.ceil_mono (exp_le_exp.mpr
    (pow_le_pow_right₀ (by norm_num) h))
  exact one_div_le_one_div_of_le ((exp_pos _).trans_le (stepW_left _)) (Nat.cast_le.mpr hh)

lemma price {E a D M p R X Y H β : ℝ} (hH : 0 ≤ H) (hp : 0 ≤ p)
    (hM : 0 ≤ M) (hX : 0 ≤ X)
    (hY : Y ≤ (exp (1+4*D)+1)*β*(X+p*M))
    (hb : H * β ≤ E/sqrt (sqrt a)*p*R) :
    H*Y ≤ ((exp (1+4*D)+1)*E)/sqrt (sqrt a)*p*R*(X+p*M) := by
  apply (mul_le_mul_of_nonneg_left hY hH).trans
  convert mul_le_mul_of_nonneg_right hb
    (show 0 ≤ (exp (1+4*D)+1)*(X+p*M) by positivity) using 1 <;> ring

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
theorem last : Last := by
  obtain ⟨B,hB,hchoice⟩ := pre_layers_eventually
  obtain ⟨D,hD,hpack⟩ := step_pack hB
  obtain ⟨start,hs⟩ := eventually_atTop.mp hpack
  obtain ⟨l₀,h₀,hst,E,hE,hch⟩ := ((eventually_ge_atTop start).and
    ((stage_eventually).and (hchoice (D+1) (by linarith)))).exists
  refine ⟨(exp (1+4*D)+1)*E,by positivity,?_⟩
  filter_upwards [hst,hch] with Y h₁ h₂ ε δ c C he he' hd hc
  filter_upwards [h₁ (C:=C) he he' hd hc,h₂ (z:=0) (ε:=ε) (δ:=δ) (c:=c) (C:=C),
    pre_lift (m:=freezeStep Y) (z:=0) (ε:=ε) (δ:=δ) (C:=C) hc,
    eventually_ge_atTop (1:ℝ)] with t hstage hget hlift ht
  intro z hz hnrm hL q g a ha hu e f hef j
  obtain ⟨l,u,I,hl,hlu,ha',hbudget,htop,hh,hgood,hlog,hband,hβ⟩ := hget q a ha hu
  obtain ⟨k,A,ν,hall,hdis,hmon,hvalid,hsq,hpay⟩ := hs l (h₀.trans hl) u hlu I hlog hband
  have hseen : seen A k = I := hall
  have rows : Rows A ν k l u D := ⟨hdis,hmon,by rw [hseen]; exact hvalid,hsq⟩
  rw [← hseen] at hgood hβ
  have hrun {N : ℕ} [Fintype (Γ N)] (hn : g.n ≤ N) (hn' : principalGrid N ≤ principalGrid g.n)
      (i : ℕ) (hi : l ≤ i) (hi' : i ≤ u) : Stage q N e f j a i :=
    hstage hz hnrm hL q g hn hn' i (hl.trans hi) ((stepLog_mono hi').trans htop)
      a ((stepW_compare hi).trans ha') hu e f hef j
  have hrow {N : ℕ} [Fintype (Γ N)] (hn : g.n ≤ N) (hn' : principalGrid N ≤ principalGrid g.n)
      (b : ℕ) (hb : b < k) : Stage q N e f j a (ν b) := by
    obtain ⟨hi,hi'⟩ := mem_Ico.mp (hvalid b hb).1
    exact hrun hn hn' (ν b) hi hi'.le
  let _ : Fintype (Γ g.n) := @Fintype.ofFinite _ g.finite
  have hsp : D * stepLog u ≤ highK t * log (t^100) := le_trans
    (mul_le_mul_of_nonneg_right (by linarith only : D ≤ D+1) (stepLog_pos u).le) hbudget
  obtain ⟨N,hN,hn,hn',W,hW,J,hJ,hF,hsize,hinside⟩ :=
    hlift q g j k A (fun b => stepLog (ν b+1))
      (fun b hb => rows.group hb (hrow le_rfl le_rfl b hb) hgood) (hpay.trans hsp)
  refine ⟨N,hN,hn,hn',W,hW,J,hJ,hF,?_⟩
  have top := hrun hn hn' u hlu le_rfl
  have hh' : 10*(highK t*log (t^100)) ≤ exp ((2:ℝ)^u) := by
    rw [← mul_assoc];exact hh
  have ans := rows.both (hrow hn hn') top hh' hgood hsize hinside
  have hlog' : 0 ≤ log (t^100) := log_nonneg (one_le_pow₀ ht)
  exact price (by unfold highStart;positivity) top.ready.density.le top.ready.mass
    (sum_nonneg fun _ _ => sq_nonneg _) ans hβ

end Sift

end Aux
end
end Sixteen
end

end

section
-- DriftPlane
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
open Sixteen.Mobile

lemma plane_edge (hm : 0 < m) (t : ℝ) (z : O) (ξ : AddChar (Γ n) ℂ) :
    ‖edgeSymbol (gridMap n) z (positions root16) (unitPool m (scaleT t)) ξ 0 1‖ =
      plane n m z t ξ := by
  let e : Window.Direction := ⟨(0,1),by decide⟩
  have hh := Window.edge_eq (gridMap n) hm (scaleT t) z e ξ
  rw [← show fiberMultiplier (fun i => gridMap n (Window.label m (scaleT t) z e i)) ξ =
    edgeSymbol (gridMap n) z (positions root16) (unitPool m (scaleT t)) ξ 0 1 from hh]
  unfold fiberMultiplier plane
  have he (i : ↥(unitSquare m (scaleT t))) : Window.label m (scaleT t) z e i =
      z*(unitScale m i.val : O) - z := by
    change z * ((1:O)-0) * (_ - 1) = _
    ring
  simp_rw [he,map_sub,AddChar.map_sub_eq_div]
  rw [← expect_div,norm_div,AddChar.norm_apply,div_one]
  rfl

variable [Reach]

theorem screened {E : ℝ} (hm : 0 < m)
    (q : FiberShell m (home z) ε δ c C t) (g : Scope q)
    (hs : Sift.OnPlane q g E) :
    Screened q g.n z E := by
  intro a h₁ h₂ k
  obtain ⟨N,hN,hn,hn',W,hW,J,hJ,hF,h⟩ := hs a h₁ h₂ 0 1 (by decide) k
  refine ⟨N,hN,hn,hn',W,hW,J,hJ,hF,?_⟩
  have he : moveGate q N 0 1 k a = gateSource (q.slideSource N k) (plane N m z t) a := by
    unfold moveGate
    simp_rw [plane_edge hm]
    rfl
  rw [he] at h
  exact h

end
end Sixteen.Front.Slide

end

section
-- DriftLight
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
open Sixteen.Mobile

def ceiling (ρ : ℝ) : Reach := ⟨bigSide ρ⟩

lemma nrm_unit (u : Oˣ) (z : O) : nrm ((u:O)*z) = nrm z := by
  have hu : nrm (u:O) = 1 := by
    apply Nat.eq_one_of_dvd_one
    exact ⟨nrm (↑u⁻¹ : O),by rw [← nrm_mul,Units.mul_inv]; simp [nrm]⟩
  rw [nrm_mul,hu,one_mul]

lemma light_bound (hs : Accurate ρ t) (ht : 1 ≤ t) (hr : ρ ≤ 1/1000000) :
    t * (exp ((1-3*ρ)*t^100) * (2*(Three.rangeB ρ t:ℝ))) ≤ (bigSide ρ t:ℝ)/2 := by
  let A := ρ/10*t^100
  have hl := hs.large
  have h₁ : t ≤ exp A := by
    apply le_trans _ hs.growth
    rw [← pow_mul]
    exact le_self_pow₀ ht (by decide)
  have h₂ : (2:ℝ) ≤ exp A := by unfold A; linarith only [hl,add_one_le_exp (ρ/10*t^100)]
  rw [le_div_iff₀' (by norm_num)]
  apply (mul_le_mul h₂ (mul_le_mul h₁
    (mul_le_mul_of_nonneg_left (mul_le_mul h₂ (Nat.floor_le (exp_pos _).le)
      (by positivity) (exp_pos _).le) (exp_pos _).le) (by positivity) (exp_pos _).le)
      (by positivity) (exp_pos _).le).trans
  simp only [← exp_add,A]
  have h₃ := mul_le_mul_of_nonneg_right hr (show 0 ≤ t^100 by positivity)
  exact slide_floor (by linarith only [hl,h₃]) (by linarith only [hl,h₃])

theorem light (hm : 0 < m) (hr : 0 < ρ) (hr' : ρ ≤ 1/1000000) (hmρ : 1 ≤ ρ*narrowing m)
    (z : O) :
    ∀ᶠ t : ℝ in atTop, ∀ u : Oˣ, geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100) →
      @Light (ceiling ρ) m ((u:O)*z) t := by
  let b (e : Window.Direction) := z * (positions root16 e.val.2 - positions root16 e.val.1)
  filter_upwards [accurate hr,eventually_ge_atTop (1:ℝ),eventually_all.mpr fun e =>
    Three.tight_both (show 0 < 1 by decide) hm hr hmρ (b e)]
    with t hs ht' hh u hu
  refine ⟨_,by positivity,?_,light_bound hs ht' hr'⟩
  intro e i
  have hi := (hh e).2 i.val i.property
  have hz := (hh e).2 0 (by simp [baseBox,unitSquare,mem_unitIndices])
  rw [unitFrequency,unitScale_zero,Units.val_one,mul_one] at hz
  have he : Window.label m (scaleT t) ((u:O)*z) e i =
      (u:O)*(unitFrequency m (b e) i.val - b e) := by
    unfold Window.label displacement unitFrequency b
    ring
  rw [he]
  refine (ht_mul_le _ _).trans (mul_le_mul hu ?_ (ht_nonneg _) (exp_pos _).le)
  rw [sub_eq_add_neg,two_mul]
  exact (ht_add_le _ _).trans (add_le_add hi (by rw [ht_neg];exact hz))

end
end Sixteen.Front.Slide

end

section
-- DriftScope
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
open Sixteen.Mobile

lemma available (he : 0 < ε) (he' : ε ≤ 1/1000) (hd : 0 < δ) (hr : 0 < ρ)
    (hr' : ρ ≤ 1/1000000) :
    letI : Reach := ceiling ρ
    ∀ᶠ t : ℝ in atTop, ∀ (q : FiberShell m z ε δ c C t)
    (n : ℕ) [Fintype (Γ n)], (1+ε/2)*gridSide δ (scaleT t) < n →
      (n:ℝ) ≤ (1+ε)*gridSide δ (scaleT t) →
      principalGrid n ≤ spanI (coneLevel (frozenLevel m) q.D) →
      ∃ g : Scope q, g.n = n := by
  letI : Reach := ceiling ρ
  filter_upwards [scaleT_atTop.eventually (gridSide_bounds hd),
    side_room hr (show 0 < ε*δ/4 by positivity),WedgeGrid.grid_volume hd]
    with t ⟨_,hg,_⟩ hs hv q n hn hl hu hp
  have h : gridSide δ (scaleT t) + 4*bigSide ρ t < n := by
    apply (Nat.cast_lt (α:=ℝ)).mp
    push_cast
    linarith only [hl,hs,mul_le_mul_of_nonneg_left hg he.le,
      mul_nonneg (show 0 ≤ ε*δ by positivity) (Nat.cast_nonneg (α:=ℝ) (scaleT t))]
  have hi : (gridSide δ (scaleT t):ℝ) + 4*bigSide ρ t < n := by exact_mod_cast h
  refine ⟨⟨n,inferInstance,hp,?_,h,?_,?_⟩,rfl⟩
  · exact Nat.floor_pos.mpr (one_le_exp_iff.mpr (mul_nonneg (by linarith) (by positivity)))
  · exact hu.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  · change (gridSide δ (scaleT t):ℝ) + 2*(bigSide ρ t + (WedgeGrid.draws:ℝ)*WedgeGrid.smooth t) ≤ _
    linarith only [hi,hv (n:=gridSide δ (scaleT t)) le_rfl,
      Nat.cast_nonneg (α:=ℝ) (WedgeGrid.inner t),Nat.cast_nonneg (α:=ℝ) (bigSide ρ t)]

end
end Sixteen.Front.Slide

end

section
-- DriftBound
-- SPDX-License-Identifier: Apache-2.0

open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
open Sixteen.Mobile

set_option maxHeartbeats 700000 in
theorem drift (hr : 0 < ρ) (hr' : ρ ≤ 1/1000000) (he₀ : 0 < e) (w : ℕ) (hmw : 1 ≤ ρ*w) :
    ∃ θ K₀ : ℝ, 0 < θ ∧ θ ≤ 1 ∧ 0 < K₀ ∧
    ∀ᶠ Y : ℕ in atTop, narrowing (freezeStep Y) = w →
    ∀ {z : O} {ε δ c C : ℝ}, z ≠ 0 → nrm z ≤ Y → 0 < ε → ε ≤ 1/1000 → 0 < δ → 0 < c →
      ∀ᶠ t : ℝ in atTop, Sixteen.Aux.Good t → ∀ (q : FiberShell (freezeStep Y) 0 ε δ c C t)
      (n : ℕ) [Fintype (Γ n)], (1+ε/2)*gridSide δ (scaleT t) < n →
      (n:ℝ) ≤ (1+ε)*gridSide δ (scaleT t) →
      principalGrid n ≤ spanI (coneLevel (frozenLevel (freezeStep Y)) q.D) →
      ∀ u : Oˣ, geoConst K * ht (u:O) ≤ exp ((1-3*ρ)*t^100) → ∀ j : Fin 4,
      Transfer (t:=t) (q.slideSource n j) (plane n (freezeStep Y) ((u:O)*z) t)
        θ (q.density*totalMass (q.F n)) e K₀ := by
  letI : Reach := ceiling ρ
  obtain ⟨E,hE,h⟩ := Sift.last
  obtain ⟨θ,K₀,hθ,hθ',hK,ht⟩ := plane_transfer w he₀ hE
  refine ⟨θ,K₀,hθ,hθ',hK,?_⟩
  filter_upwards [h] with Y hv hw
  have hm := freezeStep_pos Y
  have hmρ : 1 ≤ ρ*narrowing (freezeStep Y) := hw.symm ▸ hmw
  intro z ε δ c C hz hZ he he' hd hc
  filter_upwards [hv (C:=C) he he' hd hc,
    ht hm hw (C:=C) hz he he' hd hc hr hr' hmρ 0,light hm hr hr' hmρ z,
    available (m:=freezeStep Y) (z:=0) (C:=C) (c:=c) he he' hd hr hr']
    with t hp ht' hl hs hg q n inst hen hn hj u hu
  apply ht' hg q n hen u hu
  obtain ⟨g,hg'⟩ := hs q n hen hn hj
  have hL := hp (mul_ne_zero u.ne_zero hz) ((nrm_unit u z).le.trans hZ) (hl u hu) q g
  rw [←hg']
  exact screened hm q g hL

end
end Sixteen.Front.Slide

end

section
-- Alight
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}

def stratum (a b : ℝ) := if a ≤ b then b else 0

def lit (a b : ℝ) := if a ≤ b then (1:ℝ) else 0

lemma lit_lower (a b : ℝ) : 0 ≤ lit a b := by unfold lit; split <;> norm_num
lemma lit_upper (a b : ℝ) : lit a b ≤ 1 := by unfold lit; split <;> norm_num

def spare (t θ : ℝ) (s : ℝ) := stratum (entryCut t) s - stratum θ s

lemma spare_nonneg (ht : entryCut t ≤ θ) (h : 0 ≤ a) : 0 ≤ spare t θ a := by
  unfold spare stratum
  by_cases hh : θ ≤ a
  · rw [ite_eq_left hh,ite_eq_left (ht.trans hh),sub_self]
  rw [ite_eq_right hh,sub_zero]
  split <;> linarith

lemma spare_bound (t θ : ℝ) (ha : a ≤ 1) :
    a ≤ entryCut t + (spare t θ a + lit θ a) := by
  have h : 0 ≤ entryCut t := by unfold entryCut; positivity
  unfold spare stratum lit
  split <;> split <;> linarith

lemma Transfer.spare_bound {H : AddChar (Γ n) ℂ → ℝ} (h : Transfer (t:=t) f H θ Y e K₀) :
    (𝔼 ξ, spare t θ (H ξ) * ‖fiberFourier f ξ‖^2) ≤ 2*e*Y := by
  have he : (𝔼 ξ, spare t θ (H ξ) * ‖fiberFourier f ξ‖^2) =
      above f H (entryCut t) - above f H θ := by
    simp only [spare, stratum, sub_mul, ite_mul, zero_mul,expect_sub_distrib,above]
  rw [he]
  exact sub_le_iff_le_add'.mpr h.1

lemma Transfer.lit_bound {H : AddChar (Γ n) ℂ → ℝ} (h : Transfer (t:=t) f H θ Y e K₀) :
    (𝔼 ξ, lit (θ/5) (H ξ) * ‖fiberFourier f ξ‖^2) ≤ K₀*Y := by
  simpa only [lit,ite_mul,zero_mul,one_mul,upperMass] using h.2

lemma topcut_span (ht : 2 ≤ log t) : 2 * entryCut t ≤ Three.topCut t := by
  rw [Three.topCut_eq]
  exact mul_le_mul_of_nonneg_right ht (by unfold entryCut; positivity)

def strand (n m : ℕ) (t : ℝ) (z : O) (w : ℤ) :=
  plane n m (z * (Three.vertical w : O)) t

lemma average_plane (m : ℕ) (t : ℝ) (V : Finset ℤ) (z : O) (ξ : AddChar (Γ n) ℂ) :
    grain n m z t V ξ ≤ 𝔼 w ∈ V, strand n m t z w ξ := by
  have he : (𝔼 w : ↥(Three.block m t V), ξ (gridMap n (z*(Three.unitScale m w.val : O)))) =
      𝔼 w ∈ V, 𝔼 i : ↥(baseBox m t),
        ξ (gridMap n (z * (Three.vertical w:O) * (unitScale m i.val : O))) := by
    have bridge {α : Type} (s : Finset α) (f : α → ℂ) :
        (𝔼 i : ↥s, f i.val) = 𝔼 i ∈ s, f i := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_coe,expect_eq_sum_div_card]
      exact congrArg (fun x : ℂ => x/s.card) (sum_finset_coe f s)
    rw [bridge (Three.block m t V) (fun w => ξ (gridMap n (z*(Three.unitScale m w : O)))),
      Three.block,expect_product,expect_comm]
    refine expect_congr rfl fun w _ => ?_
    rw [bridge (baseBox m t) (fun i => ξ (gridMap n (z*(Three.vertical w:O)*(unitScale m i : O))))]
    refine expect_congr rfl fun i _ => ?_
    rw [Three.unitScale,Units.val_mul]
    unfold Three.vertical
    congr 2
    ring
  rw [grain,he]
  exact RCLike.norm_expect_le (K:=ℂ)

end
end Sixteen.Front.Slide

end

section
-- AlightMove
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}

def pulse (n m : ℕ) (t θ : ℝ) (z : O) (V : Finset ℤ) (ξ : AddChar (Γ n) ℂ) :=
  𝔼 w ∈ V, lit θ (strand n m t z w ξ)

def waste (n m : ℕ) (t θ : ℝ) (z : O) (V : Finset ℤ) (ξ : AddChar (Γ n) ℂ) :=
  min (grain n m z t V ξ) (Three.topCut t) +
    2 * 𝔼 w ∈ V, spare t θ (strand n m t z w ξ)

lemma waste_nonneg (ht : 2 ≤ log t) (hh : entryCut t ≤ θ) (ξ : AddChar (Γ n) ℂ) :
    0 ≤ waste n m t θ z V ξ := by
  apply add_nonneg (le_min (grain_nonneg ξ) (le_trans _ (topcut_span ht)))
    (mul_nonneg (by norm_num) (expect_nonneg fun w _ => spare_nonneg hh (norm_nonneg _)))
  unfold entryCut
  positivity

lemma waste_bound (hv : V.Nonempty) (ht : 2 ≤ log t) (hh : entryCut t ≤ θ)
    (ξ : AddChar (Γ n) ℂ) :
    grain n m z t V ξ ≤ waste n m t θ z V ξ + 2 * pulse n m t θ z V ξ := by
  have hx (w : ℤ) : strand n m t z w ξ ≤ 1 := (plane_range _ _ _ _ _).2
  have he := (average_plane m t V z ξ).trans
    (expect_le_expect fun w _ => spare_bound t θ (hx w))
  rw [expect_add_distrib,expect_const hv,expect_add_distrib] at he
  have hl : 0 ≤ 𝔼 w ∈ V, spare t θ (strand n m t z w ξ) :=
    expect_nonneg fun w _ => spare_nonneg hh (norm_nonneg _)
  have hp : 0 ≤ 𝔼 w ∈ V, lit θ (strand n m t z w ξ) :=
    expect_nonneg fun _ _ => lit_lower _ _
  unfold waste pulse
  rcases le_total (grain n m z t V ξ) (Three.topCut t) with h|h
  · rw [min_eq_left h]
    linarith only [hl,hp]
  rw [min_eq_right h]
  linarith only [h,he,topcut_span ht,hl,hp,show 0 ≤ entryCut t by unfold entryCut; positivity]

def cost (f : Γ n → ℂ) (p : AddChar (Γ n) ℂ → ℝ) :=
  𝔼 ξ, p ξ * ‖fiberFourier f ξ‖^2

lemma waste_cost (hv : V.Nonempty) (hc : clipped f (grain n m z t V) (Three.topCut t) ≤ e*Y)
    (hs : ∀ w ∈ V, Transfer (t:=t) f (strand n m t z w) θ Y e K₀) :
    cost f (waste n m t θ z V) ≤ 5*e*Y ∧ cost f (pulse n m t (θ/5) z V) ≤ K₀ * Y := by
  constructor
  · unfold cost waste
    simp only [add_mul,mul_assoc (2:ℝ),expect_mul,expect_add_distrib]
    rw [← mul_expect]
    rw [expect_comm (s:=univ) (t:=V)]
    have hu := expect_le hv (fun w h => (hs w h).spare_bound)
    unfold clipped at hc
    linarith only [hc,hu]
  unfold cost pulse
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_le hv (fun w h => (hs w h).lit_bound)

end
end Sixteen.Front.Slide

end

section
-- AlightBatch
open Real CMGold Seven NumberField Finset Filter
open scoped Classical BigOperators Topology
namespace Sixteen.Front.Slide
noncomputable section

open Sixteen.ConeSelection Sixteen.Aux
variable {ρ ε δ t a c C e v : ℝ} {m b n d D B j : ℕ} {z z' : O} {u : Oˣ}
  {V : Finset ℤ} [Fintype (Γ n)] {q : FiberShell m z ε δ c C t}
variable {c₀ c₁ K₀ M : ℝ}
variable {Y θ : ℝ} {f : Γ n → ℂ}
variable {U : Batch}

def rootsBox (m : ℕ) (t : ℝ) : Batch where
  I := ↥(Three.block m t (Three.series m t))
  ne := (Three.block_nonempty _ _ (Three.series_nonempty m t)).to_subtype
  u w := Three.unitScale m w.val

lemma panel (n m : ℕ) [Fintype (Γ n)] (z : O) (t : ℝ) (i : Fin 8) (ξ : AddChar (Γ n) ℂ) :
    wave (gridMap n) z (rootsBox m t).raw i ξ =
      grain n m (z * direction i) t (Three.series m t) ξ := by
  let P := rootsBox m t
  let d := z * direction i
  have hh (w : P.I) : ξ (gridMap n (d * (P.raw w - 1))) =
      ξ (gridMap n (d * P.raw w)) / ξ (gridMap n d) := by
    rw [mul_sub,mul_one,map_sub,AddChar.map_sub_eq_div]
  change ‖𝔼 w : P.I, ξ (gridMap n (d * (P.raw w - 1)))‖ =
    ‖𝔼 w : P.I, ξ (gridMap n (d * P.raw w))‖
  simp_rw [hh]
  rw [← expect_div,norm_div,AddChar.norm_apply,div_one]

def lightMean (U : Batch) (n m : ℕ) (z : O) (t θ : ℝ)
    (ξ : AddChar (Γ n) ℂ) :=
  𝔼 i, 𝔼 j, pulse n m t θ (z*U.raw i*direction j) (Three.series m t) ξ

def wage (U : Batch) (n m : ℕ) (z : O) (t θ : ℝ)
    (ξ : AddChar (Γ n) ℂ) :=
  𝔼 i, 𝔼 j, waste n m t θ (z*U.raw i*direction j) (Three.series m t) ξ

lemma wage_nonneg (ht : 2 ≤ log t) (hh : entryCut t ≤ θ) (ξ : AddChar (Γ n) ℂ) :
    0 ≤ wage U n m z t θ ξ :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => waste_nonneg ht hh ξ

lemma light_split (ht : 2 ≤ log t) (hh : entryCut t ≤ θ)
    (U : Batch) (z : O) (m : ℕ) (ξ : AddChar (Γ n) ℂ) :
    ((rootsBox m t).pair U).intensity (gridMap n) z ξ ≤
      wage U n m z t θ ξ + 2 * lightMean U n m z t θ ξ := by
  refine (Batch.score_pair _ _ _ _ _).trans ?_
  unfold wage lightMean
  rw [mul_expect,← expect_add_distrib]
  refine expect_le_expect fun i _ => ?_
  rw [mul_expect,← expect_add_distrib]
  refine expect_le_expect fun j _ => ?_
  rw [panel]
  exact waste_bound (Three.series_nonempty m t) ht hh ξ

lemma cost_avg {I : Type} [Fintype I] [Nonempty I]
    (G : I → AddChar (Γ n) ℂ → ℝ) (h : ∀ i, cost f (G i) ≤ Y) :
    cost f (fun ξ => 𝔼 i, G i ξ) ≤ Y := by
  unfold cost
  simp_rw [expect_mul]
  rw [expect_comm]
  exact expect_le univ_nonempty fun i _ => h i

end
end Sixteen.Front.Slide

end
