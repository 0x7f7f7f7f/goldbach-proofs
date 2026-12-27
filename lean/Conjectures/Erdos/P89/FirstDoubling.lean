import Mathlib
import Conjectures.Erdos.P89.UniformPlaces

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- FirstDoubling -/
section
noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem price_estimate (C : ℝ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n →
      Levels.price P C (exp (10*b*W n)^4) (exp (b*W n)) (exp (2*b*W n)) (exp (10*b*W n))
        ≤ exp (0.1*W n)*n^3 := by
  have hr : ∀ᶠ x in atTop,
      128*C*(4*(10*b*x)) + exp (b*x)*(2*(exp (2*b*x)^2*21*(C*exp (1*x)/exp (10*b*x))))
        ≤ exp (0.1*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,eventually_ge_atTop 1] with n hr hn P hP
  subst n
  rw [one_mul,expW hn] at hr
  unfold Levels.price Local.scale
  rw [log_pow,log_exp]
  push_cast
  convert mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ (P.card:ℝ)^3) using 1 <;>
    first | rfl | ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem loss_estimate (C : ℝ) (hb : 1 ≤ b) :
    ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
      Levels.loss P C (exp (10*b*W n)^4) (exp (b*W n)) (exp (2*b*W n)) (exp (10*b*W n))
        ≤ exp (-0.1*W n)*n^2 := by
  have hr : ∀ᶠ x in atTop, exp (b*x) / exp (2*b*x) + 2*exp (-0.2*x) ≤ exp (-0.1*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hr,price_estimate C hb,
    tendsto_W.eventually (eventually_ge_atTop 0),eventually_ge_atTop 1]
    with n hr hc hx hn P hP hp
  subst n
  have he := root_price (b := 0.2) hn hp (hc P rfl) hx (by norm_num)
  apply le_trans _ (mul_le_mul_of_nonneg_right hr (sq_nonneg (P.card:ℝ)))
  unfold Levels.loss
  rw [add_mul,mul_assoc 2 (exp (-0.2*W P.card))]
  exact add_le_add (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem small_lists (hA : 1 ≤ A) (hC : SparseCount C) (hc : 0 ≤ C) :
    ∀ᶠ n in atTop, ∀ {P : Finset ℂ}, P.card = n → ratio P ≤ 1 →
      ∀ {F : StableField}, (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 →
      ∀ I : Finset (Place F.K), (∀ i ∈ I, (prime i:ℝ) ≤ exp (A*W n)) →
      (I.card:ℝ) ≤ exp ((A+1)*W n) ∧
      ∀ {i : Bool} (X : Axis P F i), ∃ D, Lists X id I D (exp (83*(A+1)*W n)) ∧
        ((P.offDiag \ D).card:ℝ) ≤ exp (-0.1*W n)*n^2 := by
  have hb : 1 ≤ A+1 := by linarith
  have hi : ∀ᶠ x in atTop, (exp (A*x)+1)*(100*x^3)+100*x^3 ≤ exp ((A+1)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hl : ∀ᶠ x in atTop, exp (2*(A+1)*x)*exp (10*(A+1)*x)^8*9 ≤ exp (83*(A+1)*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [tendsto_W.eventually hi,tendsto_W.eventually hl,
    tendsto_W.eventually (grows (by linarith : 0 < 10*(A+1)) 1024),
    loss_estimate C hb,eventually_ge_atTop 1] with n hi hl hz he hn P hP hp F hf I hu
  subst n
  have h₁ := Small.small_size (multiplicity I) (by positivity) hu (exp_pos _).le
  have h₂ : (I.card:ℝ) + Module.finrank ℚ F.K ≤ exp ((A+1)*W P.card) :=
    le_trans (add_le_add (h₁.trans (mul_le_mul_of_nonneg_left hf (by positivity))) hf) hi
  refine ⟨(le_add_of_nonneg_right (by positivity)).trans h₂,?_⟩
  intro i X
  have hr : Regular P C (exp (10*(A+1)*W P.card)^4) :=
    ⟨hC,hc,hn,le_trans (by norm_num : (2:ℝ) ≤ 1024^4)
      (pow_le_pow_left₀ (by norm_num) hz _)⟩
  obtain ⟨D,hD,h⟩ := simultaneous hr X id h₂ (exp_pos (2*(A+1)*W P.card)) hz le_rfl
  exact ⟨D,⟨hD.off,fun i hi => (hD.finite i hi).trans hl,
    hD.arch.trans (pow_le_pow_left₀ (by positivity) hl _)⟩,h.trans (he P rfl hp)⟩
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem list_power (hg : 0 < γ) (ha : 0 < a) :
    ∀ᶠ x in atTop, ∀ m : ℕ, (m:ℝ) ≤ exp (2*γ*x) →
      exp (a*x)^m ≤ big (6*γ) x := by
  have hr : ∀ᶠ x in atTop, exp (2*γ*x) * (a*x) ≤ exp (6*γ*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  filter_upwards [hr,eventually_ge_atTop (0:ℝ)] with x hx hx' m hm
  rw [big,← exp_nat_mul,exp_le_exp]
  exact le_trans (mul_le_mul_of_nonneg_right hm (by positivity)) hx

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def vectorCount (F : StableField) (a γ x : ℝ) :=
  big (6*γ) x * (Small.patternLimit (exp (a*x)) (exp (2*γ*x)) (exp (83*a*x)) *
    (exp (83*a*x)^Module.finrank ℚ F.K * unitLimit F))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem vector_power (hg : 0 < γ) (ha : 0 < a) (hb : 6*γ < b) :
    ∀ᶠ x in atTop, ∀ F : StableField, (Module.finrank ℚ F.K : ℝ) ≤ 100*x^3 →
      2 * vectorCount F a γ x ^ 2 ≤ big b x := by
  have hr : ∀ᶠ x in atTop, 100*x^3 ≤ exp (2*γ*x) := by ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
  have hs : ∀ᶠ x in atTop, exp (2*γ*x)+1 ≤ exp (6*γ*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals constructor <;> linarith
  filter_upwards [list_power hg ha,list_power hg (show 0 < 83*a by positivity),hr,hs,
    grows (show 0 < 83*a by positivity) (2*exp 1+1),big_ge (show 0 < 6*γ by positivity) 2,
    big_pow hb 13] with x h₁ h₂ h₃ h₄ h₅ h₆ h₇ F hf
  have hq := Nat.floor_le (exp_pos (2*γ*x)).le
  have h₈ : (↑(⌊exp (2*γ*x)⌋₊+1) : ℝ) ≤ big (6*γ) x := by
    rw [Nat.cast_add,Nat.cast_one]
    exact (add_le_add_left hq 1).trans
      (h₄.trans (by unfold big; linarith [add_one_le_exp (exp (6*γ*x))]))
  have h₉ := h₂ _ (hf.trans h₃)
  have hu : unitLimit F ≤ big (6*γ) x :=
    (pow_le_pow_left₀ (by positivity) h₅ _).trans h₉
  have hb' : 0 ≤ big (6*γ) x := (big_one _ _).trans' zero_le_one
  apply le_trans _ h₇
  let T := big (6*γ) x
  have ht : T^13 = T * (T * (T*T*T * (T*T)))^2 := by ring
  rw [ht]
  unfold vectorCount Small.patternLimit
  exact mul_le_mul h₆ (pow_le_pow_left₀ (by unfold unitLimit big; positivity)
    (mul_le_mul_of_nonneg_left
      (mul_le_mul (mul_le_mul (mul_le_mul h₈ (h₁ _ hq) (by positivity) hb')
        (h₂ _ hq) (by positivity) (mul_nonneg hb' hb'))
        (mul_le_mul h₉ hu (by unfold unitLimit; positivity) hb') (by unfold unitLimit; positivity)
        (mul_nonneg (mul_nonneg hb' hb') hb')) hb') _) (sq_nonneg _) hb'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem deletion_power (he : 0 < e) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ x in atTop, ∀ n : ℝ,
      4 * (exp (-0.0005*x)*n^2 + (exp (-0.1*x)*n^2 + exp (-e*x)*n^2)) ≤
      exp (-d*x)*n*n := by
  let d := min 0.0001 (e/2)
  have hd : d ≤ 0.0001 := min_le_left _ _
  have hd' : d ≤ e/2 := min_le_right _ _
  have hr : ∀ᶠ x in atTop, 4*(exp (-0.0005*x)+(exp (-0.1*x)+exp (-e*x))) ≤ exp (-d*x) := by
    ((first | apply Rate.le | apply Rate.lt); (with_reducible repeat' first | apply Rate.const | apply Rate.self | exact Rate.power _ | apply Rate.pow | apply Rate.div | apply Rate.mul | apply Rate.add); all_goals (try norm_num); all_goals (try linarith))
    all_goals repeat' first | constructor | linarith
  refine ⟨d,by unfold d; positivity,?_⟩
  filter_upwards [hr] with x h n
  convert mul_le_mul_of_nonneg_right h (sq_nonneg n) using 1 <;> first | rfl | ring
end Erdos89.Growth

end

noncomputable section
open Finset Real Filter
open scoped Classical

namespace Erdos89.Growth

variable {f g : ℝ → ℝ} {a b c d : ℝ}

open Local Erdos89.Lattice FinitePlace Motion NumberField

variable {P U : Finset ℂ} {E D : Finset Segment} {F : StableField}
    {x s C H N K Q Z R J Y M B A T u v j δ γ η w r : ℝ} {n k m l : ℕ}
    {ι : Type} [DecidableEq ι] {ps : ι → Place F.K} {I O : Finset ι}

open Classes Levels
variable {C₀ e t : ℝ} {V : Finset ℂ} {cap : ℕ}

open scoped Pointwise

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem first_doubling (hb : 0 < b) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ n in atTop, ∀ P : Finset ℂ, P.card = n → ratio P ≤ 1 →
    ∀ {F : StableField}, Realization P F → (Module.finrank ℚ F.K:ℝ) ≤ 100*(W n)^3 →
    ∃ V ⊆ P, ((P \ V).card:ℝ) ≤ exp (-d*W n)*n ∧ ((V - V).card:ℝ) ≤ n * big b (W n) := by
  let γ := min 0.001 (b/7)
  have hg : 0 < γ := by unfold γ; positivity
  have hu : 6*γ < b := by linarith [show γ ≤ b/7 from min_le_right _ _]
  obtain ⟨C,hc,hC⟩ := sparse_count
  obtain ⟨A,hA,hl⟩ := all_large hg (min_le_left _ _)
  obtain ⟨e,he,hs⟩ := all_small (show (0:ℝ) < 0.1 by norm_num) hA hg
  obtain ⟨d,hd,hloss⟩ := deletion_power he
  have ha : 0 < A+1 := by linarith
  refine ⟨d,hd,?_⟩
  filter_upwards [hl,region_first C hc hC,tendsto_W.eventually hs,
    small_lists hA hC (by linarith),tendsto_W.eventually hloss,
    tendsto_W.eventually (vector_power hg ha hu),tendsto_W.eventually (eventually_ge_atTop 0),
    eventually_ge_atTop 1] with n hl hr hs hi hloss hv hw hn P hP hp F hF hf
  subst n
  let X := Axis.original hF false
  obtain ⟨G,hG⟩ := cover_all X
  let I := G.filter fun i => (prime i:ℝ) ≤ exp (A*W P.card)
  let O := G.filter fun i => ¬(prime i:ℝ) ≤ exp (A*W P.card)
  have hO : ∀ i ∈ O, exp (A*W P.card) ≤ (prime i:ℝ) := fun i h =>
    (not_le.mp (mem_filter.mp h).2).le
  have hI : ∀ i ∈ I, (prime i:ℝ) ≤ exp (A*W P.card) := fun i h => (mem_filter.mp h).2
  have hc : G ⊆ I ∪ O := le_of_eq (filter_union_filter_not_eq _ _).symm
  obtain ⟨E,hE,h₃,ho⟩ := hl P rfl hp hF hf O hO X
  obtain ⟨hu,hi⟩ := hi rfl hp hf I hI
  obtain ⟨D,hD,h₁⟩ := hi X
  have hf' := hs (hr P rfl hp _ le_rfl) hF hf I hI X
  obtain ⟨V,hV,hv₁,hv₂⟩ := doubling_step hG hc hD (one_le_exp_iff.mpr (by positivity))
    h₁ hf' (one_le_exp_iff.mpr (by positivity)) hu ho hE h₃
  have hpos : (0:ℝ) < P.card := by positivity
  refine ⟨V,hV,(mul_le_mul_iff_left₀ hpos).mp (hv₁.trans (hloss _)),
    (mul_le_mul_iff_left₀ hpos).mp (hv₂.trans ?_)⟩
  have hd' : (distinctDistances P:ℝ) ≤ P.card := (count_dist hn hp).trans
    (div_le_self hpos.le (one_le_exp_iff.mpr (by positivity)))
  change 2 * ((distinctDistances P:ℝ) * vectorCount F (A+1) γ (W P.card)) ^ 2 ≤ _
  rw [mul_pow]
  calc
    _ ≤ 2 * ((P.card:ℝ)^2 * vectorCount F (A+1) γ (W P.card)^2) := by gcongr
    _ = 2 * vectorCount F (A+1) γ (W P.card)^2 * (P.card:ℝ)^2 := by ring
    _ ≤ big b (W P.card) * (P.card:ℝ)^2 := mul_le_mul_of_nonneg_right (hv F hf) (by positivity)
    _ = _ := by ring
end Erdos89.Growth

end
end


/- FractionalModel -/
section
noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem detects : Detects ℂ := by
  apply Detects.of_hom
  intro x hx
  by_cases h : x.re = 0
  · exact ⟨Complex.imAddGroupHom,fun he => hx (Complex.ext h he)⟩
  · exact ⟨Complex.reAddGroupHom,h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def sides (M : ι → ℕ) : Finset (ι → ℤ) := Fintype.piFinset fun i => interval (M i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def form (β : ι → ℂ) (u : ι → ℤ) : ℂ := ∑ i, (u i : ℂ) * β i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem mem_sides {u : ι → ℤ} : u ∈ sides M ↔ ∀ i, u i ∈ interval (M i) :=
  Fintype.mem_piFinset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem card_sides (M : ι → ℕ) : (sides M).card = ∏ i, (2*M i+1) := by
  simp [sides,Fintype.card_piFinset]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
@[simp] theorem zero_sides (M : ι → ℕ) : 0 ∈ sides M := by simp [interval]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem form_sub (β : ι → ℂ) (u v : ι → ℤ) :
    form β (u-v) = form β u - form β v := by
  simp [form,sub_mul,sum_sub_distrib]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem form_add (β : ι → ℂ) (u v : ι → ℤ) :
    form β (u+v) = form β u + form β v := by
  simp [form,add_mul,sum_add_distrib]

structure Proper (B : Finset ℂ) (β : ι → ℂ) (M : ι → ℕ) : Prop where
  positive : ∀ i, 0 < M i
  image : (sides M).image (form β) = B
  size : (sides M).card = B.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Proper.inj (h : Proper B β M) : Set.InjOn (form β) (sides M : Set (ι → ℤ)) :=
  card_image_iff.mp (h.image ▸ h.size.symm : ((sides M).image (form β)).card = _)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Proper.base :
    Proper {0} (fun _ : Fin 0 => (0:ℂ)) (fun _ => 0) := by
  refine ⟨fun i => Fin.elim0 i,?_,?_⟩
  · ext x
    simp [form,eq_comm]
  · simp [card_sides]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Proper.step {β : Fin r → ℂ} {M : Fin r → ℕ} (h : Proper B β M) (v : ℂ)
    (hm : 0 < m) (he : (extend B v m).card = (2*m+1)*B.card) :
    Proper (extend B v m) (Fin.cons (α := fun _ => ℂ) v β)
      (Fin.cons (α := fun _ => ℕ) m M) := by
  refine ⟨?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hm
    | succ i => simpa using h.positive i
  · rw [← h.image]
    ext x
    simp only [mem_image,mem_extend,form,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    constructor
    · rintro ⟨u,hu,rfl⟩
      rw [mem_sides] at hu
      exact ⟨u 0,hu 0,_,⟨fun i => u i.succ,mem_sides.mpr fun i =>
        by simpa using hu i.succ,rfl⟩,by simp [zsmul_eq_mul]⟩
    · rintro ⟨j,hj,_,⟨u,hu,rfl⟩,rfl⟩
      refine ⟨Fin.cons (α := fun _ => ℤ) j u,mem_sides.mpr ?_,by simp [zsmul_eq_mul]⟩
      intro i
      cases i using Fin.cases with
      | zero => exact hj
      | succ i => simpa using mem_sides.mp hu i
  · rw [card_sides,Fin.prod_univ_succ,he,← h.size,card_sides]
    simp
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem unpack (h : Boxed k B) :
    ∃ r ≤ k, ∃ (β : Fin r → ℂ) (M : Fin r → ℕ), Proper B β M := by
  induction h with
  | base h₀ hB =>
    rw [detects.singleton h₀ hB]
    exact ⟨0,le_rfl,_,_,Proper.base⟩
  | @step k B v m hB he ih =>
    obtain ⟨r,hr,β,M,h⟩ := ih
    by_cases hm : m = 0
    · have h' := subset_extend B v m
      have : B = extend B v m := eq_of_subset_of_card_le h' (by rw [he,hm];simp)
      rw [← this]
      exact ⟨r,by omega,β,M,h⟩
    · exact ⟨r+1,by omega,_,_,h.step v (Nat.pos_of_ne_zero hm) he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Proper.side_le (h : Proper B β M) (i : ι) : 2*M i+1 ≤ B.card := by
  rw [← h.size,card_sides]
  exact single_le_prod' (f := fun j => 2*M j+1) (fun _ _ => Nat.succ_pos _) (mem_univ i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem form_single (β : ι → ℂ) (i : ι) (t : ℤ) :
    form β (Pi.single i t) = (t:ℂ)*β i := by
  simp [form,Pi.single_apply,ite_mul]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Proper.unit_side (h : Proper B β M) (i : ι) : Pi.single i (1:ℤ) ∈ sides M := by
  rw [mem_sides]
  intro j
  have := h.positive j
  rw [interval,mem_Icc,Pi.single_apply]
  split <;> omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Proper.mem (h : Proper B β M) (i : ι) : β i ∈ B := by
  rw [← h.image]
  exact mem_image.mpr ⟨_,h.unit_side i,by simp [form_single]⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Proper.nonzero (h : Proper B β M) (i : ι) : β i ≠ 0 := by
  intro he
  have H := h.inj (h.unit_side i) (zero_sides M)
    (show form β _ = form β 0 by rw [form_single,he]; simp [form])
  simpa using congrFun H i

structure Chart (P : Finset ℂ) (ι : Type) [Fintype ι] [DecidableEq ι] where
  β : ι → ℂ
  M : ι → ℕ
  U : Finset ℂ
  A : Finset ℂ
  proper : Proper U β M
  inside : U ⊆ 4 • P - 4 • P
  offsets : A ⊆ P
  label : ℂ → ℂ
  coeff : ℂ → ι → ℤ
  mem : ∀ p ∈ P, label p ∈ A
  bound : ∀ p ∈ P, ∀ i, |(coeff p i:ℝ)| ≤ 2 * M i
  value : ∀ p ∈ P, p = label p + form β (coeff p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem chart (hp : Proper U β M) (hi : U ⊆ 4 • P - 4 • P)
    (ha : A ⊆ P) (hc : P ⊆ A + (U - U)) :
    ∃ a : Chart P ι, a.U = U ∧ a.A = A := by
  have h (p : ℂ) (h : p ∈ P) : ∃ (x : ℂ) (u : ι → ℤ),
      x ∈ A ∧ (∀ i, |(u i:ℝ)| ≤ 2 * M i) ∧ p = x + form β u := by
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_add.mp (hc h)
    obtain ⟨v,hv,w,hw,rfl⟩ := mem_sub.mp hy
    rw [← hp.image] at hv hw
    obtain ⟨v,hv',rfl⟩ := mem_image.mp hv
    obtain ⟨w,hw',rfl⟩ := mem_image.mp hw
    refine ⟨x,v-w,hx,?_,by rw [form_sub]⟩
    intro i
    rw [Pi.sub_apply,Int.cast_sub]
    exact (abs_sub _ _).trans (by linarith [interval_abs (mem_sides.mp hv' i),interval_abs (mem_sides.mp hw' i)])
  choose! x u hx hu he using h
  exact ⟨⟨β,M,U,A,hp,hi,ha,x,u,hx,hu,he⟩,rfl,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem proper_cover (h : Additive.Small P k) :
    ∃ r ≤ rankBound k, ∃ a : Chart P (Fin r), (P.card:ℝ) ≤ exp (Additive.loss k)*a.U.card ∧
      (a.A.card:ℝ) ≤ exp (9*k+Additive.loss k) := by
  obtain ⟨m,hm,U,hU,hp,hs,A,ha,hb,hc⟩ := h.cover detects
  obtain ⟨r,hr,β,M,h⟩ := unpack hp
  obtain ⟨a,h₁,h₂⟩ := chart h hU ha hc
  exact ⟨r,hr.trans hm,a,h₁.symm ▸ hs,h₂.symm ▸ hb⟩
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem same_motion {d : Comparison} (h : left c = left d)
    (hu : (ofPair c).u = (ofPair d).u) : ofPair c = ofPair d := by
  change (c.1.1,c.2.1) = (d.1.1,d.2.1) at h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  change vec c.2 / vec c.1 = vec d.2 / vec d.1 at hu
  unfold ofPair
  rw [hu,h₁,h₂]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem inject_at {d : Comparison} (hc : c ∈ Motion.all P) (hd : d ∈ Motion.all P)
    (he : ofPair c = ofPair d) (hl : left c = left d) (hy : c.1.2 = d.1.2) : c = d := by
  have h₁ := (mem_matchesOf.mp (right_mem hc)).2
  have h₂ := (mem_matchesOf.mp (right_mem hd)).2
  unfold right at h₁ h₂
  simp only at h₁ h₂
  rw [he,hy,h₂] at h₁
  obtain ⟨h₃,h₄⟩ := Prod.mk.inj (show (c.1.1,c.2.1) = (d.1.1,d.2.1) from hl)
  exact Prod.ext (Prod.ext h₃ hy) (Prod.ext h₄ h₁.symm)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem few_rotations {α : Type*} [DecidableEq α] {T : Finset α} (f : Comparison → α)
    (h : S ⊆ Motion.all P) (hm : ∀ c ∈ S, Middle P H (ofPair c))
    (hf : ∀ c ∈ S, f c ∈ T)
    (hu : ∀ c ∈ S, ∀ d ∈ S, f c = f d → (ofPair c).u = (ofPair d).u) :
    (S.card:ℝ) ≤ T.card * (P.card:ℝ)^2 * (P.card / H^2) := by
  apply Spatial.count_by (I := T ×ˢ (P ×ˢ P)) (f := fun c => (f c,left c))
    (fun c hc => mem_product.mpr ⟨hf _ hc,(mem_matchesOf.mp (left_mem (h hc))).1⟩)
    (by simp [sq]) (by positivity)
  intro B hb he
  by_cases ha : B.Nonempty
  · obtain ⟨c,hc⟩ := ha
    have hl (d) (hd : d ∈ B) : left d = left c := (Prod.mk.inj (he d hd c hc)).2
    have hg (d) (hd : d ∈ B) : ofPair d = ofPair c :=
      same_motion (hl d hd) (hu d (hb hd) c (hb hc) (Prod.mk.inj (he d hd c hc)).1)
    apply le_trans _ (hm c (hb hc)).2.2
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn (fun d : Comparison => d.1.2)
    · intro d hd
      rw [← hg d hd]
      exact (mem_offDiag.mp (source_matches (h (hb hd)))).2.1
    · intro d hd e he hde
      exact inject_at (h (hb hd)) (h (hb he)) ((hg d hd).trans (hg e he).symm)
        ((hl d hd).trans (hl e he).symm) hde
  · rw [not_nonempty_iff_eq_empty.mp ha,card_empty,Nat.cast_zero]
    positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem by_comparisons (h : D ⊆ P.offDiag) (hC : SparseCount C) (hc : 0 ≤ C) (hh : 2 ≤ H)
    (ht : ∀ S ⊆ comparisons D lengthOf, (∀ c ∈ S, Middle P H (ofPair c)) → (S.card:ℝ) ≤ X) :
    (D.card:ℝ)^2 ≤ distinctDistances P * (64*C*P.card^3*log H + X) := by
  let T := comparisons D lengthOf
  let f := fun c => Middle P H (ofPair c)
  have h₁ := hC.outside hc hh (S := T.filter (fun c => ¬ f c))
    ((filter_subset ..).trans (comparisons_mono h _)) (fun c he => (mem_filter.mp he).2)
  have h₂ := ht (T.filter f) (filter_subset ..) (fun _ he => (mem_filter.mp he).2)
  have h₃ : D.card^2 ≤ distinctDistances P * T.card :=
    comparisons_cs (S := D) (f := lengthOf) (B := distanceSet P)
      (fun x hx => mem_image.mpr ⟨x,h hx,rfl⟩)
  apply le_trans (by exact_mod_cast h₃ : (D.card:ℝ)^2 ≤ distinctDistances P * (T.card:ℝ))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hu := congrArg (Nat.cast (R := ℝ)) (card_filter_add_card_filter_not (s := T) f)
  rw [Nat.cast_add] at hu
  linarith
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

namespace Chart
variable (a : Chart P ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def shift (s : Segment) := a.label s.2 - a.label s.1
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def code (c : Comparison) := (a.shift c.1,a.shift c.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem code_mem (h : c ∈ Motion.all P) :
    a.code c ∈ (a.A-a.A) ×ˢ (a.A-a.A) := by
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp h
  obtain ⟨h₁,h₂,_⟩ := mem_offDiag.mp hs
  obtain ⟨h₃,h₄,_⟩ := mem_offDiag.mp ht
  exact mem_product.mpr ⟨sub_mem_sub (a.mem _ h₂) (a.mem _ h₁),
    sub_mem_sub (a.mem _ h₄) (a.mem _ h₃)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Recovers (H : ℝ) (x : ℂ) :=
  x = 0 ∨ ∃ c ∈ Motion.all P, ∃ d ∈ Motion.all P,
    a.shift c.1 = x ∧ a.code c = a.code d ∧ Middle P H (ofPair c) ∧
    Middle P H (ofPair d) ∧ (ofPair c).u ≠ (ofPair d).u

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def lost (H : ℝ) := (P ×ˢ P).filter fun s => ¬a.Recovers H (a.shift s)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lost_off : a.lost H ⊆ P.offDiag := by
  intro s hs
  obtain ⟨hp,he⟩ := mem_filter.mp hs
  exact mem_offDiag.mpr ⟨(mem_product.mp hp).1,(mem_product.mp hp).2,
    fun h => he (.inl (by rw [shift,h,sub_self]))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem lost_sq (hC : SparseCount C) (hc : 0 ≤ C) (hh : 2 ≤ H)
    (ha : (a.A.card:ℝ)^2 ≤ H) :
    ((a.lost H).card:ℝ)^2 ≤ distinctDistances P * (64*C*P.card^3*log H + P.card^3) := by
  apply by_comparisons (a.lost_off) hC hc hh
  intro T ht hm
  have h : T ⊆ Motion.all P := ht.trans (comparisons_mono a.lost_off _)
  have hu (c) (hc : c ∈ T) (d) (hd : d ∈ T) (he : a.code c = a.code d) :
      (ofPair c).u = (ofPair d).u := by
    by_contra hn
    exact (mem_filter.mp (mem_comparisons.mp (ht hc)).1).2
      (.inr ⟨c,h hc,d,h hd,rfl,he,hm c hc,hm d hd,hn⟩)
  apply le_trans (few_rotations a.code h hm (fun _ he => a.code_mem (h he)) hu)
  have hm : ((a.A-a.A).card:ℝ) ≤ H :=
    le_trans (Nat.cast_le.mpr card_sub_le) (by rw [Nat.cast_mul,← sq]; exact ha)
  rw [card_product,Nat.cast_mul,← sq]
  calc
    _ ≤ H^2 * P.card^2 * (P.card / H^2) := by gcongr
    _ = _ := by
      have : 0 < H := by linarith
      field_simp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rich (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H) (hg : Middle P H g) :
    ∃ p ∈ domain P g, ∃ q ∈ domain P g,
      p ≠ q ∧ a.label p = a.label q ∧ a.label (g.act p) = a.label (g.act q) := by
  have he : (a.A ×ˢ a.A).card < (domain P g).card := by
    apply Nat.cast_lt (α := ℝ) |>.mp
    rw [card_product,Nat.cast_mul,← sq]
    exact (ha.trans_lt (by nlinarith : H < H^2)).trans_le hg.2.1
  obtain ⟨p,hp,q,hq,hpq,h⟩ := exists_ne_map_eq_of_card_lt_of_maps_to he
    (f := fun p => (a.label p,a.label (g.act p))) (fun p hp => mem_product.mpr
      ⟨a.mem _ (mem_domain.mp hp).1,a.mem _ (mem_domain.mp hp).2⟩)
  exact ⟨p,hp,q,hq,hpq,Prod.mk.inj h⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem plenty (hn : 0 < P.card) (hh : ((a.lost H).card:ℝ) ≤ X * P.card^2) :
    ∃ x ∈ P, ∃ Q ⊆ P, ((P \ Q).card:ℝ) ≤ X * P.card ∧
      ∀ z ∈ Q, a.Recovers H (a.label z - a.label x) := by
  let bad := fun x => P.filter (fun z => ¬a.Recovers H (a.label z - a.label x))
  have he : ∑ x ∈ P, (bad x).card = (a.lost H).card := by
    unfold lost
    rw [card_filter,sum_product]
    simp only [bad,card_filter,shift]
    rfl
  have ht : ∑ x ∈ P, ((bad x).card:ℝ) ≤ ∑ _x ∈ P, X * P.card := by
    rw [← Nat.cast_sum,he,sum_const,nsmul_eq_mul]
    exact hh.trans_eq (by ring)
  obtain ⟨x,hx,hs⟩ := exists_le_of_sum_le (card_pos.mp hn) ht
  refine ⟨x,hx,P \ bad x,sdiff_subset,?_,?_⟩
  · rwa [Finset.sdiff_sdiff_eq_self (show bad x ⊆ P from filter_subset ..)]
  · intro z hz
    exact of_not_not fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨(mem_sdiff.mp hz).1,h⟩)

end Chart
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Sized (w : ι → ℤ) (X : ℝ) := ∀ i, |(w i:ℝ)| ≤ X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Short (β : ι → ℂ) (X : ℝ) (z : ℂ) := ∃ w, Sized w X ∧ form β w = z

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pair (β : ι → ℂ) (γ : κ → ℂ) (i : ι × κ) := β i.1 * γ i.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def pad (β : ι → ℂ) (i : Option ι) := i.elim 1 β

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Short.add (hx : Short β X x) (hy : Short β Y y) : Short β (X+Y) (x+y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨u+v,?_,form_add ..⟩
  intro i
  rw [Pi.add_apply,Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add (hu i) (hv i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Short.sub (hx : Short β X x) (hy : Short β Y y) : Short β (X+Y) (x-y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨u-v,?_,form_sub ..⟩
  intro i
  rw [Pi.sub_apply,Int.cast_sub]
  exact (abs_sub _ _).trans (add_le_add (hu i) (hv i))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Short.mul {γ : κ → ℂ} (hx : Short β X x) (hy : Short γ Y y) :
    Short (pair β γ) (X*Y) (x*y) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨fun i => u i.1*v i.2,?_,?_⟩
  · intro i
    rw [Int.cast_mul,abs_mul]
    exact mul_le_mul (hu _) (hv _) (abs_nonneg _) ((abs_nonneg _).trans (hu i.1))
  · rw [form,form,form,Fintype.sum_prod_type,sum_mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [Int.cast_mul,pair]
    ring

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Short.mono (hx : Short β X x) (h : X ≤ Y) : Short β Y x := by
  obtain ⟨u,hu,he⟩ := hx
  exact ⟨u,fun i => (hu i).trans h,he⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Short.pad (hx : Short β X x) (h : 0 ≤ X) : Short (Progress.pad β) X x := by
  obtain ⟨u,hu,rfl⟩ := hx
  refine ⟨fun i => i.elim 0 u,?_,?_⟩
  · rintro (_|i)
    · simpa
    · exact hu i
  · simp [form,Fintype.sum_option,Progress.pad]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem one_short (β : ι → ℂ) (h : 1 ≤ X) : Short (pad β) X 1 := by
  refine ⟨Pi.single none 1,?_,by simp [form_single,pad]⟩
  rintro (_|i)
  · simpa
  · simp [zero_le_one.trans h]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem zero_short (β : ι → ℂ) (h : 0 ≤ X) : Short β X 0 :=
  ⟨0,fun _ => by simpa,by simp [form]⟩

namespace Chart
variable (a : Chart P ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def size (P : Finset ℂ) : ℝ := 4 * P.card^8

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def vecOf (s : Segment) := a.coeff s.2 - a.coeff s.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem value_vec (hs : s ∈ P.offDiag) : vec s = a.shift s + form a.β (a.vecOf s) := by
  obtain ⟨hp,hq,_⟩ := mem_offDiag.mp hs
  rw [vec,shift,vecOf,form_sub]
  linear_combination a.value s.2 hq - a.value s.1 hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem width_le (i : ι) : (a.M i:ℝ) ≤ P.card^8 := by
  have hu : a.U.card ≤ P.card ^ 8 := by
    apply le_trans (card_le_card a.inside) (card_sub_le.trans _)
    simpa only [← pow_add] using Nat.mul_le_mul
      (card_nsmul_le (n := 4) (s := P)) (card_nsmul_le (n := 4) (s := P))
  have hh := (a.proper.side_le i).trans hu
  exact_mod_cast (by omega : a.M i ≤ P.card ^ 8)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem control (hs : s ∈ P.offDiag) :
    Short (pad a.β) (size P) (vec s - a.shift s) := by
  obtain ⟨hp,hq,_⟩ := mem_offDiag.mp hs
  rw [a.value_vec hs,add_sub_cancel_left]
  apply Short.pad _ (by unfold size; positivity)
  refine ⟨a.vecOf s,?_,rfl⟩
  intro i
  rw [vecOf,Pi.sub_apply,Int.cast_sub]
  apply (abs_sub _ _).trans
  unfold size
  linarith [a.bound _ hp i,a.bound _ hq i,a.width_le i]

end Chart
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

namespace Chart
variable (a : Chart P ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem multiplier (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hg : Middle P H g) :
    ∃ u : ℂ, u ≠ 0 ∧ Short (pad a.β) (size P) u ∧ Short (pad a.β) (size P) (u*g.u) := by
  obtain ⟨p,hp,q,hq,h,he,hf⟩ := a.rich ha hh hg
  obtain ⟨hp,hp'⟩ := mem_domain.mp hp
  obtain ⟨hq,hq'⟩ := mem_domain.mp hq
  have hx : (p,q) ∈ P.offDiag := mem_offDiag.mpr ⟨hp,hq,h⟩
  have hne : g.act p ≠ g.act q := by
    intro e
    have hn : g.u ≠ 0 := norm_ne_zero_iff.mp (by rw [hg.1]; norm_num)
    exact h (mul_left_cancel₀ hn (add_right_cancel e))
  have hy : (g.act p,g.act q) ∈ P.offDiag := mem_offDiag.mpr ⟨hp',hq',hne⟩
  refine ⟨q-p, vec_ne_zero hx,?_,?_⟩
  · simpa only [vec,shift,he,sub_self,sub_zero] using a.control hx
  · rw [show (q-p)*g.u=g.act q-g.act p by unfold act; ring]
    simpa only [vec,shift,hf,sub_self,sub_zero] using a.control hy

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def quad (a : Chart P ι) := pair (pad a.β) (pad a.β)
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def cube (a : Chart P ι) := pair a.quad (pad a.β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem equation (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H) (hc : c ∈ Motion.all P)
    (hg : Middle P H (ofPair c)) :
    ∃ u : ℂ, u ≠ 0 ∧ Short (pad a.β) (size P) u ∧ Short (pad a.β) (size P) (u*(ofPair c).u) ∧
      Short a.quad (2 * size P^2) (u*((ofPair c).u*a.shift c.1-a.shift c.2)) := by
  obtain ⟨u,hu,h₁,h₂⟩ := a.multiplier ha hh hg
  obtain ⟨hs,ht,_⟩ := mem_comparisons.mp hc
  refine ⟨u,hu,h₁,h₂,?_⟩
  have he : (ofPair c).u * vec c.1 = vec c.2 := div_mul_cancel₀ _ (vec_ne_zero hs)
  have h := (h₁.mul (a.control ht)).sub (h₂.mul (a.control hs))
  unfold quad
  convert h using 1
  · ring
  · linear_combination u * he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem solve (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H) (hn : 0 < P.card)
    (h : a.Recovers H x) :
    ∃ u : ℂ, u ≠ 0 ∧ Short a.quad (2 * size P^2) u ∧ Short a.cube (4 * size P^3) (u*x) := by
  rcases h with rfl | ⟨c,hc,d,hd,rfl,hcd,hg,hg',hne⟩
  · have hn' : (1:ℝ) ≤ P.card := by exact_mod_cast hn
    have h₀ : 1 ≤ size P := by unfold size; linarith [one_le_pow₀ hn' (n := 8)]
    have h₁ := one_short a.β h₀
    refine ⟨1,one_ne_zero,?_,by rw [mul_zero]; exact zero_short _ (by unfold size; positivity)⟩
    unfold quad
    simpa only [mul_one] using (h₁.mul h₁).mono
      (by nlinarith : size P*size P ≤ 2*size P^2)
  obtain ⟨u,hu,h₁,h₂,h₃⟩ := a.equation ha hh hc hg
  obtain ⟨v,hv,h₄,h₅,h₆⟩ := a.equation ha hh hd hg'
  have h₇ := (h₂.mul h₄).sub (h₅.mul h₁)
  have h₈ := (h₃.mul h₄).sub (h₆.mul h₁)
  refine ⟨u*(ofPair c).u*v-v*(ofPair d).u*u,?_,h₇.mono (le_of_eq (by ring)),?_⟩
  · rw [show u*(ofPair c).u*v-v*(ofPair d).u*u=u*v*((ofPair c).u-(ofPair d).u) by ring]
    exact mul_ne_zero (mul_ne_zero hu hv) (sub_ne_zero.mpr hne)
  obtain ⟨he,hf⟩ := Prod.mk.inj hcd
  rw [← he,← hf] at h₈
  unfold cube
  convert h₈ using 1 <;> ring

end Chart
end Erdos89.Progress

end

noncomputable section
open Finset Real Filter
open scoped Classical Pointwise ComplexConjugate

namespace Erdos89.Progress
open Motion Erdos89.Additive

variable {P Q V U A B : Finset ℂ} {D E : Finset Segment} {S : Finset Comparison}
    {g : Motion} {x y p t z : ℂ} {s : Segment} {c : Comparison}
    {C H R J N X Y K : ℝ} {k m n r : ℕ} {F : StableField}
    {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    {β : ι → ℂ} {M : ι → ℕ}

structure Model (Q : Finset ℂ) (ι : Type) [Fintype ι] (X : ℝ) where
  num : ℂ → ι → ℤ
  den : ℂ → ι → ℤ
  num_le : ∀ p ∈ Q, Sized (num p) X
  den_le : ∀ p ∈ Q, Sized (den p) X

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def Model.Valid (m : Model Q ι X) (f : ℂ → ℂ) (z : ι → ℂ) :=
  ∀ p ∈ Q, form z (m.den p) ≠ 0 ∧ form z (m.num p) = f p * form z (m.den p)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def joined (u : ι → ℤ) (v : κ → ℤ) := Sum.elim u v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Sized.join {u : ι → ℤ} {v : κ → ℤ} (hu : Sized u X) (hv : Sized v X) :
    Sized (joined u v) X := by
  rintro (i|i)
  · exact hu i
  · exact hv i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem form_join {γ : κ → ℂ} {u : ι → ℤ} {v : κ → ℤ} :
    form (Sum.elim β γ) (joined u v) = form β u + form γ v := by
  simp [form,joined,Fintype.sum_sum_type]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem form_zero (β : ι → ℂ) : form β 0 = 0 := by simp [form]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem form_scale (c : ℂ) (β : ι → ℂ) (u : ι → ℤ) :
    form (fun i => c * β i) u = c * form β u := by
  unfold form
  rw [mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sized_zero (hX : 0 ≤ X) : Sized (0 : ι → ℤ) X := fun _ => by simpa

namespace Chart
variable (a : Chart P ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem rebuild (h : Q ⊆ P) (hx : x ∈ P) (hn : 0 < P.card)
    (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p-a.label x)) :
    ∃ b : ℂ → Option ι × Option ι → ℤ, ∀ p ∈ Q, ∃ d : ℂ,
      d ≠ 0 ∧ Sized (b (a.label p)) (2 * size P^2) ∧
      form a.quad (b (a.label p)) = d ∧ Short a.cube (6 * size P^3) (d*(p-x)) := by
  have h₁ (y : ℂ) (hy : a.Recovers H (y-a.label x)) :
      ∃ b d, d ≠ 0 ∧ Sized b (2 * size P^2) ∧ form a.quad b = d ∧
        Short a.cube (4 * size P^3) (d*(y-a.label x)) := by
    obtain ⟨d,hd,⟨b,hb,he⟩,hs⟩ := a.solve ha hh hn hy
    exact ⟨b,d,hd,hb,he,hs⟩
  choose! b d hd hb he hs using h₁
  refine ⟨b,fun p hp => ⟨_,hd _ (hr p hp),hb _ (hr p hp),he _ (hr p hp),?_⟩⟩
  have ht : Short (pad a.β) (size P) (p-x-(a.label p-a.label x)) := by
    by_cases ha : x = p
    · subst p
      simp only [sub_self]
      exact zero_short _ (by unfold size; positivity)
    · exact a.control (s := (x,p)) (mem_offDiag.mpr ⟨hx,h hp,ha⟩)
  have hd' : Short a.quad (2 * size P^2) (d (a.label p)) :=
    ⟨_,hb _ (hr p hp),he _ (hr p hp)⟩
  have ht' := (hs _ (hr p hp)).add (hd'.mul ht)
  rw [← mul_add,add_sub_cancel] at ht'
  exact ht'.mono (by ring_nf; exact le_rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Double (ι : Type) := Option ι × Option ι
set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
abbrev Params (ι : Type) := ((Double ι) × Option ι) ⊕ (Double ι) ⊕ (Double ι)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem linear_model (h : Q ⊆ P) (hx : x ∈ P) (hn : 0 < P.card)
    (ha : (a.A.card:ℝ)^2 ≤ H) (hh : 2 ≤ H)
    (hr : ∀ p ∈ Q, a.Recovers H (a.label p-a.label x))
    (u v : ℂ) :
    ∃ m : Model Q (Params ι) (6 * size P^3),
      (Q.image m.den).card ≤ a.A.card ∧ ∃ z, m.Valid (fun p => u*p+v) z := by
  obtain ⟨b,he⟩ := a.rebuild h hx hn ha hh hr
  simp only [Short] at he
  choose! d hd hb hf w hw hg using he
  let n := fun p => joined (w p) (joined (b (a.label p)) (0 : Double ι → ℤ))
  let t := fun y => joined (0 : Double ι × Option ι → ℤ)
    (joined (0 : Double ι → ℤ) (b y))
  have hn' : (1:ℝ) ≤ P.card := by exact_mod_cast hn
  have h₀ : 1 ≤ size P := by unfold size; linarith [one_le_pow₀ hn' (n := 8)]
  have hs : 2 * size P^2 ≤ 6 * size P^3 := by
    have : size P^2 ≤ size P^3 := pow_le_pow_right₀ h₀ (by decide)
    linarith [sq_nonneg (size P)]
  have hz : 0 ≤ 6 * size P^3 := by unfold size; positivity
  have ht (p) (hp : p ∈ Q) : Sized (b (a.label p)) (6*size P^3) :=
    fun i => (hb p hp i).trans hs
  let m : Model Q (Params ι) (6*size P^3) :=
    ⟨n,fun p => t (a.label p),fun p hp => (hw p hp).join ((ht p hp).join (sized_zero hz)),
      fun p hp => (sized_zero hz).join ((sized_zero hz).join (ht p hp))⟩
  refine ⟨m,le_trans (card_le_card ?_) (card_image_le (s := a.A) (f := t)),
    Sum.elim (fun i => u*a.cube i) (Sum.elim (fun i => (u*x+v)*a.quad i) a.quad),?_⟩
  · exact image_subset_iff.mpr fun p hp => mem_image.mpr ⟨_,a.mem _ (h hp),rfl⟩
  · intro p hp
    simp only [m,n,t,form_join,form_scale,hg p hp,hf p hp,form_zero,zero_add,add_zero]
    exact ⟨hd p hp,by ring⟩

end Chart
end Erdos89.Progress

end
end
