import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SampleSpread
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.BoundedSupport
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.RankDirections
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.Separation
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.TriangularLattice
import Conjectures.Goldbach.AntoQuarticPureFiveAllspacePrimeIffConjecture.SpectralLink
-- SPDX-License-Identifier: Apache-2.0
-- Integral quartic development for radicand 5. Reuses the Goldbach mini-fleet
-- mixed-signature ports for radicands 2 and 3 under Apache-2.0, based on
-- dhw1225's cubic-81 and cubic-169 proofs (2e79e8c715 and 908d16d379).
-- Shares the quartic-two coordinate and analysis setup from the Goldbach mini-fleet (Apache-2.0).
-- Adapted from dhw1225, AntoCubicCosTwoPiNineAllspaceUniversalConjecture (2e79e8c715).

section

/-! A set of active slots retains the product of their Fourier averaging lengths. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {ι : Type} [Fintype ι] {A J : ι → Type}
  [∀ i, Fintype (A i)] [∀ i, Zero (A i)] [∀ i, Fintype (J i)]
  {M : Level} {N : ℕ} [NeZero N] {R a : ℝ} {w : ∀ i, A i → Grid N} {b : ∀ i, J i → A i → ℂ}

abbrev Colour (ι : Type) := ι → Option Bool

def allowed (l : Colour ι) (j : Label J) : Prop :=
  ∀ i, l i ≠ none → j i ≠ none

def masked (l : Colour ι) (w : ∀ i, A i → Grid N) (b : ∀ i, J i → A i → ℂ)
    (ξ : Freq N) := ∏ i, if l i = none then (1:ℝ) else detect (w i) (b i) ξ

omit [∀ i, Zero (A i)] [NeZero N] in
theorem masked_formula (l : Colour ι) (w : ∀ i, A i → Grid N) (b : ∀ i, J i → A i → ℂ)
    (ξ : Freq N) :
    masked l w b ξ = ∑ j ∈ univ.filter (allowed (J := J) l), phi w b j ξ := by
  let v (i : ι) (z : Option (J i)) :=
    if l i ≠ none → z ≠ none then weight (w i) (b i) z ξ else 0
  have hh (i : ι) : (if l i = none then (1:ℝ) else detect (w i) (b i) ξ) = ∑ z, v i z := by
    by_cases hi : l i = none
    · simp only [v,hi,ne_eq,not_true_eq_false,false_implies,ite_true,weight_sum]
    · rw [ite_eq_right hi,Fintype.sum_option]
      simp [v,hi,weight,detect]
  unfold masked
  simp_rw [hh]
  rw [Fintype.prod_sum v,sum_filter]
  apply sum_congr rfl
  intro j _
  split
  · rename_i h
    exact prod_congr rfl fun i _ => ite_eq_left (h i)
  · rename_i h
    unfold allowed at h
    push Not at h
    obtain ⟨i,hi,hj⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [v,hi,hj])

omit [∀ i, Fintype (J i)] in
theorem allowed.score {l : Colour ι} {j : Label J} (h : allowed l j) :
    score (logCard A) l ≤ score (logCard A) j := by
  refine sum_le_sum fun i _ => ?_
  by_cases hi : l i = none
  · rw [ite_eq_left hi]
    split
    · exact le_rfl
    exact logCard_nonneg _
  rw [ite_eq_right hi,ite_eq_right (h i hi)]

theorem masked_spread (hR : 0 ≤ R) (hw : ∀ i, w i 0 = 0)
    (hi : Function.Injective (offset w)) (hloc : ∀ v, tiny M R (offset w v))
    (hb : ∀ i j x, ‖b i j x‖ = 1) (l : Colour ι) (hl : a ≤ score (logCard A) l)
    {bgt : ℝ} (hbudget : (Fintype.card (Label J) : ℝ) ≤ Real.exp bgt) :
    Spread M (2*R) (Real.exp a) (Real.exp (2*bgt)) (fun ξ => (masked l w b ξ : ℂ)) := by
  let c := (Fintype.card (Label J) : ℝ)
  let s := univ.filter (allowed (J := J) l)
  have hh : (fun ξ => (masked l w b ξ : ℂ)) =
      ∑ j ∈ s, (fun ξ => (phi w b j ξ : ℂ)) := by
    funext ξ
    simp [masked_formula,s]
  rw [hh]
  have hl' (j : Label J) (hj : j ∈ s) : j ∈ keepAbove A J a :=
    mem_filter.mpr ⟨mem_univ _,hl.trans ((mem_filter.mp hj).2.score)⟩
  refine (Envelope.sum s (c := fun _ => c) (fun j hj =>
    Envelope.atom (phi_atom hR hw hi hloc hb j (hl' j hj)))).mono ?_
  rw [sum_const,nsmul_eq_mul,two_mul,Real.exp_add]
  exact mul_le_mul ((Nat.cast_le.mpr (card_le_univ _)).trans hbudget) hbudget (by positivity)
    (Real.exp_pos _).le

end Quartic5.Fejer

end
end

section

/-! Two independent candidates give disjoint success events at each slot. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {ι : Type} [Fintype ι] {N : ℕ} {M : Level} [NeZero N]

/-- First candidate succeeds, second candidate alone succeeds, or both fail. -/
def pick (x y : ℝ) : Option Bool → ℝ
  | none => (1-x)*(1-y)
  | some false => x
  | some true => (1-x)*y

theorem pick_sum (x y : ℝ) : ∑ c, pick x y c = 1 := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp only [pick]
  ring

theorem pick_nonneg {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (c : Option Bool) : 0 ≤ pick x y c := by
  match c with
  | none => exact mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hy.2)
  | some false => exact hx.1
  | some true => exact mul_nonneg (sub_nonneg.mpr hx.2) hy.1

theorem pick_mean (x y a : ℝ) :
    ∑ c, pick x y c * (if c = none then 0 else a) = a * (x+(1-x)*y) := by
  rw [Fintype.sum_option,Fintype.sum_bool]
  simp [pick]
  ring

def catchMass (x y : ι → ℝ) (l : Colour ι) := law (fun i => pick (x i) (y i)) l

def cutoff (r : ι → ℝ) (a : ℝ) (x y : ι → ℝ) :=
  ∑ l ∈ univ.filter (fun l : Colour ι => a ≤ score r l), catchMass x y l

variable {r x y : ι → ℝ}

theorem cutoff_range (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    (r : ι → ℝ) (a : ℝ) : 0 ≤ cutoff r a x y ∧ cutoff r a x y ≤ 1 := by
  have hn (l : Colour ι) : 0 ≤ catchMass x y l :=
    law_nonneg (fun i => pick_nonneg (hx i) (hy i)) l
  have hs : ∑ l, catchMass x y l = 1 := law_sum (p := fun i => pick (x i) (y i))
    (fun _ => pick_sum _ _)
  exact ⟨sum_nonneg fun l _ => hn l,
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => hn _).trans_eq hs⟩

theorem cutoff_tail (hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ 1)
    {V L d a : ℝ} (hV : 0 < V) (hL : 0 < L) (hd : 0 ≤ d)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ V) (hv : ∑ i, r i ≤ L)
    (ha : a+d*L ≤ ∑ i, r i * (x i+(1-x i)*y i)) :
    1 - cutoff r a x y ≤ tail d V L := by
  have hs : ∑ l, catchMass x y l = 1 := law_sum (p := fun i => pick (x i) (y i))
    (fun _ => pick_sum _ _)
  have he : 1 - cutoff r a x y =
      ∑ l : Colour ι, if score r l < a then catchMass x y l else 0 := by
    rw [←hs,cutoff,sum_filter,←sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    by_cases h : a ≤ score r l
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),sub_self]
    rw [ite_eq_right h,ite_eq_left (not_le.mp h),sub_zero]
  rw [he]
  refine tail_mass (p := fun i => pick (x i) (y i))
    (x := fun i j => if j = none then 0 else r i)
    (fun i => pick_nonneg (hx i) (hy i)) (fun _ => pick_sum _ _) hr ?_
    hV hL hd hu hv ?_
  · intro i j
    split <;> simp [hr]
  · simpa only [pick_mean] using ha

omit [Fintype ι] in
theorem Tame.scaled_prod {R B : ι → ℝ} {P : ι → Freq N → ℂ}
    (s : Finset ι) (h : ∀ i ∈ s, Tame M (R i) (Real.exp (B i)) (P i)) :
    Tame M (∑ i ∈ s, R i) (Real.exp (∑ i ∈ s, B i)) (∏ i ∈ s, P i) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,sum_empty,Real.exp_zero]; exact Tame.one
  | insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi,sum_insert hi,Real.exp_add]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

theorem Tame.detector {A J : Type} [Fintype A] [Nonempty A] [Fintype J]
    {R B : ℝ} {w : A → Grid N} {b : J → A → ℂ} (hw : ∀ i, tiny M R (w i))
    (hb : ∀ j x, ‖b j x‖ = 1) (hk : (Fintype.card J:ℝ) ≤ Real.exp B) :
    Tame M (2*R) (Real.exp B) (fun ξ => (detect w b ξ : ℂ)) := by
  have ht (j : J) : Tame M R 1 (beam w b j) :=
    Tame.average univ_nonempty (fun i _ => hw i) (fun i _ => hb j i)
  have he : (fun ξ => (detect w b ξ : ℂ)) = ∑ j, beam w b j * (fun ξ => star (beam w b j ξ)) := by
    funext ξ
    simp [detect, Complex.sq_norm, ← Complex.mul_conj]
  rw [he,two_mul]
  refine (Tame.sum (c := fun _ => 1*1) univ (fun i _ => (ht i).mul (ht i).comp_conj)).mono le_rfl ?_
  simpa using hk

end Quartic5.Fejer

end
end

section

/-! Radius and logarithmic Fourier bound for the factors not used for averaging. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {N : ℕ} {M : Level} [NeZero N] {R D B C : ℝ} {f g : Freq N → ℝ}

def Capped (M : Level) (R B : ℝ) (f : Freq N → ℝ) : Prop :=
  Tame M R (Real.exp B) (fun ξ => (f ξ:ℂ))

namespace Capped

theorem tame (h : Capped M R B f) : Tame M R (Real.exp B) (fun ξ => (f ξ:ℂ)) := h

theorem mono (h : Capped M R B f) (hd : R ≤ D) (hc : B ≤ C) : Capped M D C f :=
  h.tame.mono hd (Real.exp_le_exp.mpr hc)

theorem one : Capped M 0 0 (fun _ : Freq N => 1) := by
  simpa only [Capped,Real.exp_zero,Complex.ofReal_one,Pi.one_def] using
    (Tame.one (M := M) (N := N))

theorem mul (h : Capped M R B f) (hg : Capped M D C g) :
    Capped M (R+D) (B+C) (fun ξ => f ξ * g ξ) := by
  simp only [Capped,Real.exp_add,Complex.ofReal_mul]
  exact h.tame.mul hg.tame

theorem flip (h : Capped M R B f) (hR : 0 ≤ R) (hB : 0 ≤ B) :
    Capped M R (B+1) (fun ξ => 1 - f ξ) := by
  have hh := (Tame.one (M := M) (N := N)).mono hR (Real.one_le_exp hB)
  have h' := hh.add (h.tame.scale (-1))
  have he := h'.mono (C := Real.exp (B+1)) le_rfl (by
    rw [Quartic5.metric_neg,show ‖(1:ℂ)‖ = 1 by simp,one_mul,←mul_two,Real.exp_add]
    exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (Real.exp_pos _).le)
  simpa only [Capped,Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_one,Pi.add_def,Pi.smul_def,Pi.one_def,
    smul_eq_mul,neg_mul,one_mul,sub_eq_add_neg] using he

theorem prod {ι : Type} [Fintype ι] {R B : ι → ℝ} {f : ι → Freq N → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Capped M (R i) (B i) (f i)) :
    Capped M (∑ i ∈ s, R i) (∑ i ∈ s, B i) (fun ξ => ∏ i ∈ s, f i ξ) := by
  simp only [Capped,Complex.ofReal_prod]
  have he : (fun ξ => ∏ i ∈ s, (f i ξ:ℂ)) = (∏ i ∈ s, fun ξ => (f i ξ:ℂ)) := by
    funext ξ
    rw [Finset.prod_apply]
  rw [he]
  exact Tame.scaled_prod (P := fun i ξ => (f i ξ:ℂ)) s (fun i hi => (h i hi).tame)

theorem uniform_prod {ι : Type} [Fintype ι] {f : ι → Freq N → ℝ}
    (s : Finset ι) (h : ∀ i ∈ s, Capped M R B (f i)) :
    Capped M (s.card * R) (s.card * B) (fun ξ => ∏ i ∈ s, f i ξ) := by
  simpa only [sum_const,nsmul_eq_mul] using prod s h

end Capped

/-- Remove the component supplying the large set of spatial shifts. -/
def spare (x : Axis → ℝ) (i : Axis) := ∏ j ∈ univ.erase i, x j

def guard (x y : Axis → ℝ) (i : Axis) : Option Bool → ℝ
  | none => (1-∏ j, x j)*(1-∏ j, y j)
  | some false => spare x i
  | some true => (1-∏ j, x j)*spare y i

def side (u v : ℝ) : Option Bool → ℝ
  | none => 1
  | some false => u
  | some true => v

theorem pick_guard (x y : Axis → ℝ) (i : Axis) (c : Option Bool) :
    pick (∏ j, x j) (∏ j, y j) c = side (x i) (y i) c * guard x y i c := by
  match c with
  | none => exact (one_mul _).symm
  | some false => exact (mul_prod_erase _ _ (mem_univ i)).symm
  | some true =>
    unfold pick side guard spare
    rw [mul_left_comm, mul_prod_erase _ _ (mem_univ i)]

theorem guard_cap {x y : Axis → Freq N → ℝ} (hx : ∀ j, Capped M (2*R) B (x j))
    (hy : ∀ j, Capped M (2*R) B (y j)) (hR : 0 ≤ R) (hB : 2 ≤ B)
    (i : Axis) (c : Option Bool) :
    Capped M (12*R) (7*B) (fun ξ => guard (fun j => x j ξ) (fun j => y j ξ) i c) := by
  have h₁ (v : Axis → Freq N → ℝ) (hv : ∀ j, Capped M (2*R) B (v j)) :
      Capped M (6*R) (3*B+1) (fun ξ => 1-∏ j, v j ξ) := by
    have ht := Capped.uniform_prod (f := v) univ (fun i _ => hv i)
    rw [card_univ,Fintype.card_fin,Nat.cast_ofNat,show 3*(2*R)=6*R by ring] at ht
    exact ht.flip (by positivity) (by linarith)
  have h₂ (v : Axis → Freq N → ℝ) (hv : ∀ j, Capped M (2*R) B (v j)) :
      Capped M (4*R) (2*B) (fun ξ => spare (fun j => v j ξ) i) := by
    have ht := Capped.uniform_prod (f := v) (univ.erase i) (fun j _ => hv j)
    rw [card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
      show (((3:ℕ)-1:ℕ):ℝ)=2 by norm_num,show 2*(2*R)=4*R by ring] at ht
    exact ht
  match c with
  | none => exact ((h₁ x hx).mul (h₁ y hy)).mono (by linarith) (by linarith)
  | some false => exact (h₂ x hx).mono (by linarith) (by linarith)
  | some true => exact ((h₁ x hx).mul (h₂ y hy)).mono (by linarith) (by linarith)

end Quartic5.Fejer

end
end

section

/-! The choice of the successful endpoint changes the physical shift but keeps the length. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {ι : Type} [Fintype ι] {N : ℕ} {M : Level} [NeZero N]
  {A J : ι → Type} [∀ i, Fintype (A i)] [∀ i, Zero (A i)] [∀ i, Fintype (J i)]
  {B : ι → ℝ} {R a : ℝ} {x y : ι → Axis → Freq N → ℝ} {m : Axis}
  {w : ∀ i, Option Bool → A i → Grid N} {b : ∀ i, J i → A i → ℂ}

def shiftedSide (w : ∀ i, Option Bool → A i → Grid N) (l : Colour ι) (i : ι) :=
  w i (l i)

def allOn (x : ι → Axis → Freq N → ℝ) (ξ : Freq N) (i : ι) := ∏ j, x i j ξ

def guardProd (x y : ι → Axis → Freq N → ℝ) (m : Axis) (l : Colour ι) (ξ : Freq N) :=
  ∏ i, guard (fun j => x i j ξ) (fun j => y i j ξ) m (l i)

omit [∀ i, Zero (A i)] [NeZero N] in
theorem mask_identity (hw : ∀ i ξ, detect (w i (some false)) (b i) ξ = x i m ξ)
    (hv : ∀ i ξ, detect (w i (some true)) (b i) ξ = y i m ξ) (l : Colour ι)
    (ξ : Freq N) : catchMass (allOn x ξ) (allOn y ξ) l =
      masked l (shiftedSide w l) b ξ * guardProd x y m l ξ := by
  unfold catchMass law masked guardProd allOn
  rw [←prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  dsimp only
  rw [pick_guard (fun j => x i j ξ) (fun j => y i j ξ) m]
  unfold shiftedSide
  match l i with
  | none => simp [side]
  | some false => simp [side,hw]
  | some true => simp [side,hv]

theorem guardProd_cap (hx : ∀ i j, Capped M (2*R) (B i) (x i j))
    (hy : ∀ i j, Capped M (2*R) (B i) (y i j)) (hR : 0 ≤ R)
    (hB : ∀ i, 2 ≤ B i) (m : Axis) (l : Colour ι) :
    Capped M (12 * (R * Fintype.card ι)) (7 * ∑ i, B i) (guardProd x y m l) := by
  have he := Capped.prod (f := fun i ξ => guard (fun j => x i j ξ)
    (fun j => y i j ξ) m (l i)) univ (fun i _ => guard_cap (hx i) (hy i) hR (hB i) m (l i))
  rw [sum_const,card_univ,nsmul_eq_mul,←mul_sum] at he
  exact he.mono (by ring_nf; exact le_rfl) le_rfl

theorem two_arm_spread (hR : 0 ≤ R) (hB : ∀ i, 2 ≤ B i)
    (hx : ∀ i j, Capped M (2*R) (B i) (x i j))
    (hy : ∀ i j, Capped M (2*R) (B i) (y i j))
    (hw : ∀ i ξ, detect (w i (some false)) (b i) ξ = x i m ξ)
    (hv : ∀ i ξ, detect (w i (some true)) (b i) ξ = y i m ξ)
    (h₀ : ∀ i u, w i u 0 = 0)
    (hI : ∀ l, Function.Injective (offset (shiftedSide w l)))
    (hS : ∀ l v, tiny M (R * Fintype.card ι) (offset (shiftedSide w l) v))
    (hb : ∀ i j a, ‖b i j a‖ = 1)
    (hs : ∀ i, (Fintype.card (J i):ℝ) + 1 ≤ Real.exp (B i)) (a : ℝ) :
    Spread M (14*(R * Fintype.card ι)) (Real.exp a) (Real.exp (10 * ∑ i, B i))
      (fun ξ => (cutoff (logCard A) a (allOn x ξ) (allOn y ξ) : ℂ)) := by
  have h₁ : (Fintype.card (Label J) : ℝ) ≤ Real.exp (∑ i, B i) := by
    rw [label_card,Nat.cast_prod,Real.exp_sum]
    exact prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => by simpa only [Nat.cast_add,Nat.cast_one] using hs i
  have h₂ : (Fintype.card (Colour ι) : ℝ) ≤ Real.exp (∑ i, B i) := by
    change (Fintype.card (Label (fun _ : ι => Bool)) : ℝ) ≤ _
    rw [label_card,Nat.cast_prod,Real.exp_sum]
    refine prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
    norm_num
    linarith only [hB i,Real.add_one_le_exp (B i)]
  let s := univ.filter (fun l : Colour ι => a ≤ score (logCard A) l)
  let f (l : Colour ι) (ξ : Freq N) := (catchMass (allOn x ξ) (allOn y ξ) l : ℂ)
  have hf (l : Colour ι) (hl : l ∈ s) :
      Spread M (14*(R * Fintype.card ι)) (Real.exp a) (Real.exp (9 * ∑ i, B i)) (f l) := by
    have he : f l = (fun ξ => (masked l (shiftedSide w l) b ξ : ℂ)) *
        (fun ξ => (guardProd x y m l ξ:ℂ)) := by
      funext ξ
      simp only [f,mask_identity hw hv,Complex.ofReal_mul,Pi.mul_apply]
    have h := (masked_spread (by positivity) (fun i => h₀ i (l i)) (hI l) (hS l)
      hb l (mem_filter.mp hl).2 h₁).mul (guardProd_cap hx hy hR hB m l).tame (by positivity)
    rw [he]
    rwa [←Real.exp_add,show ∀ z : ℝ, 2*z+7*z=9*z from fun _ => by ring,
      show ∀ z : ℝ, 2*z+12*z=14*z from fun _ => by ring] at h
  have he : (fun ξ => (cutoff (logCard A) a (allOn x ξ) (allOn y ξ) : ℂ))
      = ∑ l ∈ s, f l := by
    funext ξ
    simp [f,cutoff,s]
  rw [he]
  refine (Envelope.sum s (c := fun _ => Real.exp (9 * ∑ i, B i)) hf).mono ?_
  rw [sum_const,nsmul_eq_mul,show ∀ z : ℝ, 10*z=z+9*z from fun _ => by ring,Real.exp_add]
  exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_univ _)).trans h₂)
    (Real.exp_pos _).le

end Quartic5.Fejer

end
end

section

/-! Average the two-endpoint test independently in each row. -/

noncomputable section
open Finset Filter Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {ι : Type} [Fintype ι] {J : ι → Type} [∀ i, Fintype (J i)]
  {p x y : ∀ i, J i → ℝ} {r : ι → ℝ} {V L d a : ℝ}

def folded (p x y : ∀ i, J i → ℝ) (r : ι → ℝ) (a : ℝ) :=
  ∑ v : ∀ i, J i, law p v * cutoff r a (fun i => x i (v i)) (fun i => y i (v i))

def branch (p x y : ∀ i, J i → ℝ) (i : ι) (c : Option Bool) :=
  ∑ v, p i v * pick (x i v) (y i v) c

omit [Fintype ι] in
theorem branch_sum (ht : ∀ i, ∑ j, p i j = 1) (x y : ∀ i, J i → ℝ) (i : ι) :
    ∑ c, branch p x y i c = 1 := by
  unfold branch
  rw [sum_comm]
  simpa only [←mul_sum,pick_sum,mul_one] using (show ∑ v, p i v = 1 from ht i)

omit [Fintype ι] in
theorem branch_mean (p x y : ∀ i, J i → ℝ) (i : ι) (a : ℝ) :
    ∑ c, branch p x y i c * (if c = none then 0 else a) =
      a * ∑ v, p i v * (x i v + (1 - x i v) * y i v) := by
  unfold branch
  simp only [sum_mul,mul_assoc]
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun j _ => by rw [←mul_sum,pick_mean,mul_left_comm]

theorem folded_eq (p x y : ∀ i, J i → ℝ) (r : ι → ℝ) (a : ℝ) :
    folded p x y r a =
      ∑ l ∈ univ.filter (fun l : Colour ι => a ≤ score r l), law (branch p x y) l := by
  simp only [folded,cutoff,mul_sum,catchMass,law,←prod_mul_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => ?_
  exact (Fintype.prod_sum (fun i j => p i j * pick (x i j) (y i j) (l i))).symm

theorem folded_range (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) (hy : ∀ i j, 0 ≤ y i j ∧ y i j ≤ 1)
    (r : ι → ℝ) (a : ℝ) :
    0 ≤ folded p x y r a ∧ folded p x y r a ≤ 1 :=
  mix_range (law_nonneg hp) (law_sum ht) fun v =>
    cutoff_range (fun i => hx i (v i)) (fun i => hy i (v i)) _ _

theorem folded_tail (hp : ∀ i j, 0 ≤ p i j) (ht : ∀ i, ∑ j, p i j = 1)
    (hx : ∀ i j, 0 ≤ x i j ∧ x i j ≤ 1) (hy : ∀ i j, 0 ≤ y i j ∧ y i j ≤ 1)
    (hV : 0 < V) (hL : 0 < L) (hd : 0 ≤ d)
    (hr : ∀ i, 0 ≤ r i) (hu : ∀ i, r i ≤ V) (hv : ∑ i, r i ≤ L)
    (ha : a+d*L ≤ ∑ i, r i * ∑ v, p i v * (x i v + (1-x i v)*y i v)) :
    1 - folded p x y r a ≤ tail d V L := by
  have hs := branch_sum ht x y
  have he : 1 - folded p x y r a =
      ∑ l : Colour ι, if score r l < a then law (branch p x y) l else 0 := by
    rw [←law_sum hs,folded_eq,sum_filter,←sum_sub_distrib]
    apply sum_congr rfl
    intro l _
    by_cases h : a ≤ score r l
    · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h),sub_self]
    rw [ite_eq_right h,ite_eq_left (not_le.mp h),sub_zero]
  rw [he]
  refine tail_mass (p := branch p x y) (x := fun i j => if j = none then 0 else r i)
    (fun i j => sum_nonneg fun v _ => mul_nonneg (hp i v) (pick_nonneg (hx i v) (hy i v) j))
    hs hr ?_ hV hL hd hu hv ?_
  · intro i j
    split <;> simp [hr]
  · simp only [branch_mean]
    exact ha

end Quartic5.Fejer

end
end

section

/-! Separation of sums of physical shifts along any of the three embeddings. -/

noncomputable section
open Finset Filter Real Quartic5.Rank
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η : ℝ} {T n : ℕ}

def armShot (i : Axis) (M : ℕ) (u : Expo) {t : ℝ} {n : ℕ} (x : Tile t n) : Quad :=
  M • act (u * gear t i n) (cube axisVec x)

theorem armShot_zero (i : Axis) (M : ℕ) (u : Expo) :
    armShot i M u (0 : Tile t n) = 0 := by
  simp [armShot]

private def armBase (i : Axis) (x : Tile t n) : Quad :=
  act (gear t i n) (cube axisVec x)

private theorem armBase_inj (i : Axis) : Function.Injective (armBase i : Tile t n → Quad) :=
  (act_inj (gear t i n)).comp cube_inj

private theorem Root.armBase_bound (r : Root t) (i j : Axis) (x : Tile t n) :
    ‖arch t j (armBase i x)‖ ≤ scale t *
      (if j = i then exp (n * step t / (mult i:ℝ)) else 1) := by
  have hgear : (mesh (step t) n : ℝ) * |place t (gear t i n) j| ≤
      factor t * (if j = i then exp (n * step t / (mult i:ℝ)) else 1) := by
    refine (r.gear_bound i n j).trans (mul_le_mul_of_nonneg_left ?_ (factor_pos t).le)
    split
    next hj =>
      subst j
      exact exp_le_exp.mpr (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) r.step_pos.le)
        (Nat.cast_nonneg _))
    · rfl
  rw [armBase, r.act_arch, scale]
  calc
    _ ≤ |place t (gear t i n) j| * ((mesh (step t) n : ℝ) * width t) :=
      mul_le_mul_of_nonneg_left (cube_width t x j) (abs_nonneg _)
    _ = width t * ((mesh (step t) n : ℝ) * |place t (gear t i n) j|) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hgear (width_pos t).le).trans_eq (by ring)

private def armPad (t : ℝ) := max 1 (2*scale t)

private theorem Root.armBase_gap (r : Root t) (i : Axis) {x y : Tile t n} (hne : x ≠ y) :
    1 ≤ ‖arch t i (armBase i x) - arch t i (armBase i y)‖ * (armPad t)^4 := by
  let d := fun j => ‖arch t j (armBase i x) - arch t j (armBase i y)‖
  have hp : 1 ≤ ∏ j : Axis, (d j)^(mult j) :=
    places_separate r.quart ((armBase_inj i).ne hne)
  have h₁ : 1 ≤ armPad t := le_max_left _ _
  have hrest : (∏ j ∈ (univ : Finset Axis).erase i, (d j)^(mult j)) ≤ (armPad t)^4 := by
    have hcard : ((univ : Finset Axis).erase i).card = 2 := by simp
    rw [show (armPad t)^4 = ((armPad t)^2)^((univ : Finset Axis).erase i).card by
      rw [hcard,← pow_mul],← prod_const]
    refine prod_le_prod₀ (fun j _ => pow_nonneg (norm_nonneg _) _) (fun j hj => ?_)
    have hji := (mem_erase.mp hj).1
    have hx := r.armBase_bound i j x
    have hy := r.armBase_bound i j y
    rw [ite_eq_right hji, mul_one] at hx hy
    refine (pow_le_pow_left₀ (norm_nonneg _) ?_ _).trans (pow_le_pow_right₀ h₁ (mult_le j))
    exact (norm_sub_le _ _).trans ((show _ ≤ 2*scale t by linarith).trans (le_max_right _ _))
  rw [← prod_erase_mul _ _ (mem_univ i)] at hp
  rcases le_total 1 (d i) with h|h
  · exact one_le_mul_of_one_le_of_one_le h (one_le_pow₀ h₁)
  rw [mul_comm]
  refine hp.trans (mul_le_mul hrest ?_ (pow_nonneg (norm_nonneg _) _) (by positivity))
  simpa only [pow_one] using (pow_le_pow_of_le_one (show 0 ≤ d i from norm_nonneg _)
    h (show 1 ≤ mult i from mult_pos i))

private theorem Root.armShot_sub (r : Root t) (i j : Axis) (M : ℕ) (u : Expo)
    (x y : Tile t n) :
    ‖arch t j (armShot i M u x) - arch t j (armShot i M u y)‖ =
      (M:ℝ) * |place t u j| * ‖arch t j (armBase i x) - arch t j (armBase i y)‖ := by
  have he (z : Tile t n) : armShot i M u z = M • act u (armBase i z) := by
    rw [armShot,act_mul,armBase]
  rw [← map_sub,he,he,← smul_sub,← map_sub,map_nsmul,nsmul_eq_mul,norm_mul,
    Complex.norm_natCast,r.act_arch,map_sub,mul_assoc]

theorem Root.armShot_bound (r : Root t) (i j : Axis) (M : ℕ) (u : Expo) (x : Tile t n) :
    ‖arch t j (armShot i M u x)‖ ≤
      (M:ℝ) * |place t u j| * (scale t * (if j = i then exp (n * step t) else 1)) := by
  unfold armShot
  rw [act_mul, ← armBase, map_nsmul, nsmul_eq_mul,norm_mul,Complex.norm_natCast,
    r.act_arch, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ((r.armBase_bound i j x).trans ?_) (by positivity)
  apply mul_le_mul_of_nonneg_left _ (scale_pos t).le
  split
  · exact exp_le_exp.mpr (div_le_self (mul_nonneg (Nat.cast_nonneg _) r.step_pos.le)
      (by exact_mod_cast mult_pos i))
  · exact le_rfl

private def trackLower (t : ℝ) := exp (slack t + step t) * (armPad t)^4

private def trackUpper (t : ℝ) := exp (slack t + step t) * (2*scale t)

private theorem trackLower_pos (t : ℝ) : 0 < trackLower t := by
  have := scale_pos t
  unfold trackLower armPad
  positivity

private theorem trackUpper_pos (t : ℝ) : 0 < trackUpper t := by
  have := scale_pos t
  unfold trackUpper
  positivity

def TrackSafe (t : ℝ) (G : ℕ) : Prop :=
  0 < G ∧ ∀ i : Axis, trackLower t * trackUpper t < exp (G * step t / (mult i:ℝ)) - 1

theorem Root.track_safe (r : Root t) : ∃ G, TrackSafe t G := by
  obtain ⟨G,hG⟩ := exists_nat_gt (2 * (trackLower t * trackUpper t) / step t)
  have h₁ := (div_lt_iff₀ r.step_pos).mp hG
  have h₂ := (div_pos (mul_pos zero_lt_two (mul_pos (trackLower_pos t)
    (trackUpper_pos t))) r.step_pos).trans hG
  refine ⟨G,by exact_mod_cast h₂,fun i => ?_⟩
  have hm : (0:ℝ) < mult i := by exact_mod_cast mult_pos i
  have hh : trackLower t * trackUpper t < G * step t / (mult i:ℝ) :=
    (lt_div_iff₀ hm).mpr (by
      have h := mul_le_mul_of_nonneg_left (by exact_mod_cast mult_le i : (mult i:ℝ) ≤ 2)
        (mul_pos (trackLower_pos t) (trackUpper_pos t)).le
      linarith)
  linarith [add_one_le_exp (G * step t / (mult i:ℝ))]

variable {ι : Type*}

def Track (t η : ℝ) (k n : ι → ℕ) (G : ℕ) : Prop :=
  ∀ a b, a ≠ b → k a ≤ k b → k a + gridFactor t η * (n a + G) ≤ k b

private theorem Root.track_scale (r : Root t) (i : Axis) (u : Expo) (k : ℕ)
    (hu : |logPlace t u i - gridLevel t η T i k| ≤ slack t + step t) :
    exp (gridLevel t η T i k / (mult i:ℝ)) ≤ exp (slack t + step t) * |place t u i| ∧
      |place t u i| ≤ exp (slack t + step t) * exp (gridLevel t η T i k / (mult i:ℝ)) := by
  have hlog : exp (logPlace t u i / (mult i:ℝ)) = |place t u i| := by
    rw [r.log_div,exp_log (abs_pos.mpr (r.place_ne _ _))]
  have he : |logPlace t u i / (mult i:ℝ) - gridLevel t η T i k / (mult i:ℝ)| ≤
      slack t + step t := by
    rw [← sub_div,abs_div,Nat.abs_cast]
    exact (div_le_self (abs_nonneg _) (by exact_mod_cast mult_pos i)).trans hu
  obtain ⟨hl,hh⟩ := abs_le.mp he
  constructor <;> rw [← hlog, ← exp_add, exp_le_exp] <;> linarith

private theorem Root.track_lower (r : Root t) (i : Axis) (M : ℕ) (u : Expo) (k : ℕ)
    (hu : |logPlace t u i - gridLevel t η T i k| ≤ slack t + step t)
    {x y : Tile t n} (hne : x ≠ y) :
    (M:ℝ) * exp (gridLevel t η T i k / (mult i:ℝ)) ≤ trackLower t *
      ‖arch t i (armShot i M u x) - arch t i (armShot i M u y)‖ := by
  rw [r.armShot_sub i i, trackLower]
  refine (mul_le_mul_of_nonneg_left (r.track_scale i u k hu).1 (Nat.cast_nonneg M)).trans ?_
  refine (le_mul_of_one_le_right (by positivity) (r.armBase_gap i hne)).trans_eq ?_
  ring

private theorem Root.track_upper (r : Root t) (i : Axis) (M : ℕ) (u : Expo) (k : ℕ)
    (hu : |logPlace t u i - gridLevel t η T i k| ≤ slack t + step t)
    (x y : Tile t n) :
    ‖arch t i (armShot i M u x) - arch t i (armShot i M u y)‖ ≤
      (M:ℝ) * trackUpper t * exp (gridLevel t η T i k / (mult i:ℝ) + n * step t / (mult i:ℝ)) := by
  have hd : ‖arch t i (armBase i x) - arch t i (armBase i y)‖ ≤
      2*scale t*exp (n*step t / (mult i:ℝ)) := by
    have hx := r.armBase_bound i i x
    have hy := r.armBase_bound i i y
    simp only [ite_true] at hx hy
    exact (norm_sub_le _ _).trans (by linarith)
  rw [r.armShot_sub i i, trackUpper, exp_add (gridLevel t η T i k / (mult i:ℝ))]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (r.track_scale i u k hu).2 (Nat.cast_nonneg M))
    hd (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

variable {k lengths : ι → ℕ} {G : ℕ}

set_option maxHeartbeats 550000 in
private theorem Track.geometric (hs : Track t η k lengths G) (r : Root t) (i : Axis)
    (s : Finset ι) (a : ℕ) (ha : ∀ b ∈ s, k b + gridFactor t η * (lengths b + G) ≤ a) :
    (exp (G * step t / (mult i:ℝ)) - 1) * (∑ b ∈ s, exp (gridLevel t η T i (k b) / (mult i:ℝ) + lengths b * step t / (mult i:ℝ))) ≤
      exp (gridLevel t η T i a / (mult i:ℝ)) := by
  let p (b : ι) : Site := (k b,0,0)
  let len (b : ι) := gridFactor t η * lengths b
  let g := gridFactor t η * G
  have hs' : Spaced p len g := by
    intro b c hne hle
    change (k b : ℤ) ≤ (k c : ℤ) at hle
    have hb := hs b c hne (by exact_mod_cast hle)
    have hh : k b + len b + g ≤ k c := by simpa [len,g,Nat.mul_add,Nat.add_assoc] using hb
    change (k b : ℤ) + (len b : ℤ) + (g : ℤ) ≤ (k c : ℤ)
    exact_mod_cast hh
  let f (j : ℤ) := exp (((j:ℝ) - (4 - (mult i:ℝ)) * gridTop t η T / 4) * gridRate t η / (mult i:ℝ))
  have hm : Monotone f := by
    intro a b hab
    unfold f
    exact exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (sub_le_sub_right (by exact_mod_cast hab) _) (r.gridRate_pos η).le)
      (Nat.cast_nonneg _))
  have ht := hs'.telescope (f := f) (fun _ => (exp_pos _).le) hm s a (fun b hb => by
    have he : k b + len b + g ≤ a := by simpa [len,g,Nat.mul_add,Nat.add_assoc] using ha b hb
    change (k b : ℤ) + (len b : ℤ) + (g : ℤ) ≤ (a : ℤ)
    exact_mod_cast he)
  refine le_trans ?_ ht
  rw [mul_sum]
  apply sum_le_sum
  intro b _
  have hscale (m : ℕ) : ((gridFactor t η * m:ℕ):ℝ) * gridRate t η = m * step t := by
    rw [Nat.cast_mul, mul_comm (gridFactor t η : ℝ), mul_assoc, gridFactor_mul_rate]
  have hstep : f ((p b).1 + (len b : ℤ) + (g : ℤ)) =
      exp (G * step t / (mult i:ℝ)) * exp (gridLevel t η T i (k b) / (mult i:ℝ) + lengths b * step t / (mult i:ℝ)) := by
    unfold f p len g
    rw [← exp_add]
    push_cast
    congr 1
    calc
      _ = gridLevel t η T i (k b) / (mult i:ℝ) + ((gridFactor t η * lengths b:ℕ):ℝ) * gridRate t η / (mult i:ℝ) +
          ((gridFactor t η * G:ℕ):ℝ) * gridRate t η / (mult i:ℝ) := by
        unfold gridLevel
        push_cast
        ring
      _ = _ := by rw [hscale,hscale]; ring
  rw [sub_mul, one_mul, hstep]
  apply sub_le_sub_left
  change exp (gridLevel t η T i (k b) / (mult i:ℝ)) ≤ exp _
  exact exp_le_exp.mpr (le_add_of_nonneg_right (div_nonneg (mul_nonneg (Nat.cast_nonneg _) r.step_pos.le) (Nat.cast_nonneg _)))

variable [Fintype ι]

private theorem Track.no_cancellation (hs : Track t η k lengths G) (r : Root t) (hG : TrackSafe t G) (i : Axis)
    {c : ℝ} (hc : 0 < c) (d : ι → ℂ)
    (hl : ∀ b, d b ≠ 0 → c * exp (gridLevel t η T i (k b) / (mult i:ℝ)) ≤ trackLower t * ‖d b‖)
    (hu : ∀ b, ‖d b‖ ≤ c * trackUpper t * exp (gridLevel t η T i (k b) / (mult i:ℝ) + lengths b * step t / (mult i:ℝ)))
    (hd : ∑ b, d b = 0) : ∀ b, d b = 0 := by
  let s := univ.filter fun b => d b ≠ 0
  have hsum : ∑ b ∈ s, d b = 0 := by
    rw [← hd]
    exact sum_subset (subset_univ _) fun b _ hb => by simpa [s] using hb
  intro a
  by_contra ha
  obtain ⟨b,hb,hmax⟩ := exists_max_image s k ⟨a, by simpa [s]⟩
  have hg := hs.geometric (T:=T) r i (s.erase b) (k b) fun j hj =>
    hs j b (mem_erase.mp hj).1 (hmax j (mem_erase.mp hj).2)
  have hb' := (mem_filter.mp hb).2
  have hd' : ‖d b‖ ≤ c * trackUpper t *
      (∑ j ∈ s.erase b, exp (gridLevel t η T i (k j) / (mult i:ℝ) + lengths j * step t / (mult i:ℝ))) := by
    have hf := sum_erase_add s d hb
    rw [hsum, add_eq_zero_iff_eq_neg] at hf
    rw [← show ‖-d b‖ = ‖d b‖ by simp, ← hf, mul_sum]
    exact (norm_sum_le _ _).trans (sum_le_sum fun j _ => hu j)
  have hL := trackLower_pos t
  have hU := trackUpper_pos t
  have hE := (mul_pos hL hU).trans (hG.2 i)
  have hd'' := mul_le_mul_of_nonneg_left ((hl b hb').trans
    (mul_le_mul_of_nonneg_left hd' hL.le)) hE.le
  have hmax' := mul_le_mul_of_nonneg_left hg (show 0 ≤ trackLower t * trackUpper t * c by positivity)
  have hlast : (exp (G * step t / (mult i:ℝ)) - 1) * (c * exp (gridLevel t η T i (k b) / (mult i:ℝ))) ≤
      trackLower t * trackUpper t * (c * exp (gridLevel t η T i (k b) / (mult i:ℝ))) := by
    linarith only [hd'', hmax']
  exact (not_lt.mpr hlast) (mul_lt_mul_of_pos_right (hG.2 i) (by positivity))

theorem Root.track_offset (r : Root t) {i : Axis} {M : ℕ} {u : ι → Expo}
    (hG : TrackSafe t G) (hs : Track t η k lengths G) (hM : 0 < M)
    (hu : ∀ a, |logPlace t (u a) i - gridLevel t η T i (k a)| ≤ slack t + step t) :
    Function.Injective (offset (A := fun a => Tile t (lengths a))
      (fun a => armShot i M (u a))) := by
  intro x y hxy
  let d (a : ι) := arch t i (armShot i M (u a) (x a)) -
    arch t i (armShot i M (u a) (y a))
  have hd : ∑ a, d a = 0 := by
    simpa only [d,offset,map_sum,sum_sub_distrib,sub_eq_zero] using congrArg (arch t i) hxy
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hz := hs.no_cancellation r hG i hM' d (fun a ha =>
    r.track_lower i M (u a) (k a) (hu a) (fun he => ha (by simp [d,he])))
    (fun a => r.track_upper i M (u a) (k a) (hu a) (x a) (y a)) hd
  funext a
  by_contra ha
  have hh : (M:ℝ) * exp (gridLevel t η T i (k a) / (mult i:ℝ)) ≤ trackLower t * ‖d a‖ :=
    r.track_lower i M (u a) (k a) (hu a) ha
  rw [hz, norm_zero, mul_zero] at hh
  exact (not_lt.mpr hh) (by positivity)

theorem Root.arm_short (r : Root t) (hη : regular η) (M K : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∀ i u, u ∈ gridSupport t η T → ∀ n : ℕ, n ≤ K →
      ∀ x : Tile t n, ‖armShot i M u x‖ ≤ (T:ℝ)^(1-2*η) / (100 * ((gridTop t η T:ℝ)+1)) := by
  let C := distortion t * ((M:ℝ) * (scale t * exp (K * step t)))
  have hp := scale_pos t
  have hD := distortion_pos t
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hrate := r.gridRate_pos η
  filter_upwards [r.grid_small hη, (r.gridRows_lim hη).eventually_gt_atTop 0,
    eventually_ge_atTop (2:ℕ), logSize_small hη (C * 100 / gridRate t η)]
    with T hU hRows hT hsmall i u hu n hn x
  have hT' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hmax : ((gridTop t η T:ℝ)+1) ≤ logSize T / gridRate t η := by
    apply (le_div_iff₀ hrate).mpr
    exact (r.grid_extent_bounds hη hT hRows).2.trans
      (mul_le_of_le_one_left (logSize_pos hT).le (by linarith [hη.1]))
  have hsingle : ‖armShot i M u x‖ ≤ C * (T:ℝ)^(1-3*η) := by
    have hR : 0 ≤ ((M:ℝ) * (scale t * exp (K*step t))) * (T:ℝ)^(1-3*η) := by positivity
    rw [show C * (T:ℝ)^(1-3*η) = distortion t *
      (((M:ℝ) * (scale t * exp (K*step t))) * (T:ℝ)^(1-3*η)) by unfold C; ring]
    apply r.physical_size hR
    intro j
    have hpow : (if j=i then exp (n*step t) else 1) ≤ exp (K*step t) := by
      split
      · exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by exact_mod_cast hn) r.step_pos.le)
      · exact one_le_exp_iff.mpr (mul_nonneg (Nat.cast_nonneg _) r.step_pos.le)
    refine (r.armShot_bound i j M u x).trans ?_
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (hU u hu j) (Nat.cast_nonneg M))
      (mul_le_mul_of_nonneg_left hpow hp.le) (by split; positivity; positivity)
      (by positivity)).trans_eq ?_
    ring
  apply (le_div_iff₀ (by positivity)).mpr
  refine (mul_le_mul_of_nonneg_right hsingle (by positivity)).trans ?_
  have hb : C * (100 * ((gridTop t η T:ℝ)+1)) ≤ (T:ℝ)^η := by
    calc
      _ ≤ C*100*(logSize T / gridRate t η) := by simpa only [mul_assoc] using
        (mul_le_mul_of_nonneg_left hmax (show 0 ≤ C*100 by positivity))
      _ = (C*100 / gridRate t η) * logSize T := by ring
      _ ≤ _ := hsmall
  rw [show 1-2*η = η+(1-3*η) by ring, rpow_add hT']
  calc
    _ = (C * (100 * ((gridTop t η T:ℝ)+1))) * (T:ℝ)^(1-3*η) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)

open Edge Residue

variable {i : Axis} {M N : ℕ} {u : ι → Expo} {R : ℝ}

theorem arm_offset_le (hshort : ∀ a (x : Tile t (lengths a)), ‖armShot i M (u a) x‖ ≤ R)
    (x : ∀ a, Tile t (lengths a)) :
    ‖offset (fun a => armShot i M (u a)) x‖ ≤ R * (Fintype.card ι : ℝ) := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun a _ => hshort a (x a)).trans_eq ?_)
  rw [sum_const, nsmul_eq_mul, card_univ, mul_comm]

theorem Root.track_reduce (r : Root t) (hG : TrackSafe t G) (hs : Track t η k lengths G)
    (hM : 0 < M) (hu : ∀ a, |logPlace t (u a) i - gridLevel t η T i (k a)| ≤ slack t + step t)
    (hshort : ∀ a (x : Tile t (lengths a)), ‖armShot i M (u a) x‖ ≤ R)
    (hN : 2 * (R * (Fintype.card ι : ℝ)) < N) :
    Function.Injective (offset (A := fun a => Tile t (lengths a))
      (fun a x => reduce N (armShot i M (u a) x))) := by
  intro x y he
  apply r.track_offset hG hs hM hu
  apply sub_eq_zero.mp
  apply small_eq_zero (N := N)
  · exact (norm_sub_le _ _).trans_lt (by linarith [arm_offset_le hshort x, arm_offset_le hshort y])
  · simpa only [offset, map_sum, map_sub, sub_eq_zero] using he

lemma idx_kills (M : Level) (v : Quad) : res M (Supply.idx M • v) = 0 := by
  rw [map_nsmul,nsmul_eq_mul]
  have h : (Supply.idx M : Residue.Ring M) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk (Supply.modulus M))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.absNorm_mem M)
  rw [h,zero_mul]

theorem arm_offset_tiny {M : Level}
    (hshort : ∀ a (x : Tile t (lengths a)), ‖armShot i (Supply.idx M) (u a) x‖ ≤ R)
    (x : ∀ a, Tile t (lengths a)) :
    tiny M (R * (Fintype.card ι : ℝ))
      (offset (fun a x => reduce N (armShot i (Supply.idx M) (u a) x)) x) := by
  let v := offset (fun a => armShot i (Supply.idx M) (u a)) x
  refine ⟨v, by simp [v,offset], arm_offset_le hshort x, ?_⟩
  have hv : v = Supply.idx M • ∑ a, act (u a * gear t i (lengths a)) (cube axisVec (x a)) := by
    simp only [v, offset, armShot, Finset.smul_sum]
  exact hv.symm ▸ idx_kills _ _

end Quartic5.Fejer

end
end

section

/-! Actual directional eyes on the torus and their finite-grid support. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η γ R : ℝ} {T N n G : ℕ} {M : Level} [NeZero N]

def Plan.focus (d : Plan t n γ) (r : Root t) (M : ℕ) (u : Expo) (i : Axis)
    (ξ : Freq N) : ℝ :=
  d.eye r i (r.frame.model.op u (M • freqLift ξ))

def Plan.mark (d : Plan t n γ) (r : Root t) (M : ℕ) (u : Expo) (ξ : Torus) : ℝ :=
  d.test r (r.frame.model.op u (M • ξ))

def armMove (i : Axis) (M N : ℕ) (u : Expo) {t : ℝ} {n : ℕ} (x : Tile t n) :=
  reduce N (armShot i M u x)

theorem armMove_zero (i : Axis) (M N : ℕ) (u : Expo) :
    armMove i M N u (0 : Tile t n) = 0 := by
  rw [armMove, armShot_zero, map_zero]

theorem Plan.focus_eq (d : Plan t n γ) (r : Root t) (M : ℕ) (u : Expo) (i : Axis)
    (ξ : Freq N) :
    detect (armMove (t := t) (n := d.length) i M N u) (d.choice i).channel ξ =
      d.focus r M u i ξ := by
  let w (j : Coord) := M • act (u * gear t i d.length) (axisVec j)
  have he : (armMove i M N u : Tile t d.length → Grid N) =
      cube (fun j => reduce N (w j)) := by
    funext x
    rw [armMove,cube_map]
    have hw := cube_map (M • act (u * gear t i d.length)) axisVec x
    simpa only [armShot,w,AddMonoidHom.smul_apply] using congrArg (reduce N) hw.symm
  rw [he]
  refine (cube_detect _ (d.keep i) ξ).trans ?_
  unfold focus eye Choice.test dial gridTest
  refine sum_congr rfl ?_
  intro j _
  have hh (k : Coord) :
      ξ (reduce N (w k)) = chi (r.frame.model.op (gear t i d.length)
        (r.frame.model.op u (M • freqLift ξ))) (axisVec k) := by
    rw [r.chi_act,r.chi_act,chi_nsmul,chi_freqLift,←act_mul]
  simp only [hh,aligned,choice,Choice.length]

theorem Plan.focus_cap (d : Plan t n γ) (r : Root t) (i : Axis) (u : Expo)
    (hs : ∀ x : Tile t d.length, ‖armShot i (Supply.idx M) u x‖ ≤ R) :
    Capped M (2*R) (γ*d.length) (d.focus r (Supply.idx M) u i (N := N)) := by
  have h₁ : (Fintype.card (d.choice i).keep:ℝ) ≤ Real.exp (γ*d.length) := by
    rw [Fintype.card_coe]
    exact (le_add_of_nonneg_right zero_le_one).trans (d.size i)
  have he := Tame.detector (w := (armMove i (Supply.idx M) N u : Tile t d.length → Grid N))
    (M := M) (R := R) (by
      intro x
      refine ⟨armShot i (Supply.idx M) u x,rfl,hs x,?_⟩
      exact idx_kills M _) (d.choice i).channel_norm h₁
  simp_rw [d.focus_eq r (Supply.idx M) u i] at he
  exact he

def endpoint (v : Expo × Expo) (c : Option Bool) := if c = some true then v.2 else v.1

theorem endpoint_of_mem {v : Expo × Expo} {i : Axis} {k : ℕ}
    (hv : v ∈ draws t η T i k) (c : Option Bool) :
    endpoint v c ∈ gridSupport t η T := by
  unfold endpoint
  split
  · exact (draws_mem hv).2
  exact (draws_mem hv).1

variable {ι : Type} [Fintype ι] {k : ι → ℕ}

def paired (d : ι → Plan t n γ) (r : Root t) (M : ℕ) (v : ι → Expo × Expo)
    (a : ℝ) (ξ : Freq N) :=
  cutoff (fun j => meshScore (step t) (d j).length) a
    (fun j => (d j).mark r M (v j).1 (freqLift ξ))
    (fun j => (d j).mark r M (v j).2 (freqLift ξ))

theorem Root.paired_spread (r : Root t) (d : ι → Plan t n γ) (i : Axis)
    (hG : TrackSafe t G) (hs : Track t η k (fun j => (d j).length) G)
    (hk : ∀ j, k j ≤ gridTop t η T) (hM : 0 < M)
    (hR : 0 ≤ R) (hN : 2 * (R * (Fintype.card ι:ℝ)) < N)
    (hb : ∀ j, 2 ≤ γ*(d j).length)
    (hshort : ∀ j a u, u ∈ gridSupport t η T → ∀ x : Tile t (d j).length, ‖armShot a (Supply.idx M) u x‖ ≤ R)
    (v : ι → Expo × Expo) (hv : ∀ j, v j ∈ draws t η T i (k j)) (a : ℝ) :
    Spread M (14*(R * Fintype.card ι)) (Real.exp a) (Real.exp (10 * ∑ j, γ*(d j).length))
      (fun ξ : Freq N => (paired d r (Supply.idx M) v a ξ : ℂ)) := by
  let w (j : ι) (c : Option Bool) (x : Tile t (d j).length) :=
    armMove i (Supply.idx M) N (endpoint (v j) c) x
  let b (j : ι) (e : (d j).keep i) (x : Tile t (d j).length) := rootPhase e.val x
  have hl (l : Colour ι) (j : ι) :
      |logPlace t (endpoint (v j) (l j)) i - gridLevel t η T i (k j)| ≤ slack t + step t := by
    unfold endpoint
    split
    · exact (r.draws_level (hk j) (hv j)).2
    exact (r.draws_level (hk j) (hv j)).1
  have hx (l : Colour ι) (j : ι) := hshort j i _ (endpoint_of_mem (hv j) (l j))
  refine two_arm_spread (w := w) (b := b) (m := i) (A := fun j => Tile t (d j).length) (J := fun j => (d j).keep i)
    (x := fun j => (d j).focus r (Supply.idx M) (v j).1)
    (y := fun j => (d j).focus r (Supply.idx M) (v j).2)
    hR hb ?_ ?_ ?_ ?_ ?_ ?_ ?_ (fun j => ((d j).choice i).channel_norm) ?_ a
  · exact fun j a => (d j).focus_cap r a _ (hshort j a _ (draws_mem (hv j)).1)
  · exact fun j a => (d j).focus_cap r a _ (hshort j a _ (draws_mem (hv j)).2)
  · exact fun j => (d j).focus_eq r (Supply.idx M) (v j).1 i
  · exact fun j => (d j).focus_eq r (Supply.idx M) (v j).2 i
  · exact fun _ _ => armMove_zero _ _ _ _
  · exact fun l => r.track_reduce hG hs (Supply.idx_pos hM) (hl l) (hx l) hN
  · exact fun l => arm_offset_tiny (hx l)
  · intro j
    rw [Fintype.card_coe]
    exact (d j).size i

end Quartic5.Fejer

end
end

section

/-! The finite-grid gate after independent sampling along the transverse slices. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η γ R : ℝ} {T N n G : ℕ} {M : Level} [NeZero N]

def Plan.slice (d : Plan t n γ) (r : Root t) (η : ℝ) (T M : ℕ) (x : Torus)
    (i : Axis) (k : ℕ) : ℝ :=
  ∑ v ∈ draws t η T i k, drawMass t η T i k v *
    (d.mark r M v.1 x + (1-d.mark r M v.1 x) * d.mark r M v.2 x)

def chance (t η : ℝ) (T : ℕ) (i : Axis) (k : ℕ) (v : draws t η T i k) :=
  drawMass t η T i k v.val

theorem chance_nonneg (t η : ℝ) (T : ℕ) (i : Axis) (k : ℕ) (v : draws t η T i k) :
    0 ≤ chance t η T i k v := drawMass_nonneg ..

theorem chance_sum (t η : ℝ) (T : ℕ) (i : Axis) (k : ℕ) :
    ∑ v, chance t η T i k v = 1 := by
  rw [←drawMass_sum t η T i k]
  exact sum_attach _ (drawMass t η T i k)

theorem Plan.mark_range (d : Plan t n γ) (r : Root t) (M : ℕ) (u : Expo) (x : Torus) :
    0 ≤ d.mark r M u x ∧ d.mark r M u x ≤ 1 := d.test_range r _

theorem Plan.slice_range (d : Plan t n γ) (r : Root t) (η : ℝ) (T M : ℕ) (x : Torus)
    (i : Axis) (k : ℕ) :
    0 ≤ d.slice r η T M x i k ∧ d.slice r η T M x i k ≤ 1 := by
  let f (v : Expo × Expo) :=
    d.mark r M v.1 x + (1-d.mark r M v.1 x) * d.mark r M v.2 x
  have h (v : Expo × Expo) : 0 ≤ f v ∧ f v ≤ 1 := by
    have ha := d.mark_range r M v.1 x
    have hb := d.mark_range r M v.2 x
    exact ⟨add_nonneg ha.1 (mul_nonneg (sub_nonneg.mpr ha.2) hb.1),
      (add_le_add_right (mul_le_of_le_one_right (sub_nonneg.mpr ha.2) hb.2) _).trans
        (by linarith)⟩
  refine ⟨sum_nonneg fun v _ => mul_nonneg (drawMass_nonneg ..) (h v).1,?_⟩
  exact (sum_le_sum fun v _ => mul_le_of_le_one_right (drawMass_nonneg ..) (h v).2).trans_eq
    (drawMass_sum t η T i k)

variable {ι : Type} [Fintype ι]

def ballot (d : ι → Plan t n γ) (r : Root t) (η : ℝ) (T M : ℕ) (i : Axis)
    (k : ι → ℕ) (a : ℝ) (ξ : Freq N) :=
  folded (fun j => chance t η T i (k j))
    (fun j v => (d j).mark r M v.val.1 (freqLift ξ))
    (fun j v => (d j).mark r M v.val.2 (freqLift ξ))
    (fun j => meshScore (step t) (d j).length) a

theorem ballot_range (d : ι → Plan t n γ) (r : Root t) (η : ℝ) (T M : ℕ)
    (i : Axis) (k : ι → ℕ) (a : ℝ) (ξ : Freq N) :
    0 ≤ ballot d r η T M i k a ξ ∧ ballot d r η T M i k a ξ ≤ 1 :=
  folded_range (fun _ _ => chance_nonneg ..) (fun _ => chance_sum ..)
    (fun j _ => (d j).mark_range ..) (fun j _ => (d j).mark_range ..) _ _

theorem ballot_tail (d : ι → Plan t n γ) (r : Root t) (η : ℝ) (T M : ℕ)
    (i : Axis) (k : ι → ℕ) (ξ : Freq N)
    {V L δ a : ℝ} (hV : 0 < V) (hL : 0 < L) (hd : 0 ≤ δ)
    (hu : ∀ j, meshScore (step t) (d j).length ≤ V)
    (hv : ∑ j, meshScore (step t) (d j).length ≤ L)
    (ha : a+δ*L ≤ ∑ j, meshScore (step t) (d j).length *
      (d j).slice r η T M (freqLift ξ) i (k j)) :
    1 - ballot d r η T M i k a ξ ≤ tail δ V L := by
  unfold ballot
  refine folded_tail (fun _ _ => chance_nonneg ..) (fun _ => chance_sum ..)
    (fun j _ => (d j).mark_range ..) (fun j _ => (d j).mark_range ..)
    hV hL hd (fun _ => meshScore_nonneg ..) hu hv (ha.trans_eq ?_)
  refine sum_congr rfl fun j _ => congrArg (meshScore (step t) (d j).length * ·) ?_
  unfold Plan.slice
  rw [sum_subtype (draws t η T i (k j)) (p := fun v => v ∈ draws t η T i (k j))
    (fun _ => Iff.rfl)]
  rfl

theorem Root.ballot_spread (r : Root t) (d : ι → Plan t n γ) (i : Axis) {k : ι → ℕ}
    (hG : TrackSafe t G) (hs : Track t η k (fun j => (d j).length) G)
    (hk : ∀ j, k j ≤ gridTop t η T) (hM : 0 < M)
    (hR : 0 ≤ R) (hN : 2 * (R * (Fintype.card ι:ℝ)) < N)
    (hb : ∀ j, 2 ≤ γ*(d j).length)
    (hshort : ∀ j a u, u ∈ gridSupport t η T → ∀ x : Tile t (d j).length, ‖armShot a (Supply.idx M) u x‖ ≤ R)
    (a : ℝ) :
    Spread M (14*(R * Fintype.card ι)) (Real.exp a) (Real.exp (10 * ∑ j, γ*(d j).length))
      (fun ξ : Freq N => (ballot d r η T (Supply.idx M) i k a ξ : ℂ)) := by
  let p (j : ι) := chance t η T i (k j)
  let f (v : ∀ j, draws t η T i (k j)) (ξ : Freq N) :=
    (paired d r (Supply.idx M) (fun j => (v j).val) a ξ : ℂ)
  have h := Envelope.mix (law p) (law_nonneg fun _ _ => chance_nonneg ..)
    (law_sum fun _ => chance_sum ..) (f := f)
    (fun v => r.paired_spread d i hG hs hk hM hR hN hb hshort
      (fun j => (v j).val) (fun j => (v j).property) a)
  refine Eq.mp (congrArg (Spread M _ _ _) ?_) h
  funext ξ
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ballot,folded,Complex.ofReal_sum,
    Complex.ofReal_mul]
  rfl

end Quartic5.Fejer

end
end

section

/-! Combining the two affine probes with the gain from the three directions. -/

noncomputable section
open Finset Filter Quartic5.Rank Quartic5.Edge
open scoped Classical BigOperators Topology
namespace Quartic5.Fejer

variable {t η γ ε : ℝ} {M T n : ℕ}

private lemma lift_margin {x y e : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1)
    (hy : 0 ≤ y) (hy' : y ≤ 1) (he : 0 ≤ e) (h : x ≤ y + e) :
    lift x ≤ lift y + 2*e := by
  let a := 1 + (1/100000:ℝ)*(1+x^2+x*y+y^2-2*x-2*y)
  have ha : 0 ≤ a := by
    unfold a
    linarith only [hx',hy',sq_nonneg x,sq_nonneg y,mul_nonneg hx hy]
  have ha' : a ≤ 2 := by
    unfold a
    nlinarith only [hx,hx',hy,hy',mul_le_mul hx' hy' hy zero_le_one]
  have hh := (mul_le_mul_of_nonneg_right (sub_le_iff_le_add'.mpr h) ha).trans
    (mul_le_mul_of_nonneg_left ha' he)
  have hh' : lift x - lift y = (x-y)*a := by unfold lift a; ring
  linarith only [hh,hh']

private lemma boost_scalar {x y l : ℝ} (hη : regular η) (he : 0 < ε)
    (hl : 0 ≤ l) (hx : x ≤ 1) (hy : 0 ≤ y ∧ y ≤ 1)
    (h : (1-η)*x ≤ y + 5*ε + l) :
    (1-5*η)*lift x ≤ (1-4*η)*lift y + 10*ε + 2*l := by
  have hη' := hη.1
  have h₀ := hη.grid_pos
  have h₁ : 0 ≤ 1-η := by linarith
  have h₂ : 0 ≤ 1-5*η := sub_nonneg.mpr hη.2.le
  rcases le_total x 0 with hneg|hpos
  · have hle : lift x ≤ 0 := add_nonpos hneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hneg)
        (sq_nonneg _))
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos h₂ hle)
      (add_nonneg (add_nonneg (mul_nonneg h₀.le (lift_nonneg hy.1)) (by positivity))
        (by positivity))
  have h₃ : (1-η)*x ≤ x := mul_le_of_le_one_left hpos (by linarith)
  have h₄ : (1-η)*lift x ≤ lift ((1-η)*x) := by
    have h₅ := pow_le_pow_left₀ (sub_nonneg.mpr hx)
      (sub_le_sub_left h₃ 1) 2
    unfold lift
    linarith only [mul_le_mul_of_nonneg_left h₅ (mul_nonneg h₁ hpos)]
  have h₅ := lift_margin (mul_nonneg h₁ hpos) (h₃.trans hx) hy.1 hy.2
    (show 0 ≤ 5*ε+l by positivity) (by linarith only [h])
  have h₆ : 1-5*η ≤ (1-4*η)*(1-η) := by nlinarith [sq_nonneg η]
  calc
    _ ≤ (1-4*η)*(1-η)*lift x := mul_le_mul_of_nonneg_right h₆ (lift_nonneg hpos)
    _ ≤ (1-4*η)*(lift y + 2*(5*ε+l)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (h₄.trans h₅) h₀.le
    _ ≤ _ := by linarith only [mul_nonneg hη'.le he.le, mul_nonneg hη'.le hl]

private def Plan.grid (d : Plan t n γ) (r : Root t) (η : ℝ) (T M : ℕ) (x : Torus) :=
  ∑ u ∈ gridSupport t η T, gridMass t η T u * d.mark r M u x

private theorem Plan.grid_range (d : Plan t n γ) (r : Root t) (η : ℝ)
    (T M : ℕ) (x : Torus) :
    0 ≤ d.grid r η T M x ∧ d.grid r η T M x ≤ 1 := by
  refine ⟨sum_nonneg fun u _ => mul_nonneg (gridMass_nonneg ..) (d.mark_range ..).1,?_⟩
  exact (sum_le_sum fun u _ => mul_le_of_le_one_right (gridMass_nonneg ..)
    (d.mark_range r M u x).2).trans_eq (gridMass_sum ..)

private theorem Plan.boost_bound (d : Plan t n γ) (r : Root t) (hη : regular η)
    (he : 0 < ε) (s : SparseProbe r ε) (x : Torus) {c : ℝ}
    (hgrid : 0 < gridRows t η T)
    (hpre : c-4*ε < 𝔼 u ∈ primary t η T, s.test (r.frame.model.op u (M • x)))
    (hsig : (1-η) * (𝔼 u ∈ primary t η T, d.mark r M u x) ≤ d.grid r η T M x + ε) :
    (1-5*η)*lift (min 1 c) ≤ (1-4*η) *
      (𝔼 i : Axis, 𝔼 k ∈ range (gridTop t η T+1), d.slice r η T M x i k) +
      10*ε + 2*(𝔼 u ∈ primary t η T, s.loss d (r.frame.model.op u (M • x))) := by
  have hg : lift (d.grid r η T M x) ≤ 𝔼 i : Axis, 𝔼 k ∈ range (gridTop t η T+1),
      d.slice r η T M x i k :=
    draw_gain t η hgrid (fun u => d.mark r M u x) (fun u => d.mark_range r M u x)
  let l := 𝔼 u ∈ primary t η T, s.loss d (r.frame.model.op u (M • x))
  have hl : 0 ≤ l := expect_nonneg fun u _ =>
    mul_nonneg (s.range _).1 (sub_nonneg.mpr (d.test_range r _).2)
  have hh : (𝔼 u ∈ primary t η T, s.test (r.frame.model.op u (M • x))) - l ≤
      𝔼 u ∈ primary t η T, d.mark r M u x := by
    unfold l
    rw [← expect_sub_distrib]
    apply expect_le_expect
    intro u _
    unfold SparseProbe.loss Plan.mark
    linarith only [mul_le_of_le_one_left (d.test_range r (r.frame.model.op u (M • x))).1
      (s.range (r.frame.model.op u (M • x))).2]
  have h : (1-η)*(min 1 c) ≤ d.grid r η T M x + 5*ε + l := by
    have h₀ : 0 ≤ 1-η := by linarith [hη.2]
    have h' := (mul_le_mul_of_nonneg_left
      (show min 1 c - 4*ε-l ≤ 𝔼 u ∈ primary t η T, d.mark r M u x by
        linarith only [hpre,hh,min_le_right (1:ℝ) c]) h₀).trans hsig
    linarith only [h',mul_nonneg hη.1.le he.le, mul_nonneg hη.1.le hl]
  exact (boost_scalar hη he hl (min_le_left _ _) (d.grid_range r η T M x) h).trans
    (add_le_add_left (add_le_add_left (mul_le_mul_of_nonneg_left hg hη.grid_pos.le) _) _)

private theorem choose_axis {J : Type} [Fintype J] {p l : J → ℝ} {f : J → Axis → ℝ}
    {a b : ℝ} (hb : 0 ≤ b) (he : 0 < ε) (hp : ∀ j, 0 ≤ p j) (ht : ∑ j, p j = 1)
    (hl : (∑ j, p j * l j) < 13*ε)
    (h : ∀ j, a ≤ b * (𝔼 i, f j i) + 10*ε + 2*l j) :
    ∃ i : Axis, a - 100*ε ≤ b * ∑ j, p j * f j i := by
  let g (i : Axis) := ∑ j, p j * f j i
  have hh : a ≤ ∑ j, (b*(p j*(𝔼 i, f j i)) + p j*(10*ε) + 2*(p j*l j)) := by
    calc
      _ = ∑ j, p j * a := by rw [← sum_mul,ht,one_mul]
      _ ≤ _ := sum_le_sum fun j _ => by
        refine (mul_le_mul_of_nonneg_left (h j) (hp j)).trans_eq ?_
        ring
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,← mul_sum,ht,one_mul] at hh
  have heq : (𝔼 i, g i) = ∑ j, p j*(𝔼 i, f j i) := by
    simp only [g,expect_sum_comm,mul_expect]
  rw [← heq] at hh
  obtain ⟨i,_,hi⟩ := exists_le_of_le_expect (f:=g) univ_nonempty (le_refl _)
  exact ⟨i,le_trans (by linarith only [hh,he,hl]) (mul_le_mul_of_nonneg_left hi hb)⟩

variable {L : Type} [CommGroup L] [Fintype L] [TopologicalSpace L] [DiscreteTopology L]
  [MeasurableSpace L] [BorelSpace L] [DecidableEq L]

theorem Root.boost (r : Root t) (hη : regular η) (hsig : PrimarySignal r η (primary t η))
    (q : Expo →* L) (z : Quad) {c : (L → ℂ) → ℝ} (hc : Continuous c)
    (hready : Marked.Ready r q M z c ε) (n : ℕ)
    (hγ : 0 < γ) (hγ' : γ < step t) (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ (A : Finset (Plan t n γ)) (p : A → ℝ), (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
      ∀ᶠ T : ℕ in atTop, ∀ (N : ℕ) [NeZero N] (ξ : Freq N), ∃ i : Axis,
        (1-5*η)*lift (min 1 (c (Cell.adjusted z (poolLabel q) (pool3 t η T) ξ))) - 100*ε ≤
          (1-4*η) * (∑ j : A, p j * (𝔼 k ∈ range (gridTop t η T+1),
            j.val.slice r η T M (freqLift ξ) i k)) := by
  obtain ⟨s,hpilot⟩ := r.pilot_probe hη hc hready hγ hγ' he he'
  obtain ⟨A,p,hp,ht,hloss⟩ := r.finite_loss hη q s M n hγ hγ' he he'
  have hgrid := eventually_all.mpr fun j : A =>
    hsig (j.val.test r) (j.val.cont r) (fun x => (j.val.test_range r x).1) ε he
  refine ⟨A,p,hp,ht,?_⟩
  filter_upwards [hpilot,hloss,hgrid,(r.gridRows_lim hη).eventually_gt_atTop 0]
    with T h₁ h₂ h₃ hT N hn ξ
  refine choose_axis (f := fun j : A => fun i => 𝔼 k ∈ range (gridTop t η T+1),
    j.val.slice r η T M (freqLift ξ) i k) hη.grid_pos.le he hp ht (h₂ (freqLift ξ)) ?_
  intro j
  exact j.val.boost_bound r hη he s (freqLift ξ) hT (h₁ N ξ) (h₃ j (M • freqLift ξ))

end Quartic5.Fejer

end
end
