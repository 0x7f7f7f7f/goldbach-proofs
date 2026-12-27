import Mathlib
import Conjectures.Erdos.P89.LabelAction

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- WideSteps -/
section
noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def valid (A B : Finset G) (h : G → ℝ) (k : ℕ) (t : ℝ) :=
  accurate (fun x : B => centered A h x) k t A.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem valid_card (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (ht : 0 < t) (hu : t ≤ 1)
    (hd : 4 * B.card * Real.exp (-(k:ℝ)*t^2/4) ≤ t*A.card) :
    A.card ^ k ≤ 2 * (valid A B h k t).card := by
  have hv := accurate_card (f:=fun x : B => centered A h x) (fun _ => centered_abs ha hh _)
    (fun _ => centered_sum ha _ _) ht hu (Nat.cast_pos.mpr (card_pos.mpr ha))
    (k:=k) (by rw [Fintype.card_coe]; exact hd)
  rw [Fintype.card_coe] at hv
  exact hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem valid_error (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0)
    (ht : 0 < t) {w : Fin k → A} (hw : w ∈ valid A B h k t)
    {S : Finset G} (hS : S.card = A.card) :
    |∑ x ∈ S, err (centered A h) w x| ≤ 2*k*t*A.card := by
  let f : B → A → ℝ := fun x => centered A h x
  let J := badArgs f t w
  let U := J.image Subtype.val
  have hu : (U.card:ℝ) ≤ t*A.card := by
    unfold U
    rw [card_image_of_injective _ Subtype.val_injective]
    exact (mem_filter.mp hw).2
  have he (x : G) : |err (centered A h) w x| ≤ k*t + (if x ∈ U then (k:ℝ) else 0) := by
    split
    · apply le_add_of_nonneg_of_le (by positivity)
      apply (abs_sum_le_sum_abs _ _).trans
      simpa using sum_le_card_nsmul univ (fun i => |centered A h x (w i)|) 1
        (fun _ _ => centered_abs ha hh _ _)
    · rename_i hx
      rw [add_zero]
      by_cases hx' : x ∈ B
      · exact le_of_not_gt fun h' => hx (mem_image.mpr
          ⟨⟨x,hx'⟩,mem_filter.mpr ⟨mem_univ _,h'⟩,rfl⟩)
      · have hh : ∀ a : A, centered A h x a = 0 := by
          intro a
          unfold centered
          rw [hb _ hx' _ a.property,sum_eq_zero (fun a ha => hb _ hx' a ha)]
          simp
        simp only [err,hh,sum_const_zero,abs_zero]
        positivity
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun x _ => he x)).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,hS,← sum_filter,sum_const,nsmul_eq_mul]
  have hle : S.filter (fun x => x ∈ U) ⊆ U := fun _ h => (mem_filter.mp h).2
  linarith [mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_le_card hle)).trans hu)
    (Nat.cast_nonneg k)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem local_probe (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0)
    (ht : 0 < t) {w : Fin k → A} (hw : w ∈ valid A B h k t) (x : G) :
    |probeSum h w x - k * correlate A h x / A.card| ≤ 2*k*t*A.card := by
  let f := fun a => x+a
  have hi : Function.Injective f := fun _ _ e => add_left_cancel e
  have h' := valid_error ha hh hb ht hw (card_image_of_injective A hi)
  rw [sum_image hi.injOn] at h'
  rw [← sum_err]
  exact h'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem local_shift (ha : A.Nonempty) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hb : ∀ x ∉ B, ∀ a ∈ A, h (x-a) = 0) (hk : 0 < k) (ht : 0 < t)
    {v w : Fin k → A} (hv : v ∈ valid A B h k t) (hw : w ∈ valid A B h k t)
    {u : G} (hu : ∀ i, (w i:G) = (v i:G)+u) (x : G) :
    correlate A h x ≤ correlate A h (x+u) + 4*t*A.card^2 := by
  have h₀ := local_probe ha hh hb ht hv x
  have h₁ := local_probe ha hh hb ht hw (x+u)
  have h₂ : probeSum h w (x+u) = probeSum h v x := by
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro i _
    rw [hu,add_right_comm x u a,add_sub_add_right_eq_sub]
  rw [h₂] at h₁
  have hp := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  have hk' := Nat.cast_pos (α:=ℝ) |>.mpr hk
  have he : (k:ℝ) * correlate A h x / A.card - k * correlate A h (x+u) / A.card ≤
      4*k*t*A.card := by linarith [(abs_le.mp h₀).1,(abs_le.mp h₁).2]
  rw [← sub_div,div_le_iff₀ hp] at he
  apply le_of_mul_le_mul_left _ hk'
  linarith

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem pool {α β : Type*} [DecidableEq β] {D : Finset α} {I : Finset β}
    (f : α → β) (hi : I.Nonempty) (hf : ∀ x ∈ D, f x ∈ I) :
    ∃ F ⊆ D, D.card ≤ F.card*I.card ∧ ∀ x ∈ F, ∀ y ∈ F, f x = f y := by
  obtain ⟨y,_,hy⟩ := I.exists_max_image (fun y => (D.filter fun x => f x = y).card) hi
  exact ⟨_,filter_subset ..,card_le_mul_card_image_of_maps_to hf _ hy,
    fun _ h _ h' => (mem_filter.mp h).2.trans (mem_filter.mp h').2.symm⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem common_translates (ha : A.Nonempty) (W : Finset (Fin k → A)) :
    ∃ T ⊆ A, W.card * A.card ≤ T.card * (A+A).card^k ∧
    ∀ x ∈ T, ∀ y ∈ T, ∃ v ∈ W, ∃ w ∈ W, ∀ i, (w i : G) = (v i : G) + (x-y) := by
  let f := fun z : (Fin k → A) × G => fun i => (z.1 i : G) + z.2
  let D := W ×ˢ A
  let I := Fintype.piFinset fun _ : Fin k => A+A
  have hi : I.Nonempty := by
    obtain ⟨x,hx⟩ := ha
    exact ⟨fun _ => x+x,Fintype.mem_piFinset.mpr fun _ => add_mem_add hx hx⟩
  have hf : ∀ x ∈ D, f x ∈ I := fun z hz => Fintype.mem_piFinset.mpr fun i => add_mem_add (z.1 i).property (mem_product.mp hz).2
  obtain ⟨F,hF,hs,he⟩ := pool f hi hf
  have hin : Set.InjOn Prod.snd (↑F : Set ((Fin k → A) × G)) := by
    intro x hx y hy h
    refine Prod.ext ?_ h
    funext i
    apply Subtype.ext
    have hh := congrFun (he x hx y hy) i
    simp only [f,h] at hh
    exact add_right_cancel hh
  refine ⟨F.image Prod.snd,?_,?_,?_⟩
  · exact image_subset_iff.mpr fun _ h => (mem_product.mp (hF h)).2
  · rw [card_image_iff.mpr hin]
    simpa [D,I,Fintype.card_piFinset] using hs
  · intro x hx y hy
    obtain ⟨⟨v,x⟩,hv,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨w,y⟩,hw,rfl⟩ := mem_image.mp hy
    refine ⟨v,(mem_product.mp (hF hv)).1,w,(mem_product.mp (hF hw)).1,?_⟩
    intro i
    have h : (w i : G) + y = (v i : G) + x := congrFun (he _ hw _ hv) i
    change (w i : G) = (v i : G) + (x-y)
    rw [← add_sub_assoc,← h,add_sub_cancel_right]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem double_step (ha : A.Nonempty) (ht : T ⊆ A) (he : E ⊆ A) :
    ∃ D ⊆ T, T.card * E.card ≤ D.card * (A+A-A).card ∧
    ∀ x ∈ D, ∀ y ∈ D, ∃ a ∈ E, ∃ b ∈ E, (2:ℕ) • (x-y) = a-b := by
  let f := fun z : G × G => z.1+z.1-z.2
  have hf : ∀ x ∈ T ×ˢ E, f x ∈ A+A-A := fun z hz =>
    sub_mem_sub (add_mem_add (ht (mem_product.mp hz).1) (ht (mem_product.mp hz).1))
      (he (mem_product.mp hz).2)
  obtain ⟨F,hF,hs,hq⟩ := pool f ((ha.add ha).sub ha) hf
  have hin : Set.InjOn Prod.fst (↑F : Set (G × G)) := by
    intro x hx y hy h
    refine Prod.ext h ?_
    have he := hq _ hx _ hy
    simpa only [f,h,sub_right_inj] using he
  refine ⟨F.image Prod.fst,image_subset_iff.mpr (fun _ h => (mem_product.mp (hF h)).1),?_,?_⟩
  · rw [card_image_iff.mpr hin]
    rwa [card_product] at hs
  · intro x hx y hy
    obtain ⟨⟨x,a⟩,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨y,b⟩,hb,rfl⟩ := mem_image.mp hy
    refine ⟨a,(mem_product.mp (hF ha)).2,b,(mem_product.mp (hF hb)).2,?_⟩
    have hh : x+x-a = y+y-b := hq _ ha _ hb
    simp only [two_smul]
    linear_combination (norm:=abel) hh

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def steps (A : Finset G) (h : G → ℝ) (T : Finset G) (t : ℝ) (m : ℕ) :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ i : ℕ, i < 2^m → ∀ x : G,
    correlate A h x ≤ correlate A h (x + i • (a-b)) + m*(4*t*A.card^2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem steps_succ (ht : 0 ≤ t)
    (hs : ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A h x ≤ correlate A h (x+(a-b)) + 4*t*A.card^2)
    (he : steps A h E t m) (hd : B ⊆ T)
    (hd' : ∀ x ∈ B, ∀ y ∈ B, ∃ a ∈ E, ∃ b ∈ E, (2:ℕ) • (x-y) = a-b) :
    steps A h B t (m+1) := by
  intro a ha b hb i hi x
  obtain ⟨u,hu,v,hv,h⟩ := hd' a ha b hb
  rw [pow_succ] at hi
  have h₀ := he _ hu _ hv (i/2) (by omega) x
  rw [← h,smul_smul] at h₀
  rw [Nat.cast_add,Nat.cast_one]
  rcases (show i = i/2*2 ∨ i = i/2*2+1 by omega) with h₁|h₁
  · rw [← h₁] at h₀
    linarith only [h₀,mul_nonneg ht (sq_nonneg (A.card:ℝ))]
  · have h₂ : x + i • (a-b) = x + (i/2*2) • (a-b) + (a-b) := by
      nth_rw 1 [h₁]
      rw [add_smul,one_smul,add_assoc]
    rw [h₂]
    linarith only [h₀,hs _ (hd ha) _ (hd hb) (x+(i/2*2) • (a-b))]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem binary_periods (ha : A.Nonempty)
    (ht : 0 ≤ t) (hk : 1 ≤ K)
    (hs : T ⊆ A) (hc : (A.card:ℝ) ≤ K*T.card)
    (hd : ((A+A-A).card:ℝ) ≤ K*A.card)
    (he : ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A h x ≤ correlate A h (x+(a-b)) + 4*t*A.card^2)
    (m : ℕ) :
    ∃ E ⊆ A, (A.card:ℝ) ≤ K^(2*m) * E.card ∧ steps A h E t m := by
  induction m with
  | zero =>
    refine ⟨A,Subset.rfl,by simp,?_⟩
    intro a _ b _ i hi x
    simp only [pow_zero,Nat.lt_one_iff] at hi
    simp [hi]
  | succ m ih =>
    obtain ⟨E,hE,hm,he'⟩ := ih
    obtain ⟨D,hD,h₀,h₁⟩ := double_step ha hs hE
    refine ⟨D,hD.trans hs,?_,steps_succ ht he he' hD h₁⟩
    have hpos := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
    have hK : 0 < K := by linarith
    have h₂ : (E.card:ℝ) ≤ K^2*D.card := by
      apply le_of_mul_le_mul_left _ hpos
      have hh : (T.card:ℝ)*E.card ≤ D.card*(A+A-A).card := by exact_mod_cast h₀
      apply (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α:=ℝ) E.card)).trans
      rw [mul_assoc]
      apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hd
        (Nat.cast_nonneg D.card))) hK.le).trans_eq
      ring
    exact hm.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ K^(2*m))).trans_eq (by
      rw [Nat.mul_succ,pow_add]; ring))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def halo (A : Finset G) (x : G) : ℝ := if x ∈ A-A then 1 else 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem halo_bound (A : Finset G) (x : G) : 0 ≤ halo A x ∧ halo A x ≤ 1 := by
  unfold halo
  split <;> norm_num

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem halo_support (A : Finset G) (x : G) (hx : x ∉ A+A-A)
    (a : G) (ha : a ∈ A) : halo A (x-a) = 0 := by
  apply if_neg
  rintro h
  obtain ⟨u,hu,v,hv,h⟩ := mem_sub.mp h
  exact hx (mem_sub.mpr ⟨_,add_mem_add hu ha,v,hv,by linear_combination (norm:=abel) h⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem halo_zero (A : Finset G) : correlate A (halo A) 0 = (A.card:ℝ)^2 := by
  have hh (a) (ha : a ∈ A) : (∑ b ∈ A, halo A (0+a-b)) = (A.card:ℝ) := by
    rw [← mul_one (A.card:ℝ),← nsmul_eq_mul,← sum_const]
    exact sum_congr rfl fun b hb => if_pos (by rw [zero_add]; exact sub_mem_sub ha hb)
  unfold correlate
  rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,sq]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem halo_mem {x : G} (h : 0 < correlate A (halo A) x) : x ∈ (A+A)-(A+A) := by
  by_contra hn
  apply h.ne'
  apply sum_eq_zero
  intro a ha
  apply sum_eq_zero
  intro b hb
  apply if_neg
  intro h
  obtain ⟨u,hu,v,hv,h⟩ := mem_sub.mp h
  exact hn (mem_sub.mpr ⟨_,add_mem_add hu hb,_,add_mem_add hv ha,
    by linear_combination (norm:=abel) h⟩)

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def tolerance (m : ℕ) := (8*(m:ℝ)^2)⁻¹

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def samples (m : ℕ) := 4096*m^5

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tolerance_pos (hm : 1 ≤ m) : 0 < tolerance m := by
  unfold tolerance
  have : 0 < m := by omega
  positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem tolerance_cost (hm : 1 ≤ m) :
    tolerance m ≤ 1 ∧ 4*exp m * exp (-(samples m:ℝ)*(tolerance m)^2/4) ≤ tolerance m := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < m := by linarith
  unfold tolerance
  constructor
  · exact inv_le_one_of_one_le₀ (by nlinarith)
  have he : -(samples m:ℝ)*((8*(m:ℝ)^2)⁻¹)^2/4 = -16*(m:ℝ) := by
    unfold samples
    push_cast
    field_simp
    <;> ring
  rw [he,mul_assoc,← Real.exp_add,show (m:ℝ)+ -16*m = -(15*m) by ring,Real.exp_neg,
    ← div_eq_mul_inv,← one_div,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have h₀ : 6*(m:ℝ) ≤ exp (7*m) := by linarith [add_one_le_exp (7*m)]
  have h₁ := pow_le_pow_left₀ (by positivity) h₀ 2
  rw [sq (exp _),← Real.exp_add] at h₁
  exact le_trans (by nlinarith) (Real.exp_le_exp.mpr (show 7*(m:ℝ)+7*m ≤ 15*m by linarith))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem sampled (ha : A.Nonempty) (hm : 1 ≤ m)
    (hc : ((A+A).card:ℝ) ≤ exp m * A.card)
    (hd : ((A+A-A).card:ℝ) ≤ exp m * A.card) :
    ∃ T ⊆ A, (A.card:ℝ) ≤ exp (m*((samples m:ℝ)+1))*T.card ∧
      ∀ a ∈ T, ∀ b ∈ T, ∀ x, correlate A (halo A) x ≤
        correlate A (halo A) (x+(a-b)) + 4*tolerance m*A.card^2 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hk : 0 < samples m := by unfold samples; exact Nat.mul_pos (by decide) (pow_pos hm _)
  have hp : (0:ℝ) < A.card := Nat.cast_pos.mpr (card_pos.mpr ha)
  let W := valid A (A+A-A) (halo A) (samples m) (tolerance m)
  obtain ⟨hu,he⟩ := tolerance_cost hm
  have hs : A.card ^ samples m ≤ 2 * W.card := by
    apply valid_card ha (halo_bound A) (tolerance_pos hm) hu
    have hh := mul_le_mul_of_nonneg_right hd
      (exp_pos (-(samples m:ℝ)*(tolerance m)^2/4)).le
    linarith only [hh,mul_le_mul_of_nonneg_right he hp.le]
  obtain ⟨T,hT,h₁,h₂⟩ := common_translates ha W
  refine ⟨T,hT,?_,?_⟩
  · have hs' : (A.card:ℝ)^samples m ≤ 2*(W.card:ℝ) := by exact_mod_cast hs
    have ht' : (W.card:ℝ)*A.card ≤ T.card*((A+A).card:ℝ)^samples m := by exact_mod_cast h₁
    have hl : 2 ≤ exp m := by linarith [add_one_le_exp m]
    have hn := ht'.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hc _) (Nat.cast_nonneg _))
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (A.card:ℝ)^samples m)
    calc
      _ ≤ 2 * (W.card * (A.card:ℝ)) := by rw [← mul_assoc]; gcongr
      _ ≤ exp m * (T.card * (exp m * A.card)^samples m) := by gcongr
      _ = _ := by rw [mul_pow,mul_add,mul_one,mul_comm _ (samples m:ℝ),
        Real.exp_add,Real.exp_nat_mul]; ring
  · intro a ha' b hb x
    obtain ⟨v,hv,w,hw,h⟩ := h₂ _ ha' _ hb
    exact local_shift ha (halo_bound A) (halo_support A) hk (tolerance_pos hm) hv hw h x

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def binaryLoss (m : ℕ) := 2*(m:ℝ)^2*((samples m:ℝ)+1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def LongSet (A E : Finset G) (m : ℕ) :=
  ∀ (I : Finset ℕ) (g : ℕ → G) (c : ℕ → ℕ), I.card ≤ m →
    (∀ i ∈ I, g i ∈ E-E) → (∀ i ∈ I, c i < 2^m) →
      ∑ i ∈ I, c i • g i ∈ (A+A)-(A+A)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem steps.total (hs : steps A h E t m)
    {ι : Type*} {I : Finset ι} {g : ι → G} {c : ι → ℕ}
    (hg : ∀ i ∈ I, g i ∈ E-E) (hc : ∀ i ∈ I, c i < 2^m) :
    correlate A h 0 ≤ correlate A h (∑ i ∈ I, c i • g i) +
      I.card*(m*(4*t*A.card^2)) := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert i I hi ih =>
    have he := ih (fun _ hj => hg _ (mem_insert_of_mem hj)) (fun _ hj => hc _ (mem_insert_of_mem hj))
    obtain ⟨a,ha,b,hb,h₁⟩ := mem_sub.mp (hg _ (mem_insert_self ..))
    have hv := hs a ha b hb _ (hc _ (mem_insert_self ..)) (∑ j ∈ I, c j • g j)
    rw [h₁,add_comm _ (c i • g i)] at hv
    rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
    linarith only [he,hv]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem steps.long (ha : A.Nonempty) (hm : 1 ≤ m)
    (hs : steps A (halo A) E (tolerance m) m)
    {ι : Type*} {I : Finset ι} {g : ι → G} {c : ι → ℕ} (hi : I.card ≤ m)
    (hg : ∀ i ∈ I, g i ∈ E-E) (hc : ∀ i ∈ I, c i < 2^m) :
    ∑ i ∈ I, c i • g i ∈ (A+A)-(A+A) := by
  have he := hs.total hg hc
  rw [halo_zero] at he
  have hp := tolerance_pos hm
  have hm' : (0:ℝ) < m := Nat.cast_pos.mpr hm
  have hh : (I.card:ℝ)*(m*(4*tolerance m*A.card^2)) ≤ (A.card:ℝ)^2/2 := by
    apply (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi)
      (by positivity : 0 ≤ m*(4*tolerance m*A.card^2))).trans_eq
    unfold tolerance
    field_simp
    <;> ring
  have hn := Nat.cast_pos (α:=ℝ) |>.mpr (card_pos.mpr ha)
  apply halo_mem
  linarith only [he,hh,sq_pos_of_pos hn]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Small.local_steps (h : Small A k) (hm : 3*k ≤ m) :
    ∃ E ⊆ A, (A.card:ℝ) ≤ exp (binaryLoss m)*E.card ∧
      steps A (halo A) E (tolerance m) m := by
  have hp := h.pos
  have hm' : 1 ≤ m := by omega
  have h₀ : ((A+A-A).card:ℝ) ≤ exp m * A.card := by
    have he := h.growth 2 1
    rw [two_nsmul,one_nsmul] at he
    push_cast at he
    apply he.trans
    gcongr
    exact_mod_cast (show (2+1)*k ≤ m by omega)
  have h₁ : ((A+A).card:ℝ) ≤ exp m * A.card := by
    obtain ⟨x,hx⟩ := h.nonempty
    apply le_trans _ h₀
    apply Nat.cast_le.mpr
    exact card_le_card_of_injOn (fun a => a-x) (fun _ ha => sub_mem_sub ha hx)
      (fun _ _ _ _ e => sub_left_inj.mp e)
  obtain ⟨T,hT,h₂,h₃⟩ := sampled h.nonempty hm' h₁ h₀
  have h₄ : exp m ≤ exp (m*((samples m:ℝ)+1)) := by
    gcongr
    exact le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α:=ℝ) (samples m)])
  obtain ⟨E,hE,hc,he⟩ := binary_periods h.nonempty (tolerance_pos hm').le
    (Real.one_le_exp_iff.mpr (by positivity)) hT h₂
    (h₀.trans (mul_le_mul_of_nonneg_right h₄ (Nat.cast_nonneg _))) h₃ m
  refine ⟨E,hE,hc.trans_eq ?_,he⟩
  rw [← Real.exp_nat_mul]
  unfold binaryLoss
  push_cast
  ring_nf

end Erdos89.Additive

end

noncomputable section
open Finset Real
open scoped Classical Pointwise

namespace Erdos89.Additive

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A E T B : Finset G}
    {k l m n : ℕ} {t K : ℝ} {h : G → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reps {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty α]
    (A : Finset α) (f : α → β) :
    ∃ T ⊆ A, T.card = (A.image f).card ∧ Set.InjOn f (T : Set α) := by
  have hh : ∀ y ∈ A.image f, ∃ x ∈ A, f x = y := fun _ h => mem_image.mp h
  choose! g hg he using hh
  let T := (A.image f).image g
  have eq : T.image f = A.image f := by
    unfold T
    rw [image_image]
    exact (image_congr (g:=id) (fun y hy => he y hy)).trans image_id
  have hc : T.card = (A.image f).card :=
    le_antisymm card_image_le (eq ▸ card_image_le (s:=T) (f:=f))
  exact ⟨T,image_subset_iff.mpr hg,hc,card_image_iff.mp (eq ▸ hc.symm)⟩

variable {L : Type*} [AddCommGroup L] [DecidableEq L]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem diff_fiber (f : G →+ L) (h : ∀ x ∈ E, ∀ y ∈ E, f x = f y) :
    (A.image f).card * E.card ≤ (A-E).card := by
  obtain ⟨T,ht,he,hi⟩ := reps A f
  rw [← he,← card_product]
  apply card_le_card_of_injOn (fun p => p.1-p.2)
  · intro p hp
    exact sub_mem_sub (ht (mem_product.mp hp).1) (mem_product.mp hp).2
  · intro p hp q hq he
    obtain ⟨a,b⟩ := mem_product.mp hp
    obtain ⟨c,d⟩ := mem_product.mp hq
    have h₀ := congrArg f he
    simp only [map_sub,h _ b _ d,sub_left_inj] at h₀
    have h₁ := hi a c h₀
    simp only [h₁,sub_right_inj] at he
    exact Prod.ext h₁ he

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Small.visible (h : Small A k) (f : G →+ L)
    (hE : E ⊆ A) (hc : (A.card:ℝ) ≤ exp (binaryLoss m)*E.card)
    (hh : exp (binaryLoss m+k) < (A.image f).card) :
    ∃ a ∈ E-E, f a ≠ 0 := by
  by_contra! hf
  have he := diff_fiber (A:=A) f (E:=E) (fun _ ha _ hb =>
    sub_eq_zero.mp ((map_sub f _ _).symm.trans (hf _ (sub_mem_sub ha hb))))
  have hs : ((A.image f).card:ℝ)*E.card ≤ exp k * A.card := by
    apply le_trans _ h.diff
    exact_mod_cast he.trans (card_le_card (Finset.sub_subset_sub Subset.rfl hE))
  have hn : (0:ℝ) < E.card := pos_of_mul_pos_right
    ((Nat.cast_pos.mpr (card_pos.mpr h.nonempty)).trans_le hc) (exp_pos _).le
  rw [Real.exp_add] at hh
  linarith only [hs,mul_lt_mul_of_pos_right hh hn,mul_le_mul_of_nonneg_left hc (exp_pos k).le]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem steps.single (ha : A.Nonempty) (hm : 1 ≤ m)
    (hs : steps A (halo A) E (tolerance m) m) {x : G} (hx : x ∈ E-E)
    (i : ℕ) (hi : i < 2^m) :
    i • x ∈ (A+A)-(A+A) := by
  simpa using hs.long ha hm (I:={0}) (g:=fun _ : ℕ => x) (c:=fun _ => i)
    (by simpa) (fun _ _ => hx) (fun _ _ => hi)

end Erdos89.Additive

end
end


/- UnitRoute -/
section
noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {U' V' : Finset ℂ} {X : ℂ → ι} {f : ℂ → ℂ → Prop} {J : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def miss (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :=
  (U ×ˢ V).filter fun t => ¬f t.1 t.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def keep (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :=
  U.filter fun x => 3*V.card ≤ 4 * (V.filter (f x)).card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem miss_symm (U V : Finset ℂ) (f : ℂ → ℂ → Prop) :
    (miss V U (fun y x => f x y)).card = (miss U V f).card := by
  apply card_bij' (fun p _ => p.swap) (fun p _ => p.swap) <;> simp [miss,and_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem keep_size (h : 16*(miss U V f).card < U.card*V.card) :
    3*U.card ≤ 4*(keep U V f).card := by
  let bad := U \ keep U V f
  have hb : bad.card * V.card ≤ 4*(miss U V f).card := by
    have h₀ : ∀ x ∈ bad, V.card ≤ 4*(V.filter fun y => ¬f x y).card := by
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_sdiff.mp hx
      have h₁ : ¬ 3*V.card ≤ 4 * (V.filter (f x)).card :=
        fun hh => hx₂ (mem_filter.mpr ⟨hx₁,hh⟩)
      have := card_filter_add_card_filter_not (s:=V) (f x)
      omega
    have h₁ : (∑ x ∈ U, (V.filter fun y => ¬f x y).card) = (miss U V f).card := by
      unfold miss
      simp_rw [card_filter]
      rw [sum_product]
    have he := sum_le_sum h₀
    rw [sum_const,smul_eq_mul,← mul_sum] at he
    rw [← h₁]
    exact he.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (sdiff_subset)))
  have hc : bad.card+(keep U V f).card = U.card :=
    card_sdiff_add_card_eq_card (filter_subset ..)
  have hd : 4*bad.card < U.card := lt_of_mul_lt_mul_right
    (by linarith only [hb,h] : 4*bad.card*V.card < U.card*V.card) (Nat.zero_le _)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem kept_many {x : ℂ} (h : x ∈ keep U V f) :
    3*V.card ≤ 4*(V.filter (f x)).card := by
  have he := (mem_filter.mp h).2
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem overlap {B D E : Finset ℂ} (hb : B ⊆ E) (hd : D ⊆ E)
    (h : 3*E.card ≤ 4*B.card) (h' : 3*E.card ≤ 4*D.card) :
    E.card ≤ 2*(B ∩ D).card := by
  have := card_union_add_card_inter B D
  have := card_le_card (union_subset hb hd)
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem many_partners (h : 16*(miss U V f).card < U.card*V.card) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, U.card ≤ 2*U'.card ∧ V.card ≤ 2*V'.card ∧
      (∀ x ∈ U', ∀ y ∈ U', ∃ J ⊆ V, V.card ≤ 2*J.card ∧ ∀ z ∈ J, f x z ∧ f y z) ∧
      (∀ z ∈ V', ∃ J ⊆ U', U.card ≤ 2*J.card ∧ ∀ x ∈ J, f x z) := by
  have he := keep_size h
  have h' : 16*(miss V U (fun y x => f x y)).card < V.card*U.card := by
    rw [miss_symm, mul_comm V.card]; exact h
  have he' := keep_size h'
  refine ⟨keep U V f,filter_subset ..,keep V U (fun y x => f x y),filter_subset ..,by omega,
    by omega,?_,?_⟩
  · intro x hx y hy
    exact ⟨_,inter_subset_left.trans (filter_subset ..),
      overlap (filter_subset ..) (filter_subset ..) (kept_many hx) (kept_many hy),
      fun _ hz => ⟨(mem_filter.mp (mem_inter.mp hz).1).2,(mem_filter.mp (mem_inter.mp hz).2).2⟩⟩
  · intro z hz
    exact ⟨_,inter_subset_left,overlap (filter_subset ..) (filter_subset ..) he (kept_many hz),
      fun _ hx => (mem_filter.mp (mem_inter.mp hx).2).2⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

structure Side (P U : Finset ℂ) (R Z : ℝ) (X : ℂ → ι) : Prop where
  sub : U ⊆ P
  mass : (P.card:ℝ) ≤ Z*U.card
  bal : ∀ x ∈ U, balanced R Z P.card (loads P X x)

variable {X : ℂ → ι} {U' : Finset ℂ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Side.support (r : Range P H R Z) (a : Side P U R Z X) :
    ((U.image X).card:ℝ) ≤ R*Z := by
  have := r.pos
  have := r.zpos
  apply supported_card (f:=X) (Nat.cast_pos.mpr r.card)
    (le_refl (P.card:ℝ)) (mul_nonneg r.pos.le r.zpos.le)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact (a.bal _ hx).1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Side.fiber (a : Side P U R Z X) {i : ι} (hi : i ∈ U.image X)
    (hs : U' ⊆ P) (hr : 0 ≤ R) : R*freq U' X i ≤ P.card*Z := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
  exact le_trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
    (filter_subset_filter _ hs))) hr) (a.bal _ hx).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Side.many (r : Range P H R Z) (a : Side P U R Z X)
    (hs : U' ⊆ U) (hm : U.card ≤ 2*U'.card) :
    R ≤ Z^3*(U'.image X).card := by
  have hp := r.pos
  have hz := r.zpos
  have hb : R*U'.card ≤ ((U'.image X).card:ℝ) * (P.card*Z) := by
    rw [← freq_sum (show ∀ x ∈ U', X x ∈ U'.image X from fun _ hx => mem_image_of_mem _ hx),
      mul_sum,← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun _ h => a.fiber (image_mono _ hs h) (hs.trans a.sub) hp.le
  have hm' : (U.card:ℝ) ≤ 2*U'.card := by exact_mod_cast hm
  have ha : (P.card:ℝ) ≤ Z^2*U'.card := a.mass.trans (by
    rw [sq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hm'.trans (mul_le_mul_of_nonneg_right r.base
      (Nat.cast_nonneg _))) hz.le)
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr r.card : (0:ℝ) < P.card)
  linarith only [mul_le_mul_of_nonneg_left ha hp.le,mul_le_mul_of_nonneg_left hb (sq_nonneg Z)]

variable [AddCommGroup ι] {A B T D : Finset ι} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem reps_bound {β : Type*} {E : Finset β} {f : β → ι} (h : ∀ x ∈ A, M ≤ freq E f x) :
    (A.card:ℝ)*M ≤ E.card := by
  rw [← nsmul_eq_mul,← sum_const]
  exact (sum_le_sum h).trans (freq_sum_le _ (u:=id) (Set.injOn_id _))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem popular_small (r : Range P H R Z) (hs : ((A.card:ℝ)) ≤ R*Z)
    (ht : (B.card:ℝ) ≤ R*Z) :
    ((popular A B (R/Z^23)).card:ℝ) ≤ R * Z^25 := by
  have hp := r.pos
  have hz := r.zpos
  have he := reps_bound (A:=popular A B (R/Z^23)) (E:=A ×ˢ B)
    (f:=fun p => p.1+p.2) (M:=R/Z^23) fun _ h => (mem_filter.mp h).2
  rw [card_product,Nat.cast_mul,← mul_div_assoc,div_le_iff₀ (by positivity)] at he
  have hv := mul_le_mul hs ht (Nat.cast_nonneg _) (by positivity)
  exact le_of_mul_le_mul_right
    (by linarith only [he,mul_le_mul_of_nonneg_right hv (by positivity : 0 ≤ Z^23)]) hp

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def linked (X : ℂ → ι) (T : Finset ι) (x y : ℂ) := X x + X y ∈ T

structure Links (A B T : Finset ι) (M : ℝ) : Prop where
  pair : ∀ a ∈ A, ∀ b ∈ A, ∃ J : Finset ι, M ≤ J.card ∧
    ∀ y ∈ J, a+y ∈ T ∧ b+y ∈ T
  cross : ∀ b ∈ B, ∃ J ⊆ A, M ≤ J.card ∧ ∀ x ∈ J, x+b ∈ T

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem obtain_links (r : Range P H R Z) (a : Side P U R Z X) (b : Side P V R Z X)
    (h : 16*(miss U V (linked X T)).card < U.card*V.card) :
    ∃ U' ⊆ U, ∃ V' ⊆ V, U.card ≤ 2*U'.card ∧ V.card ≤ 2*V'.card ∧
      Links (U'.image X) (V'.image X) T (R/Z^3) := by
  have hz := r.zpos
  obtain ⟨U',hu,V',hv,h₀,h₁,h₂,h₃⟩ := many_partners h
  refine ⟨_,hu,_,hv,h₀,h₁,⟨?_,?_⟩⟩
  · intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    obtain ⟨J,hJ,hs,he⟩ := h₂ x hx y hy
    refine ⟨J.image X,(div_le_iff₀' (by positivity)).mpr (b.many r hJ hs),?_⟩
    intro k hk
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hk
    exact he _ hz
  · intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨J,hJ,hs,he⟩ := h₃ y hy
    refine ⟨J.image X,image_mono _ hJ,
      (div_le_iff₀' (by positivity)).mpr (a.many r (hJ.trans hu) hs),?_⟩
    intro k hk
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hk
    exact he _ hx

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable [AddCommGroup ι] {D E T : Finset ι} {M : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Links.differences (h : Links D E T M) :
    ((D-D).card:ℝ) * M ≤ (T.card:ℝ) * T.card := by
  rw [← Nat.cast_mul,← card_product]
  apply reps_bound (f:=fun p => p.1-p.2)
  intro i hi
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sub.mp hi
  obtain ⟨J,hJ,he⟩ := h.pair _ ha _ hb
  apply hJ.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun y => (a+y,b+y))
  · exact fun y hy => mem_filter.mpr ⟨mem_product.mpr (he _ hy),add_sub_add_right_eq_sub ..⟩
  · exact fun _ _ _ _ e => add_left_cancel (congrArg Prod.fst e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Links.sums (h : Links D E T M) :
    ((E+D).card:ℝ) * M ≤ (T.card:ℝ) * (D-D).card := by
  rw [← Nat.cast_mul,← card_product]
  apply reps_bound (f:=fun p => p.1+p.2)
  intro i hi
  obtain ⟨b,hb,a,ha,rfl⟩ := mem_add.mp hi
  obtain ⟨J,hJ,hJ',he⟩ := h.cross _ hb
  apply hJ'.trans
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun x => (x+b,a-x))
  · exact fun x hx => mem_filter.mpr
      ⟨mem_product.mpr ⟨he x hx,sub_mem_sub ha (hJ hx)⟩,show x+b+(a-x) = b+a by abel⟩
  · exact fun _ _ _ _ e => add_right_cancel (congrArg Prod.fst e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem combine_loss {c d a b : ℝ} {i j : ℕ} (k : ℕ) (hk : i+j+3 = k)
    (hr : 0 < R) (hz : 0 < Z) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hd : R ≤ Z^3*d) (ha : a ≤ R*Z^i) (hb' : b ≤ R*Z^j) (he : c*d ≤ a*b) :
    c ≤ R*Z^k := by
  subst k
  have hh := he.trans (mul_le_mul ha hb' hb (by positivity))
  rw [pow_add,pow_add]
  exact le_of_mul_le_mul_right
    (by linarith only [mul_le_mul_of_nonneg_left hd hc,mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ Z^3)]) hr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Links.union_diff (h : Links D E T (R/Z^3))
    (hr : 0 < R) (hz : 2 ≤ Z) (ht : (T.card:ℝ) ≤ R*Z^25) (hd : R ≤ Z^3*D.card) :
    (((D ∪ E)-(D ∪ E)).card:ℝ) ≤ R*Z^279 := by
  have hp : 0 < Z := by linarith
  have hl : R ≤ Z^3*(R/Z^3) := (mul_div_cancel₀ R (by positivity : Z^3 ≠ 0)).symm.le
  have h₀ : ((D-D).card:ℝ) ≤ R*Z^53 :=
    combine_loss (i:=25) (j:=25) 53 (by decide) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ht ht h.differences
  have h₁ : ((E+D).card:ℝ) ≤ R*Z^81 :=
    combine_loss (i:=25) (j:=53) 81 (by decide) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl ht h₀ h.sums
  have h₂ : ((E-D).card:ℝ) ≤ R*Z^137 := by
    apply combine_loss (i:=81) (j:=53) 137 (by decide) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd h₁ h₀
    exact_mod_cast ruzsa_triangle_inequality_sub_add_sub E D D
  have h₃ : (((D ∪ E)-D).card:ℝ) ≤ R*Z^138 := by
    rw [union_sub]
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add,pow_succ Z 137]
    have hx := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1 ≤ Z)
      (show (53:ℕ) ≤ 137 by decide)) hr.le
    refine (add_le_add (h₀.trans hx) h₂).trans ?_
    rw [← mul_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  apply combine_loss (i:=138) (j:=138) 279 (by decide) hr hp (Nat.cast_nonneg _) (Nat.cast_nonneg _) hd h₃ h₃
  exact_mod_cast ruzsa_triangle_inequality_sub_sub_sub (D ∪ E) D (D ∪ E)

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {I : Finset α} {F : α → Finset Segment} {K Q d : ℝ} [AddCommGroup ι]
    {X : ℂ → ι} {U₀ V₀ : Finset ℂ} {T : Finset ι}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def compatible (P : Finset ℂ) (H : ℝ) (D : Finset Segment) (X : ℂ → ι)
    (I : Finset α) (F : α → Finset Segment) :=
  ∀ i ∈ I, ∀ A : Finset Comparison, Both P H A → (∀ z ∈ A, z.1 ∈ D) →
    (∀ z ∈ A, z.2 ∈ F i) → ∃ Y : ℂ → ι, Nonempty (Affine A X Y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem compatible.aligned (h : compatible P H D X I F) : AlignedOn P H D X I F := by
  intro i hi A a hs ht
  obtain ⟨Y,⟨b⟩⟩ := h i hi A a hs ht
  exact ⟨Y,b.link a.direct.all⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tests.popular (r : Regular P C H) (h : Range P H R Z)
    (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : compatible P H (U ×ˢ V) X I F)
    (hk : R*Z ≤ K) (hq : 8 ≤ Q) (hc : 352*Z⁻¹*scale P C ≤ d)
    (u : U₀ ⊆ U) (v : V₀ ⊆ V)
    (hu : (U.card:ℝ) ≤ 2*U₀.card) (hv : (V.card:ℝ) ≤ 2*V₀.card)
    (a : Side P U₀ R Z X) (b : Side P V₀ R Z X) :
    16*(miss U₀ V₀ (linked X (Local.popular (U₀.image X) (V₀.image X) (R/Z^23)))).card <
      U₀.card*V₀.card := by
  let T := Local.popular (U₀.image X) (V₀.image X) (R/Z^23)
  let E := miss U₀ V₀ (linked X T)
  have hs : E ⊆ U ×ˢ V := (filter_subset ..).trans (product_subset_product u v)
  have ht : Tiled E K := by
    convert (Tiled.by_first (U:=U₀) (V:=V₀) X
      (fun i y => ¬ (i + X y ∈ T))).mono ((a.support h).trans hk) using 1
    ext t
    simp only [E,miss,mem_filter,linked]
    refine @mem_filter _ (fun t : Segment => X t.1 + X t.2 ∉ T) ?_ (U₀ ×ˢ V₀) t
  by_contra! hn
  have he : (U₀.card:ℝ)*V₀.card ≤ 16*E.card := by exact_mod_cast hn
  have ha : ((U ×ˢ V).card:ℝ) ≤ Q^2*E.card := by
    rw [card_product,Nat.cast_mul]
    have hh := mul_le_mul hu hv (Nat.cast_nonneg _) (by positivity)
    linarith only [hh,he,mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num) hq 2) (Nat.cast_nonneg (α:=ℝ) E.card)]
  obtain ⟨i,hi,A,ha,hl,hr,hd⟩ := test _ hs ht ha
  obtain ⟨Y,⟨c⟩⟩ := hb i hi A ha (fun _ hz => hs (hl _ hz)) hr
  have hz := h.zpos
  have hR := h.pos
  have hv (z) (hz : z ∈ A) := mem_product.mp (mem_filter.mp (hl z hz)).1
  apply hd.not_ge
  apply le_trans _ hc
  exact h.rare_cost r ha (c.link ha.direct.all)
    (fun _ hx => a.bal _ (hv _ hx).1) (fun _ hx => b.bal _ (hv _ hx).2) c.assigned
    (rare_of_avoids (fun _ hx => mem_image_of_mem _ (hv _ hx).1)
      (fun _ hx => mem_image_of_mem _ (hv _ hx).2)
      (fun _ hx => (mem_filter.mp (hl _ hx)).2) (by positivity))

structure Patch (P U V : Finset ℂ) (R Z : ℝ) (X : ℂ → ι) (T : Finset ι) : Prop where
  sub : U ∪ V ⊆ P
  used : (U ∪ V).image X ⊆ T
  lower : R ≤ Z^3*T.card
  upper : (T.card:ℝ) ≤ R*Z^2
  diff : ((T-T).card:ℝ) ≤ R*Z^279
  heavy : ∀ i ∈ T, balanced R Z P.card (freq P X i)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Tests.patch (r : Regular P C H) (h : Range P H R Z)
    (test : Tests P H K (Q^2) d (U ×ˢ V) I F)
    (hb : compatible P H (U ×ˢ V) X I F)
    (hk : R*Z ≤ K) (hq : 8 ≤ Q) (hc : 352*Z⁻¹*scale P C ≤ d)
    (u : U₀ ⊆ U) (v : V₀ ⊆ V)
    (hu : (U.card:ℝ) ≤ 2*U₀.card) (hv : (V.card:ℝ) ≤ 2*V₀.card)
    (a : Side P U₀ R Z X) (b : Side P V₀ R Z X) :
    ∃ U' ⊆ U₀, ∃ V' ⊆ V₀, U₀.card ≤ 2*U'.card ∧ V₀.card ≤ 2*V'.card ∧
      Patch P U' V' R Z X ((U' ∪ V').image X) := by
  obtain ⟨D,hD,E,hE,hl,hr,hL⟩ := obtain_links h a b (test.popular r h hb hk hq hc u v hu hv a b)
  have h₀ := a.many h hD hl
  have hp := h.pos
  have hz := h.zpos
  refine ⟨D,hD,E,hE,hl,hr,union_subset (hD.trans a.sub) (hE.trans b.sub),Subset.rfl,?_,?_,?_,?_⟩
  · apply h₀.trans
    gcongr
    exact subset_union_left
  · rw [image_union]
    have h₁ := (Nat.cast_le.mpr (card_le_card (image_mono X hD))).trans (a.support h)
    have h₂ := (Nat.cast_le.mpr (card_le_card (image_mono X hE))).trans (b.support h)
    apply (Nat.cast_le.mpr (card_union_le _ _)).trans
    rw [Nat.cast_add]
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h.base (by positivity : 0 ≤ R*Z)]
  · rw [image_union]
    exact hL.union_diff hp h.base (popular_small h (a.support h) (b.support h)) h₀
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact (mem_union.mp hx).elim (fun he => a.bal x (hD he)) (fun he => b.bal x (hE he))

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable {X : ℂ → ι} {Y : ℂ → κ} {k : Segment → α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def capAt (U V : Finset ℂ) (X : ℂ → ι) (k : Segment → α) (B : ℝ) :=
  ∀ x ∈ U, ∀ y ∈ V, freq U (fun a => (X a,k (a,y))) (X x,k (x,y)) ≤ B

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem capAt.of_child {γ : Type*} [DecidableEq γ] {child : ℂ → γ}
    (hd : ∀ x ∈ U, freq U child (child x) ≤ B)
    (hf : ∀ x ∈ U, ∀ z ∈ U, ∀ y ∈ V, X x = X z → k (x,y) = k (z,y) → child x = child z) :
    capAt U V X k B := by
  intro x hx y hy
  apply le_trans _ (hd x hx)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz',he⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz',hf _ hz' _ hx _ hy (congrArg Prod.fst he) (congrArg Prod.snd he)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem capAt.small (h : capAt U V X k B) (hd : 0 ≤ B) (Y : ℂ → κ) (i : (ι × κ) × α) :
    freq (U ×ˢ V) (joint X Y k) i ≤ B * freq V Y i.1.2 := by
  have hpos := freq_nonneg U X i.1.1
  rw [mul_comm]
  apply Spatial.count_by (f:=Prod.snd) (I:=V.filter fun y => Y y = i.1.2)
    _ le_rfl (by positivity)
  · intro T ht e
    rcases T.eq_empty_or_nonempty with rfl|⟨p,hp⟩
    · simp only [card_empty,Nat.cast_zero]
      positivity
    obtain ⟨hm,hp'⟩ := mem_filter.mp (ht hp)
    subst i
    apply le_trans _ (h _ (mem_product.mp hm).1 _ (mem_product.mp hm).2)
    apply Nat.cast_le.mpr
    apply card_le_card_of_injOn Prod.fst
    · intro q hq
      obtain ⟨ha,hb⟩ := mem_filter.mp (ht hq)
      have hy := e q hq p hp
      refine mem_filter.mpr ⟨(mem_product.mp ha).1,Prod.ext (congrArg (fun u => u.1.1) hb) ?_⟩
      dsimp only
      rw [show (q.1,p.2) = q from Prod.ext rfl hy.symm]
      exact congrArg Prod.snd hb
    · intro x hx y hy he
      exact Prod.ext he (e x hx y hy)
  · intro p hp
    obtain ⟨ha,hb⟩ := mem_filter.mp hp
    subst i
    exact mem_filter.mpr ⟨(mem_product.mp ha).2,rfl⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Route.light (b : Route G U V X Y k) (hg : g ∈ G)
    (hv : V ⊆ P) (d : capAt U V X k B)
    (hd : 0 ≤ δ) (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card) :
    let f := joint X Y k
    ∑ i ∈ used U V f g, √(freq (U ×ˢ V) f i) ≤ δ*P.card := by
  let I := used U V (joint X Y k) g
  have ht : ∑ _ ∈ I, B ≤ δ^2*P.card := by
    rw [sum_const,nsmul_eq_mul]
    exact le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (b.rows hg)) hb) hc
  have hs := sqrt_sum_le (T:=I) (x:=fun _ => B)
    (y:=fun i => freq V Y i.1.2) (fun _ => hb) (fun _ => freq_nonneg ..)
    ht ((freq_sum_le I (b.injections hg).2).trans (Nat.cast_le.mpr (card_le_card hv)))
  rw [Real.sqrt_mul (sq_nonneg δ),Real.sqrt_sq hd,mul_assoc,Real.mul_self_sqrt (Nat.cast_nonneg _)] at hs
  exact le_trans (sum_le_sum fun _ _ => Real.sqrt_le_sqrt (d.small hb Y _)) hs

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Route.absolute (r : Regular P C H) (hG : ∀ g ∈ G, Middle P H g)
    (hu : U ⊆ P) (hv : V ⊆ P) (b : Route G U V X Y k) (d : capAt U V X k B)
    (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    ∑ g ∈ G, pop (U ×ˢ V) g ^2 ≤ 128*δ*scale P C := by
  let f := joint X Y k
  have hi (g) (_ : g ∈ G) : used U V f g ⊆ (U ×ˢ V).image f :=
    image_mono _ (filter_subset ..)
  have he (g) : pop (part (U ×ˢ V) f (used U V f g)) g = pop (U ×ˢ V) g := by
    unfold pop
    congr 2
    ext p
    simp only [mem_matchesOf, part, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,mem_image_of_mem f (mem_matchesOf.mpr h)⟩,h.2⟩⟩
  simp_rw [← he]
  rw [show 128*δ = 64*(2*δ) by ring]
  apply part_cost r.sparse r.pos r.nonempty r.size hG (product_subset_product hu hv)
    _ _ hi _ (by positivity) hd'
  intro g hg
  exact weights_add r (b.light hg hv d hd hb hc)
    ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (b.rows hg)) (by norm_num : (0:ℝ) ≤ 2)).trans hl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem Route.endpoint {f : Comparison → Segment}
    (r : Regular P C H) (a : Good P H A)
    (hu : U ⊆ P) (hv : V ⊆ P) (hf : ∀ z ∈ A, f z ∈ U ×ˢ V)
    (b : Route (A.image ofPair) U V X Y k) (d : capAt U V X k B)
    (hb : 0 ≤ B) (hc : ((U.image X).card:ℝ)*B ≤ δ^2*P.card)
    (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1)
    (hl : 2*((U.image X).card:ℝ) ≤ δ*H) :
    EndCost P C A f δ :=
  ⟨_,hf, b.absolute r a.mid_image hu hv d hb hc hd hd' hl⟩

end Erdos89.Local

end

noncomputable section
open Finset Real
open scoped Classical ComplexConjugate Pointwise

namespace Erdos89.Local
open Motion

variable {P U V : Finset ℂ} {Z C H T B R s δ : ℝ} {n : ℕ} {p : Segment} {z : Comparison}
    {D E : Finset Segment} {A : Finset Comparison} {G : Finset Motion} {g : Motion}
    {ι κ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq α]

variable [AddCommGroup ι] {X Y : ℂ → ι} {φ : Motion → ι ≃+ ι}
    [AddCommGroup κ] [AddCommGroup α] {pr : ι →+ κ} {q : ι →+ α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def transports (G : Finset Motion) (U V : Finset ℂ) (X Y : ℂ → ι) (φ : Motion → ι ≃+ ι) :=
  ∀ g ∈ G, ∀ x ∈ U, g.act x ∈ V → ∀ y ∈ U, g.act y ∈ V →
    Y (g.act x) - Y (g.act y) = φ g (X x-X y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def keeps (s : ι ≃+ ι) (pr : ι →+ κ) :=
  ∀ x, pr (s x) = 0 ↔ pr x = 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def agrees (pr : ι →+ κ) (q : ι →+ α) (s t : ι ≃+ ι) :=
  ∀ x, pr x = 0 → q (s x) = q (t x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
def digit (X Y : ℂ → ι) (q : ι →+ α) (s : ι ≃+ ι) (p : Segment) :=
  q (Y p.2) - q (s (X p.1))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem transports.route (h : transports G U V X Y φ) (s : ι ≃+ ι)
    (hk : ∀ g ∈ G, keeps (φ g) pr) (hd : ∀ g ∈ G, agrees pr q (φ g) s) :
    Route G U V (pr ∘ X) (pr ∘ Y) (digit X Y q s) := by
  constructor
  · intro g hg x hx hx' y hy hy'
    simp only [Function.comp_apply]
    rw [← sub_eq_zero (a:=pr (Y _)),← map_sub, h _ hg _ hx hx' _ hy hy',hk _ hg,map_sub,sub_eq_zero]
  · intro g hg x hx hx' y hy hy' he
    have ht := hd _ hg (X x-X y) (by rw [map_sub,sub_eq_zero]; exact he)
    rw [← h _ hg _ hx hx' _ hy hy',map_sub,map_sub s,map_sub] at ht
    unfold digit
    dsimp only
    linear_combination (norm:=abel) ht

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem capAt.digit_cap {s : ι ≃+ ι} (hs : keeps s q)
    (hd : ∀ x ∈ U, freq U (q ∘ X) (q (X x)) ≤ B) :
    capAt U V (pr ∘ X) (digit X Y q s) B := by
  apply capAt.of_child (child:=q ∘ X) hd
  intro x hx z hz y hy _ he
  unfold digit at he
  dsimp only at he ⊢
  rw [sub_right_inj,← sub_eq_zero,← map_sub,← map_sub,hs] at he
  exact sub_eq_zero.mp ((map_sub q _ _).symm.trans he)

structure TestWindow (P U : Finset ℂ) (H δ : ℝ) (X : ℂ → ι) (pr : ι →+ κ)
    (q : ι →+ α) : Prop where
  small : 2*((U.image (pr ∘ X)).card:ℝ) ≤ δ*H
  thin : ∀ x ∈ U, ((U.image (pr ∘ X)).card:ℝ)*freq U (q ∘ X) (q (X x)) ≤ δ^2*P.card

set_option maxRecDepth 8192 in
set_option maxHeartbeats 450000 in
theorem TestWindow.cost {f : Comparison → Segment}
    (r : Regular P C H) (a : Good P H A)
    (hu : U ⊆ P) (hv : V ⊆ P) (hf : ∀ z ∈ A, f z ∈ U ×ˢ V)
    (h : transports (A.image ofPair) U V X Y φ)
    {s : ι ≃+ ι} (hs : keeps s q)
    (hk : ∀ g ∈ A.image ofPair, keeps (φ g) pr)
    (ha : ∀ g ∈ A.image ofPair, agrees pr q (φ g) s)
    (w : TestWindow P U H δ X pr q) (hd : 0 ≤ δ) (hd' : 2*δ ≤ 1) :
    EndCost P C A f δ := by
  rcases U.eq_empty_or_nonempty with hu'|hu'
  · have he : A = ∅ := eq_empty_of_forall_notMem fun z hz => by
      have hh := hf z hz
      simp [hu'] at hh
    refine ⟨∅,by simp [he],?_⟩
    have := scale_nn P r.pos
    simp only [he,image_empty,sum_empty]; positivity
  obtain ⟨x,hx,he⟩ := U.exists_max_image (fun x => freq U (q ∘ X) (q (X x))) hu'
  exact (h.route s hk ha).endpoint r a hu hv hf (capAt.digit_cap hs he)
    (freq_nonneg ..) (w.thin _ hx) hd hd' w.small

end Erdos89.Local

end
end
