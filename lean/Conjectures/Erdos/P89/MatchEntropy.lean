import Mathlib
import Conjectures.Erdos.P89.SampleEntropy

/- SPDX-License-Identifier: Apache-2.0
Adapted for 4.36.0 from Liam Price, Erdős problem 89
https://github.com/Leeham06972452/erdos-89/tree/f5db245c234921822d8802248827f43d5d5d87d5
Changes include regrouping, expanding tactics and updating proofs.
-/

/- MatchEntropy -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion

variable {P : Finset ℂ} {A : Finset Motion} {F : Finset Segment} {H C b v : ℝ}
    {N : ℕ} {g : Motion} {u : Segment → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.indicator (h : SparseCount C) (hc : 0 ≤ C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ g ∈ A, Middle P H g)
    (hf : F ⊆ P ×ˢ P) :
    (∑ g ∈ A, pop F g ^ 2) ≤ 64*C*L P.card * ((√F.card)^3 + P.card^3/H) := by
  have hs := h.selected hc hh ha (I:={()}) (fun _ => F)
    (fun _ _ => hf) (fun _ => ()) (by simp)
  rw [sum_singleton] at hs
  apply hs.trans
  have hH : 0 < H := by linarith
  have hL := log_scale (show (1:ℝ) ≤ P.card by exact_mod_cast hn)
  have hL' : 0 ≤ L P.card := by linarith
  have hp := Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hf)
  rw [card_product,Nat.cast_mul] at hp
  have hu := mul_le_mul_of_nonneg_left hp
    (by positivity : 0 ≤ 32*C*L P.card*(P.card/H))
  have hv := mul_le_mul_of_nonneg_right hL (by positivity : 0 ≤ 8*C*P.card^3/H)
  rw [pow_succ (√(F.card:ℝ)) 2,Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv] at hu hv ⊢
  linarith only [hu,hv,show 0 ≤ C*L P.card*P.card^3*H⁻¹ by positivity,
    show 0 ≤ C*L P.card*F.card*√F.card by positivity]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def fourth (P : Finset ℂ) (u : Segment → ℝ) := ∑ a ∈ P ×ˢ P, (u a)^4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def above (P : Finset ℂ) (u : Segment → ℝ) (v : ℝ) :=
  (P ×ˢ P).filter fun a => v ≤ u a

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem fourth_nonneg (P : Finset ℂ) (u : Segment → ℝ) : 0 ≤ fourth P u :=
  sum_nonneg fun _ _ => by positivity

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem part_fourth (hf : F ⊆ P ×ˢ P) (hv : 0 ≤ v) (hu : ∀ a ∈ F, v ≤ u a) :
    v^6 * (√F.card)^3 ≤ (√(fourth P u))^3 := by
  have hl : v^2*√F.card ≤ √(fourth P u) := by
    apply le_sqrt_of_sq_le
    rw [mul_pow,sq_sqrt (by positivity),mul_comm,← nsmul_eq_mul,← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (f:=fun a => (u a)^4) hf
      (fun _ _ _ => by positivity))
    apply sum_le_sum
    intro a ha
    rw [← pow_mul]
    exact pow_le_pow_left₀ hv (hu a ha) 4
  simpa only [mul_pow,← pow_mul] using pow_le_pow_left₀ (by positivity) hl 3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem floor_fourth (hb : 0 < b) (hu : ∀ a ∈ P ×ˢ P, b ≤ u a)
    (hh : exp (6*(N:ℝ)) ≤ H) (hv : v ≤ b*exp N) (hp : 0 ≤ v) :
    v^6 * (P.card^3/H) ≤ (√(fourth P u))^3 := by
  have hH := (exp_pos ..).trans_le hh
  apply le_trans _ (part_fourth Subset.rfl hb.le hu)
  rw [card_product,Nat.cast_mul,← sq,sqrt_sq (by positivity)]
  calc
    _ ≤ (b * exp N)^6 * (P.card^3/H) := by gcongr
    _ = b^6 * P.card^3 * (exp (6*(N:ℝ))/H) := by
      rw [mul_pow,← exp_nat_mul]; push_cast; ring
    _ ≤ b^6 * (P.card:ℝ)^3 * 1 := by
      exact mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hh hH.le) (by positivity)
    _ = _ := mul_one _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.layer (h : SparseCount C) (hc : 0 ≤ C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ g ∈ A, Middle P H g)
    (hb : 0 < b) (hu : ∀ a ∈ P ×ˢ P, b ≤ u a)
    (he : exp (6*(N:ℝ)) ≤ H) (hv : v ≤ b*exp N) (hp : 0 ≤ v) :
    (∑ g ∈ A, ((3*v)^3 * pop (above P u v) g)^2) ≤
      10^5*C*L P.card*(√(fourth P u))^3 := by
  have hs : above P u v ⊆ P ×ˢ P := filter_subset ..
  have hl := log_scale_nonneg P.card
  have hu' := part_fourth hs hp (u:=u) (fun _ ha => (mem_filter.mp ha).2)
  have hv' := floor_fourth hb hu he hv hp
  simp_rw [mul_pow ((3*v)^3)]
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left (h.indicator hc hh hn ha hs) (sq_nonneg _)).trans
  linarith only [mul_le_mul_of_nonneg_left hu' (show 0 ≤ C*L P.card by positivity),
    mul_le_mul_of_nonneg_left hv' (show 0 ≤ C*L P.card by positivity),
    show 0 ≤ C*L P.card*(√(fourth P u))^3 by positivity]

end Erdos89.Motion

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion

variable {P : Finset ℂ} {A : Finset Motion} {F : Finset Segment} {H C b v : ℝ}
    {N : ℕ} {g : Motion} {u : Segment → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem exists_level (hb : 0 < b) (hl : b ≤ v) (hu : v ≤ b*exp N) :
    ∃ i ∈ range (N+1), b*exp (i:ℝ) ≤ v ∧ v ≤ 3*(b*exp (i:ℝ)) := by
  induction N with
  | zero =>
    simp only [Nat.cast_zero,exp_zero,mul_one] at hu
    exact ⟨0,by simp,by simpa,by simp; linarith⟩
  | succ N ih =>
    by_cases he : v ≤ b*exp N
    · obtain ⟨i,hi,h⟩ := ih he
      exact ⟨i,range_mono (by omega : N+1 ≤ N+1+1) hi,h⟩
    refine ⟨N,mem_range.mpr (by omega),le_of_not_ge he,hu.trans ?_⟩
    rw [Nat.cast_succ,exp_add,← mul_assoc,mul_comm (3:ℝ)]
    gcongr
    linarith [Real.exp_one_lt_d9]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def cubic (P : Finset ℂ) (u : Segment → ℝ) (g : Motion) :=
  ∑ a ∈ matchesOf (P ×ˢ P) g, (u a)^3

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cubic_bound (hb : 0 < b) (hu : ∀ a ∈ P ×ˢ P, b ≤ u a ∧ u a ≤ b*exp N)
    (g : Motion) :
    cubic P u g ≤ ∑ i ∈ range (N+1),
      (3*(b*exp (i:ℝ)))^3 * pop (above P u (b*exp i)) g := by
  let F := matchesOf (P ×ˢ P) g
  let V := fun i : ℕ => b*exp (i:ℝ)
  let d := fun (i : ℕ) (a : Segment) => if V i ≤ u a then (3*V i)^3 else 0
  calc
    cubic P u g ≤ ∑ a ∈ F, ∑ i ∈ range (N+1), d i a := by
      apply sum_le_sum
      intro a ha
      obtain ⟨hl,hr⟩ := hu a (mem_matchesOf.mp ha).1
      obtain ⟨i,hi,hv,hv'⟩ := exists_level hb hl hr
      apply le_trans _ (single_le_sum (f:=fun j => d j a) ?_ hi)
      · rw [show d i a = (3*V i)^3 from if_pos hv]
        exact pow_le_pow_left₀ (hb.le.trans hl) hv' 3
      intro j _
      unfold d V
      split <;> positivity
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      unfold d
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      have he : F.filter (fun a => V i ≤ u a) = matchesOf (above P u (V i)) g := by
        ext a
        simp only [F,above,matchesOf,mem_filter]
        tauto
      rw [he]
      rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def fee (n N : ℕ) (C : ℝ) := ((N:ℝ)+1)^2 * 10^5*C*L n

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.weighted (h : SparseCount C) (hc : 0 ≤ C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ g ∈ A, Middle P H g)
    (hb : 0 < b) (hu : ∀ a ∈ P ×ˢ P, b ≤ u a ∧ u a ≤ b*exp N)
    (he : exp (6*(N:ℝ)) ≤ H) :
    (∑ g ∈ A, cubic P u g ^ 2) ≤ fee P.card N C * (√(fourth P u))^3 := by
  let d := fun (g : Motion) (i : ℕ) =>
    (3*(b*exp (i:ℝ)))^3 * pop (above P u (b*exp i)) g
  have ht (g : Motion) : 0 ≤ cubic P u g := by
    apply sum_nonneg
    exact fun a ha => pow_nonneg (hb.le.trans (hu a (mem_matchesOf.mp ha).1).1) _
  calc
    _ ≤ ∑ g ∈ A, (((range (N+1)).card:ℝ) * ∑ i ∈ range (N+1), d g i ^ 2) :=
      sum_le_sum fun g _ =>
        (pow_le_pow_left₀ (ht g) (cubic_bound hb hu g) 2).trans sq_sum_le_card_mul_sum_sq
    _ = ((N:ℝ)+1) * ∑ i ∈ range (N+1), ∑ g ∈ A, d g i ^ 2 := by
      rw [← mul_sum,card_range,Nat.cast_add,Nat.cast_one,sum_comm]
    _ ≤ ((N:ℝ)+1) * ∑ _i ∈ range (N+1),
        10^5*C*L P.card*(√(fourth P u))^3 := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply sum_le_sum
      intro i hi
      exact h.layer hc hh hn ha hb (fun _ ha => (hu _ ha).1) he
        (mul_le_mul_of_nonneg_left (exp_monotone
          (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hi)))) hb.le) (by positivity)
    _ = _ := by
      rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,fee]
      ring

end Erdos89.Motion

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem code {B : ℝ} {F : α → ℝ} (hB : 0 < B)
    (hf : ∀ i ∈ p.values X, 0 < F i) (hb : ∑ i ∈ p.values X, F i ≤ B) :
    p.ent X + p.avg (fun x => log (F (X x))) ≤ log B := by
  have h := p.coding hB hf hb
  rw [avg_neg] at h
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem subcode {F : α → β → ℝ} {K : β → ℝ}
    (hf : ∀ x ∈ p.space, 0 < F (X x) (Y x))
    (hb : ∀ j ∈ p.values Y, ∑ i ∈ p.after X Y j, F i j ≤ K j) :
    p.cond X Y + p.avg (fun x => log (F (X x) (Y x))) ≤
      p.avg (fun x => log (K (Y x))) := by
  have hk (j) (hj : j ∈ p.values Y) : 0 < K j := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hj
    have hv (i) (hi : i ∈ p.after X Y (Y x)) : 0 < F i (Y x) := by
      obtain ⟨y,hy,he,rfl⟩ := p.mem_after.mp hi
      rw [← he]
      exact hf y hy
    exact (sum_pos hv ⟨X x,p.mem_after.mpr ⟨_,hx,rfl,rfl⟩⟩).trans_le (hb _ hj)
  have h := p.cond_coding (X:=X) (Y:=Y) (F:=fun i j => F i j / K j) zero_lt_one
    (fun x hx => div_pos (hf _ hx) (hk _ (p.val_mem _ hx)))
    (fun j hj => by rw [← sum_div]; exact (div_le_one (hk _ hj)).mpr (hb _ hj))
  have he : p.avg (fun x => -log (F (X x) (Y x) / K (Y x))) =
      p.avg (fun x => log (K (Y x))) - p.avg (fun x => log (F (X x) (Y x))) := by
    rw [← avg_sub]
    apply p.avg_congr
    intro x hx
    rw [log_div (hf _ hx).ne' (hk _ (p.val_mem _ hx)).ne']
    abel
  rw [log_one,zero_add,he] at h
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_sum {F : β → ℝ}
    (hf : ∀ j ∈ p.values Y, ((p.after X Y j).card:ℝ) ≤ F j) :
    p.cond X Y ≤ p.avg (fun x => log (F (Y x))) := by
  simpa only [log_one,avg_const,add_zero] using
    p.subcode (X:=X) (Y:=Y) (F:=fun _ _ => 1) (K:=F) (by simp)
      (by intro j hj; simpa using hf _ hj)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_inter (X : Ω → α) (Y : Ω → β) (Z : Ω → γ) :
    p.cond X (joint Y Z) + p.cond Z Y = p.cond X Y + p.cond Z (joint X Y) := by
  have h := p.ent_congr (X:=joint X (joint Y Z)) (Y:=joint Z (joint X Y))
    (by simp only [joint,Prod.mk.injEq]; tauto)
  unfold cond
  rw [p.ent_swap Y Z] at *
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem moment_code {F : α → β → γ → ℝ} {M : β → γ → ℝ}
    {K : γ → ℝ}
    (hp : ∀ x ∈ p.space, 0 < F (X x) (Y x) (Z x))
    (hf : ∀ j ∈ p.values (joint Y Z), ∑ i ∈ p.after X (joint Y Z) j, F i j.1 j.2 ≤ M j.1 j.2)
    (hm : ∀ x ∈ p.space, 0 < M (Y x) (Z x))
    (hs : ∀ k ∈ p.values Z, ∑ j ∈ p.after Y Z k, (M j k)^2 ≤ K k) :
    2*p.cond X (joint Y Z) + p.cond Y Z +
      2*p.avg (fun x => log (F (X x) (Y x) (Z x))) ≤ p.avg (fun x => log (K (Z x))) := by
  have h₁ := p.subcode (X:=X) (Y:=joint Y Z)
    (F:=fun i j => F i j.1 j.2) (K:=fun j => M j.1 j.2) hp hf
  have h₂ := p.subcode (X:=Y) (Y:=Z) (F:=fun j k => (M j k)^2)
    (fun x hx => pow_pos (hm _ hx) _) hs
  simp only [log_pow,Nat.cast_ofNat,avg_mul] at h₂
  simp only [joint] at h₁ ⊢
  linarith

end Law
end Erdos89

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion
open Law

variable {Ω ι : Type*} {P : Finset ℂ} {H C b B : ℝ} {N : ℕ}
    {p : Law Ω} {G : Ω → Motion} {X : Ω → Segment} {I : Ω → ι}
    {u : ι → Segment → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem test_positive (hn : 0 < P.card) (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (i) (hi : i ∈ p.values I) : 0 < fourth P (u i) := by
  have h := card_pos.mp hn
  exact sum_pos (fun _ ha => pow_pos (hb.trans_le (hu i hi _ ha).1) _)
    (h.product h)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem submatch_cube (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hx : ∀ x ∈ p.space, X x ∈ matchesOf (P ×ˢ P) (G x))
    (j) (hj : j ∈ p.values (joint G I)) :
    ∑ a ∈ p.after X (joint G I) j, (u j.2 a)^3 ≤ cubic P (u j.2) j.1 := by
  have hi : j.2 ∈ p.values I := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hj
    exact p.val_mem _ hx
  apply sum_le_sum_of_subset_of_nonneg _ (fun a ha _ =>
    pow_nonneg (hb.le.trans (hu _ hi _ (mem_matchesOf.mp ha).1).1) _)
  intro a ha
  obtain ⟨x,hx',rfl,rfl⟩ := p.mem_after.mp ha
  exact hx x hx'

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.test_match (h : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ x ∈ p.space, Middle P H (G x))
    (he : exp (6*(N:ℝ)) ≤ H) (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hx : ∀ x ∈ p.space, X x ∈ matchesOf (P ×ˢ P) (G x)) :
    2*p.cond X (joint G I) + p.cond G I +
      2*p.avg (fun x => log ((u (I x) (X x))^3)) ≤
      log (fee P.card N C) + (3/2)*p.avg (fun x => log (fourth P (u (I x)))) := by
  let K := fun i => fee P.card N C * (√(fourth P (u i)))^3
  have hl : 0 < L P.card := by
    linarith [log_scale (show (1:ℝ) ≤ P.card by exact_mod_cast hn)]
  have hv : 0 < fee P.card N C := by unfold fee; positivity
  have hp (x) (hx' : x ∈ p.space) : 0 < u (I x) (X x) :=
    hb.trans_le (hu _ (p.val_mem _ hx') _ (mem_matchesOf.mp (hx _ hx')).1).1
  have hm (x) (hx' : x ∈ p.space) : 0 < cubic P (u (I x)) (G x) :=
    sum_pos (fun _ h => pow_pos
      (hb.trans_le (hu _ (p.val_mem _ hx') _ (mem_matchesOf.mp h).1).1) _) ⟨_,hx _ hx'⟩
  have hf (i) (hi : i ∈ p.values I) :
      ∑ g ∈ p.after G I i, (cubic P (u i) g)^2 ≤ K i := by
    apply h.weighted hc.le hh hn _ hb (hu i hi) he
    intro g hg
    obtain ⟨x,hx',-,rfl⟩ := p.mem_after.mp hg
    exact ha x hx'
  apply le_trans (p.moment_code (X:=X) (Y:=G) (Z:=I) (F:=fun a _ i => (u i a)^3)
    (M:=fun g i => cubic P (u i) g) (K:=K) (fun x hx' => pow_pos (hp _ hx') _)
      (submatch_cube hb hu hx) hm hf)
  rw [← p.avg_mul,← p.avg_const (log (fee P.card N C)),← p.avg_add]
  apply p.avg_mono
  intro x hx'
  have hw := test_positive hn hb hu _ (p.val_mem _ hx')
  unfold K
  rw [log_mul hv.ne' (by positivity),log_pow,log_sqrt hw.le]
  push_cast
  linarith

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.test (h : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (ha : ∀ x ∈ p.space, Middle P H (G x))
    (he : exp (6*(N:ℝ)) ≤ H) (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hx : ∀ x ∈ p.space, X x ∈ matchesOf (P ×ˢ P) (G x))
    (hB : 0 < B) (hs : ∑ i ∈ p.values I, fourth P (u i) ≤ B) :
    p.ent G + 2*p.cond X G + p.ent I/2 +
      2*(p.cond I (joint X G) + p.avg (fun x => log ((u (I x) (X x))^3))) ≤
        p.cond I G + log (fee P.card N C) + (3/2)*log B := by
  have h₁ := h.test_match hc hh hn ha he hb hu hx
  have h₂ := p.code hB (test_positive hn hb hu) hs
  have h₃ := p.cond_inter X G I
  linarith only [h₁,h₂,h₃,p.chain G I,p.chain I G,p.ent_swap G I]

end Erdos89.Motion

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion
open Law

variable {Ω ι : Type*} {P : Finset ℂ} {H C b B : ℝ} {N : ℕ}
    {p : Law Ω} {G : Ω → Motion} {X : Ω → Segment} {I : Ω → ι}
    {u : ι → Segment → ℝ}

variable {Z : Ω → Comparison}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.enlarge (h : SparseCount C) {C' : ℝ} (hc : C ≤ C') :
    SparseCount C' := by
  intro p e he g t n ht htn hn h' hg hf
  apply (h p e he g t n ht htn hn h' hg hf).trans
  have : 0 ≤ n := by linarith
  gcongr

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem match_bound (hz : ∀ x ∈ p.space, Z x ∈ all P) :
    p.ent Z ≤ p.ent (ofPair ∘ Z) + p.cond (left ∘ Z) (ofPair ∘ Z) +
      p.avg (fun x => log (Motion.mass P (ofPair (Z x)))) := by
  let F := joint (left ∘ Z) (ofPair ∘ Z)
  have he : p.ent Z ≤ p.ent (joint (right ∘ Z) F) := by
    apply p.ent_mono
    intro x _ y _ h
    simp only [F,joint,Function.comp_apply,Prod.mk.injEq,left,right] at h
    exact Prod.ext (Prod.ext h.2.1.1 h.1.1) (Prod.ext h.2.1.2 h.1.2)
  have hk := p.cond_sum (X:=right ∘ Z) (Y:=F) (F:=fun j => Motion.mass P j.2)
  apply he.trans
  rw [p.chain,show p.ent F = _ from p.chain (left ∘ Z) (ofPair ∘ Z)]
  apply add_le_add le_rfl
  apply hk
  intro j _
  rw [← pop_full]
  apply Nat.cast_le.mpr
  apply card_le_card
  intro a ha
  obtain ⟨x,hx,rfl,rfl⟩ := p.mem_after.mp ha
  exact right_mem (hz x hx)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.match_entropy (h : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (hz : ∀ x ∈ p.space, Z x ∈ all P)
    (ha : ∀ x ∈ p.space, Middle P H (ofPair (Z x))) :
    2*p.ent Z - log (16*C*P.card^3*L P.card) ≤
      p.ent (ofPair ∘ Z) + 2*p.cond (left ∘ Z) (ofPair ∘ Z) := by
  let G := ofPair ∘ Z
  have hm (g) (hg : g ∈ p.values G) : Middle P H g := by
    obtain ⟨x,hx,rfl⟩ := p.mem_values.mp hg
    exact ha x hx
  have hv (g) (hg : g ∈ p.values G) : 2 ≤ Motion.mass P g :=
    hh.trans (((middle_num hh (hm g hg)).1).trans (hm g hg).2.1)
  have hl : 0 < L P.card := by
    linarith [log_scale (show (1:ℝ) ≤ P.card by exact_mod_cast hn)]
  have he := h.second hc.le (fun _ hg => (hm _ hg).unit) hv
  have hd := p.code (X:=G) (F:=fun g => Motion.mass P g ^ 2) (by positivity)
    (fun g hg => pow_pos (by linarith [hv _ hg]) _) he
  simp only [log_pow,Nat.cast_ofNat,avg_mul,G,Function.comp_apply] at hd
  linarith only [hd,match_bound hz]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.channel (h : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (hz : ∀ x ∈ p.space, Z x ∈ all P)
    (ha : ∀ x ∈ p.space, Middle P H (ofPair (Z x)))
    (he : exp (6*(N:ℝ)) ≤ H) (hb : 0 < b)
    (hu : ∀ i ∈ p.values I, ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hB : 0 < B) (hs : ∑ i ∈ p.values I, fourth P (u i) ≤ B) :
    2*p.ent Z + p.ent I/2 +
      2*(p.cond I Z + p.avg (fun x => log ((u (I x) (left (Z x)))^3))) ≤
        p.cond I (ofPair ∘ Z) + log (fee P.card N C) +
          log (16*C*P.card^3*L P.card) + (3/2)*log B := by
  have ht := h.test (G:=ofPair ∘ Z) (X:=left ∘ Z) hc hh hn ha he hb hu
    (fun x hx => left_mem (hz x hx)) hB hs
  have hd := p.cond_mono (Y:=Z) (Z:=joint (left ∘ Z) (ofPair ∘ Z)) I
    (fun _ _ _ _ e => by simp only [joint,Function.comp_apply,e])
  simp only [Function.comp_apply] at ht
  linarith only [ht,hd,h.match_entropy hc hh hn hz ha]

end Erdos89.Motion

end
end


/- ChannelEstimate -/
section
noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def branches (r : Ω → Law α) (x : Ω) := (r x).space.image (Prod.mk x)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mem_branches {r : Ω → Law α} {z : Ω × α} :
    z ∈ branches r x ↔ z.1 = x ∧ z.2 ∈ (r x).space := by
  obtain ⟨y,a⟩ := z
  simp [branches,eq_comm,and_comm]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem branches_sum (r : Ω → Law α) (f : Ω × α → ℝ) :
    ∑ z ∈ p.space.biUnion (branches r), f z =
      ∑ x ∈ p.space, ∑ a ∈ (r x).space, f (x,a) := by
  have hd : (p.space : Set Ω).PairwiseDisjoint (branches r) := by
    intro x _ y _ h
    apply disjoint_left.mpr
    exact fun z hx hy => h ((mem_branches.mp hx).1.symm.trans (mem_branches.mp hy).1)
  rw [sum_biUnion hd]
  apply sum_congr rfl
  intro x _
  exact sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def extend (r : Ω → Law α) : Law (Ω × α) where
  space := p.space.biUnion (branches r)
  wt z := p.wt z.1 * (r z.1).wt z.2
  pos z h := by
    obtain ⟨x,hx,hz⟩ := mem_biUnion.mp h
    obtain ⟨rfl,h⟩ := mem_branches.mp hz
    exact mul_pos (p.pos _ hx) ((r _).pos _ h)
  total := by
    rw [branches_sum]
    simp only [← mul_sum,total,mul_one]

variable {r₀ : Ω → Law α} {z : Ω × α}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mem_extend : z ∈ (p.extend r₀).space ↔
    z.1 ∈ p.space ∧ z.2 ∈ (r₀ z.1).space := by
  simp only [extend,mem_biUnion,mem_branches]
  aesop

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_extend (r : Ω → Law α) (f : Ω × α → ℝ) :
    (p.extend r).avg f = p.avg (fun x => (r x).avg (fun y => f (x,y))) := by
  simp only [avg,extend,branches_sum,mul_sum,mul_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_fst (r : Ω → Law α) (f : Ω → ℝ) :
    (p.extend r).avg (fun z => f z.1) = p.avg f := by
  simp only [avg_extend,avg_const]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem mass_indicator (X : Ω → α) (i : α) :
    p.mass X i = p.avg (fun x => if X x = i then 1 else 0) := by
  simp only [mass,fiber,sum_filter,avg,mul_ite,mul_one,mul_zero]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mass_fst (r : Ω → Law β) (X : Ω → α) (i : α) :
    (p.extend r).mass (fun z => X z.1) i = p.mass X i := by
  rw [mass_indicator, mass_indicator]
  exact p.avg_fst r (fun x => if X x = i then 1 else 0)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem ent_fst (r : Ω → Law β) (X : Ω → α) :
    (p.extend r).ent (fun z => X z.1) = p.ent X := by
  simp only [ent,p.mass_fst,p.avg_extend,avg_const]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem cond_fst (r : Ω → Law γ) (X : Ω → α) (Y : Ω → β) :
    (p.extend r).cond (fun z => X z.1) (fun z => Y z.1) = p.cond X Y := by
  exact congrArg₂ (· - ·) (p.ent_fst r (joint X Y)) (p.ent_fst r Y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_id : p.ent id = p.avg (fun x => -log (p.wt x)) := by
  apply p.avg_congr
  intro x hx
  have he : p.fiber id x = {x} := by
    ext a
    simp only [mem_fiber,id_eq,mem_singleton]
    exact and_iff_right_of_imp (by rintro rfl; exact hx)
  simp only [mass,id_eq,he,sum_singleton]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_extend (r : Ω → Law α) :
    (p.extend r).ent id = p.ent id + p.avg (fun x => (r x).ent id) := by
  simp only [ent_id]
  rw [← p.avg_fst r (fun x => -log (p.wt x)),← p.avg_extend r (fun z => -log ((r z.1).wt z.2)),
    ← avg_add]
  apply avg_congr
  intro z hz
  obtain ⟨hx,ha⟩ := p.mem_extend.mp hz
  change -log (p.wt z.1*(r z.1).wt z.2) = _
  rw [log_mul (p.pos _ hx).ne' ((r z.1).pos _ ha).ne']
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem kernel_entropy (r : Ω → Law α) :
    (p.extend r).cond Prod.snd Prod.fst = p.avg (fun x => (r x).ent id) := by
  have he : (p.extend r).ent Prod.fst = p.ent id := p.ent_fst r id
  rw [cond,ent_swap,he]
  change (p.extend r).ent id - _ = _
  rw [ent_extend,add_sub_cancel_left]

end Law
end Erdos89

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89

variable {Ω α β γ δ : Type*}

namespace Law

variable (p : Law Ω) {X : Ω → α} {Y : Ω → β} {Z : Ω → γ} {W : Ω → δ}
    {x : Ω} {i : α} {r : ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem entropy_of_injective {X : Ω → α} (h : Function.Injective X) :
    p.ent X = p.ent id := p.ent_congr (by simp [h.eq_iff])

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_congr {X' : Ω → γ}
    (h : ∀ x ∈ p.space, ∀ y ∈ p.space, Y x = Y y → (X x = X y ↔ X' x = X' y)) :
    p.cond X Y = p.cond X' Y := by
  apply congrArg (· - p.ent Y)
  apply p.ent_congr
  intro x hx y hy
  simp only [joint,Prod.mk.injEq]
  exact ⟨fun ⟨hx',he⟩ => ⟨(h _ hx _ hy he).mp hx',he⟩,
    fun ⟨hx',he⟩ => ⟨(h _ hx _ hy he).mpr hx',he⟩⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem det_cond {X' : Ω → γ}
    (h : ∀ x ∈ p.space, ∀ y ∈ p.space, Y x = Y y → X x = X y → X' x = X' y) :
    p.cond X' Y ≤ p.cond X Y := by
  refine sub_le_sub ?_ le_rfl
  exact p.ent_mono fun x hx y hy e =>
    Prod.ext (h _ hx _ hy (Prod.mk.inj e).2 (Prod.mk.inj e).1) (Prod.mk.inj e).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem cond_kernel {r : Ω → Law α} (F : β → Law α) (Y : Ω → β)
    (hr : ∀ x ∈ p.space, r x = F (Y x)) :
    (p.extend r).cond Prod.snd (fun z => Y z.1) = p.avg (fun x => (r x).ent id) := by
  have hb := (p.extend r).cond_mono (Y:=Prod.fst) (Z:=fun z => Y z.1) Prod.snd
    (fun _ _ _ _ e => congrArg Y e)
  rw [p.kernel_entropy] at hb
  refine le_antisymm ?_ hb
  have hh := (p.extend r).cond_coding (X:=Prod.snd) (Y:=fun z => Y z.1)
    (F:=fun a j => (F j).wt a) zero_lt_one
  rw [log_one] at hh
  refine (hh ?_ ?_).trans ?_
  · intro z hz
    obtain ⟨hx,ha⟩ := p.mem_extend.mp hz
    rw [← hr _ hx]
    exact (r z.1).pos _ ha
  · intro j _
    rw [← (F j).total]
    apply sum_le_sum_of_subset_of_nonneg _ (fun a ha _ => ((F j).pos _ ha).le)
    intro a ha
    obtain ⟨z,hz,rfl,rfl⟩ := (p.extend r).mem_after.mp ha
    obtain ⟨hx,ha⟩ := p.mem_extend.mp hz
    rw [← hr _ hx]
    exact ha
  rw [zero_add,avg_extend]
  apply le_of_eq
  apply p.avg_congr
  intro x hx
  dsimp only
  rw [← hr _ hx,ent_id]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem entropy_kernel {r : Ω → Law α} (F : β → Law α) (Y : Ω → β)
    (hr : ∀ x ∈ p.space, r x = F (Y x)) :
    (p.extend r).ent (fun z => (z.2,Y z.1)) =
      p.ent Y + p.avg (fun x => (r x).ent id) := by
  exact (chain _ Prod.snd (fun z => Y z.1)).trans
    (congrArg₂ (· + ·) (p.ent_fst r _) (p.cond_kernel F Y hr))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem shift_cond [AddCommGroup α] (r : Ω → Law α) (X : Ω → α) (Y : Ω → β)
    (F : β → Law α) (hr : ∀ x ∈ p.space, r x = F (Y x)) :
    p.cond X Y ≤ (p.extend r).cond (fun z => X z.1+z.2) (fun z => Y z.1) := by
  let q := p.extend r
  let U := fun z : Ω × α => X z.1 + z.2
  let V := fun z : Ω × α => Y z.1
  have ha : q.ent (joint Prod.snd (joint U V)) =
      q.ent (fun z => (z.2,joint X Y z.1)) := by
    apply q.ent_congr
    intro x _ y _
    simp only [joint,U,V,Prod.mk.injEq]
    by_cases h : x.2 = y.2 <;> simp [h]
  have he := p.entropy_kernel (r:=r) (fun j : α × β => F j.2) (joint X Y) hr
  have hk := p.cond_kernel F Y hr
  have hu := q.cond_mono Prod.snd (Y:=joint U V) (Z:=V)
    (fun _ _ _ _ e => congrArg Prod.snd e)
  rw [cond,ha,he,hk] at hu
  change _ ≤ q.ent (joint U V) - q.ent V
  rw [show q.ent V = p.ent Y from p.ent_fst _ _,cond]
  linarith

end Law
end Erdos89

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Law

namespace Noise

variable {Ω α β γ δ : Type*} [AddCommGroup α]
    (p : Law Ω) (F : Ω → α) (v : Law α) (Q : γ → α → Law α)
    (V : Ω → γ) (C : Ω → β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def first := p.extend (fun _ => v)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def y (z : Ω × α) := F z.1 + z.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def kernel (z : Ω × α) := Q (V z.1) (y F z)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def second := (first p v).extend (kernel F Q V)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def k (z : (Ω × α) × α) := F z.1.1 + z.2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def out (z : (Ω × α) × α) := (y F z.1,k F z)

omit [AddCommGroup α] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mem_first {z : Ω × α} :
    z ∈ (first p v).space ↔ z.1 ∈ p.space ∧ z.2 ∈ v.space := p.mem_extend

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
@[simp] theorem mem_second {z : (Ω × α) × α} :
    z ∈ (second p F v Q V).space ↔ z.1 ∈ (first p v).space ∧ z.2 ∈ (kernel F Q V z.1).space :=
  (first p v).mem_extend

omit [AddCommGroup α] in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_first (X : Ω → β) : (first p v).ent (fun z => X z.1) = p.ent X :=
  p.ent_fst _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_second (X : Ω × α → β) :
    (second p F v Q V).ent (fun z => X z.1) = (first p v).ent X :=
  (first p v).ent_fst _ _

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem avg_second (f : Ω × α → β) (g : β → ℝ) :
    (second p F v Q V).avg (fun z => g (f z.1)) = (first p v).avg (fun z => g (f z)) :=
  (first p v).avg_fst _ (fun z => g (f z))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem first_cost :
    (first p v).cond (y F) Prod.fst = v.ent id := by
  have h := p.kernel_entropy (fun _ => v)
  rw [avg_const] at h
  apply Eq.trans _ h
  apply cond_congr
  intro a _ b _ e
  simp [y,e]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_exact :
    (second p F v Q V).cond (out F) (fun z => z.1.1) =
      v.ent id + (first p v).avg (fun z => (kernel F Q V z).ent id) := by
  let r := second p F v Q V
  have h₁ : r.ent (joint (out F) (fun z => z.1.1)) = r.ent id := by
    apply r.entropy_of_injective
    rintro ⟨⟨a,b⟩,c⟩ ⟨⟨x,y'⟩,d⟩ h
    simp only [joint,out,y,k,Prod.mk.injEq] at h
    rcases h with ⟨⟨h₁,h₂⟩,rfl⟩
    rw [add_left_cancel h₁,add_left_cancel h₂]
  have h₂ : r.ent (fun z => z.1.1) = p.ent id :=
    (ent_second p F v Q V Prod.fst).trans (ent_first p v id)
  rw [cond,h₁,h₂,show r.ent id = _ from (first p v).ent_extend (kernel F Q V),
    show (first p v).ent id = _ from p.ent_extend (fun _ => v),p.avg_const]
  abel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem second_gain :
    (first p v).cond (fun z => F z.1) (joint (y F) (fun z => (C z.1,V z.1))) ≤
      (second p F v Q V).cond (k F) (fun z => y F z.1) := by
  let D := joint (y F) (fun z => (C z.1,V z.1))
  apply le_trans ((first p v).shift_cond (kernel F Q V) (fun z => F z.1) D
    (fun j => Q j.2.2 j.1) (by intros; rfl))
  exact cond_mono _ _ (fun _ _ _ _ e => (Prod.mk.inj e).1)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem first_gain :
    p.cond F (joint C V) + v.ent id ≤
      (first p v).cond (y F) (fun z => C z.1) +
      (first p v).cond (fun z => F z.1) (joint (y F) (fun z => (C z.1,V z.1))) := by
  let r := first p v
  let X := fun z : Ω × α => F z.1
  let D := fun z : Ω × α => (C z.1,V z.1)
  have h₁ := r.cond_inter X D (y F)
  have he : r.cond X (joint D (y F)) = r.cond X (joint (y F) D) := by
    apply r.cond_eq <;> intro a _ b _ e <;> exact Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1
  rw [he] at h₁
  have h₂ := r.cond_mono (y F) (Y:=D) (Z:=fun z => C z.1)
    (fun _ _ _ _ e => (Prod.mk.inj e).1)
  have h₃ : v.ent id ≤ r.cond (y F) (joint X D) :=
    (first_cost p F v).symm.trans_le (r.cond_mono (y F) (Y:=Prod.fst) (Z:=joint X D)
      (fun _ _ _ _ e => congrArg (joint F (joint C V)) e))
  rw [show r.cond X D = p.cond F (joint C V) from p.cond_fst (fun _ => v) F (joint C V)] at h₁
  exact (add_le_add le_rfl h₃).trans (by rw [← h₁,add_comm]; exact add_le_add h₂ le_rfl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem ent_lower {d : ℝ}
    (hd : (first p v).cond (y F) (fun z => C z.1) ≤ p.cond F (joint C V) + d) :
    (first p v).ent (y F) + v.ent id - d ≤ (second p F v Q V).ent (out F) := by
  let r := second p F v Q V
  let Y := fun z : (Ω × α) × α => y F z.1
  have he : r.ent (out F) = (first p v).ent (y F) + r.cond (k F) Y := by
    change r.ent (joint Y (k F)) = _
    rw [r.ent_swap,r.chain,show r.ent Y = _ from ent_second p F v Q V (y F)]
  rw [he]
  linarith only [hd,first_gain p F v V C,second_gain p F v Q V C]

end Noise
end Erdos89.Law

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Law

namespace Noise

variable {Ω α β γ δ : Type*} [AddCommGroup α]
    (p : Law Ω) (F : Ω → α) (v : Law α) (Q : γ → α → Law α)
    (V : Ω → γ) (C : Ω → β)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def cost (F : Ω → α) (Q : γ → α → Law α) (V : Ω → γ) (z : (Ω × α) × α) :=
  -log ((kernel F Q V z.1).wt z.2)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem channel_cost :
    (second p F v Q V).cond (out F) (fun z => z.1.1) =
      v.ent id + (second p F v Q V).avg (cost F Q V) := by
  rw [ent_exact,second,avg_extend]
  simp only [cost,ent_id]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem dual (G : Ω → δ) (W : (Ω × α) × α → ℝ) (gain : Ω × α → ℝ)
    (R : α × α → δ → ℝ) {B : ℝ} (hB : 0 < B)
    (hR : ∀ g ∈ p.values G,
      ∑ i ∈ (second p F v Q V).after (out F) (fun z => G z.1.1) g, R i g ≤ B)
    (hw : ∀ z ∈ (second p F v Q V).space, 0 < W z)
    (hp : ∀ z ∈ (second p F v Q V).space,
      exp (gain z.1) * ((kernel F Q V z.1).wt z.2)^2 ≤
        R (out F z) (G z.1.1) * W z ^ 2) :
    (second p F v Q V).cond (out F) (fun z => G z.1.1) + (first p v).avg gain +
        2*v.ent id ≤ log B +
      2*((second p F v Q V).cond (out F) (fun z => z.1.1) +
          (second p F v Q V).avg (fun z => log (W z))) := by
  let r := second p F v Q V
  let J := fun z : (Ω × α) × α => G z.1.1
  let L := fun z => -log (R (out F z) (J z))
  have hq (z) (hz : z ∈ r.space) : 0 < (kernel F Q V z.1).wt z.2 :=
    (kernel F Q V z.1).pos _ ((mem_second p F v Q V).mp hz).2
  have ht (z) (hz : z ∈ r.space) : 0 < R (out F z) (J z) :=
    pos_of_mul_pos_left ((mul_pos (exp_pos _) (pow_pos (hq _ hz) _)).trans_le (hp _ hz))
      (sq_nonneg _)
  have hc : r.cond (out F) J ≤ log B + r.avg L := by
    apply r.cond_coding (F:=R) hB ht
    intro g hg
    apply hR
    obtain ⟨z,hz,rfl⟩ := r.mem_values.mp hg
    exact p.val_mem G ((mem_first p v).mp ((mem_second p F v Q V).mp hz).1).1
  have he : r.avg L + (first p v).avg gain ≤
      2*(r.avg (cost F Q V) + r.avg (fun z => log (W z))) := by
    rw [← (first p v).avg_fst (kernel F Q V) gain]
    change r.avg L + r.avg (fun z => gain z.1) ≤ _
    rw [← r.avg_add,← r.avg_add,← r.avg_mul]
    apply r.avg_mono
    intro z hz
    have hl := log_le_log (mul_pos (exp_pos _) (pow_pos (hq _ hz) _)) (hp _ hz)
    change _ ≤ log (R (out F z) (J z) * W z ^ 2) at hl
    rw [log_mul (exp_pos _).ne' (pow_pos (hq _ hz) _).ne',log_exp,
      log_mul (ht _ hz).ne' (pow_pos (hw _ hz) _).ne',log_pow,log_pow] at hl
    push_cast at hl
    change -log (R (out F z) (J z)) + _ ≤ 2*(-log ((kernel F Q V z.1).wt z.2) + _)
    linarith only [hl]
  rw [channel_cost]
  linarith only [hc,he]

end Noise
end Erdos89.Law

end

noncomputable section
open Finset Real
open scoped Classical

namespace Erdos89.Motion
open Law Law.Noise

variable {α β γ : Type*} [AddCommGroup α] {P : Finset ℂ} {H C b h d e : ℝ} {N : ℕ}
    {p : Law Comparison} {F : Comparison → α} {v : Law α}
    {Q : γ → α → Law α} {V : Comparison → γ} {J : Comparison → β}
    {u : α × α → Segment → ℝ} {R : α × α → Motion → ℝ} {s : Comparison × α → ℝ}

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
def loss (n N : ℕ) (C t : ℝ) :=
  log (fee n N C) + log (16*C*n^3*L n) + 3*log n - 2*t

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem SparseCount.integrated (hC : SparseCount C) (hc : 0 < C)
    (hh : 2 ≤ H) (hn : 0 < P.card) (hz : p.space ⊆ all P)
    (ha : ∀ x ∈ p.space, Middle P H (ofPair x))
    (hn' : exp (6*(N:ℝ)) ≤ H) (hb : 0 < b)
    (hd : (Noise.first p v).cond (y F) (fun z => J z.1) ≤ p.cond F (joint J V) + d)
    (hu : ∀ i ∈ (Noise.second p F v Q V).values (out F),
      ∀ a ∈ P ×ˢ P, b ≤ u i a ∧ u i a ≤ b*exp N)
    (hs : ∑ i ∈ (Noise.second p F v Q V).values (out F), fourth P (u i) ≤
      P.card^2 * exp (v.ent id+h))
    (hR : ∀ g ∈ p.values ofPair,
      ∑ i ∈ (Noise.second p F v Q V).after (out F) (fun z => ofPair z.1.1) g, R i g ≤ exp e)
    (hp : ∀ z ∈ (Noise.second p F v Q V).space,
      exp (s z.1 - v.ent id) * ((kernel F Q V z.1).wt z.2)^2 ≤
        R (out F z) (ofPair z.1.1) * ((u (out F z) (left z.1.1))^3)^2) :
    (Noise.first p v).ent (y F)/2 + (Noise.first p v).avg s ≤
      loss P.card N C (p.ent id) + e + d/2 + 3*h/2 := by
  let r := Noise.second p F v Q V
  let Z := fun z : (Comparison × α) × α => z.1.1
  have hz' (z) (hz : z ∈ r.space) : Z z ∈ p.space :=
    ((mem_first p v).mp ((mem_second p F v Q V).mp hz).1).1
  have hx (z) (h : z ∈ r.space) : Z z ∈ all P := hz (hz' z h)
  have h₁ := hC.channel (Z:=Z) hc hh hn hx (fun z h => ha _ (hz' z h))
    hn' hb hu (by positivity) hs
  have hw (z) (h : z ∈ r.space) : 0 < (u (out F z) (left z.1.1))^3 :=
    pow_pos (hb.trans_le (hu _ (r.val_mem _ h) _
      (mem_matchesOf.mp (left_mem (hx z h))).1).1) _
  have h₂ := Noise.dual p F v Q V ofPair (fun z => (u (out F z) (left z.1.1))^3)
    (fun z => s z - v.ent id) R (exp_pos e) hR hw hp
  have h₃ := Noise.ent_lower p F v Q V J hd
  have he : r.ent Z = p.ent id :=
    (ent_second p F v Q V Prod.fst).trans (ent_first p v id)
  rw [he,log_mul (by positivity) (exp_pos _).ne',log_pow,log_exp] at h₁
  rw [log_exp,avg_sub,avg_const] at h₂
  push_cast at h₁
  unfold loss
  simp only [Z,Function.comp_def] at h₁
  linarith only [h₁,h₂,h₃]

end Erdos89.Motion

end
end
