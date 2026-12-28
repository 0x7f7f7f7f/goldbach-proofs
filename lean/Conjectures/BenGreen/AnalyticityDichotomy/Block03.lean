import Conjectures.BenGreen.AnalyticityDichotomy.Block02

-- SPDX-License-Identifier: Apache-2.0
/- Ported to v4.36, reorganized, adjusted proofs and connected to
the requested formulation. Based on Ali Uyar, Sidon-analyticity dichotomy.
https://github.com/aliuyar1234/sidon-analyticity-dichotomy-lean4
705242c2093cb2e0c62b53cd6669be971d4fde33
Includes the Sidon library by Mark Lewko, Apache-2.0, with adaptations by Ali Uyar.
https://github.com/mrklwk/sidon-decomposition
da9acc7e8752b9d75def28d6ed71bece592f771b
The adapted bundle is licensed under Apache-2.0. Uyar's notice follows.

MIT License

Copyright (c) 2026 Ali Uyar

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the ’Software’), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED ’AS IS’, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

-- Sidon.Reports
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))
include h

def size (i : ℕ) (u : Trials A d M) (a : Address A) :=
  max (h.requests u a) (h.occurrences i u a)

lemma requests_pos {i : ℕ} {u : Trials A d M} {a : Address A}
    (ho : 0 < h.occurrences i u a) : 0 < h.requests u a := by
  by_contra! he
  have hz : h.occurrences i u a = 0 := by
    refine sum_eq_zero (fun b _ => ?_)
    by_contra hn
    have ha := h.times_reach (card_pos.mp (Nat.pos_of_ne_zero hn))
    exact he.not_gt (card_pos.mpr ⟨b,(Requests.mem_active _ _ _ _).mpr ha⟩)
  exact ho.ne' hz

theorem size_le (i : ℕ) (u : Trials A d M) (a : Address A) (hn : 0 < A.card) :
    h.size i u a ≤ M * A.card := by
  apply max_le
  · apply le_trans _ (Nat.le_mul_of_pos_right M hn)
    simpa [requests] using card_le_univ (Requests.active h.readAt u a)
  · unfold occurrences
    have ht (b : Fin M) : (h.times i a.2.val a.1.val (u b)).card ≤ A.card :=
      (card_le_card (filter_subset _ _)).trans (card_range _).le
    simpa using sum_le_sum (s := univ) (fun b _ => ht b)

variable [NeZero M] {L : ℕ}

def report (i : ℕ) (u : Trials A d M) (l : ℕ) (a : Address A) : Option (Contents d) :=
  if 0 < h.occurrences i u a ∧ Nat.log 16 (h.size i u a) = l then some (h.payload i u a)
  else none

theorem report_ne (i : ℕ) (u : Trials A d M) (l : ℕ) (a : Address A) :
    h.report i u l a ≠ none ↔ 0 < h.occurrences i u a ∧ Nat.log 16 (h.size i u a) = l := by
  simp [report]

theorem size_bounds {i l : ℕ} {u : Trials A d M} {a : Address A}
    (he : h.report i u l a ≠ none) :
    16^l ≤ h.size i u a ∧ h.size i u a < block l := by
  obtain ⟨ho,rfl⟩ := (h.report_ne _ _ _ _).mp he
  exact ⟨Nat.pow_log_le_self _ (ne_of_gt (ho.trans_le (le_max_right _ _))),
    Nat.lt_pow_succ_log_self (by decide) _⟩

omit h in
def unpack (R : Fin L × Address A → Option (Contents d)) (a : Address A) : Contents d :=
  ∑ l : Fin L, (R (l,a)).getD 0

theorem unpack_report (i : ℕ) (u : Trials A d M)
    (hn : 0 < A.card) (hL : M * A.card ≤ L) :
    unpack (fun p : Fin L × Address A => h.report i u p.1.val p.2) = h.payload i u := by
  funext a
  unfold unpack
  by_cases ho : 0 < h.occurrences i u a
  · have hs : 0 < h.size i u a := ho.trans_le (le_max_right _ _)
    have hl := (Nat.log_lt_self 16 hs.ne').trans_le ((h.size_le i u a hn).trans hL)
    let l : Fin L := ⟨_,hl⟩
    rw [sum_eq_single_of_mem l (mem_univ _)]
    · simp [l,report,ho]
    · intro b _ hb
      have ne : Nat.log 16 (h.size i u a) ≠ b.val := fun e => hb (Fin.ext e.symm)
      simp [report,ne]
  · simp [report,ho,h.payload_zero (Nat.eq_zero_of_not_pos ho)]

end Fails
end Sidon
end
end

-- Sidon.Frequency
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))
include h

theorem mean_requests (a : Address A) :
    (𝔼 u : Trials A d M, (h.requests u a : ℝ)) = M * h.r a.2.val a.1.val := by
  unfold r chance
  rw [←avg_total]
  apply expect_congr rfl
  intro u _
  unfold requests Requests.active ind
  rw [sum_boole]
  rfl

theorem mean_occurrences (i : ℕ) (a : Address A) :
    (𝔼 u : Trials A d M, (h.occurrences i u a : ℝ)) = M * h.m i a.2.val a.1.val := by
  unfold m occurrences
  simp only [Nat.cast_sum]
  exact avg_total M (fun w => ((h.times i a.2.val a.1.val w).card : ℝ))

variable [NeZero M]

theorem frequency (i l : ℕ) (a : Address A) :
    chance (fun u : Trials A d M => h.report i u l a ≠ none) ≤
      min 1 (M * h.rate i a.2.val l a.1.val) := by
  refine le_min (chance_le _) ?_
  have hp : (0:ℝ) ≤ M := Nat.cast_nonneg _
  rw [rate,mul_min_of_nonneg _ _ hp,mul_min_of_nonneg _ _ hp,
    ←mul_div_assoc, mul_add,←h.mean_requests a,←h.mean_occurrences i a, chance]
  refine le_min (le_min ?_ ?_) ?_
  · apply expect_le_expect
    intro u _
    by_cases he : h.report i u l a ≠ none
    · rw [ind_true he]
      exact_mod_cast h.requests_pos ((h.report_ne _ _ _ _).mp he).1
    · rw [ind_false he]
      positivity
  · apply expect_le_expect
    intro u _
    by_cases he : h.report i u l a ≠ none
    · rw [ind_true he]
      exact_mod_cast ((h.report_ne _ _ _ _).mp he).1
    · rw [ind_false he]
      positivity
  · rw [le_div_iff₀ (by positivity),expect_mul,←expect_add_distrib]
    apply expect_le_expect
    intro u _
    by_cases he : h.report i u l a ≠ none
    · rw [ind_true he,one_mul]
      have hs : 16^l ≤ h.requests u a + h.occurrences i u a :=
        (h.size_bounds he).1.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      exact_mod_cast hs
    · rw [ind_false he,zero_mul]
      positivity

end Fails
end Sidon
end
end

-- Sidon.Values
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))

def box (n B : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Icc (-(B:ℤ)) (B:ℤ))

lemma box_mem {n B : ℕ} {v : Fin n → ℤ} : v ∈ box n B ↔ ∀ j, |v j| ≤ (B:ℤ) := by
  simp only [box,Fintype.mem_piFinset,mem_Icc,abs_le]

lemma box_card (n B : ℕ) : #(box n B) = (2*B+1)^n := by
  have hc : #(Icc (-(B:ℤ)) (B:ℤ)) = 2*B+1 := by rw [Int.card_Icc]; omega
  simp [box,Fintype.card_piFinset,hc]

def form (y : Trials A d M) (a : Address A) {B : ℕ} (c : Fin B → ℤ) (z : Fin d) : ℤ :=
  ∑ b : Fin M, (if hb : b.val < B then c ⟨b.val,hb⟩ else 0) * bit (y b a) z

def values (y : Trials A d M) (l : ℕ) (a : Address A) : Finset (Contents d) :=
  Icc (-1:ℤ) 1 ×ˢ (box d (block l) ∩
    (box (block l) (block l)).image (form y a))

omit [AddCommGroup G] [DecidableEq G] in
theorem values_card (y : Trials A d M) (l : ℕ) (a : Address A) :
    ((values y l a).card : ℝ) ≤ capacity d l := by
  have he : #(Icc (-1:ℤ) 1) = 3 := by rw [Int.card_Icc]; decide
  have hs : #(box d (block l) ∩ (box (block l) (block l)).image (form y a)) ≤
      (2 * block l + 1)^min (block l) d := by
    rcases le_total (block l) d with h₁|h₁
    · rw [min_eq_left h₁,←box_card]
      exact (card_le_card inter_subset_right).trans card_image_le
    · rw [min_eq_right h₁,←box_card]
      exact card_le_card inter_subset_left
  rw [values,card_product,he,capacity]
  exact_mod_cast Nat.mul_le_mul_left 3 hs

variable [NeZero M]
include h

theorem vec_in_image {i l : ℕ} {u : Trials A d M} {a : Address A}
    (he : h.report i u l a ≠ none) (y : Trials A d M)
    (hy : ∀ b, ¬(a.2.val = i ∧ b = 0) → h.packed M u b a = y b a) :
    h.vec i u a ∈ (box (block l) (block l)).image (form y a) := by
  have hs := (h.size_bounds he).2
  rw [size,max_lt_iff] at hs
  let c (j : Fin (block l)) : ℤ :=
    if hj : j.val < M then h.rest i u a ⟨j.val,hj⟩ else 0
  refine mem_image.mpr ⟨c,box_mem.mpr ?_,?_⟩
  · intro j
    unfold c
    split
    · exact (h.rest_le _ _ _ _).trans
        ((h.ordered_le _ _ _ _).trans (Int.ofNat_le.mpr hs.2.le))
    · simp
  · funext z
    unfold form vec
    apply sum_congr rfl
    intro b _
    by_cases hb : b.val < block l
    · rw [dite_eq_left hb]
      simp only [c,dite_eq_left b.isLt,Fin.eta]
      by_cases hz : a.2.val = i ∧ b = 0
      · simp [rest,hz]
      · rw [hy b hz]
    · have ho := h.ordered_zero i u a b (hs.1.le.trans (le_of_not_gt hb))
      simp [hb,rest,ho]

theorem report_mem (i l : ℕ) (u : Trials A d M) (a : Address A) (y : Trials A d M)
    (hy : ∀ b, ¬(a.2.val = i ∧ b = 0) → h.packed M u b a = y b a) :
    h.report i u l a ∈ (values y l a).insertNone := by
  by_cases he : h.report i u l a ≠ none
  · have hl : h.occurrences i u a ≤ block l :=
      (le_max_right _ _).trans (h.size_bounds he).2.le
    rw [report,ite_eq_left ((h.report_ne _ _ _ _).mp he)]
    simp only [mem_insertNone,Option.mem_def,Option.some.injEq,forall_eq']
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (h.sign_abs i u a)),
      mem_inter.mpr ⟨box_mem.mpr (fun z => (h.vec_abs i u a z).trans (Int.ofNat_le.mpr hl)),
        h.vec_in_image he y hy⟩⟩
  · simp [not_ne_iff.mp he]

end Fails
end Sidon
end
end

-- Sidon.Uniform
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))
variable [NeZero M]

def row (q : Fin (A.card+1)) (y : Trials A d M) (z : Fin d) :=
  A.filter fun x => ∃ hx : x ∈ A, y 0 (⟨x,hx⟩,q) z = true

def writeRow (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G) :
    Trials A d M :=
  fun b a => if a.2 = q ∧ b = 0 then assignment φ a.1.val else y b a

omit [AddCommGroup G] in
lemma row_mem (q : Fin (A.card+1)) (y : Trials A d M) : row q y ∈ maps A d :=
  mem_maps.mpr fun _ => filter_subset _ _

omit [AddCommGroup G] in
lemma read_write (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G)
    (hφ : φ ∈ maps A d) : row q (writeRow q y φ) = φ := by
  funext z
  ext x
  by_cases hx : x ∈ A
  · simp [row,writeRow,hx,assignment]
  · have hh : x ∉ φ z := fun hm => hx (mem_maps.mp hφ z hm)
    simp [row,hx,hh]

omit [AddCommGroup G] in
lemma write_back (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G) :
    writeRow q (writeRow q y φ) (row q y) = y := by
  funext b a z
  obtain ⟨x,j⟩ := a
  by_cases he : j = q ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := he
    simp [writeRow,assignment,row,x.property]
  · simp [writeRow,he]

include h
def draw (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G) : Trials A d M :=
  (h.packed M).symm (writeRow q y φ)

theorem uniform (q : Fin (A.card+1)) (F : Trials A d M → ℝ) :
    (∑ y : Trials A d M, ∑ φ ∈ maps A d, F (h.draw q y φ)) =
      ((↑(#((univ : Finset (Trials A d M)) ×ˢ maps A d))) : ℝ) * 𝔼 u, F u := by
  let T := (univ : Finset (Trials A d M)) ×ˢ maps A d
  let e := fun p : Trials A d M × (Fin d → Finset G) => (writeRow q p.1 p.2,row q p.1)
  have em (p) (_ : p ∈ T) : e p ∈ T :=
    mem_product.mpr ⟨mem_univ _,row_mem _ _⟩
  have ei (p) (hp : p ∈ T) : e (e p) = p :=
    Prod.ext (write_back _ _ _) (read_write _ _ _ (mem_product.mp hp).2)
  calc
    _ = ∑ p ∈ T, F (h.draw q p.1 p.2) := by rw [sum_product]
    _ = ∑ p ∈ T, F ((h.packed M).symm p.1) :=
      sum_bij' (fun p _ => e p) (fun p _ => e p) em em ei ei (fun _ _ => rfl)
    _ = _ := by
      unfold T
      rw [sum_product,card_product,card_univ,Nat.cast_mul,mul_comm (Fintype.card _ : ℝ),
        mul_assoc,Fintype.card_mul_expect]
      simp only [sum_const,nsmul_eq_mul,←Finset.mul_sum,Equiv.sum_comp]

theorem draw_at (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G) (x : ↥A) :
    h.packed M (h.draw q y φ) 0 (x,q) = assignment φ x.val := by
  simp [draw,writeRow]

theorem draw_other (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G)
    (a : Address A) (b : Fin M) (hb : ¬(a.2.val = q.val ∧ b = 0)) :
    h.packed M (h.draw q y φ) b a = y b a := by
  have hn : ¬(a.2 = q ∧ b = 0) := fun he => hb ⟨congrArg Fin.val he.1,he.2⟩
  simp [draw,writeRow,hn]

end Fails
end Sidon
end
end

-- Sidon.Counting
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem counting_nonneg {A : Finset G} {k d : ℕ}
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    {I C Y : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (T : Finset Y) (R : Y → (Fin d → Finset G) → I → Option C)
    (P N : Y → (I → Option C) → Finset G) (g : Y → (I → Option C) → Fin d → G)
    (he : ∀ y ∈ T, ∀ φ ∈ maps A d, (P y (R y φ),N y (R y φ)) ∈ patterns A ∧
      ∀ j, signed (P y (R y φ)) (N y (R y φ)) (φ j) = g y (R y φ) j)
    (u K : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1) (hn : ∀ i, 1 ≤ K i)
    (S : Y → I → Finset C) (hS : ∀ y ∈ T, ∀ i, ((S y i).card : ℝ) ≤ K i)
    (hr : ∀ y ∈ T, ∀ φ ∈ maps A d, ∀ i, R y φ i ∈ (S y i).insertNone)
    (hc : ∀ i, (#{z ∈ T ×ˢ maps A d | R z.1 z.2 i ≠ none} : ℝ) ≤
      (↑(#(T ×ˢ maps A d)) : ℝ) * u i) :
    (d : ℝ) * log 2 * (∑ y ∈ T, ∑ φ ∈ maps A d,
      ((P y (R y φ) ∪ N y (R y φ)).card : ℝ)) ≤
      k * ((↑(#(T ×ˢ maps A d)) : ℝ) * ∑ i, cost (u i) (K i)) := by
  classical
  let J := {i // 0 < u i}
  let E (r : J → Option C) (i : I) : Option C :=
    if hi : 0 < u i then r ⟨i,hi⟩ else none
  let R' (y : Y) (φ : Fin d → Finset G) (i : J) := R y φ i.val
  have restore (y : Y) (hy : y ∈ T) (φ) (hφ : φ ∈ maps A d) :
      E (R' y φ) = R y φ := by
    funext i
    unfold E
    split
    · rfl
    · rename_i hi
      have hz := hc i
      rw [le_antisymm (le_of_not_gt hi) (hu i),mul_zero] at hz
      by_contra hn
      have hm : (y,φ) ∈ (T ×ˢ maps A d).filter (fun z => R z.1 z.2 i ≠ none) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hy,hφ⟩,Ne.symm hn⟩
      exact hz.not_gt (by exact_mod_cast card_pos.mpr ⟨_,hm⟩)
  have hj := counting hA T R' (fun y r => P y (E r)) (fun y r => N y (E r))
    (fun y r => g y (E r))
    (by intro y hy φ hφ; rw [restore y hy φ hφ]; exact he y hy φ hφ)
    (fun j : J => u j.val) (fun j => K j.val) (fun j => j.property)
    (fun j => hu' _) (fun j => hn _)
    (fun y j => S y j.val) (fun y hy j => hS y hy _) (fun y hy φ hφ j => hr y hy φ hφ _)
    (fun j => hc _)
  have hs : (∑ j : J, cost (u j.val) (K j.val)) = ∑ i, cost (u i) (K i) := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < u i) (fun i => cost (u i) (K i))
    have hz : (∑ j : {i // ¬0 < u i}, cost (u j.val) (K j.val)) = 0 := by
      apply sum_eq_zero
      intro j _
      rw [le_antisymm (le_of_not_gt j.property) (hu _),cost_zero]
    rw [hz,add_zero] at hh
    exact hh
  rw [←hs]
  refine le_trans (le_of_eq ?_) hj
  congr 1
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro φ hφ
  rw [restore y hy φ hφ]

end Sidon
end
end

-- Sidon.Fixed
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))
include h

variable [NeZero M]

lemma count_occurring (q : Fin (A.card+1)) (P : Trials A d M → Prop)
    [DecidablePred P] (r : ℝ) (hr : chance P ≤ r) :
    (#{p ∈ (univ : Finset (Trials A d M)) ×ˢ maps A d | P (h.draw q p.1 p.2)} : ℝ) ≤
      (↑(#((univ : Finset (Trials A d M)) ×ˢ maps A d)) : ℝ) * r := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
  unfold chance
  rw [←h.uniform q, ←sum_boole,sum_product]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro φ _
  by_cases hp : P (h.draw q y φ) <;> simp [hp]

def allowance (i M : ℕ) {L : ℕ} (p : Fin L × Address A) :=
  min 1 (M * h.rate i p.2.2.val p.1.val p.2.1.val)

theorem by_repetitions (q : Fin (A.card+1)) {k L : ℕ}
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    (hn : 0 < A.card) (hL : M * A.card ≤ L) :
    (d : ℝ) * log 2 * (𝔼 u : Trials A d M, h.support q.val u) ≤
      k * ∑ p : Fin L × Address A, cost (h.allowance q.val M p) (capacity d p.1.val) := by
  let T := (univ : Finset (Trials A d M))
  let R (y : Trials A d M) (φ : Fin d → Finset G) (p : Fin L × Address A) :=
    h.report q.val (h.draw q y φ) p.1.val p.2
  have he (y : Trials A d M) (φ : Fin d → Finset G) :
      unpack (R y φ) = h.payload q.val (h.draw q y φ) :=
    h.unpack_report q.val _ hn hL
  have hc := counting_nonneg hA T R
    (fun _ r => part q (unpack r) 1) (fun _ r => part q (unpack r) (-1))
    (fun _ r => target (unpack r))
    (by
      intro y _ φ _
      rw [he]
      exact ⟨parts _ _,h.recover q _ φ (h.draw_at q y φ)⟩)
    (h.allowance q.val M) (fun p => capacity d p.1.val)
    (fun p => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (h.rate_nn _ _ _ _)))
    (fun p => min_le_left _ _) (fun p => cap_one _ _)
    (fun y p => values y p.1.val p.2) (fun y _ p => values_card _ _ _)
    (fun y _ φ _ p => h.report_mem _ _ _ _ _ (h.draw_other q y φ p.2))
    (fun p => h.count_occurring q
      (fun u : Trials A d M => h.report q.val u p.1.val p.2 ≠ none)
      _ (h.frequency _ _ _))
  simp_rw [he,h.card_parts] at hc
  unfold T at hc
  rw [h.uniform q (h.support q.val)] at hc
  have hp : 0 < (↑(#((univ : Finset (Trials A d M)) ×ˢ maps A d)) : ℝ) := by
    rw [card_product,card_univ,card_maps]
    positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ ((d:ℝ) * log 2),mul_left_comm _ (k:ℝ)]
  exact hc

theorem sum_allowance (i L t : ℕ) :
    (∑ p : Fin L × Address A, cost (h.allowance i (16^t) p) (capacity d p.1.val)) =
      h.budget d i L t := by
  unfold allowance budget
  simp only [Fintype.sum_prod_type,Nat.cast_pow,Nat.cast_ofNat]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  rw [sum_comm,←Fin.sum_univ_eq_sum_range]

end Fails

theorem fixed {G : Type*} [AddCommGroup G] [DecidableEq G] : FixedEstimate G := by
  intro A k d hA h i hi t L hL
  let q : Fin (A.card+1) := ⟨i,hi.1.trans (Nat.lt_succ_self _)⟩
  rw [←h.sum_allowance]
  exact h.by_repetitions q hA ((Nat.zero_le _).trans_lt hi.1) hL

end Sidon
end
end

-- Sidon.Compact
section
open Finset
namespace Sidon

variable {G C : Type*} [AddCommGroup G]

theorem compactness [Finite C] (Λ : Set G)
    (h : ∀ A : Finset G, (A : Set G) ⊆ Λ →
      ∃ f : G → C, ∀ j, AddDissociated {x | x ∈ A ∧ f x = j}) :
    ∃ f : G → C, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  classical
  let : TopologicalSpace C := ⊥
  let : DiscreteTopology C := ⟨rfl⟩
  let I := {A : Finset G // (A : Set G) ⊆ Λ}
  let T (a : I) : Set (G → C) :=
    {f | ∀ j, AddDissociated {x | x ∈ a.val ∧ f x = j}}
  have cl (a : I) : IsClosed (T a) := by
    let res (f : G → C) : (↥a.val → C) := fun x => f x.val
    have cont : Continuous res := continuous_pi fun i => continuous_apply i.val
    have eq : T a = res ⁻¹' (res '' T a) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image res _) ?_
      rintro f ⟨g,hg,e⟩ j
      apply AddDissociated.subset _ (hg j)
      rintro x ⟨hx,he⟩
      exact ⟨hx,(congrFun e ⟨x,hx⟩).trans he⟩
    rw [eq]
    exact (Set.toFinite _).isClosed.preimage cont
  have meet (s : Finset I) : (⋂ a ∈ s, T a).Nonempty := by
    let A := s.biUnion fun a => a.val
    have sub : (A : Set G) ⊆ Λ := by
      intro x hx
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
      exact a.property ha
    obtain ⟨f,hf⟩ := h A sub
    refine ⟨f,Set.mem_iInter₂.mpr fun a ha j => AddDissociated.subset ?_ (hf j)⟩
    rintro x ⟨hx,he⟩
    exact ⟨mem_biUnion.mpr ⟨a,ha,hx⟩,he⟩
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty cl meet
  refine ⟨f,fun j => ?_⟩
  by_contra bad
  obtain ⟨P,N,hP,hN,hd,hne,he⟩ := not_addDissociated_iff_exists_disjoint.mp bad
  have sub : (↑(P ∪ N) : Set G) ⊆ Λ := by
    intro x hx
    exact (mem_union.mp hx).elim (fun a => (hP a).1) (fun a => (hN a).1)
  have hg := Set.mem_iInter.mp hf (⟨P ∪ N, sub⟩ : I) j
  apply hne
  apply hg _ _ he
  · exact fun x hx => ⟨mem_union_left _ hx,(hP hx).2⟩
  · exact fun x hx => ⟨mem_union_right _ hx,(hN hx).2⟩

theorem lift_finite_bound (k K : ℕ)
    (hfin : ∀ A : Finset G,
      (∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) →
      ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ A ∧ f x = j})
    (Λ : Set G)
    (hΛ : ∀ B : Finset G, (B : Set G) ⊆ Λ →
      ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) :
    ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  apply compactness Λ
  intro A hA
  exact hfin A fun B hb => hΛ B ((Finset.coe_subset.mpr hb).trans hA)

end Sidon
end

-- Sidon.Partition
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

universe u

theorem integer_bound (k : ℕ) (hk : 0 < k) :
    ∃ K : ℕ, 0 < K ∧ ∀ (G : Type u) [AddCommGroup G] (Λ : Set G),
      (∀ B : Finset G, (B : Set G) ⊆ Λ →
        ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) →
      ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  classical
  obtain ⟨d,_,hd⟩ := choose_dimension (16 * 16 * 28 * k) (by positivity)
  refine ⟨Fintype.card (VectorLabel d),Fintype.card_pos,?_⟩
  intro G _ Λ hΛ
  refine lift_finite_bound k _ ?_ Λ hΛ
  intro A hA
  obtain ⟨f,hf⟩ := conclude fixed hd A hA
  let e := Fintype.equivFin (VectorLabel d)
  refine ⟨fun x => e (f x),fun j => AddDissociated.subset ?_ (hf (e.symm j))⟩
  rintro x ⟨hx,hj⟩
  exact ⟨hx,e.eq_symm_apply.mpr hj⟩

theorem real_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (G : Type u) [AddCommGroup G] (Λ : Set G),
      (∀ B : Finset G, (B : Set G) ⊆ Λ →
        ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ δ * B.card ≤ (Q.card : ℝ)) →
      ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have hp : 0 < k := by exact_mod_cast (show (0:ℝ) < k from (by positivity : (0:ℝ) < 1/δ).trans hk)
  obtain ⟨K,hK,h⟩ := integer_bound.{u} k hp
  refine ⟨K,hK,?_⟩
  intro G _ Λ hΛ
  apply h G Λ
  intro B hB
  obtain ⟨Q,hq,hd,he⟩ := hΛ B hB
  refine ⟨Q,hq,hd,?_⟩
  have hl : (B.card : ℝ) ≤ k * (Q.card : ℝ) := calc
    _ = 1/δ * (δ * B.card) := by field_simp
    _ ≤ k * (Q.card : ℝ) := mul_le_mul hk.le he (by positivity) (by positivity)
  exact_mod_cast hl

end Sidon
end
end

-- Sidon.Compression
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

def supp (A : Finset G) (c : G → ℕ) := A.filter fun x => 0 < c x

def total (A : Finset G) (c : G → ℕ) := ∑ x ∈ A, c x • x

lemma shorter {c : G → ℕ} {P N : Finset G}
    (hp : P ⊆ supp A c) (hn : N ⊆ supp A c) (hd : Disjoint P N)
    (hne : P ≠ N) (hs : ∑ x ∈ P, x = ∑ x ∈ N, x) (hle : N.card ≤ P.card) :
    ∃ b : G → ℕ, total A b = total A c ∧ (∑ x ∈ A, b x) ≤ ∑ x ∈ A, c x ∧
      (supp A b).card < (supp A c).card := by
  have hP : P.Nonempty := by
    by_contra hem
    have hp0 := not_nonempty_iff_eq_empty.mp hem
    rw [hp0,card_empty,nonpos_iff_eq_zero,card_eq_zero] at hle
    exact hne (hp0.trans hle.symm)
  obtain ⟨a,ha,hm⟩ := P.exists_min_image c hP
  let v (S : Finset G) (x : G) := if x ∈ S then c a else 0
  let b (x : G) := c x - v P x + v N x
  have eq (x : G) : b x + v P x = c x + v N x := by
    have hv : v P x ≤ c x := by
      unfold v
      split
      · exact hm x ‹_›
      · exact Nat.zero_le _
    unfold b
    omega
  have hp' : P ⊆ A := hp.trans (filter_subset _ _)
  have hn' : N ⊆ A := hn.trans (filter_subset _ _)
  refine ⟨b,?_,?_,?_⟩
  · have sub (S : Finset G) (hS : S ⊆ A) :
        total A (v S) = c a • ∑ x ∈ S, x := by
      simp only [total,v,ite_smul,zero_smul,sum_ite_mem,inter_eq_right.mpr hS,smul_sum]
    apply add_right_cancel (b := total A (v P))
    calc
      _ = total A c + total A (v N) := by
        simp only [total,←sum_add_distrib,←add_smul,eq]
      _ = _ := by rw [sub N hn',sub P hp',hs]
  · have sub (S : Finset G) (hS : S ⊆ A) : ∑ x ∈ A, v S x = S.card * c a := by
      unfold v
      rw [sum_ite_mem,inter_eq_right.mpr hS,sum_const,smul_eq_mul]
    have he := sum_congr (s₁ := A) rfl (fun x _ => eq x)
    simp only [sum_add_distrib,sub N hn',sub P hp'] at he
    have := Nat.mul_le_mul_right (c a) hle
    omega
  · apply card_lt_card
    have hh : supp A b ⊆ supp A c := by
      intro x hx
      obtain ⟨hx,hb⟩ := mem_filter.mp hx
      by_cases h : x ∈ N
      · exact hn h
      · simp [b,v,h] at hb
        exact mem_filter.mpr ⟨hx,by omega⟩
    refine (ssubset_iff_of_subset hh).mpr ⟨a,hp ha,?_⟩
    have an := disjoint_left.mp hd ha
    simp [supp,b,v,ha,an]

theorem compress (A : Finset G) (c : G → ℕ) :
    ∃ b : G → ℕ, total A b = total A c ∧ (∑ x ∈ A, b x) ≤ ∑ x ∈ A, c x ∧
      AddDissociated (supp A b : Set G) := by
  induction he : (supp A c).card using Nat.strong_induction_on generalizing c with
  | ind n ih =>
    by_cases hd : AddDissociated (supp A c : Set G)
    · exact ⟨c,rfl,le_rfl,hd⟩
    obtain ⟨P,N,hP,hN,hd,hne,hs⟩ := not_addDissociated_iff_exists_disjoint.mp hd
    have aux : ∃ b : G → ℕ, total A b = total A c ∧ (∑ x ∈ A, b x) ≤ ∑ x ∈ A, c x ∧
        (supp A b).card < (supp A c).card := by
      rcases le_total N.card P.card with h | h
      · exact shorter hP hN hd hne hs h
      · exact shorter hN hP hd.symm hne.symm hs.symm h
    obtain ⟨b,hs,hb,hl⟩ := aux
    obtain ⟨e,h₁,h₂,h₃⟩ := ih _ (hl.trans_eq he) b rfl
    exact ⟨e,h₁.trans hs,h₂.trans hb,h₃⟩

end Arithmetic
end Sidon
end
end

-- Sidon.Sumset
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

def sums (A : Finset G) := A.powerset.image fun E => ∑ x ∈ E, x

theorem represent {s : G} (hs : s ∈ sums A) :
    ∃ c : G → ℕ, total A c = s ∧ (∑ x ∈ A, c x) ≤ A.card ∧
      AddDissociated (supp A c : Set G) := by
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hs
  have h := mem_powerset.mp hE
  obtain ⟨c,hc,ht,hd⟩ := compress A (fun x => if x ∈ E then 1 else 0)
  refine ⟨c,?_,ht.trans ?_,hd⟩
  · rw [hc]
    simp only [total,ite_smul,one_smul,zero_smul,sum_ite_mem,inter_eq_right.mpr h]
  · rw [sum_ite_mem,inter_eq_right.mpr h]
    simpa using card_le_card h

def wt (a b : ℝ) (k : ℕ) := exp (-a * k - if 0 < k then b else 0)

lemma wt_sum {a b : ℝ} (ha : 0 < a) (hb : exp (-b) ≤ a^2) (n : ℕ) :
    (∑ k ∈ range (n+1), wt a b k) ≤ exp a := by
  let f (k : ℕ) := exp (-a * k - b)
  have h (k : ℕ) : a * f (k+1) ≤ f k - f (k+1) := by
    have he : exp a * f (k+1) = f k := by
      unfold f
      rw [←exp_add]
      push_cast
      congr 1
      ring
    have hm := mul_le_mul_of_nonneg_right (add_one_le_exp a) (show 0 ≤ f (k+1) by unfold f; positivity)
    rw [he] at hm
    linarith
  have he : a * (∑ k ∈ range n, f (k+1)) ≤ a^2 := by
    rw [Finset.mul_sum]
    refine (sum_le_sum (fun k _ => h k)).trans ?_
    rw [sum_range_sub']
    simpa [f] using (sub_le_self (exp (-b)) (show 0 ≤ f n by unfold f; positivity)).trans hb
  have hh : (∑ k ∈ range n, f (k+1)) ≤ a := by
    apply le_of_mul_le_mul_left _ ha
    rwa [←sq]
  rw [sum_range_succ']
  have hz : wt a b 0 = 1 := by simp [wt]
  rw [hz]
  refine le_trans (add_le_add_left ?_ _) (add_one_le_exp a)
  simpa [wt,f] using hh

omit [AddCommGroup G] [DecidableEq G] in
lemma wt_prod (A : Finset G) (c : G → ℕ) (a b : ℝ) :
    (∏ x : ↥A, wt a b (c x.val)) =
      exp (-a * (∑ x ∈ A, c x : ℕ) - (supp A c).card * b) := by
  change (∏ x ∈ A.attach, wt a b (c x.val)) = _
  rw [prod_attach A (fun x => wt a b (c x))]
  unfold wt
  rw [←exp_sum,sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,←sum_filter,sum_const,nsmul_eq_mul]
  rfl

theorem sums_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : exp (-b) ≤ a^2)
    {r : ℕ} (hr : ∀ Q ⊆ A, AddDissociated (Q : Set G) → Q.card ≤ r) :
    ((sums A).card : ℝ) ≤ exp (2*a*A.card + r*b) := by
  have rep (s : G) : ∃ c : G → ℕ, s ∈ sums A →
      total A c = s ∧ (∑ x ∈ A, c x) ≤ A.card ∧ AddDissociated (supp A c : Set G) := by
    by_cases hs : s ∈ sums A
    · obtain ⟨c,hc⟩ := represent hs
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose c hc using rep
  let e (s : G) (x : ↥A) := c s x.val
  have inj : Set.InjOn e (sums A : Set G) := by
    intro s hs t ht he
    rw [←(hc s hs).1,←(hc t ht).1]
    apply sum_congr rfl
    intro x hx
    rw [show c s x = c t x from congrFun he ⟨x,hx⟩]
  let T : Finset (↥A → ℕ) := Fintype.piFinset (fun _ => range (A.card+1))
  let w (v : ↥A → ℕ) := ∏ x, wt a b (v x)
  have hs : (sums A).image e ⊆ T := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    refine Fintype.mem_piFinset.mpr fun x => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (single_le_sum (f := c s) (fun _ _ => Nat.zero_le _) x.property).trans (hc s hs).2.1
  have hw (s : G) (hs : s ∈ sums A) : exp (-a*A.card - r*b) ≤ w (e s) := by
    unfold w e
    rw [wt_prod,exp_le_exp]
    have hl := (hc s hs).2.1
    have hd := hr (supp A (c s)) (filter_subset _ _) (hc s hs).2.2
    have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) ha.le
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd) hb.le
    linarith
  have hx := sum_le_sum_of_injOn (s := sums A) (t := T) (g := w)
    (f := fun _ => exp (-a*A.card - r*b)) e inj hs hw
    (fun v _ _ => prod_nonneg (fun x _ => (exp_pos _).le))
  rw [sum_const,nsmul_eq_mul] at hx
  have hu : (∑ v ∈ T, w v) ≤ exp (A.card * a) := by
    unfold T w
    rw [sum_prod_piFinset _ (fun _ : ↥A => wt a b),prod_const,card_univ,Fintype.card_coe,
      exp_nat_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (wt_sum ha ht _) _
  apply le_of_mul_le_mul_right _ (exp_pos (-a*A.card - r*b))
  refine (hx.trans hu).trans (le_of_eq ?_)
  rw [←exp_add]
  congr 1
  ring

end Arithmetic
end Sidon
end
end

-- Sidon.Signs
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [DecidableEq G] {A : Finset G}

abbrev Signs (A : Finset G) := ↥A → Bool

def pm (b : Bool) : ℝ := if b then 1 else -1

def eps (ω : Signs A) (x : G) : ℝ := if hx : x ∈ A then pm (ω ⟨x,hx⟩) else 1

def walsh (ω : Signs A) (E : Finset G) := ∏ x ∈ E, eps ω x

lemma eps_abs (ω : Signs A) (x : G) : |eps ω x| = 1 := by
  unfold eps pm
  split_ifs <;> norm_num

lemma walsh_prod (ω : Signs A) {E : Finset G} (hE : E ⊆ A) :
    walsh ω E = ∏ x : ↥A, if x.val ∈ E then pm (ω x) else (1:ℝ) := by
  have he : (∏ x : ↥A, if x.val ∈ E then eps ω x.val else (1:ℝ)) = walsh ω E := by
    change (∏ x ∈ A.attach, if x.val ∈ E then eps ω x.val else 1) = _
    rw [prod_attach A (fun x => if x ∈ E then eps ω x else 1),
      prod_ite_mem,inter_eq_right.mpr hE]
    rfl
  rw [←he]
  apply prod_congr rfl
  intro x _
  simp [eps,x.property]

lemma walsh_orth {E F : Finset G} (hE : E ⊆ A) (hF : F ⊆ A) :
    (∑ ω : Signs A, walsh ω E * walsh ω F) =
      if E = F then (Fintype.card (Signs A) : ℝ) else 0 := by
  by_cases he : E = F
  · subst F
    have hw (ω : Signs A) : walsh ω E * walsh ω E = 1 := by
      unfold walsh
      rw [←prod_mul_distrib]
      exact prod_eq_one fun x _ => by
        rw [←sq,←sq_abs,eps_abs,one_pow]
    simp [hw]
  rw [ite_eq_right he]
  let f (x : ↥A) (b : Bool) :=
    (if x.val ∈ E then pm b else 1) * (if x.val ∈ F then pm b else 1)
  have hh : ∃ x : ↥A, ¬(x.val ∈ E ↔ x.val ∈ F) := by
    by_contra! h
    exact he (Finset.ext (fun x => ⟨fun hx => (h ⟨x,hE hx⟩).mp hx,
      fun hx => (h ⟨x,hF hx⟩).mpr hx⟩))
  obtain ⟨x,hx⟩ := hh
  simp_rw [walsh_prod _ hE,walsh_prod _ hF,←prod_mul_distrib]
  rw [←Fintype.prod_sum f]
  apply prod_eq_zero (mem_univ x)
  rw [Fintype.sum_bool]
  by_cases hm : x.val ∈ E
  · have hn : x.val ∉ F := fun hf => hx (iff_of_true hm hf)
    simp [f,pm,hm,hn]
  · have hn : x.val ∈ F := by by_contra hf; exact hx (iff_of_false hm hf)
    simp [f,pm,hm,hn]

theorem parseval (D : Finset (Finset G)) (hD : ∀ E ∈ D, E ⊆ A) (c : Finset G → ℝ) :
    (∑ ω : Signs A, (∑ E ∈ D, c E * walsh ω E)^2) =
      Fintype.card (Signs A) * ∑ E ∈ D, (c E)^2 := by
  simp only [sq,sum_mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Signs A)))]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro E hE
  have pair (F : Finset G) (hF : F ∈ D) :
      (∑ ω : Signs A, c E * walsh ω E * (c F * walsh ω F)) =
        c E * c F * (if E = F then (Fintype.card (Signs A) : ℝ) else 0) := by
    rw [←walsh_orth (hD E hE) (hD F hF),Finset.mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [sum_congr rfl pair]
  simp [mul_ite,hE]
  ring

end Arithmetic
end Sidon
end
end

-- Sidon.Expansion
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

def key (E : Finset G) : ℕ × G := (E.card,∑ x ∈ E, x)

def keys (A : Finset G) := range (A.card+1) ×ˢ sums A

lemma key_mem (E : Finset G) (hE : E ∈ A.powerset) : key E ∈ keys A :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hE))),
    mem_image_of_mem _ hE⟩

def coefficient (t : ℝ) (ω : Signs A) (p : ℕ × G) : ℝ :=
  ∑ E ∈ A.powerset with key E = p, t ^ E.card * walsh ω E

theorem energy (t : ℝ) (A : Finset G) :
    (∑ ω : Signs A, ∑ p ∈ keys A, (coefficient t ω p)^2) =
      Fintype.card (Signs A) * (1+t^2)^A.card := by
  have hh (p : ℕ × G) : (∑ ω : Signs A, (coefficient t ω p)^2) =
      Fintype.card (Signs A) * ∑ E ∈ A.powerset with key E = p, (t ^ E.card)^2 :=
    parseval _ (fun E hE => mem_powerset.mp (mem_filter.mp hE).1) (fun E => t ^ E.card)
  rw [sum_comm]
  simp_rw [hh]
  rw [←Finset.mul_sum,sum_fiberwise_of_maps_to key_mem]
  have he := prod_one_add (f := fun _ : G => t^2) A
  simp only [prod_const] at he
  rw [he]
  simp_rw [←pow_mul,mul_comm _ 2]

structure Evaluation (G : Type*) [AddCommGroup G] where
  val : G → ℂ
  unit : ∀ x, ‖val x‖ = 1
  zero : val 0 = 1
  add : ∀ x y, val (x+y) = val x * val y

lemma eval_sum (w : Evaluation G) (E : Finset G) :
    w.val (∑ x ∈ E, x) = ∏ x ∈ E, w.val x := by
  induction E using Finset.induction_on with
  | empty => simp [w.zero]
  | @insert x E hx ih => rw [sum_insert hx,w.add,ih,prod_insert hx]

def poly (t : ℝ) (ω : Signs A) (u : ℂ) (w : Evaluation G) :=
  ∏ x ∈ A, (1 + (t:ℂ) * ((eps ω x : ℂ) * (u * w.val x)))

theorem expansion (t : ℝ) (ω : Signs A) (u : ℂ) (w : Evaluation G) :
    poly t ω u w = ∑ p ∈ keys A, (coefficient t ω p : ℂ) * (u^p.1 * w.val p.2) := by
  unfold poly
  rw [prod_one_add,←sum_fiberwise_of_maps_to (key_mem (A := A))]
  apply sum_congr rfl
  intro p _
  rw [coefficient,Complex.ofReal_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro E hE
  have he : key E = p := (mem_filter.mp hE).2
  subst p
  simp only [key,walsh,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow,
    prod_mul_distrib,prod_const,eval_sum]
  ring

theorem upper (t : ℝ) (ω : Signs A) {u : ℂ} (hu : ‖u‖ = 1) (w : Evaluation G) :
    ‖poly t ω u w‖^2 ≤ ((keys A).card : ℝ) * ∑ p ∈ keys A, (coefficient t ω p)^2 := by
  rw [expansion]
  have hh := norm_sum_le (keys A) (fun p => (coefficient t ω p : ℂ) * (u^p.1 * w.val p.2))
  simp only [norm_mul,norm_pow,hu,one_pow,w.unit,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq (keys A) (fun _ => (1:ℝ))
    (fun p => |coefficient t ω p|)

end Arithmetic
end Sidon
end
end

-- Sidon.Growth
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

lemma factor {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (z : ℂ) (hz : ‖z‖ = 1) :
    exp (t * z.re - 2*t^2) ≤ ‖1 + (t:ℂ) * z‖ := by
  let y := t * z.re
  have hy : |y| ≤ t := by
    unfold y
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le ((Complex.abs_re_le_norm z).trans_eq hz)
  have h₁ := (abs_le.mp hy).1
  have h₂ : y^2 ≤ t^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h : 0 < 1+y := by linarith
  have he : y-2*t^2 ≤ 1 - (1+y)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*y by linarith)]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hl
  have hlog : y-2*t^2 ≤ log (1+y) := by linarith
  refine (exp_le_exp.mpr hlog).trans ?_
  rw [exp_log h]
  simpa [y] using Complex.re_le_norm (1 + (t:ℂ) * z)

lemma align (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨(starRingEnd ℂ) z / (‖z‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self hn]
  · rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hn),Complex.ofReal_re]

theorem lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (ω : Signs A) (w : Evaluation G)
    (he : 4*t*A.card ≤ ‖∑ x ∈ A, (eps ω x : ℂ) * w.val x‖) :
    exp (4*t^2*A.card) ≤ ((keys A).card : ℝ) * ∑ p ∈ keys A, (coefficient t ω p)^2 := by
  obtain ⟨u,hu,heq⟩ := align (∑ x ∈ A, (eps ω x : ℂ) * w.val x)
  let f (x : G) := (eps ω x : ℂ) * (u * w.val x)
  have hf (x : G) : ‖f x‖ = 1 := by
    simp [f,hu,w.unit,Complex.norm_real,eps_abs]
  have hs : 4*t*A.card ≤ ∑ x ∈ A, (f x).re := by
    rw [←heq,Finset.mul_sum,Complex.re_sum] at he
    simpa only [f,mul_left_comm u] using he
  have hb : exp (2*t^2*A.card) ≤ ‖poly t ω u w‖ := by
    unfold poly
    rw [norm_prod]
    refine le_trans ?_ (Finset.prod_le_prod₀ (s := A) (fun x _ => (exp_pos _).le)
      (fun x _ => factor ht ht' (f x) (hf x)))
    rw [←exp_sum,exp_le_exp,sum_sub_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hs ht.le]
  apply le_trans _ (upper t ω hu w)
  rw [show 4*t^2*(A.card : ℝ) = (2:ℕ) * (2*t^2*A.card) by push_cast; ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hb _

theorem keys_lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (h : ∀ ω : Signs A, ∃ w : Evaluation G, 4*t*A.card ≤ ‖∑ x ∈ A, (eps ω x : ℂ) * w.val x‖) :
    exp (3*t^2*A.card) ≤ (keys A).card := by
  have hh (ω : Signs A) : exp (4*t^2*A.card) ≤
      ((keys A).card : ℝ) * ∑ p ∈ keys A, (coefficient t ω p)^2 := by
    obtain ⟨w,hw⟩ := h ω
    exact lower ht ht' ω w hw
  have hv := sum_le_sum (s := univ) (fun ω _ => hh ω)
  rw [sum_const,card_univ,nsmul_eq_mul,←Finset.mul_sum,energy,mul_left_comm] at hv
  have hh := le_of_mul_le_mul_left hv (by exact_mod_cast Fintype.card_pos)
  apply le_of_mul_le_mul_right _ (exp_pos (A.card*t^2))
  rw [←exp_add,show 3*t^2*A.card + A.card*t^2 = 4*t^2*A.card by ring]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using add_one_le_exp (t^2)) _

end Arithmetic
end Sidon
end
end

-- Sidon.Density
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

lemma card_factor (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (n:ℝ) + 1 ≤ exp (a*n + a⁻¹) := by
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul (add_one_le_exp (a*n)) (add_one_le_exp a⁻¹)
    (by positivity) (by positivity))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α := ℝ) n)]

def proportion (a : ℝ) := a / ((a^2)⁻¹ + a⁻¹)

lemma proportion_pos {a : ℝ} (ha : 0 < a) : 0 < proportion a := by
  unfold proportion
  positivity

theorem large_subset (h0 : (0:G) ∉ A) {a : ℝ} (ha : 0 < a)
    (hg : exp (6*a*A.card) ≤ (keys A).card) :
    ∃ Q ⊆ A, AddDissociated (Q : Set G) ∧ proportion a * A.card ≤ (Q.card : ℝ) := by
  by_cases hA : A = ∅
  · subst A
    exact ⟨∅,by simp⟩
  classical
  let D := A.powerset.filter (fun Q : Finset G => AddDissociated (Q : Set G))
  have hh : D.Nonempty := ⟨∅,by simp [D]⟩
  obtain ⟨Q,hq,hmax⟩ := D.exists_max_image Finset.card hh
  have hm (B : Finset G) (hB : B ⊆ A) (hd : AddDissociated (B : Set G)) : B.card ≤ Q.card :=
    hmax B (mem_filter.mpr ⟨mem_powerset.mpr hB,hd⟩)
  have hq' : (1:ℝ) ≤ Q.card := by
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hA
    have hn : x ≠ 0 := by intro e; exact h0 (e ▸ hx)
    have he := hm {x} (singleton_subset_iff.mpr hx) (by simpa using hn)
    rw [card_singleton] at he
    exact_mod_cast he
  let b := (a^2)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have ht : exp (-b) ≤ a^2 := by
    rw [exp_neg]
    calc
      _ ≤ b⁻¹ := inv_anti₀ hb (by linarith [add_one_le_exp b])
      _ = _ := inv_inv _
  have hcnt := sums_bound ha hb ht hm
  rw [keys,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hg
  have hdim := hg.trans (mul_le_mul (card_factor A.card ha) hcnt (by positivity) (by positivity))
  rw [←exp_add,exp_le_exp] at hdim
  obtain ⟨hsub,hd⟩ := mem_filter.mp hq
  refine ⟨Q,mem_powerset.mp hsub,hd,?_⟩
  change a/(b+a⁻¹) * A.card ≤ (Q.card:ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hx := mul_le_mul_of_nonneg_right hq' (inv_nonneg.mpr ha.le)
  nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) A.card)]

theorem from_signs (h0 : (0:G) ∉ A) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hs : ∀ ω : Signs A, ∃ w : Evaluation G, 4*t*A.card ≤ ‖∑ x ∈ A, (eps ω x : ℂ) * w.val x‖) :
    ∃ Q ⊆ A, AddDissociated (Q : Set G) ∧ proportion (t^2/2) * A.card ≤ (Q.card : ℝ) := by
  apply large_subset h0 (by positivity)
  rw [show 6*(t^2/2) = 3*t^2 by ring]
  exact keys_lower ht ht' hs

end Arithmetic
end Sidon
end
end

-- Sidon.Forward
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

universe u

open Arithmetic

theorem analytic_bound (S : ℝ) (hS : 0 < S) :
    ∃ K : ℕ, 0 < K ∧ ∀ (H : Type u) [CommGroup H] [TopologicalSpace H]
      [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
      (Λ : Set (Additive (PontryaginDual H))), 0 ∉ Λ →
      (∀ B : Finset (Additive (PontryaginDual H)), (B : Set _) ⊆ Λ →
        ∀ c : Additive (PontryaginDual H) → ℂ, ∃ y : H,
          ∑ x ∈ B, ‖c x‖ ≤ S * ‖∑ x ∈ B, c x * (x.toMul y : ℂ)‖) →
      ∃ f : Additive (PontryaginDual H) → Fin K,
        ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  classical
  let t := 1 / (4*(S+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨K,hK,h⟩ := real_bound.{u} (proportion (t^2/2)) (proportion_pos (by positivity))
  refine ⟨K,hK,?_⟩
  intro H _ _ _ _ _ Λ h0 hΛ
  apply h _ Λ
  intro B hB
  refine from_signs (fun hx => h0 (hB hx)) ht ht' ?_
  intro ω
  obtain ⟨y,hy⟩ := hΛ B hB (fun x => (eps ω x : ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,eps_abs,sum_const,nsmul_eq_mul,mul_one] at hy
  let w : Evaluation (Additive (PontryaginDual H)) :=
    ⟨fun x => (x.toMul y : ℂ),fun _ => Circle.norm_coe _,rfl,fun _ _ => rfl⟩
  refine ⟨w,?_⟩
  have he : 4*t * (S+1) = 1 := by unfold t; field_simp
  change (B.card : ℝ) ≤ S * ‖∑ x ∈ B, (eps ω x : ℂ) * w.val x‖ at hy
  calc
    _ ≤ 4*t * ((S+1)*‖∑ x ∈ B, (eps ω x : ℂ) * w.val x‖) :=
      mul_le_mul_of_nonneg_left (hy.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (by positivity)
    _ = _ := by rw [←mul_assoc,he,one_mul]

end Sidon
end
end

-- Sidon.Haar
section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

abbrev Dual (H : Type*) [CommGroup H] [TopologicalSpace H] := Additive (PontryaginDual H)

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

def char (x : Dual H) (y : H) : ℂ := (x.toMul y : ℂ)

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma continuous_char (x : Dual H) : Continuous (char x) :=
  continuous_subtype_val.comp (map_continuous x.toMul)

omit [IsTopologicalGroup H] [CompactSpace H] in
@[simp] lemma norm_char (x : Dual H) (y : H) : ‖char x y‖ = 1 := Circle.norm_coe _

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma char_neg (x : Dual H) (y : H) : char (-x) y = conj (char x y) :=
  Circle.coe_inv_eq_conj _

def product (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) (y : H) : ℝ :=
  ∏ x ∈ Q, (1 + t * (z x * conj (char x y)).re)

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma continuous_product (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) :
    Continuous (product Q z t) := by
  unfold product
  exact continuous_finsetProd _ (fun x _ =>
    continuous_const.add (continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.mul (continuous_star.comp (continuous_char x))))))

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma product_nn (Q : Finset (Dual H)) {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (y : H) : 0 ≤ product Q z t y := by
  apply prod_nonneg
  intro x _
  have hx : ‖z x * conj (char x y)‖ ≤ 1 := by simpa using hz x
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hx)).1
  nlinarith

variable [MeasurableSpace H] [BorelSpace H]

abbrev mu (H : Type*) [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H] : Measure H :=
  Measure.haarMeasure ⊤

instance prob : IsProbabilityMeasure (mu H) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

lemma intC {f : H → ℂ} (hf : Continuous f) : Integrable f (mu H) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma intR {f : H → ℝ} (hf : Continuous f) : Integrable f (mu H) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def coeff (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) (a : Dual H) : ℂ :=
  ∫ y, char a y * (product Q z t y : ℂ) ∂mu H

lemma int_term (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) (a : Dual H) :
    Integrable (fun y => char a y * (product Q z t y : ℂ)) (mu H) :=
  intC ((continuous_char _).mul (Complex.continuous_ofReal.comp (continuous_product _ _ _)))

lemma coeff_zero (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) :
    coeff Q z t 0 = ((∫ y, product Q z t y ∂mu H : ℝ) : ℂ) := by
  simp only [coeff,show char (0 : Dual H) = fun _ => 1 from rfl,one_mul,integral_complex_ofReal]

variable [DecidableEq (Dual H)]

lemma coeff_empty (z : Dual H → ℂ) (t : ℝ) (a : Dual H) :
    coeff ∅ z t a = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [coeff_zero,product]
  have hx : ∃ x, char a x ≠ 1 := by
    by_contra! hn
    exact ha (Additive.toMul.injective (PontryaginDual.ext fun x => Subtype.ext (hn x)))
  obtain ⟨x,hx⟩ := hx
  have he := integral_mul_left_eq_self (μ := mu H) (char a) x
  have eq (y) : char a (x*y) = char a x * char a y := by
    simp [char,map_mul]
  simp_rw [eq] at he
  rw [integral_const_mul] at he
  simp only [coeff,product,prod_empty,Complex.ofReal_one,mul_one,ite_eq_right ha]
  by_contra hn
  exact hx ((mul_eq_right₀ hn).mp he)

lemma coeff_step {Q : Finset (Dual H)} {x : Dual H} (hx : x ∉ Q)
    (z : Dual H → ℂ) (t : ℝ) (a : Dual H) :
    coeff (insert x Q) z t a = coeff Q z t a + (t:ℂ)/2 *
      (z x * coeff Q z t (a-x) + conj (z x) * coeff Q z t (a+x)) := by
  let f (b : Dual H) (y : H) := char b y * (product Q z t y : ℂ)
  have fi (b) : Integrable (f b) (mu H) := int_term Q z t b
  have id (y : H) : char a y * (product (insert x Q) z t y : ℂ) =
      f a y + (t:ℂ)/2 * (z x * f (a-x) y + conj (z x) * f (a+x) y) := by
    have hp : product (insert x Q) z t y = (1+t*(z x * conj (char x y)).re)*product Q z t y :=
      prod_insert hx
    have he : char (a-x) y = char a y * conj (char x y) := by
      rw [sub_eq_add_neg,←char_neg]
      rfl
    have hh := Complex.add_conj (z x * conj (char x y))
    rw [map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at hh
    unfold f
    rw [hp,he,show char (a+x) y = char a y * char x y from rfl]
    push_cast
    linear_combination -(t:ℂ) / 2 * char a y * (product Q z t y : ℂ) * hh
  unfold coeff
  simp_rw [id]
  have h1 := (fi (a-x)).const_mul (z x)
  have h2 := (fi (a+x)).const_mul (conj (z x))
  have h3 : Integrable (fun y => z x * f (a-x) y + conj (z x) * f (a+x) y) (mu H) :=
    h1.add h2
  rw [integral_add (fi a) (h3.const_mul ((t:ℂ)/2)),integral_const_mul,
    integral_add h1 h2,integral_const_mul,integral_const_mul]

end Sidon.Riesz
end
end

-- Sidon.Mass
section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]
variable [MeasurableSpace H] [BorelSpace H]
variable [DecidableEq (Dual H)]

lemma support {Q : Finset (Dual H)} {z : Dual H → ℂ} {t : ℝ} {a : Dual H}
    (hn : coeff Q z t a ≠ 0) :
    ∃ E ⊆ Q, ∃ F ⊆ Q, ∑ x ∈ E, x = a + ∑ x ∈ F, x := by
  induction Q using Finset.induction_on generalizing a with
  | empty =>
    simp [coeff_empty] at hn
    exact ⟨∅,Finset.Subset.rfl,∅,Finset.Subset.rfl,by simp [hn]⟩
  | @insert x Q hx ih =>
    rw [coeff_step hx] at hn
    by_cases ha : coeff Q z t a ≠ 0
    · obtain ⟨E,hE,F,hF,he⟩ := ih ha
      exact ⟨E,hE.trans (subset_insert x Q),F,hF.trans (subset_insert x Q),he⟩
    by_cases hb : coeff Q z t (a-x) ≠ 0
    · obtain ⟨E,hE,F,hF,he⟩ := ih hb
      refine ⟨insert x E,insert_subset_insert x hE,F,hF.trans (subset_insert x Q),?_⟩
      rw [sum_insert (fun h => hx (hE h)),he]
      abel
    have hc : coeff Q z t (a+x) ≠ 0 := by
      intro hc
      simp [not_ne_iff.mp ha,not_ne_iff.mp hb,hc] at hn
    obtain ⟨E,hE,F,hF,he⟩ := ih hc
    refine ⟨E,hE.trans (subset_insert x Q),insert x F,insert_subset_insert x hF,?_⟩
    rw [sum_insert (fun h => hx (hF h)),he,add_assoc]

theorem unit_mass {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    (z : Dual H → ℂ) (t : ℝ) : coeff Q z t 0 = 1 := by
  induction Q using Finset.induction_on with
  | empty => simp [coeff_empty]
  | @insert x Q hx ih =>
    have aux (E F : Finset (Dual H)) (hE : E ⊆ Q) (hF : F ⊆ Q)
        (he : ∑ a ∈ E, a = x + ∑ a ∈ F, a) : False := by
      have eq : E = insert x F := hd (Finset.coe_subset.mpr (hE.trans (subset_insert x Q)))
        (Finset.coe_subset.mpr (insert_subset_insert x hF))
        (by dsimp only; rw [sum_insert (fun h => hx (hF h)),he])
      exact hx (hE (eq.symm ▸ mem_insert_self _ _))
    have h1 : coeff Q z t (0-x) = 0 := by
      by_contra hn
      obtain ⟨E,hE,F,hF,he⟩ := support hn
      apply aux F E hF hE
      rw [he]
      abel
    have h2 : coeff Q z t (0+x) = 0 := by
      rw [zero_add]
      by_contra hn
      obtain ⟨E,hE,F,hF,he⟩ := support hn
      exact aux E F hE hF he
    have hd' := hd.subset (Finset.coe_subset.mpr (subset_insert x Q))
    rw [coeff_step hx,ih hd',h1,h2]
    ring

lemma integral_product {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    (z : Dual H → ℂ) (t : ℝ) : (∫ y, product Q z t y ∂mu H) = 1 := by
  have h := unit_mass hd z t
  rw [coeff_zero] at h
  exact_mod_cast h

theorem test {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : H → ℂ) (hf : Continuous f) {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    ‖∫ y, f y * (product Q z t y : ℂ) ∂mu H‖ ≤ C := by
  apply le_trans (norm_integral_le_integral_norm _)
  have h1 := intC (hf.mul (Complex.continuous_ofReal.comp (continuous_product Q z t)))
  refine le_trans (integral_mono h1.norm ((intR (continuous_product Q z t)).const_mul C) ?_) ?_
  · intro y
    have he := product_nn Q hz ht ht' y
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (hb y) he
  · rw [integral_const_mul,integral_product hd,mul_one]

theorem coeff_le {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    (a : Dual H) : ‖coeff Q (fun _ => 1) 1 a‖ ≤ 1 :=
  test hd (fun _ => norm_one.le) zero_le_one le_rfl (char a)
    (continuous_char _) (fun y => (norm_char a y).le)

end Sidon.Riesz
end
end

-- Sidon.Remainder
section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]
variable [MeasurableSpace H] [BorelSpace H]
variable [DecidableEq (Dual H)]

def delta (a : Dual H) : ℂ := if a = 0 then 1 else 0

def linear (Q : Finset (Dual H)) (z : Dual H → ℂ) (a : Dual H) : ℂ :=
  ∑ x ∈ Q, (z x * delta (a-x) + conj (z x) * delta (a+x))

def major (Q : Finset (Dual H)) (a : Dual H) : ℝ := (coeff Q (fun _ => 1) 1 a).re

lemma major_step {Q : Finset (Dual H)} {x : Dual H} (hx : x ∉ Q) (a : Dual H) :
    major (insert x Q) a = major Q a + (major Q (a-x) + major Q (a+x))/2 := by
  unfold major
  rw [coeff_step hx]
  simp [div_eq_inv_mul]

omit [MeasurableSpace H] [BorelSpace H] [DecidableEq (Dual H)] in
lemma norm_step {u v w z : ℂ} {U V W t : ℝ} (ht : 0 ≤ t)
    (hz : ‖z‖ ≤ 1) (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ W) :
    ‖u + (t:ℂ)/2 * (z*v + conj z*w)‖ ≤ U + t*((V+W)/2) := by
  refine (norm_add_le _ _).trans (add_le_add hu ?_)
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    Complex.norm_ofNat,div_mul_eq_mul_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ ht
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_conj]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hv)
    ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hw)

lemma estimates {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (Q : Finset (Dual H)) (a : Dual H) :
    ‖coeff Q z t a‖ ≤ major Q a ∧
    ‖coeff Q z t a - delta a‖ ≤ t * major Q a ∧
    ‖coeff Q z t a - delta a - (t:ℂ)/2 * linear Q z a‖ ≤ t^2 * major Q a := by
  induction Q using Finset.induction_on generalizing a with
  | empty =>
    by_cases he : a = 0 <;> simp [major,coeff_empty,delta,he,linear,ht]
  | @insert x Q hx ih =>
    obtain ⟨ha,hb,hc⟩ := ih a
    obtain ⟨hm,hm',_⟩ := ih (a-x)
    obtain ⟨hp,hp',_⟩ := ih (a+x)
    rw [major_step hx,coeff_step hx]
    refine ⟨(norm_step ht (hz x) ha hm hp).trans ?_,?_,?_⟩
    · exact add_le_add le_rfl (mul_le_of_le_one_left
        (div_nonneg (add_nonneg ((norm_nonneg _).trans hm) ((norm_nonneg _).trans hp)) (by norm_num)) ht')
    · rw [add_sub_right_comm,mul_add t]
      exact norm_step ht (hz x) hb hm hp
    · have he : linear (insert x Q) z a =
          z x * delta (a-x) + conj (z x) * delta (a+x) + linear Q z a := sum_insert hx
      rw [he]
      have eq : coeff Q z t a + (t:ℂ)/2 *
            (z x*coeff Q z t (a-x) + conj (z x)*coeff Q z t (a+x)) - delta a -
            (t:ℂ)/2 * (z x * delta (a-x) + conj (z x) * delta (a+x) + linear Q z a) =
          (coeff Q z t a - delta a - (t:ℂ)/2 * linear Q z a) +
          (t:ℂ)/2 * (z x * (coeff Q z t (a-x) - delta (a-x)) +
            conj (z x) * (coeff Q z t (a+x) - delta (a+x))) := by ring
      rw [eq]
      exact (norm_step ht (hz x) hc hm' hp').trans (le_of_eq (by ring))

theorem remainder {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {a : Dual H} (ha : a ≠ 0) :
    ‖coeff Q z t a - (t:ℂ)/2 * linear Q z a‖ ≤ t^2 := by
  have he := (estimates hz ht ht' Q a).2.2
  rw [delta,ite_eq_right ha,sub_zero] at he
  exact he.trans (mul_le_of_le_one_right (sq_nonneg _)
    ((Complex.re_le_norm _).trans (coeff_le hd a)))

end Sidon.Riesz
end
end

-- Sidon.Test
section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]
variable [MeasurableSpace H] [BorelSpace H]
variable [DecidableEq (Dual H)]

def rotate (z : Dual H → ℂ) (x : Dual H) := Complex.I * z x

def oneSide (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) (a : Dual H) :=
  coeff Q z t a - Complex.I * coeff Q (rotate z) t a

omit [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H] in
lemma linear_diff (Q : Finset (Dual H)) (z : Dual H → ℂ) (a : Dual H) :
    linear Q z a - Complex.I * linear Q (rotate z) a =
      if a ∈ Q then 2 * z a else 0 := by
  unfold linear
  rw [Finset.mul_sum,←sum_sub_distrib]
  have he (x : Dual H) :
      z x * delta (a-x) + conj (z x) * delta (a+x) - Complex.I *
        (rotate z x * delta (a-x) + conj (rotate z x) * delta (a+x)) =
        if a = x then 2 * z x else 0 := by
    rw [rotate,map_mul,Complex.conj_I]
    have aux (b c : ℂ) : z x*b + conj (z x)*c - Complex.I *
        (Complex.I*z x*b + -Complex.I*conj (z x)*c) = 2 * z x * b := by
      linear_combination (conj (z x)*c - z x*b) * Complex.I_sq
    rw [aux]
    simp [delta,sub_eq_zero,mul_ite]
  simp_rw [he]
  rw [sum_ite_eq]

theorem approximate {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {a : Dual H} (ha : a ≠ 0) :
    ‖oneSide Q z t a - (if a ∈ Q then (t:ℂ) * z a else 0)‖ ≤ 2*t^2 := by
  have hr : ∀ x, ‖rotate z x‖ ≤ 1 := fun x => by simpa [rotate] using hz x
  have he : (if a ∈ Q then (t:ℂ) * z a else 0) =
      (t:ℂ)/2 * (linear Q z a - Complex.I*linear Q (rotate z) a) := by
    rw [linear_diff]
    split <;> ring
  rw [he,oneSide]
  have id (A B C D : ℂ) :
      A - Complex.I * B - (t:ℂ)/2*(C - Complex.I*D) =
      (A - (t:ℂ)/2*C) - Complex.I * (B - (t:ℂ)/2*D) := by ring
  rw [id,two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add (remainder hd hz ht ht' ha) (remainder hd hr ht ht' ha)

def fourier (B : Finset (Dual H)) (c : Dual H → ℂ) (y : H) := ∑ x ∈ B, c x * char x y

omit [MeasurableSpace H] [BorelSpace H] [DecidableEq (Dual H)] [IsTopologicalGroup H] [CompactSpace H] in
lemma continuous_fourier (B : Finset (Dual H)) (c : Dual H → ℂ) : Continuous (fourier B c) :=
  continuous_finsetSum B fun x _ => continuous_const.mul (continuous_char x)

theorem pairing {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {B : Finset (Dual H)}
    {c : Dual H → ℂ} {C : ℝ} (hb : ∀ y, ‖fourier B c y‖ ≤ C) :
    ‖∑ a ∈ B, c a * coeff Q z t a‖ ≤ C := by
  have hh := test hd hz ht ht' _ (continuous_fourier B c) hb
  have hi (a : Dual H) (_ : a ∈ B) :
      Integrable (fun y => c a * (char a y * (product Q z t y : ℂ))) (mu H) :=
    (int_term Q z t a).const_mul _
  simp only [fourier,Finset.sum_mul,mul_assoc] at hh
  rw [integral_finsetSum B hi] at hh
  simp_rw [integral_const_mul] at hh
  exact hh

theorem oneSide_bound {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {B : Finset (Dual H)}
    {c : Dual H → ℂ} {C : ℝ} (hb : ∀ y, ‖fourier B c y‖ ≤ C) :
    ‖∑ a ∈ B, c a * oneSide Q z t a‖ ≤ 2*C := by
  have hr : ∀ x, ‖rotate z x‖ ≤ 1 := fun x => by simpa [rotate] using hz x
  simp only [oneSide,mul_sub,sum_sub_distrib,mul_left_comm _ Complex.I,←Finset.mul_sum]
  rw [two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add (pairing hd hz ht ht' hb) (pairing hd hr ht ht' hb)

end Sidon.Riesz
end
end

-- Sidon.Union
section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

lemma phase (c : ℂ) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ c*z = (‖c‖ : ℂ) := by
  by_cases h : c = 0
  · exact ⟨0,by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨conj c / (‖c‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self hn]
  · rw [←mul_div_assoc,Complex.mul_conj',sq,mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hn)]

theorem one_part {B Q : Finset (Dual H)} (h0 : 0 ∉ B) (hQ : Q ⊆ B)
    (hd : AddDissociated (Q : Set (Dual H))) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {c : Dual H → ℂ} {C : ℝ} (hb : ∀ y, ‖fourier B c y‖ ≤ C) :
    t * (∑ x ∈ Q, ‖c x‖) ≤ 2*C + (∑ x ∈ B, ‖c x‖) * (2*t^2) := by
  classical
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  choose z hz he using fun x => phase (c x)
  let v (x : Dual H) := if x ∈ Q then (t:ℂ)*z x else 0
  have hm : t * (∑ x ∈ Q, ‖c x‖) = ‖∑ x ∈ B, c x * v x‖ := by
    have hh (x : Dual H) : c x * v x = if x ∈ Q then (t:ℂ) * (‖c x‖ : ℂ) else 0 := by
      unfold v
      split
      · rw [mul_left_comm,he]
      · simp
    simp_rw [hh]
    rw [sum_ite_mem,inter_eq_right.mpr hQ,←Finset.mul_sum,←Complex.ofReal_sum,
      norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  rw [hm]
  refine (norm_le_norm_add_norm_sub (∑ x ∈ B, c x * oneSide Q z t x) _).trans
    (add_le_add (oneSide_bound hd hz ht ht' hb) ?_)
  rw [←sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro x hx
  rw [←mul_sub,norm_mul]
  have hn : x ≠ 0 := fun e => h0 (e ▸ hx)
  exact mul_le_mul_of_nonneg_left (approximate hd hz ht ht' hn) (norm_nonneg _)

omit [IsTopologicalGroup H] in
theorem max_point (B : Finset (Dual H)) (c : Dual H → ℂ) :
    ∃ y, ∀ u, ‖fourier B c u‖ ≤ ‖fourier B c y‖ := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_fourier B c).norm.continuousOn
  exact ⟨y,fun u => hy (Set.mem_univ u)⟩

theorem union_estimate {B : Finset (Dual H)} (h0 : 0 ∉ B)
    {K : ℕ} (f : Dual H → Fin K)
    (hd : ∀ j, AddDissociated {x | x ∈ B ∧ f x = j})
    (c : Dual H → ℂ) :
    ∃ y, (∑ x ∈ B, ‖c x‖) ≤ 16*((K:ℝ)+1)^2 * ‖fourier B c y‖ := by
  classical
  obtain ⟨y,hy⟩ := max_point B c
  let t := 1/(4*((K:ℝ)+1))
  have hp : 0 < t := by unfold t; positivity
  have ht : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  let C := ‖fourier B c y‖
  let S := ∑ x ∈ B, ‖c x‖
  have hC : 0 ≤ C := norm_nonneg _
  have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have h (j : Fin K) : t * (∑ x ∈ B with f x = j, ‖c x‖) ≤ 2*C + S*(2*t^2) := by
    apply one_part h0 (filter_subset _ _) _ hp.le ht hy
    simpa using hd j
  have hh := sum_le_sum (s := univ) (fun j _ => h j)
  rw [←Finset.mul_sum,sum_fiberwise,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hle : t*S ≤ ((K:ℝ)+1)*(2*C+S*(2*t^2)) :=
    hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨y,?_⟩
  change S ≤ 16*((K:ℝ)+1)^2*C
  unfold t at hle
  have hk : 0 < (K:ℝ)+1 := by positivity
  field_simp at hle
  linarith

end Sidon.Riesz
end
end

-- Dichotomy.SidonBridge
section
noncomputable section
open Finset MeasureTheory
open scoped ComplexConjugate BigOperators
namespace Green411

lemma diss_image {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Nonempty A] {s : Set A} (f : A →+ B) (hf : Function.Injective f)
    (hs : AddDissociated s) : AddDissociated (f '' s) := by
  classical
  let g := Function.invFun f
  have hgf : Function.LeftInverse g f := Function.leftInverse_invFun hf
  have hfg : ∀ x ∈ f '' s, f (g x) = x := by
    rintro _ ⟨x, _, rfl⟩
    rw [hgf x]
  have lift (t : Finset B) (ht : (t : Set B) ⊆ f '' s) :
      ((t.image g : Finset A) : Set A) ⊆ s ∧ (t.image g).image f = t := by
    constructor
    · intro x hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hx
      obtain ⟨a,ha,he⟩ := ht hb
      rwa [← he, hgf a]
    · rw [image_image]
      exact (image_congr (g := id) (fun b hb => hfg b (ht hb))).trans image_id
  intro t ht u hu he
  obtain ⟨ht',htf⟩ := lift t ht
  obtain ⟨hu',huf⟩ := lift u hu
  have hh : t.image g = u.image g := by
    apply hs ht' hu'
    apply hf
    rw [map_sum, map_sum]
    change (∑ x ∈ t.image g, f x) = ∑ x ∈ u.image g, f x
    have h1 := sum_image (f := fun x : B => x) (s := t.image g) hf.injOn
    have h2 := sum_image (f := fun x : B => x) (s := u.image g) hf.injOn
    rw [htf] at h1
    rw [huf] at h2
    exact h1.symm.trans (he.trans h2)
  exact htf.symm.trans ((congrArg (Finset.image f) hh).trans huf)

abbrev GroupT := Multiplicative T
abbrev DualT := Sidon.Riesz.Dual GroupT

def embed : ℤ →+ DualT where
  toFun n := Additive.ofMul (show PontryaginDual GroupT from
    (show GroupT →ₜ* Circle from {
      toFun := fun x => AddCircle.toCircle (n • x.toAdd)
      map_one' := by change AddCircle.toCircle (n • (0:T)) = 1; simp
      map_mul' := by
        intro a b
        change AddCircle.toCircle (n • (a.toAdd + b.toAdd)) = _
        rw [smul_add, AddCircle.toCircle_add]
      continuous_toFun := AddCircle.continuous_toCircle.comp
        ((continuous_zsmul n).comp continuous_toAdd)
    }))
  map_zero' := by
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    change AddCircle.toCircle ((0:ℤ) • x.toAdd) = 1
    simp
  map_add' := by
    intro n m
    apply Additive.toMul.injective
    apply PontryaginDual.ext
    intro x
    change AddCircle.toCircle ((n+m) • x.toAdd) =
      AddCircle.toCircle (n • x.toAdd) * AddCircle.toCircle (m • x.toAdd)
    rw [add_smul, AddCircle.toCircle_add]

@[simp] lemma embed_apply (n : ℤ) (x : GroupT) :
    Sidon.Riesz.char (embed n) x = χ n x.toAdd := rfl

lemma embed_inj : Function.Injective embed := by
  intro n m h
  by_contra hn
  have hp (x : T) : χ n x = χ m x :=
    congrArg (fun a : DualT => Sidon.Riesz.char a (Multiplicative.ofAdd x)) h
  have he := orthog n m
  simp [hp, hn] at he

lemma coeff_bound {s : Finset ℤ} {c : ℤ → ℂ} {B : ℝ} (hb : ∀ x, ‖poly s c x‖ ≤ B)
    {n : ℤ} (hn : n ∈ s) : ‖c n‖ ≤ B := by
  have he : (∫ x, poly s c x * conj (χ n x) ∂H) = c n := by
    unfold poly
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [integral_finsetSum _ (fun i _ => int_cont (by have fχ := cont_χ; have fr := cont_raw; have fp := cont_poly; fun_prop))]
    simp_rw [integral_const_mul, orthog]
    simp [hn]
  rw [← he]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hi : (∫ _ : T, B ∂H) = B := by simp
  exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
    (integrable_const B) (Filter.Eventually.of_forall fun x => by simpa using hb x)).trans_eq hi

lemma sid_adjoin_zero {E : Set ℤ} (h : Sid (E \ {0})) : Sid E := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨2*C+1, by positivity, ?_⟩
  intro s hs c
  obtain ⟨x,hx⟩ := max_poly s c
  refine ⟨x,?_⟩
  by_cases hz : (0 : ℤ) ∈ s
  · have hb := coeff_bound hx hz
    obtain ⟨y,hy⟩ := h (s.erase 0) (by
      intro i hi
      obtain ⟨hi',hi''⟩ := mem_erase.mp hi
      exact ⟨hs hi'',hi'⟩) c
    have hp : poly (s.erase 0) c y = poly s c y - c 0 := by
      unfold poly
      rw [← sum_erase_add _ _ hz]
      simp
    have hn := (norm_sub_le (poly s c y) (c 0)).trans (add_le_add (hx y) hb)
    rw [hp] at hy
    rw [← sum_erase_add _ _ hz]
    linarith only [hy,hb,mul_le_mul_of_nonneg_left hn hC.le]
  · obtain ⟨y,hy⟩ := h s (by
      intro i hi
      refine ⟨hs hi,?_⟩
      change i ≠ 0
      rintro rfl
      contradiction) c
    exact hy.trans (mul_le_mul (by linarith) (hx _) (norm_nonneg _) (by positivity))

theorem sid_of_density {E : Set ℤ} {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ s : Finset ℤ, (s : Set ℤ) ⊆ E \ {0} → ∃ Q ⊆ s,
      AddDissociated (Q : Set ℤ) ∧ δ * s.card ≤ (Q.card : ℝ)) : Sid E := by
  classical
  obtain ⟨K,hK,hs⟩ := Sidon.real_bound.{0} δ hδ
  obtain ⟨f,hf⟩ := hs ℤ (E \ {0}) hd
  apply sid_adjoin_zero
  refine ⟨16*((K:ℝ)+1)^2, by positivity, ?_⟩
  intro s hsub c
  let g := Function.extend embed f (fun _ => ⟨0,hK⟩)
  let d := Function.extend embed c (fun _ => 0)
  have hz : (0:DualT) ∉ s.image embed := by
    intro hh
    obtain ⟨n,hn,he⟩ := mem_image.mp hh
    exact (hsub hn).2 (embed_inj (he.trans (map_zero embed).symm))
  have hg (j : Fin K) : AddDissociated {x | x ∈ s.image embed ∧ g x = j} := by
    apply AddDissociated.subset _ (diss_image embed embed_inj (hf j))
    rintro x ⟨hx,he⟩
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hx
    refine ⟨n,⟨hsub hn,?_⟩,rfl⟩
    exact (embed_inj.extend_apply f _ n).symm.trans he
  obtain ⟨y,hy⟩ := Sidon.Riesz.union_estimate hz g hg d
  refine ⟨y.toAdd,?_⟩
  simp only [Sidon.Riesz.fourier, sum_image embed_inj.injOn, d,
    embed_inj.extend_apply, embed_apply] at hy
  exact hy

end Green411
end
end

-- Dichotomy.Local
section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

lemma sum_represent (g : ℕ → T → ℂ) (hg : ∀ i, Continuous (g i))
    (hs : Summable (fun i => ∫ x, ‖g i x‖ ∂H)) :
    ∃ G : T → ℂ, Integrable G H ∧ ∀ n,
      fourierCoeff G n = ∑' i, fourierCoeff (g i) n := by
  let G (x : T) := ∑' i, g i x
  have he (n : ℤ) : fourierCoeff G n = ∑' i, fourierCoeff (g i) n := by
    have hu : Summable fun i => ∫ x, ‖χ (-n) x * g i x‖ ∂H := by
      simpa only [norm_mul, norm_χ, one_mul] using hs
    have hh := integral_tsum_of_summable_integral_norm
      (μ := H) (F := fun i x => χ (-n) x * g i x)
      (fun i => int_cont ((cont_χ _).mul (hg i))) hu
    simp_rw [int_fourier, G, ← tsum_mul_left]
    exact hh.symm
  by_cases h : ∀ n, fourierCoeff G n = 0
  · exact ⟨0, integrable_zero _ _ _, fun n => by rw [← he, h]; simp [int_fourier]⟩
  push Not at h
  obtain ⟨n,hn⟩ := h
  rw [int_fourier] at hn
  have hi := Integrable.of_integral_ne_zero hn
  have hnorm := hi.norm
  simp only [norm_mul, norm_χ, one_mul] at hnorm
  exact ⟨G, hnorm.mono' (Measurable.tsum (fun i => (hg i).measurable)).aestronglyMeasurable
    (Eventually.of_forall fun _ => le_rfl), he⟩

def LocalBound (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∃ (δ M : ℝ), 0 < δ ∧ 0 < M ∧ ∀ v : ℤ → ℝ, RealTest v δ → TestBound E (F ∘ v) M

private def Violates (E : Set ℤ) (F : ℝ → ℂ) (i : ℕ) (g : T → ℂ) (U : Finset ℤ) : Prop :=
  Continuous g ∧ (∫ x, ‖g x‖ ∂H) ≤ (1/2:ℝ)^i ∧
  (∀ n ∉ U, fourierCoeff g n = 0) ∧ (∀ n, (fourierCoeff g n).im = 0) ∧
  ¬TestBound (E ∩ (U : Set ℤ)) (fun n => F (fourierCoeff g n).re) (i+1)

private lemma bad_block {E : Set ℤ} {F : ℝ → ℂ}
    (hbad : ∀ W : Finset ℤ, ¬ LocalBound (E \ (W : Set ℤ)) F) (i : ℕ) (W : Finset ℤ) :
    ∃ (g : T → ℂ) (U : Finset ℤ), Disjoint U W ∧ Violates E F i g U := by
  let δ : ℝ := (1/2:ℝ)^i / (2 + W.card)
  have hδ : 0 < δ := by unfold δ; positivity
  have hf := hbad W
  unfold LocalBound TestBound at hf
  push Not at hf
  obtain ⟨v,hv,s,hs,c,b,hb,hc,hm⟩ := hf δ (i+1) hδ (by positivity)
  have hd : Disjoint s W := disjoint_left.mpr fun n hn => (hs hn).2
  obtain ⟨g,U,hg,hgu,hu,hd',hin,hout,hr⟩ := interpolate_block hv hδ.le s W hd
  refine ⟨g,U,hd',hg,hgu.trans_eq ?_,hout,hr,?_⟩
  · unfold δ
    field_simp
  · intro h
    have h' := h s (fun n hn => ⟨(hs hn).1,hu hn⟩) c b hb hc
    exact hm.not_ge ((sum_congr (s₂ := s)
      (g := fun n => c n * F (fourierCoeff g n).re)
      (f := fun n => c n * F (v n)) rfl (fun n hn => by rw [hin n hn]; simp)) ▸ h')

def WeakActs (E : Set ℤ) (F : ℝ → ℂ) : Prop :=
  ∀ u : ℤ → ℝ, (∃ f : T → ℂ, Integrable f H ∧ ∀ n ∈ E, fourierCoeff f n = u n) →
    ∃ M, TestBound E (F ∘ u) M

lemma Operates.weak {E : Set ℤ} {F : ℝ → ℂ} (hop : Operates E F) : WeakActs E F := by
  intro u hu
  obtain ⟨g,hg,hg'⟩ := hop u hu
  exact ⟨_,bound_coeff hg hg'⟩

theorem operate_tail_weak {E : Set ℤ} {F : ℝ → ℂ} (hop : WeakActs E F) :
    ∃ W : Finset ℤ, LocalBound (E \ (W : Set ℤ)) F := by
  by_contra! hbad
  choose g U hdis hproperties using bad_block hbad
  let W : ℕ → Finset ℤ := Nat.rec ∅ (fun i w => w ∪ U i w)
  have hW (i : ℕ) : W (i+1) = W i ∪ U i (W i) := rfl
  have hmono : Monotone W := monotone_nat_of_le_succ (fun i => by
    rw [hW]; exact subset_union_left)
  let A (i : ℕ) := U i (W i)
  let f (i : ℕ) := g i (W i)
  have hp (i : ℕ) : Violates E F i (f i) (A i) := hproperties i _
  have dis (i j : ℕ) (hij : i < j) : Disjoint (A i) (A j) := by
    have hsubset : A i ⊆ W (i+1) := by rw [hW]; exact subset_union_right
    exact (hdis j (W j)).symm.mono_left (hsubset.trans (hmono hij))
  have hs : Summable (fun i => ∫ x, ‖f i x‖ ∂H) :=
    Summable.of_nonneg_of_le (fun i => integral_nonneg (fun _ => norm_nonneg _))
      (fun i => (hp i).2.1) summable_geometric_two
  obtain ⟨G,hG,he⟩ := sum_represent f (fun i => (hp i).1) hs
  let v (n : ℤ) := ∑' i, (fourierCoeff (f i) n).re
  have hv (n : ℤ) : fourierCoeff G n = (v n : ℂ) := by
    rw [he, show (v n : ℂ) = _ from Complex.ofReal_tsum _]
    apply tsum_congr
    intro i
    exact (Complex.re_add_im _).symm.trans (by simp [(hp i).2.2.2.1 n])
  obtain ⟨M,hb⟩ := hop v ⟨G,hG, fun n _ => hv n⟩
  obtain ⟨i,hi⟩ := exists_nat_gt M
  apply (hp i).2.2.2.2
  apply ((hb.restrict (Set.inter_subset_left (t := (A i : Set ℤ)))).mono
    (show M ≤ i+1 by linarith)).congr
  intro n hn
  change F (∑' j, (fourierCoeff (f j) n).re) = _
  rw [tsum_eq_single i]
  intro j hj
  have hd : Disjoint (A i) (A j) :=
    (lt_or_gt_of_ne hj).elim (fun h => (dis j i h).symm) (dis i j)
  rw [(hp j).2.2.1 n (disjoint_left.mp hd hn.2), Complex.zero_re]

theorem operate_tail {E : Set ℤ} {F : ℝ → ℂ} (hop : Operates E F) :
    ∃ W : Finset ℤ, LocalBound (E \ (W : Set ℤ)) F := operate_tail_weak hop.weak

lemma finite_sid {E : Set ℤ} (he : E.Finite) : Sid E := by
  refine ⟨he.toFinset.card+1, by positivity, ?_⟩
  intro s hs c
  obtain ⟨x,hx⟩ := max_poly s c
  have hh : (s.card : ℝ) ≤ he.toFinset.card := by
    exact_mod_cast card_le_card (show s ⊆ he.toFinset from fun i hi =>
      he.mem_toFinset.mpr (hs hi))
  refine ⟨x,(sum_le_sum (fun i hi => coeff_bound hx hi)).trans ?_⟩
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

lemma finite_extension {E : Set ℤ} (W : Finset ℤ) (h : Sid (E \ (W : Set ℤ))) : Sid E := by
  obtain ⟨C,hC,h⟩ := h
  refine ⟨(C+1)*(W.card+1),by positivity,?_⟩
  intro s hs c
  obtain ⟨x,hx⟩ := max_poly s c
  have hb (y : T) : poly (s ∩ W) c y + poly (s \ W) c y = poly s c y :=
    sum_inter_add_sum_sdiff s W _
  have hbound : ∑ i ∈ s ∩ W, ‖c i‖ ≤ W.card * ‖poly s c x‖ := by
    apply (sum_le_sum (s := s ∩ W) (fun i hi => coeff_bound hx (mem_inter.mp hi).1)).trans
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card inter_subset_right)
      (norm_nonneg _)
  have hsub : ((s \ W : Finset ℤ) : Set ℤ) ⊆ E \ (W : Set ℤ) :=
    fun i hi => ⟨hs (Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hi).2⟩
  obtain ⟨y,hy⟩ := h _ hsub c
  have hpoly : ‖poly (s \ W) c y‖ ≤ (W.card+1)*‖poly s c x‖ := by
    rw [eq_sub_of_add_eq' (hb y)]
    linarith only [norm_sub_le (poly s c y) (poly (s ∩ W) c y), hx y,
      (poly_bound (s ∩ W) c y).trans hbound]
  refine ⟨x,?_⟩
  rw [← sum_inter_add_sum_sdiff s W]
  linarith only [hbound,hy,mul_le_mul_of_nonneg_left hpoly hC.le,norm_nonneg (poly s c x)]

end Green411
end
end

-- Dichotomy.Continuity
section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators
namespace Green411

lemma RealTest.constant (a : ℝ) : RealTest (fun _ => a) |a| := by
  simpa [RealTest] using (TestBound.one Set.univ).scaled (a : ℂ)

lemma RealTest.two_values (A : Finset ℤ) (x y : ℝ) :
    RealTest (fun n => if n ∈ A then y else x) (|x| + |y-x| * A.card) := by
  let c : ℤ → ℂ := fun _ => 1
  have hp : TestBound Set.univ (fun n => if n ∈ A then (1:ℂ) else 0) A.card := by
    have hu := bound_coeff (E := Set.univ) (int_cont (cont_poly A c))
      (v := fun n => if n ∈ A then (1:ℂ) else 0) (fun i _ => coeff_poly _ _ _)
    apply hu.mono
    have ht (z : T) : ‖poly A c z‖ ≤ (A.card : ℝ) := by simpa [c] using poly_bound A c z
    simpa using integral_mono (μ := H) (int_cont (cont_poly A c).norm) (integrable_const _) ht
  have h := TestBound.add (RealTest.constant x) (hp.scaled ((y-x : ℝ) : ℂ))
  rw [Complex.norm_real,Real.norm_eq_abs] at h
  apply h.congr
  intro i _
  by_cases hi : i ∈ A <;> simp [hi]

private lemma parts_real (s : Finset ℤ) (f : ℤ → ℝ) (D : ℝ)
    (h : ∀ A ⊆ s, |∑ n ∈ A, f n| ≤ D) : ∑ i ∈ s, |f i| ≤ 2*D := by
  let P (n : ℤ) := 0 ≤ f n
  let : DecidablePred P := fun i => inferInstanceAs (Decidable (0 ≤ f i))
  have hp := (abs_le.mp (h _ (filter_subset P s))).2
  have hn := (abs_le.mp (h _ (filter_subset (fun i => ¬P i) s))).1
  rw [← sum_filter_add_sum_filter_not s P]
  have h1 : (∑ i ∈ s with P i, |f i|) = ∑ i ∈ s with P i, f i :=
    sum_congr rfl fun i hi => abs_of_nonneg (mem_filter.mp hi).2
  have h2 : (∑ i ∈ s with ¬P i, |f i|) = -(∑ i ∈ s with ¬P i, f i) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i hi
    exact abs_of_neg (lt_of_not_ge (mem_filter.mp hi).2)
  rw [h1,h2]
  linarith

lemma parts_complex (s : Finset ℤ) (c : ℤ → ℂ) (D : ℝ)
    (h : ∀ A ⊆ s, ‖∑ n ∈ A, c n‖ ≤ D) : ∑ i ∈ s, ‖c i‖ ≤ 4*D := by
  have hr := parts_real s (fun n => (c n).re) D (fun A hA => by
    rw [← Complex.re_sum]; exact (Complex.abs_re_le_norm _).trans (h A hA))
  have hi := parts_real s (fun n => (c n).im) D (fun A hA => by
    rw [← Complex.im_sum]; exact (Complex.abs_im_le_norm _).trans (h A hA))
  refine (sum_le_sum (fun i _ => Complex.norm_le_abs_re_add_abs_im (c i))).trans ?_
  rw [sum_add_distrib]
  linarith

theorem continuity_small {E : Set ℤ} {F : ℝ → ℂ} {M δ x : ℝ} (hE : ¬Sid E)
    (hm : 0 < M) (hop : ∀ u, RealTest u δ → TestBound E (F ∘ u) M) (hx : |x| < δ) :
    ContinuousAt F x := by
  by_contra hn
  rw [Metric.continuousAt_iff] at hn
  push Not at hn
  obtain ⟨ε,hε,hbad⟩ := hn
  apply hE
  refine ⟨4*(2*M/ε),by positivity,?_⟩
  intro s hs c
  obtain ⟨t,ht⟩ := max_poly s c
  let B := ‖poly s c t‖
  have hb : 0 ≤ B := norm_nonneg _
  have hx' := hop (fun _ => x) (TestBound.mono (RealTest.constant x) hx.le)
  refine ⟨t,?_⟩
  rw [mul_assoc]
  apply parts_complex
  intro A hA
  obtain ⟨y,hy,hFy⟩ := hbad ((δ-|x|)/(A.card+1)) (by
    exact div_pos (sub_pos.mpr hx) (by positivity))
  rw [Real.dist_eq,lt_div_iff₀ (by positivity)] at hy
  rw [dist_eq_norm] at hFy
  have hv := hop (fun n => if n ∈ A then y else x)
    (TestBound.mono (RealTest.two_values A x y) (by linarith [abs_nonneg (y-x)]))
  have h1 := hv s hs c B hb ht
  have h2 := hx' s hs c B hb ht
  have hh := (norm_sub_le _ _).trans (add_le_add h1 h2)
  rw [← sum_sub_distrib] at hh
  have he : (∑ i ∈ s, (c i * (F ∘ (fun n => if n ∈ A then y else x)) i -
      c i * (F ∘ (fun _ => x)) i)) = (∑ i ∈ A, c i) * (F y - F x) := by
    rw [Finset.sum_mul, ← inter_eq_right.mpr hA, ← sum_ite_mem]
    apply sum_congr rfl
    intro n hn
    by_cases h : n ∈ A <;> simp [mul_sub,h,hn]
  rw [he, norm_mul] at hh
  have ht' := (mul_le_mul_of_nonneg_left hFy (norm_nonneg _)).trans hh
  change _ ≤ 2*M/ε*B
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  linarith

end Green411
end
end

-- Dichotomy.Decay
section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators Real
namespace Green411

def argPoint (x : ℝ) : T := ((x / (2 * π) : ℝ) : T)

lemma χ_argPoint (n : ℤ) (x : ℝ) :
    χ n (argPoint x) = Complex.exp (n * (x : ℂ) * Complex.I) := by
  unfold argPoint
  rw [χ_real, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  congr 1
  field_simp

lemma Im_argPoint (x : ℝ) : (χ 1 (argPoint x)).im = Real.sin x := by
  rw [χ_argPoint, Int.cast_one, one_mul, Complex.exp_ofReal_mul_I_im]

lemma repr_argPoint (x : T) : ∃ t : ℝ, x = argPoint t := by
  induction x using QuotientAddGroup.induction_on with
  | _ y =>
    refine ⟨y*(2*π),?_⟩
    unfold argPoint
    rw [mul_div_cancel_right₀ _ (by positivity)]

lemma abs_cast_eq (n : ℤ) : |(n : ℝ)| = (n.natAbs : ℝ) := by
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

lemma summable_exp_int {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℤ => Real.exp (-c * n.natAbs)) := by
  have hh := summable_geometric_of_lt_one (Real.exp_pos (-c)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa [← Real.exp_nat_mul,mul_comm] using hh

theorem analytic_decay (g : C(T,ℂ)) {M η : ℝ} (hm : 0 ≤ M) (hη : 0 < η)
    (hc : ∀ n : ℤ, ‖fourierCoeff g n‖ ≤ M*Real.exp (-η*n.natAbs)) :
    AnalyticAt ℝ (fun x => g (argPoint x)) 0 := by
  let c := fourierCoeff g
  let v (n : ℤ) (w : ℂ) := c n * Complex.exp (n*w*Complex.I)
  let r := η / 2
  have hr : 0 < r := by unfold r; positivity
  have hu := (summable_exp_int hr).mul_left M
  have hbound (n : ℤ) (w : ℂ) (hw : w ∈ Metric.ball (0:ℂ) r) :
      ‖v n w‖ ≤ M * Real.exp (-r*n.natAbs) := by
    have hw' : ‖w‖ < r := by simpa [Metric.mem_ball] using hw
    have he : ((n:ℂ)*w*Complex.I).re ≤ (n.natAbs : ℝ)*r := by
      refine (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans ?_)
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_intCast,abs_cast_eq]
      exact mul_le_mul_of_nonneg_left hw'.le (by positivity)
    unfold v
    rw [norm_mul, Complex.norm_exp]
    refine (mul_le_mul (hc n) (Real.exp_le_exp.mpr he) (Real.exp_pos _).le (by positivity)).trans ?_
    rw [mul_assoc, ← Real.exp_add, show -η * (n.natAbs : ℝ) + n.natAbs*r = -r*n.natAbs by
      unfold r; ring]
  have hd : DifferentiableOn ℂ (fun w => ∑' n : ℤ, v n w) (Metric.ball (0:ℂ) r) :=
    Complex.differentiableOn_tsum_of_summable_norm hu
      (fun i => (show Differentiable ℂ (v i) by unfold v; fun_prop).differentiableOn)
      Metric.isOpen_ball hbound
  have ha := hd.analyticAt (Metric.ball_mem_nhds (0:ℂ) hr)
  have hc' : Summable c := (Summable.of_norm_bounded ((summable_exp_int hη).mul_left M) hc)
  have hreal : AnalyticAt ℝ (fun w : ℂ => ∑' n : ℤ, v n w) 0 :=
    ha.restrictScalars
  apply (hreal.comp_of_eq (Complex.ofRealCLM.analyticAt 0) (by simp)).congr
  filter_upwards with x
  have he := (has_pointwise_sum_fourier_series_of_summable (f := g) hc' (argPoint x)).tsum_eq
  change (∑' n, c n * χ n (argPoint x)) = _ at he
  simp_rw [χ_argPoint] at he
  exact he

theorem analytic_sine_chart {F : ℝ → ℂ} {a : ℝ} (ha : 0 < a) {g : C(T,ℂ)}
    (hg : ∀ t, g t = F (a * (χ 1 t).im)) {M η : ℝ} (hm : 0 ≤ M) (hη : 0 < η)
    (hc : ∀ n : ℤ, ‖fourierCoeff g n‖ ≤ M * Real.exp (-η * n.natAbs)) :
    AnalyticAt ℝ F 0 := by
  have h := analytic_decay g hm hη hc
  simp_rw [hg,Im_argPoint] at h
  have hp : AnalyticAt ℝ (fun t => a * Real.sin t) 0 :=
    analyticAt_const.fun_mul Real.analyticAt_sin
  have hd := ((Real.hasDerivAt_sin 0).const_mul a).deriv
  have hn : deriv (fun t => a * Real.sin t) 0 ≠ 0 := by simpa [hd] using ha.ne'
  have hu := (analyticAt_comp_iff_of_deriv_ne_zero (g := F) hp hn).mp h
  simpa using hu

end Green411
end
end

-- Dichotomy.Slow
section
noncomputable section
open Finset MeasureTheory Filter Topology
open scoped ComplexConjugate BigOperators Real
namespace Green411

def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*Complex.I)
@[simp] lemma phase_norm (x : ℝ) : ‖phase x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase,add_mul,Complex.exp_add]
@[simp] lemma phase_zero : phase 0 = 1 := by simp [phase]

def Rate (E : Set ℤ) (m : ℕ) (γ : ℝ) : Prop :=
  ∀ u : ℤ → ℝ, RealTest u m → TestBound E (fun n => phase (u n)) (Real.exp (γ*m))

def Slow (E : Set ℤ) : Prop :=
  ∀ γ : ℝ, 0 < γ → ∀ N : ℕ, ∃ m : ℕ, N ≤ m ∧ Rate E m γ

variable {E : Set ℤ} {F : ℝ → ℂ} {M δ a : ℝ}

lemma RealTest.scale {u : ℤ → ℝ} (h : RealTest u M) (b : ℝ) :
    RealTest (fun i => b*u i) (|b| * M) := by
  simpa [RealTest] using TestBound.scaled h (b : ℂ)

lemma RealTest.unit_div {u : ℤ → ℝ} {k : ℤ} (h : RealTest u k.natAbs) (hk : k ≠ 0) :
    RealTest (fun i => u i / (k:ℝ)) 1 := by
  have hn := Int.natAbs_ne_zero.mpr hk
  have hh := h.scale (k:ℝ)⁻¹
  rw [abs_inv, abs_cast_eq, inv_mul_cancel₀ (by exact_mod_cast hn)] at hh
  simpa only [div_eq_mul_inv, mul_comm (k:ℝ)⁻¹] using hh

lemma shifted_coeff (g : C(T,ℂ)) (k : ℤ) (x : T) :
    (∫ t, χ (-k) t * g (t + x) ∂H) = χ k x * fourierCoeff g k := by
  rw [int_fourier,
    ← integral_add_right_eq_self (μ := H) (fun t => χ (-k) t * g t) x,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [χ_plus, χ_neg, χ_neg]
  linear_combination (norm := ring) -(conj (χ k t) * g (t + x)) * χ_conj k x

lemma phase_coeff_bound (hop : ∀ u, RealTest u δ → TestBound E (F ∘ u) M)
    (ha : 0 < a) (ha' : a * Real.exp 1 ≤ δ)
    (g : C(T,ℂ)) (hg : ∀ t, g t = F (a * (χ 1 t).im))
    (k : ℤ) (hk : k ≠ 0) (u : ℤ → ℝ) (hu : RealTest u k.natAbs) :
    TestBound E (fun i => phase (u i) * fourierCoeff g k) M := by
  intro s hs c b hb hc
  let ψ (i : ℤ) := argPoint (u i / (k:ℝ))
  have hi (i : ℤ) :
      phase (u i) * fourierCoeff g k = ∫ t, χ (-k) t * g (t + ψ i) ∂H := by
    rw [shifted_coeff, show ψ i = _ from rfl, χ_argPoint]
    have hn : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    rw [Complex.ofReal_div, Complex.ofReal_intCast, mul_div_cancel₀ _ hn]
    rfl
  simp_rw [hi, ← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ => int_cont (by have fχ := cont_χ; have fr := cont_raw; have fp := cont_poly; fun_prop))]
  suffices hh : ∀ t : T, ‖∑ i ∈ s, c i * (χ (-k) t * g (t + ψ i))‖ ≤ M*b by
    simpa using norm_integral_le_of_norm_le_const (μ := H) (Eventually.of_forall hh)
  intro t
  obtain ⟨x,hx⟩ := repr_argPoint t
  let v (i : ℤ) := a * Real.sin (u i/(k:ℝ) + x)
  have hv : RealTest v δ := by
    have hu' : RealTest (fun i => Real.sin (u i / (k:ℝ) + x)) (Real.exp 1) :=
      TestBound.sin_shift (hu.unit_div hk) x
    exact TestBound.mono (hu'.scale a) (by rwa [abs_of_pos ha])
  have he (i : ℤ) : g (t+ψ i) = (F ∘ v) i := by
    rw [hg, hx, χ_plus, χ_argPoint]
    unfold ψ
    rw [χ_argPoint, Int.cast_one, one_mul, one_mul, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add,
      Complex.exp_ofReal_mul_I_im, add_comm x]
    rfl
  simp_rw [he, mul_left_comm (c _) (χ (-k) t), ← Finset.mul_sum, norm_mul, norm_χ, one_mul]
  exact hop v hv s hs c b hb hc

lemma rate_of_coeff (hm : 0 < M) (hop : ∀ u, RealTest u δ → TestBound E (F ∘ u) M)
    (ha : 0 < a) (ha' : a * Real.exp 1 ≤ δ)
    (g : C(T,ℂ)) (hg : ∀ t, g t = F (a * (χ 1 t).im))
    (k : ℤ) (hk : k ≠ 0) (γ : ℝ)
    (hc : M*Real.exp (-γ*k.natAbs) < ‖fourierCoeff g k‖) :
    Rate E k.natAbs γ := by
  intro u hu s hs c b hb hb'
  have ht := phase_coeff_bound hop ha ha' g hg k hk u hu s hs c b hb hb'
  simp only [← mul_assoc, ← Finset.sum_mul, norm_mul] at ht
  by_contra! h
  have hh : M*b < ‖∑ i ∈ s, c i * phase (u i)‖ * ‖fourierCoeff g k‖ := by
    calc
      M*b = (Real.exp (γ*k.natAbs) * b) * (M*Real.exp (-γ*k.natAbs)) := by
        rw [neg_mul, Real.exp_neg]
        field_simp
      _ ≤ ‖∑ i ∈ s, c i * phase (u i)‖ * (M*Real.exp (-γ*k.natAbs)) := by
        exact mul_le_mul_of_nonneg_right h.le (by positivity)
      _ < _ := mul_lt_mul_of_pos_left hc ((by positivity : 0 ≤ Real.exp (γ * k.natAbs) * b).trans_lt h)
  exact hh.not_ge ht

theorem slow_of_local (hE : ¬Sid E) (hF : ¬AnalyticAt ℝ F 0) (h : LocalBound E F) :
    Slow E := by
  obtain ⟨δ,M,hδ,hm,hop⟩ := h
  let a := δ / (2 * Real.exp 1)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a * Real.exp 1 ≤ δ := by unfold a; field_simp; linarith
  have haδ : a < δ := by
    unfold a
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [Real.add_one_le_exp 1]
  have hcont : Continuous fun t : T => F (a * (χ 1 t).im) := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hx : |a * (χ 1 t).im| < δ := by
      rw [abs_mul, abs_of_pos ha]
      exact lt_of_le_of_lt (mul_le_of_le_one_right ha.le
        ((Complex.abs_im_le_norm _).trans_eq (norm_χ _ _))) haδ
    exact (continuity_small hE hm hop hx).comp (f := fun t : T => a * (χ 1 t).im)
      (show ContinuousAt (fun t : T => a * (χ 1 t).im) t by have fχ := cont_χ; have fr := cont_raw; have fp := cont_poly; fun_prop)
  let g : C(T,ℂ) := ⟨_,hcont⟩
  have hg (t : T) : g t = F (a * (χ 1 t).im) := rfl
  intro γ hγ N
  by_contra! hbad
  have hi (k : ℤ) (hk : N < k.natAbs) :
      ‖fourierCoeff g k‖ ≤ M*Real.exp (-γ*k.natAbs) := by
    by_contra! hc
    exact hbad k.natAbs hk.le (rate_of_coeff hm hop ha ha' g hg k
      (Int.natAbs_pos.mp ((Nat.zero_le _).trans_lt hk)) γ hc)
  let f (k : ℤ) := ‖fourierCoeff g k‖ / Real.exp (-γ*k.natAbs)
  obtain ⟨D,hD⟩ := ((box N).image f).exists_le
  apply hF
  apply analytic_sine_chart ha hg (show 0 ≤ max M D by positivity) hγ
  intro k
  rcases le_or_gt k.natAbs N with hk|hk
  · have hb : k ∈ box N := by simp only [box,mem_Icc]; omega
    exact (div_le_iff₀ (Real.exp_pos _)).mp
      ((hD _ (mem_image_of_mem f hb)).trans (le_max_right M D))
  · exact (hi k hk).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))

theorem reduction {E : Set ℤ} (hE : ¬Sid E) (hop : Operates E F) (hF : ¬AnalyticAt ℝ F 0) :
    ∃ E' : Set ℤ, ¬Sid E' ∧ Slow E' := by
  obtain ⟨W,hW⟩ := operate_tail hop
  have hn : ¬Sid (E \ (W : Set ℤ)) := fun h => hE (finite_extension W h)
  exact ⟨_,hn,slow_of_local hn hF hW⟩

end Green411
end
end

