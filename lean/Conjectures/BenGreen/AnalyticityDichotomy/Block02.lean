import Conjectures.BenGreen.AnalyticityDichotomy.Block01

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

-- Sidon.LayerProcess
section
noncomputable section
open Finset Real
namespace Sidon

structure LayerProcess (G Ω : Type*) where
  A : Finset G
  W : Finset Ω
  B : Ω → (G → ℕ) → Finset G
  valid : ∀ w ∈ W, ∀ h, B w h ⊆ A
  exists_point : ∀ w ∈ W, ∀ h, (B w h).Nonempty

namespace LayerProcess
variable {G Ω : Type*} [DecidableEq G] (p : LayerProcess G Ω)

def visits (H : Ω → G → ℕ) (j : ℕ) (x : G) : ℝ :=
  ∑ w ∈ p.W, if j ≤ H w x then (1:ℝ) else 0

def score (H : Ω → G → ℕ) (w : Ω) (j : ℕ) : ℝ :=
  (∑ x ∈ (p.B w (H w)).filter (fun x => H w x = j),
    1 / √(p.visits H j x)) / 8 ^ j

def choices (H : Ω → G → ℕ) (w : Ω) := (p.B w (H w)).image (H w)

def pick (H : Ω → G → ℕ) (w : Ω) : ℕ :=
  if h : (p.choices H w).Nonempty then
    (exists_max_image _ (p.score H w) h).choose
  else 0

def height : ℕ → Ω → G → ℕ
  | 0 => fun _ _ => 0
  | t+1 => fun w x =>
    let H := height t
    if x ∈ p.B w (H w) ∧ H w x = p.pick H w then H w x + 1 else H w x

def chosen (t : ℕ) (w : Ω) := p.pick (p.height t) w

def layer (t : ℕ) (w : Ω) (j : ℕ) :=
  (p.B w (p.height t w)).filter fun x => p.height t w x = j

def reach (t j : ℕ) (x : G) := p.visits (p.height t) j x

def count (t i j : ℕ) (x : G) : ℝ :=
  ∑ w ∈ p.W, if p.chosen t w = i ∧ x ∈ p.layer t w j then (1:ℝ) else 0

def occ (n i j : ℕ) (x : G) := ∑ t ∈ range n, p.count t i j x

def S (t j : ℕ) : ℝ := ∑ x ∈ p.A, √(p.reach t j x)

theorem height_step (t : ℕ) (w : Ω) (x : G) :
    p.height (t+1) w x = if x ∈ p.layer t w (p.chosen t w)
      then p.height t w x + 1 else p.height t w x := by
  have h : x ∈ p.layer t w (p.chosen t w) ↔
      x ∈ p.B w (p.height t w) ∧ p.height t w x = p.pick (p.height t) w :=
    Finset.mem_filter
  rw [height]
  dsimp only
  split_ifs <;> grind

theorem height_mono {t n : ℕ} (ht : t ≤ n) (w : Ω) (x : G) :
    p.height t w x ≤ p.height n w x := by
  induction n, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [p.height_step]; split <;> omega

theorem height_le (t : ℕ) (w : Ω) (x : G) : p.height t w x ≤ t := by
  induction t with
  | zero => simp [height]
  | succ t ih => rw [p.height_step]; split <;> omega

theorem layer_subset {w : Ω} (hw : w ∈ p.W) (t j : ℕ) : p.layer t w j ⊆ p.A :=
  (filter_subset _ _).trans (p.valid w hw _)

theorem choice_spec {w : Ω} (hw : w ∈ p.W) (t : ℕ) :
    (p.layer t w (p.chosen t w)).Nonempty ∧
      ∀ j ∈ p.choices (p.height t) w, p.score (p.height t) w j ≤
        p.score (p.height t) w (p.chosen t w) := by
  have hn : (p.choices (p.height t) w).Nonempty := (p.exists_point w hw _).image _
  have h : p.chosen t w ∈ p.choices (p.height t) w ∧
      ∀ j ∈ p.choices (p.height t) w, p.score (p.height t) w j ≤
        p.score (p.height t) w (p.chosen t w) := by
    unfold chosen pick
    rw [dite_eq_left hn]
    exact (exists_max_image _ _ hn).choose_spec
  obtain ⟨x,hx,he⟩ := mem_image.mp h.1
  exact ⟨⟨x, mem_filter.mpr ⟨hx,he⟩⟩, h.2⟩

theorem reach_nonneg (t j : ℕ) (x : G) : 0 ≤ p.reach t j x := by
  unfold reach visits
  exact sum_nonneg fun _ _ => by split <;> simp

theorem reach_mono {t n : ℕ} (ht : t ≤ n) (j : ℕ) (x : G) :
    p.reach t j x ≤ p.reach n j x := by
  apply sum_le_sum
  intro w _
  have h := p.height_mono ht w x
  split_ifs <;> first | omega | norm_num

theorem reach_pos {w : Ω} (hw : w ∈ p.W) {t j : ℕ} {x : G}
    (hx : x ∈ p.layer t w j) : 0 < p.reach t j x := by
  have hj := (mem_filter.mp hx).2
  unfold reach visits
  exact sum_pos' (fun _ _ => by split <;> simp) ⟨w,hw,by simp [hj]⟩

theorem reach_zero (t : ℕ) (x : G) : p.reach t 0 x = (p.W.card : ℝ) := by
  simp [reach,visits]

theorem reach_prev (t i : ℕ) (x : G) :
    p.reach (t+1) (i+1) x ≤ p.reach t i x := by
  unfold reach visits
  apply sum_le_sum
  intro w _
  rw [p.height_step]
  split_ifs <;> first | omega | norm_num

theorem reach_succ (t i : ℕ) (x : G) :
    p.reach (t+1) (i+1) x = p.reach t (i+1) x + p.count t i i x := by
  unfold reach visits count
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  rw [p.height_step]
  simp only [layer,mem_filter]
  split_ifs <;> first | omega | norm_num
  all_goals grind

theorem count_nonneg (t i j : ℕ) (x : G) : 0 ≤ p.count t i j x :=
  sum_nonneg fun _ _ => by split <;> simp

theorem occ_nonneg (n i j : ℕ) (x : G) : 0 ≤ p.occ n i j x :=
  sum_nonneg fun _ _ => p.count_nonneg _ _ _ _

theorem occ_self (n i : ℕ) (x : G) : p.occ n i i x = p.reach n (i+1) x := by
  induction n with
  | zero => simp [occ,reach,visits,height]
  | succ n ih =>
    rw [p.reach_succ, ← ih]
    exact sum_range_succ _ _

end LayerProcess
end Sidon
end
end

-- Sidon.Charge
section
noncomputable section
open Finset Real
namespace Sidon.LayerProcess
variable {G Ω : Type*} [DecidableEq G] (p : LayerProcess G Ω)

theorem count_weight (t i j : ℕ) (f : G → ℝ) :
    ∑ x ∈ p.A, p.count t i j x * f x =
    ∑ w ∈ p.W, if p.chosen t w = i then ∑ x ∈ p.layer t w j, f x else 0 := by
  unfold count
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  by_cases hc : p.chosen t w = i
  · simp only [hc, true_and, ite_true, ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (p.layer_subset hw t j)]
  · simp [hc]

theorem compare (t n i j : ℕ) (ht : t ≤ n) {w : Ω} (hw : w ∈ p.W)
    (hc : p.chosen t w = i) :
    (8:ℝ)^i * (∑ x ∈ p.layer t w j, 1 / √(p.reach n j x)) ≤
      8^j * (∑ x ∈ p.layer t w i, 1 / √(p.reach t i x)) := by
  by_cases hj : (p.layer t w j).Nonempty
  · obtain ⟨x,hx⟩ := hj
    obtain ⟨hx,hj⟩ := mem_filter.mp hx
    have hm := (p.choice_spec hw t).2 j (mem_image.mpr ⟨x,hx,hj⟩)
    rw [hc] at hm
    unfold score at hm
    have h := (div_le_div_iff₀ (by positivity : 0 < (8:ℝ)^j)
      (by positivity : 0 < (8:ℝ)^i)).mp hm
    rw [mul_comm _ ((8:ℝ)^i), mul_comm _ ((8:ℝ)^j)] at h
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro y hy
    exact div_le_div_of_nonneg_left zero_le_one
      (sqrt_pos_of_pos (p.reach_pos hw hy)) (sqrt_le_sqrt (p.reach_mono ht j y))
  · rw [not_nonempty_iff_eq_empty.mp hj, sum_empty, mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

theorem charge (t n i j : ℕ) (ht : t ≤ n) :
    (8:ℝ)^i * (∑ x ∈ p.A, p.count t i j x * (1 / √(p.reach n j x))) ≤
      8^j * (∑ x ∈ p.A, p.count t i i x * (1 / √(p.reach t i x))) := by
  rw [p.count_weight, p.count_weight, mul_sum, mul_sum]
  apply sum_le_sum
  intro w hw
  split
  · exact p.compare t n i j ht hw ‹_›
  · simp

private lemma sqrt_increment {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) :
    (b-a) * (1 / √c) ≤ 2 * (√b - √a) := by
  have hab := sqrt_le_sqrt hb
  have hbc := sqrt_le_sqrt hc
  rcases (ha.trans (hb.trans hc)).eq_or_lt with h | h
  · rw [← h]; simp; linarith
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (sqrt_pos_of_pos h)]
  have hmul := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 2 * √c - (√b + √a) by linarith)
  nlinarith only [hmul, sq_sqrt ha, sq_sqrt (ha.trans hb)]

theorem step_potential (t i : ℕ) :
    (∑ x ∈ p.A, p.count t i i x * (1 / √(p.reach t i x))) ≤
      2 * (p.S (t+1) (i+1) - p.S t (i+1)) := by
  unfold S
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := sqrt_increment (p.reach_nonneg t (i+1) x)
    (p.reach_mono (Nat.le_succ t) (i+1) x) (p.reach_prev t i x)
  rw [reach_succ, add_sub_cancel_left] at h
  rw [reach_succ]
  exact h

theorem weighted_occ (n i j : ℕ) :
    (8:ℝ)^i * (∑ x ∈ p.A, p.occ n i j x * (1 / √(p.reach n j x))) ≤
      8^j * (2 * p.S n (i+1)) := by
  unfold occ
  simp_rw [Finset.sum_mul]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ t ∈ range n, (8:ℝ)^j * (2 * (p.S (t+1) (i+1) - p.S t (i+1))) := by
      refine sum_le_sum fun t ht => ?_
      exact (p.charge t n i j (mem_range.mp ht).le).trans
        (mul_le_mul_of_nonneg_left (p.step_potential t i) (by positivity))
    _ = _ := by
      rw [← mul_sum]
      simp_rw [← Finset.mul_sum, sum_range_sub (fun t => p.S t (i+1))]
      simp [S,reach,visits,height]

end Sidon.LayerProcess
end
end

-- Sidon.Selection
section
noncomputable section
open Finset Real
namespace Sidon.LayerProcess
variable {G Ω : Type*} [DecidableEq G] (p : LayerProcess G Ω)

theorem occ_zero {n j : ℕ} (i : ℕ) {x : G} (h : p.reach n j x = 0) :
    p.occ n i j x = 0 := by
  refine sum_eq_zero fun t ht => ?_
  refine sum_eq_zero fun w hw => ?_
  split
  · rename_i hall
    have hp := (p.reach_pos hw hall.2).trans_le (p.reach_mono (mem_range.mp ht).le j x)
    exact (ne_of_gt hp h).elim
  · rfl

theorem occ_cauchy (n i j : ℕ) :
    (∑ x ∈ p.A, √(p.occ n i j x))^2 ≤
      p.S n j * (∑ x ∈ p.A, p.occ n i j x * (1 / √(p.reach n j x))) := by
  let f (x : G) := √(p.reach n j x)
  let g (x : G) := p.occ n i j x * (1 / f x)
  have hf (x : G) : 0 ≤ f x := sqrt_nonneg _
  have hg (x : G) : 0 ≤ g x := mul_nonneg (p.occ_nonneg n i j x) (by unfold f; positivity)
  have he (x : G) : √(p.occ n i j x) = √(f x) * √(g x) := by
    rw [← sqrt_mul (hf x)]
    by_cases h : p.reach n j x = 0
    · simp [g,f,p.occ_zero i h,h]
    have hp : f x ≠ 0 := (sqrt_pos_of_pos (lt_of_le_of_ne (p.reach_nonneg n j x) (Ne.symm h))).ne'
    unfold g
    congr 1
    field_simp
  rw [sum_congr rfl (fun x _ => he x)]
  apply le_trans (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (Real.sum_sqrt_mul_sqrt_le p.A hf hg) 2)
  rw [mul_pow, sq_sqrt (sum_nonneg fun x _ => hf x), sq_sqrt (sum_nonneg fun x _ => hg x)]
  exact le_rfl

theorem bound_occ (n i j : ℕ)
    (h : (2:ℝ)^j * p.S n j ≤ 2^i * (2 * p.S n (i+1))) :
    (2:ℝ)^i * (∑ x ∈ p.A, √(p.occ n i j x)) ≤ 2^j * (2 * p.S n (i+1)) := by
  let L := ∑ x ∈ p.A, √(p.occ n i j x)
  let V := ∑ x ∈ p.A, p.occ n i j x * (1 / √(p.reach n j x))
  have hV : 0 ≤ V := sum_nonneg fun x _ => mul_nonneg (p.occ_nonneg _ _ _ _) (by positivity)
  have hs (j : ℕ) : 0 ≤ p.S n j := sum_nonneg fun _ _ => sqrt_nonneg _
  have h8 (m : ℕ) : (8:ℝ)^m = (2^m)^3 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hm : (8:ℝ)^i * V ≤ 8^j * (2 * p.S n (i+1)) := p.weighted_occ _ _ _
  rw [h8 i, h8 j] at hm
  have hprod := mul_le_mul h hm (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hs _)))
  have hsq : ((2:ℝ)^i * L)^2 ≤ (2^j * (2 * p.S n (i+1)))^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^i * 2^j)
    calc
      _ = (2:ℝ)^j * ((2^i)^3 * L^2) := by ring
      _ ≤ 2^j * ((2^i)^3 * (p.S n j * V)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (p.occ_cauchy n i j) (by positivity)) (by positivity)
      _ = _ := by ring
      _ ≤ _ := hprod
      _ = _ := by ring
  have hr := hs (i+1)
  exact le_of_sq_le_sq hsq (by positivity)

theorem total_height {w : Ω} (hw : w ∈ p.W) (t : ℕ) :
    t ≤ ∑ x ∈ p.A, p.height t w x := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    obtain ⟨x,hx⟩ := (p.choice_spec hw t).1
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt ih
    apply sum_lt_sum (fun y _ => p.height_mono (Nat.le_succ t) w y)
    exact ⟨x,p.layer_subset hw _ _ hx,by rw [p.height_step, ite_eq_left hx]; omega⟩

theorem sum_reach (n : ℕ) :
    (n : ℝ) * p.W.card ≤ ∑ j ∈ range n, ∑ x ∈ p.A, p.reach n (j+1) x := by
  have hid (w : Ω) (x : G) :
      (∑ j ∈ range n, if j+1 ≤ p.height n w x then (1:ℝ) else 0) = p.height n w x := by
    have hf : (range n).filter (fun j => j+1 ≤ p.height n w x) = range (p.height n w x) := by
      have h := p.height_le n w x
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole, hf, card_range]
  unfold reach visits
  simp_rw [sum_comm (s := p.A) (t := p.W)]
  rw [sum_comm]
  simp_rw [sum_comm (s := range n) (t := p.A), hid]
  calc
    _ = ∑ _w ∈ p.W, (n : ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro w hw
      exact_mod_cast p.total_height hw n

theorem sum_levels (n : ℕ) (hn : n = p.A.card) (hw : p.W.Nonempty) :
    p.S n 0 ≤ ∑ j ∈ range n, p.S n (j+1) := by
  have hW : 0 < (p.W.card : ℝ) := by exact_mod_cast card_pos.mpr hw
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hW)
  calc
    _ = (n:ℝ) * p.W.card := by
      unfold S
      simp only [reach_zero,sum_const,nsmul_eq_mul]
      rw [mul_assoc, ← sq, sq_sqrt hW.le, hn]
    _ ≤ _ := p.sum_reach n
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro j _
      unfold S
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro x _
      have h : p.reach n (j+1) x ≤ (p.W.card : ℝ) := by
        unfold reach visits
        rw [sum_boole]
        exact_mod_cast card_le_card (filter_subset _ _)
      have hl := p.reach_nonneg n (j+1) x
      simpa only [← sq,sq_sqrt hl] using
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg (p.reach n (j+1) x))

theorem selection (n : ℕ) (hn : n = p.A.card) (ha : p.A.Nonempty) (hw : p.W.Nonempty) :
    ∃ i < n, 0 < p.S n (i+1) ∧ ∀ j : ℕ,
      (2:ℝ)^j * p.S n j ≤ 2^i * (2 * p.S n (i+1)) ∧
      (2:ℝ)^i * (∑ x ∈ p.A, √(p.occ n i j x)) ≤ 2^j * (2 * p.S n (i+1)) := by
  have hn' : 0 < n := by rw [hn]; exact card_pos.mpr ha
  have h0 : 0 < p.S n 0 := by
    have hA : 0 < (p.A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
    have hW : 0 < (p.W.card : ℝ) := by exact_mod_cast card_pos.mpr hw
    simp only [S,reach_zero,sum_const,nsmul_eq_mul]
    positivity
  obtain ⟨i,hi,hm⟩ := exists_max_image (range n)
    (fun j => (2:ℝ)^j * (2 * p.S n (j+1))) ⟨0,mem_range.mpr hn'⟩
  let T := (2:ℝ)^i * (2 * p.S n (i+1))
  have ht : 0 ≤ T := by
    have hs : 0 ≤ p.S n (i+1) := sum_nonneg fun _ _ => sqrt_nonneg _
    unfold T
    positivity
  have h0' : p.S n 0 ≤ T := by
    calc
      _ ≤ ∑ j ∈ range n, p.S n (j+1) := p.sum_levels _ hn hw
      _ ≤ ∑ j ∈ range n, (T / 2^j - T / 2^(j+1)) := by
        apply sum_le_sum
        intro j hj
        have h : (2:ℝ)^j * (2 * p.S n (j+1)) ≤ T := hm j hj
        rw [pow_succ]
        field_simp
        linarith
      _ ≤ T := by
        rw [sum_range_sub' (fun j => T / 2^j),pow_zero,div_one]
        exact sub_le_self _ (by positivity)
  have hp : 0 < p.S n (i+1) := by
    have hp' := h0.trans_le h0'
    unfold T at hp'
    by_contra! h
    exact (not_le_of_gt hp') (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h))
  refine ⟨i,mem_range.mp hi,hp,fun j => ?_⟩
  have hj : (2:ℝ)^j * p.S n j ≤ T := by
    cases j with
    | zero => simpa using h0'
    | succ j =>
      by_cases h : j < n
      · rw [pow_succ,mul_assoc]
        exact hm j (mem_range.mpr h)
      · have hz (x : G) : p.reach n (j+1) x = 0 := by
          unfold reach visits
          apply sum_eq_zero
          intro w _
          have := p.height_le n w x
          split <;> first | rfl | omega
        simpa [S,hz] using ht
  exact ⟨hj,p.bound_occ n i j hj⟩

end Sidon.LayerProcess
end
end

-- Sidon.Count
section
open Finset
namespace Sidon

section WithGroup
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def signed (P N X : Finset G) : G :=
  (∑ x ∈ P ∩ X, x) - ∑ x ∈ N ∩ X, x

lemma signed_disjoint_union (P N X Y : Finset G) (h : Disjoint X Y) :
    signed P N (X ∪ Y) = signed P N X + signed P N Y := by
  have hP : Disjoint (P ∩ X) (P ∩ Y) := h.mono inter_subset_right inter_subset_right
  have hN : Disjoint (N ∩ X) (N ∩ Y) := h.mono inter_subset_right inter_subset_right
  unfold signed
  rw [inter_union_distrib_left, inter_union_distrib_left, sum_union hP, sum_union hN]
  abel

theorem signed_recover {P N Q X Y : Finset G}
    (hd : Disjoint P N) (hq : Q ⊆ P ∪ N) (hi : AddDissociated (Q : Set G))
    (hs : signed P N X = signed P N Y) (ho : X \ Q = Y \ Q) : X = Y := by
  have split (Z : Finset G) :
      signed P N Z = signed P N (Z \ Q) + signed P N (Z ∩ Q) := by
    rw [← signed_disjoint_union _ _ _ _ (by simp [Finset.disjoint_left]; grind),
        sdiff_union_inter]
  have h : signed P N (X ∩ Q) = signed P N (Y ∩ Q) := by
    rw [split X, split Y, ho] at hs
    exact add_left_cancel hs
  have he : (P ∩ (X ∩ Q)) ∪ (N ∩ (Y ∩ Q)) = (P ∩ (Y ∩ Q)) ∪ (N ∩ (X ∩ Q)) := by
    apply hi
    · change ↑(_ ∪ _ : Finset G) ⊆ (Q : Set G)
      simp only [coe_union, coe_inter]; grind
    · change ↑(_ ∪ _ : Finset G) ⊆ (Q : Set G)
      simp only [coe_union, coe_inter]; grind
    · dsimp only
      rw [sum_union (hd.mono inter_subset_left inter_subset_left),
          sum_union (hd.mono inter_subset_left inter_subset_left)]
      exact sub_eq_sub_iff_add_eq_add.mp h
  rw [Finset.disjoint_left] at hd
  ext z
  have hz := Finset.ext_iff.mp he z
  have hw := Finset.ext_iff.mp ho z
  have hqz : z ∈ Q → z ∈ P ∪ N := fun hz => hq hz
  simp only [mem_union, mem_inter, mem_sdiff] at *
  grind

end WithGroup

variable {G : Type*}

def maps (A : Finset G) (d : ℕ) : Finset (Fin d → Finset G) :=
  Fintype.piFinset fun _ => A.powerset

@[simp] theorem mem_maps {A : Finset G} {d : ℕ} {φ : Fin d → Finset G} :
    φ ∈ maps A d ↔ ∀ i, φ i ⊆ A := by simp [maps]

@[simp] theorem card_maps (A : Finset G) (d : ℕ) :
    #(maps A d) = 2 ^ (d * A.card) := by
  simp [maps, Fintype.card_piFinset, pow_mul, Nat.mul_comm d]

variable [AddCommGroup G] [DecidableEq G]

def fiber (A P N : Finset G) {d : ℕ} (g : Fin d → G) :=
  (maps A d).filter (fun φ => ∀ i, signed P N (φ i) = g i)

theorem fiber_bound {A P N Q : Finset G} {d : ℕ} (g : Fin d → G)
    (hd : Disjoint P N) (hs : Q ⊆ P ∪ N) (hi : AddDissociated (Q : Set G)) :
    #(fiber A P N g) ≤ 2 ^ (d * (A \ Q).card) := by
  rw [← card_maps]
  apply card_le_card_of_injOn (fun φ i => φ i \ Q)
  · intro φ hφ
    have ha := mem_maps.mp (mem_filter.mp hφ).1
    exact mem_maps.mpr fun i => sdiff_subset_sdiff (ha i) (Subset.refl Q)
  · intro φ hφ ψ hψ he
    funext i
    exact signed_recover hd hs hi
      (((mem_filter.mp hφ).2 i).trans ((mem_filter.mp hψ).2 i).symm) (congrFun he i)

end Sidon
end

-- Sidon.Simultaneous
section
open Finset
namespace Sidon

variable {G : Type*} [DecidableEq G]

def patterns (A : Finset G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun p => Disjoint p.1 p.2)

theorem mem_patterns {A P N : Finset G} :
    (P,N) ∈ patterns A ↔ P ∪ N ⊆ A ∧ Disjoint P N := by
  simp only [patterns, mem_filter, mem_product, mem_powerset, union_subset_iff]

theorem patterns_bound (A : Finset G) : #(patterns A) ≤ 3 ^ A.card := by
  let c (p : Finset G × Finset G) (x : A) : Fin 3 :=
    if x.val ∈ p.1 then 1 else if x.val ∈ p.2 then 2 else 0
  calc
    _ ≤ #(univ : Finset (A → Fin 3)) := by
      apply card_le_card_of_injOn c (fun _ _ => mem_univ _)
      rintro ⟨P,N⟩ hp ⟨R,S⟩ hr he
      obtain ⟨h₁, h₂⟩ := mem_patterns.mp hp
      obtain ⟨h₃, h₄⟩ := mem_patterns.mp hr
      rw [union_subset_iff] at h₁ h₃
      rw [Finset.disjoint_left] at h₂ h₄
      have agree (x : G) (hx : x ∈ A) :
          (x ∈ P ↔ x ∈ R) ∧ (x ∈ N ↔ x ∈ S) := by
        have e := congrFun he ⟨x,hx⟩
        simp only [c] at e
        split_ifs at e <;> simp_all
      apply Prod.ext
      · change P = R
        ext x
        exact ⟨fun h => (agree x (h₁.1 h)).1.mp h, fun h => (agree x (h₃.1 h)).1.mpr h⟩
      · change N = S
        ext x
        exact ⟨fun h => (agree x (h₁.2 h)).2.mp h, fun h => (agree x (h₃.2 h)).2.mpr h⟩
    _ = _ := by simp

variable [AddCommGroup G]

theorem scaled_fiber_bound {A P N Q : Finset G} {d t : ℕ} (g : Fin d → G)
    (hp : (P,N) ∈ patterns A) (hs : Q ⊆ P ∪ N)
    (hi : AddDissociated (Q : Set G)) (ht : t ≤ d * Q.card) :
    #(fiber A P N g) * 2 ^ t ≤ #(maps A d) := by
  obtain ⟨ha, hd⟩ := mem_patterns.mp hp
  apply (Nat.mul_le_mul (fiber_bound g hd hs hi)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mpr ht)).trans
  rw [← pow_add, ← Nat.left_distrib, card_sdiff_add_card_eq_card (hs.trans ha), card_maps]

theorem union_bound {A : Finset G} {d t : ℕ}
    (R : Finset (Finset G × Finset G)) (b : (Finset G × Finset G) → Fin d → G)
    (hr : R ⊆ patterns A)
    (hq : ∀ p ∈ R, ∃ Q ⊆ p.1 ∪ p.2, AddDissociated (Q : Set G) ∧ t ≤ d * Q.card) :
    #(R.biUnion fun p => fiber A p.1 p.2 (b p)) * 2 ^ t ≤ 3 ^ A.card * #(maps A d) := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _p ∈ R, #(maps A d) := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨Q,hQ,hD,hc⟩ := hq p hp
      exact scaled_fiber_bound _ (hr hp) hQ hD hc
    _ ≤ _ := by
      rw [sum_const]
      change R.card * _ ≤ _
      exact Nat.mul_le_mul_right _ ((card_le_card hr).trans (patterns_bound A))

theorem simultaneous {A : Finset G} {k : ℕ} (d : ℕ)
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    (b : (Finset G × Finset G) → Fin d → G) :
    ∃ φ ∈ maps A d, ∀ P N, P ∪ N ⊆ A → Disjoint P N →
      (∀ i, signed P N (φ i) = b (P,N) i) → d * (P ∪ N).card ≤ k * (2 * A.card) := by
  let R := (patterns A).filter fun p => k * (2 * A.card) < d * (p.1 ∪ p.2).card
  have H : ∀ p ∈ R, ∃ Q ⊆ p.1 ∪ p.2,
      AddDissociated (Q : Set G) ∧ 2 * A.card + 1 ≤ d * Q.card := by
    rintro ⟨P,N⟩ h
    obtain ⟨hp,hc⟩ := mem_filter.mp h
    obtain ⟨Q,hQ,hD,hq⟩ := hA _ (mem_patterns.mp hp).1
    refine ⟨Q,hQ,hD, Nat.succ_le_of_lt ?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [mul_left_comm k d]
    exact lt_of_lt_of_le hc (Nat.mul_le_mul_left _ hq)
  have lim := union_bound R b (filter_subset _ _) H
  by_contra! bad
  have sub : maps A d ⊆ R.biUnion fun p => fiber A p.1 p.2 (b p) := by
    intro φ hφ
    obtain ⟨P,N,ha,hd,he,hl⟩ := bad φ hφ
    exact mem_biUnion.mpr ⟨(P,N), mem_filter.mpr ⟨mem_patterns.mpr ⟨ha,hd⟩,hl⟩,
      mem_filter.mpr ⟨hφ,he⟩⟩
  have h := (Nat.mul_le_mul_right _ (card_le_card sub)).trans lim
  rw [mul_comm] at h
  have hup := Nat.le_of_mul_le_mul_right h (by rw [card_maps]; positivity)
  have hlo : 3 ^ A.card ≤ (2:ℕ) ^ (2 * A.card) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.not_succ_le_self _)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hup.trans hlo))

end Sidon
end

-- Sidon.Partial
section
open Finset
namespace Sidon

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def assignment {d : ℕ} (φ : Fin d → Finset G) (x : G) (i : Fin d) : Bool :=
  decide (x ∈ φ i)

lemma signed_union {P N T U : Finset G} (X : Finset G)
    (hP : Disjoint P T) (hN : Disjoint N U) :
    signed (P ∪ T) (N ∪ U) X = signed P N X + signed T U X := by
  unfold signed
  rw [union_inter_distrib_right, union_inter_distrib_right,
    sum_union (hP.mono inter_subset_left inter_subset_left),
    sum_union (hN.mono inter_subset_left inter_subset_left)]
  abel

theorem constant_relation {d : ℕ} (φ : Fin d → Finset G) (v : Fin d → Bool)
    {T U : Finset G} (hc : ∀ x ∈ T ∪ U, assignment φ x = v)
    (he : ∑ x ∈ T, x = ∑ x ∈ U, x) (i : Fin d) :
    signed T U (φ i) = 0 := by
  have eq (S : Finset G) (hs : S ⊆ T ∪ U) :
      S ∩ φ i = if v i then S else ∅ := by
    ext x
    by_cases hx : x ∈ S
    · have h := congrFun (hc x (hs hx)) i
      by_cases hy : x ∈ φ i <;> simp [hx, ← h, assignment, hy]
    · split <;> simp [hx]
  unfold signed
  rw [eq T subset_union_left, eq U subset_union_right]
  split <;> simp [he]

omit [AddCommGroup G] in
private theorem extend_pattern {A P N T U : Finset G} (ha : P ∪ N ⊆ A)
    (hd : Disjoint P N) (ht : T ∪ U ⊆ A \ (P ∪ N)) (hu : Disjoint T U) (hne : T ≠ U) :
    (P ∪ T,N ∪ U) ∈ patterns A ∧ (P ∪ N).card < ((P ∪ T) ∪ (N ∪ U)).card := by
  have ds : Disjoint (P ∪ N) (T ∪ U) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.mp (ht hx')).2 hx
  have re : (P ∪ T) ∪ (N ∪ U) = (P ∪ N) ∪ (T ∪ U) := by
    ext; simp only [mem_union]; tauto
  constructor
  · rw [mem_patterns, re]
    refine ⟨union_subset ha (ht.trans sdiff_subset), ?_⟩
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hd,ds.mono subset_union_left subset_union_right⟩,
      ⟨ds.symm.mono subset_union_left subset_union_right,hu⟩⟩
  · rw [re, card_union_of_disjoint ds]
    have h : 0 < (T ∪ U).card := by
      apply card_pos.mpr
      by_contra h0
      have hzero := Finset.not_nonempty_iff_eq_empty.mp h0
      simp only [union_eq_empty] at hzero
      exact hne (hzero.1.trans hzero.2.symm)
    omega

theorem maximal_pattern (A : Finset G) {d : ℕ} (φ : Fin d → Finset G) :
    ∃ P N, P ∪ N ⊆ A ∧ Disjoint P N ∧ (∀ i, signed P N (φ i) = 0) ∧
      ∀ v, AddDissociated {x | x ∈ A \ (P ∪ N) ∧ assignment φ x = v} := by
  let R := (patterns A).filter (fun p => ∀ i, signed p.1 p.2 (φ i) = 0)
  have nr : R.Nonempty := ⟨(∅,∅), mem_filter.mpr
    ⟨mem_patterns.mpr (by simp), by simp [signed]⟩⟩
  obtain ⟨⟨P,N⟩,hp,hm⟩ := exists_max_image R (fun p => (p.1 ∪ p.2).card) nr
  obtain ⟨hra,hs⟩ := mem_filter.mp hp
  obtain ⟨ha,hd⟩ := mem_patterns.mp hra
  refine ⟨P,N,ha,hd,hs,?_⟩
  intro v
  by_contra bad
  obtain ⟨T,U,hT,hU,hu,hne,he⟩ := not_addDissociated_iff_exists_disjoint.mp bad
  have hh (x : G) (hx : x ∈ T ∪ U) :
      x ∈ A \ (P ∪ N) ∧ assignment φ x = v :=
    (mem_union.mp hx).elim (fun h => hT h) (fun h => hU h)
  have ht : T ∪ U ⊆ A \ (P ∪ N) := fun {x} hx => (hh x hx).1
  obtain ⟨hb,hb'⟩ := extend_pattern ha hd ht hu hne
  have ds : Disjoint (P ∪ N) (T ∪ U) := by
    exact Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (ht hx')).2 hx
  apply (not_le.mpr hb')
  apply hm (P ∪ T,N ∪ U)
  refine mem_filter.mpr ⟨hb, ?_⟩
  intro i
  change signed (P ∪ T) (N ∪ U) (φ i) = 0
  rw [signed_union _ (ds.mono subset_union_left subset_union_left)
    (ds.mono subset_union_right subset_union_right),
    constant_relation φ v (fun x hx => (hh x hx).2) he i]
  exact (add_zero _).trans (hs i)

theorem partial_decomposition (A : Finset G) (k d : ℕ)
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) :
    ∃ φ ∈ maps A d,
      (∀ P N, P ∪ N ⊆ A → Disjoint P N → (∀ i, signed P N (φ i) = 0) →
        d * (P ∪ N).card ≤ k * (2 * A.card)) ∧
      ∃ E ⊆ A, d * E.card ≤ k * (2 * A.card) ∧
        ∀ v, AddDissociated {x | x ∈ A \ E ∧ assignment φ x = v} := by
  obtain ⟨φ,hφ,hlim⟩ := simultaneous d hA (fun _ _ => 0)
  obtain ⟨P,N,ha,hd,he,hi⟩ := maximal_pattern A φ
  exact ⟨φ,hφ,hlim,P ∪ N,ha,hlim P N ha hd he,hi⟩

end Sidon
end

-- Sidon.History
section
noncomputable section
open Finset
namespace Sidon

namespace LayerProcess
variable {G Ω : Type*} [DecidableEq G] (p : LayerProcess G Ω)

theorem chosen_eq {w w' : Ω} {t : ℕ}
    (h : p.height t w = p.height t w')
    (e : p.B w (p.height t w) = p.B w' (p.height t w')) :
    p.chosen t w = p.chosen t w' := by
  have eqS : p.score (p.height t) w = p.score (p.height t) w' := by
    funext j
    unfold score
    rw [e,h]
  have eqC : p.choices (p.height t) w = p.choices (p.height t) w' := by
    unfold choices
    rw [e,h]
  unfold chosen pick
  simp only [eqS,eqC]

theorem height_eq {w w' : Ω} (n : ℕ)
    (he : ∀ t < n, p.B w (p.height t w) = p.B w' (p.height t w)) :
    p.height n w = p.height n w' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := ih (fun t ht => he t (by omega))
    have hb := he n (by omega)
    have hb' : p.B w (p.height n w) = p.B w' (p.height n w') := hb.trans (congrArg _ hn)
    have hc := p.chosen_eq hn hb'
    funext x
    rw [height_step,height_step,hc]
    unfold layer
    rw [hb',hn]

end LayerProcess

variable {G V : Type*} [AddCommGroup G] [DecidableEq G]

def Fails (A : Finset G) (V : Type*) : Prop :=
  ¬ ∃ f : G → V, ∀ v, AddDissociated {x | x ∈ A ∧ f x = v}

structure Witness (A : Finset G) (f : G → V) where
  pos : Finset G
  neg : Finset G
  sub : pos ∪ neg ⊆ A
  disj : Disjoint pos neg
  nonempty : (pos ∪ neg).Nonempty
  value : V
  common : ∀ x ∈ pos ∪ neg, f x = value
  relation : ∑ x ∈ pos, x = ∑ x ∈ neg, x

namespace Fails
variable {A : Finset G} (h : Fails A V)

theorem witness_exists (f : G → V) (hf : Fails A V) : Nonempty (Witness A f) := by
  have bad : ¬ ∀ v, AddDissociated {x | x ∈ A ∧ f x = v} :=
    fun hh => hf ⟨f,hh⟩
  obtain ⟨v,hv⟩ := not_forall.mp bad
  obtain ⟨P,N,hP,hN,hd,hne,he⟩ := not_addDissociated_iff_exists_disjoint.mp hv
  have hc (x : G) (hx : x ∈ P ∪ N) : x ∈ A ∧ f x = v :=
    (mem_union.mp hx).elim (fun a => hP a) (fun a => hN a)
  have hn : (P ∪ N).Nonempty := by
    by_contra hz
    have h0 := Finset.not_nonempty_iff_eq_empty.mp hz
    simp only [union_eq_empty] at h0
    exact hne (h0.1.trans h0.2.symm)
  exact ⟨⟨P,N,fun {_} hx => (hc _ hx).1,hd,hn,v,fun x hx => (hc x hx).2,he⟩⟩

include h in
def witness (f : G → V) : Witness A f := Classical.choice (witness_exists f h)

end Fails

abbrev Address (A : Finset G) := ↥A × Fin (A.card+1)
abbrev Tape (A : Finset G) (V : Type*) := Address A → V

variable {A : Finset G} [Inhabited V] [Fintype V]

def view (w : Tape A V) (r : G → ℕ) (x : G) : V :=
  if hx : x ∈ A then
    if hj : r x < A.card + 1 then w (⟨x,hx⟩,⟨r x,hj⟩) else default
  else default

namespace Fails
variable (h : Fails A V)
include h

def process : LayerProcess G (Tape A V) where
  A := A
  W := univ
  B w r := (h.witness (view w r)).pos ∪ (h.witness (view w r)).neg
  valid w _ r := (h.witness (view w r)).sub
  exists_point w _ r := (h.witness (view w r)).nonempty

def readAt (w : Tape A V) (a : Address A) : Prop :=
  a.2.val ≤ h.process.height A.card w a.1.val

theorem same_history {w w' : Tape A V}
    (eq : ∀ a, h.readAt w a → h.readAt w' a → w a = w' a) {n : ℕ} (hn : n ≤ A.card) :
    h.process.height n w = h.process.height n w' := by
  induction n with
  | zero => rfl
  | succ t ih =>
    have ht : t ≤ A.card := by omega
    have hpre := ih ht
    suffices e : h.process.B w (h.process.height t w) =
        h.process.B w' (h.process.height t w) by
      have hb' := e.trans (congrArg (h.process.B w') hpre)
      have hc := h.process.chosen_eq hpre hb'
      funext x
      rw [LayerProcess.height_step,LayerProcess.height_step,hc]
      unfold LayerProcess.layer
      rw [hb',hpre]
    have ev : view w (h.process.height t w) = view w' (h.process.height t w) := by
      funext x
      unfold view
      split
      · rename_i hx
        split
        · rename_i hj
          apply eq (⟨x,hx⟩,⟨_,hj⟩) (h.process.height_mono ht w x)
          change h.process.height t w x ≤ h.process.height A.card w' x
          rw [hpre]
          exact h.process.height_mono ht w' x
        · rfl
      · rfl
    change (h.witness (view w _)).pos ∪ (h.witness (view w _)).neg =
      (h.witness (view w' _)).pos ∪ (h.witness (view w' _)).neg
    rw [ev]

theorem same_reads {w w' : Tape A V}
    (eq : ∀ a, h.readAt w a → h.readAt w' a → w a = w' a) :
    h.readAt w = h.readAt w' := by
  funext a
  unfold readAt
  rw [h.same_history eq le_rfl]

end Fails
end Sidon
end
end

-- Sidon.Requests
section
noncomputable section
open Finset
namespace Sidon
namespace Requests

variable {M : ℕ}

def before (s : Finset (Fin M)) (b : Fin M) := (s.filter (· < b)).card

theorem before_lt {s : Finset (Fin M)} {b : Fin M} (h : b ∈ s) :
    before s b < s.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun hs => (lt_irrefl b) (mem_filter.mp (hs h)).2⟩

theorem before_mono {s : Finset (Fin M)} {b c : Fin M} (hb : b ∈ s) (h : b < c) :
    before s b < before s c := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, hx'.trans h⟩
  · exact fun hs => (lt_irrefl b) (mem_filter.mp (hs (mem_filter.mpr ⟨hb,h⟩))).2

theorem before_inj {s : Finset (Fin M)} {b c : Fin M} (hb : b ∈ s) (hc : c ∈ s)
    (e : before s b = before s c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact ((before_mono hb h).ne e).elim
  · exact h
  · exact ((before_mono hc h).ne e.symm).elim

def place (s : Finset (Fin M)) (b : Fin M) : Fin M :=
  if h : b ∈ s then
    ⟨before s b, (before_lt h).trans_le (by simpa using card_le_univ s)⟩
  else
    ⟨s.card + before (univ \ s) b, by
      have ht := before_lt (show b ∈ univ \ s by simp [h])
      have hc := card_sdiff_add_card_eq_card (subset_univ s)
      simp only [card_univ,Fintype.card_fin] at hc
      omega⟩

theorem on_set {s : Finset (Fin M)} {b : Fin M} (h : b ∈ s) :
    (place s b).val = before s b := by simp [place,h]

theorem outside {s : Finset (Fin M)} {b : Fin M} (h : b ∉ s) :
    (place s b).val = s.card + before (univ \ s) b := by simp [place,h]

theorem place_injective (s : Finset (Fin M)) : Function.Injective (place s) := by
  intro b c h
  have e := congrArg Fin.val h
  by_cases hb : b ∈ s <;> by_cases hc : c ∈ s
  · rw [on_set hb,on_set hc] at e
    exact before_inj hb hc e
  · rw [on_set hb,outside hc] at e
    have := before_lt hb
    omega
  · rw [outside hb,on_set hc] at e
    have := before_lt hc
    omega
  · rw [outside hb,outside hc] at e
    exact before_inj (by simp [hb] : b ∈ univ \ s) (by simp [hc]) (Nat.add_left_cancel e)

def reorder (s : Finset (Fin M)) : Equiv.Perm (Fin M) :=
  Equiv.ofBijective (place s) (Finite.injective_iff_bijective.mp (place_injective s))

theorem reorder_active {s : Finset (Fin M)} {b : Fin M} (h : b ∈ s) :
    (reorder s b).val = before s b := on_set h

theorem reorder_agree {s t : Finset (Fin M)} {b : Fin M}
    (hs : b ∈ s) (ht : b ∈ t) (e : ∀ c < b, c ∈ s ↔ c ∈ t) :
    reorder s b = reorder t b := by
  apply Fin.ext
  rw [reorder_active hs,reorder_active ht]
  unfold before
  congr 1
  ext c
  by_cases hc : c < b
  · simp [hc,e c hc]
  · simp [hc]

variable {X V : Type*} (readAt : (X → V) → X → Prop)

open scoped Classical in
def active (u : Fin M → X → V) (x : X) : Finset (Fin M) :=
  univ.filter fun b => readAt (u b) x

@[simp] theorem mem_active (u : Fin M → X → V) (x : X) (b : Fin M) :
    b ∈ active readAt u x ↔ readAt (u b) x := by
  classical
  simp [active]

def pack (u : Fin M → X → V) (b : Fin M) (x : X) : V :=
  u ((reorder (active readAt u x)).symm b) x

theorem pack_get (u : Fin M → X → V) (b : Fin M) (x : X) :
    pack readAt u (reorder (active readAt u x) b) x = u b x := by simp [pack]

def Consistent : Prop := ∀ u v : X → V,
  (∀ x, readAt u x → readAt v x → u x = v x) → readAt u = readAt v

theorem pack_injective (h : Consistent readAt) :
    Function.Injective (pack (M := M) readAt) := by
  intro u v e
  have he (b : Fin M) : readAt (u b) = readAt (v b) := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      apply h
      intro x hx hx'
      have hs := (mem_active readAt u x b).mpr hx
      have ht := (mem_active readAt v x b).mpr hx'
      have eq := reorder_agree hs ht (fun c hc => by simp only [mem_active, ih c hc])
      rw [← pack_get readAt u b x, ← pack_get readAt v b x, e, eq]
  funext b x
  have hs : active readAt u x = active readAt v x := by
    ext c
    simp only [mem_active, he c]
  rw [← pack_get readAt u b x, ← pack_get readAt v b x, e,hs]

def perm [Finite X] [Finite V] (h : Consistent readAt) :
    Equiv.Perm (Fin M → X → V) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (pack_injective readAt h))

end Requests

namespace Fails
variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [Inhabited V] [Fintype V]
  {A : Finset G} (h : Fails A V)
include h

def packed (M : ℕ) : Equiv.Perm (Fin M → Tape A V) :=
  Requests.perm h.readAt (fun _ _ eq => h.same_reads eq)

theorem packed_at {M : ℕ} (u : Fin M → Tape A V) (b : Fin M) (a : Address A) :
    h.packed M u (Requests.reorder (Requests.active h.readAt u a) b) a = u b a :=
  Requests.pack_get _ _ _ _

end Fails
end Sidon
end
end

-- Sidon.Weights
section
noncomputable section

open Finset Real
namespace Sidon

theorem log_count {α β : Type*} [DecidableEq β] (s : Finset α) (F : α → β)
    (w : β → ℝ) (r : β → ℕ) (hw : ∀ b, 0 < w b)
    (hm : ∑ b ∈ s.image F, w b ≤ 1)
    (hc : ∀ b ∈ s.image F, #{x ∈ s | F x = b} * 2 ^ r b ≤ s.card) :
    ∑ x ∈ s, ((r (F x) : ℝ) * log 2 + log (w (F x))) ≤ 0 := by
  let f (b : β) : ℝ := 2 ^ r b * w b
  have bound : ∑ x ∈ s, f (F x) ≤ (s.card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g := F) (t := s.image F) (fun _ hx => mem_image_of_mem F hx)]
    calc
      _ ≤ ∑ b ∈ s.image F, (s.card : ℝ) * w b := by
        apply sum_le_sum
        intro b hb
        have hbr : (#{x ∈ s | F x = b} : ℝ) * 2 ^ r b ≤ (s.card : ℝ) := by
          exact_mod_cast hc b hb
        calc
          _ = ∑ _x ∈ s with F _x = b, f b :=
            sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            unfold f
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hbr (hw b).le
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) hm
  calc
    _ ≤ ∑ x ∈ s, (f (F x) - 1) := by
      refine sum_le_sum fun x _ => ?_
      have hp := hw (F x)
      have h := log_le_sub_one_of_pos (show 0 < f (F x) by unfold f; positivity)
      rw [show f (F x) = 2 ^ r (F x) * w (F x) from rfl,
        log_mul (by positivity) hp.ne', log_pow] at h
      exact h
    _ ≤ 0 := by simpa [sum_sub_distrib] using sub_nonpos.mpr bound

def mass {C : Type*} (u N : ℝ) (c : Option C) : ℝ :=
  match c with
  | none => 1 / (1 + u)
  | some _ => (u / N) / (1 + u)

lemma mass_pos {u N : ℝ} (hu : 0 < u) (hn : 1 ≤ N) {C : Type*} (c : Option C) :
    0 < mass u N c := by
  cases c <;> simp only [mass] <;> positivity

lemma mass_sum {C : Type*} (S : Finset C) {u N : ℝ} (hu : 0 < u) (hn : 1 ≤ N)
    (hs : (S.card : ℝ) ≤ N) : ∑ c ∈ S.insertNone, mass u N c ≤ 1 := by
  rw [sum_insertNone]
  simp only [mass, sum_const, nsmul_eq_mul]
  have hN : 0 < N := by linarith
  have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ u / N / (1+u) by positivity)
  refine (add_le_add_right hm _).trans ?_
  field_simp
  linarith

lemma mass_cost {u N : ℝ} (hu : 0 < u) (hn : 1 ≤ N) {C : Type*} [DecidableEq C]
    (c : Option C) :
    -log (mass u N c) ≤ u + if c ≠ none then log (N / u) else 0 := by
  have h := log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
  have hN : 0 < N := by linarith
  cases c with
  | none =>
    simp only [mass, one_div, log_inv, neg_neg, ne_eq, not_true_eq_false, ite_false, add_zero]
    linarith
  | some x =>
    simp only [mass, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
    rw [log_div (by positivity) (by positivity), log_div hu.ne' hN.ne', log_div hN.ne' hu.ne']
    linarith

lemma prod_mass {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (u N : I → ℝ) (hu : ∀ i, 0 < u i) (hn : ∀ i, 1 ≤ N i)
    (S : I → Finset C) (hS : ∀ i, ((S i).card : ℝ) ≤ N i)
    (T : Finset (I → Option C)) (ht : ∀ t ∈ T, ∀ i, t i ∈ (S i).insertNone) :
    ∑ t ∈ T, ∏ i, mass (u i) (N i) (t i) ≤ 1 := by
  let L (i : I) := (S i).insertNone
  have sub : T ⊆ Fintype.piFinset L := fun {t} h => Fintype.mem_piFinset.mpr (ht t h)
  apply (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ =>
    prod_nonneg fun i _ => (mass_pos (hu i) (hn i) (t i)).le)).trans
  rw [← prod_univ_sum L (fun i => mass (u i) (N i))]
  apply Finset.prod_le_one₀
  · intro i _
    exact sum_nonneg fun _ _ => (mass_pos (hu i) (hn i) _).le
  · intro i _
    exact mass_sum _ (hu i) (hn i) (hS i)

end Sidon
end
end

-- Sidon.Record
section
noncomputable section

open Finset Real
namespace Sidon

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem record_cost {A : Finset G} {k d : ℕ}
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    {β : Type*} [DecidableEq β] (R : (Fin d → Finset G) → β)
    (P N : β → Finset G) (g : β → Fin d → G)
    (he : ∀ φ ∈ maps A d, (P (R φ),N (R φ)) ∈ patterns A ∧
      ∀ i, signed (P (R φ)) (N (R φ)) (φ i) = g (R φ) i)
    (w : β → ℝ) (hw : ∀ b, 0 < w b)
    (hm : ∑ b ∈ (maps A d).image R, w b ≤ 1) :
    (d : ℝ) * log 2 * ∑ φ ∈ maps A d, ((P (R φ) ∪ N (R φ)).card : ℝ) ≤
      k * ∑ φ ∈ maps A d, -log (w (R φ)) := by
  have hv : ∀ b ∈ (maps A d).image R, (P b, N b) ∈ patterns A := by
    intro b hb
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hb
    exact (he φ hφ).1
  have hq : ∀ b, ∃ Q : Finset G, b ∈ (maps A d).image R →
      Q ⊆ P b ∪ N b ∧ AddDissociated (Q : Set G) ∧ (P b ∪ N b).card ≤ k * Q.card := by
    intro b
    by_cases h : b ∈ (maps A d).image R
    · obtain ⟨Q,hQ,hi,hc⟩ := hA _ (mem_patterns.mp (hv b h)).1
      exact ⟨Q,fun _ => ⟨hQ,hi,hc⟩⟩
    · exact ⟨∅, fun hb => (h hb).elim⟩
  choose Q hQ using hq
  let r (b : β) := d * (Q b).card
  have hc : ∀ b ∈ (maps A d).image R,
      #{φ ∈ maps A d | R φ = b} * 2 ^ r b ≤ #(maps A d) := by
    intro b hb
    have sub : {φ ∈ maps A d | R φ = b} ⊆ fiber A (P b) (N b) (g b) := by
      intro φ hφ
      obtain ⟨hφ', rfl⟩ := mem_filter.mp hφ
      exact mem_filter.mpr ⟨hφ',(he φ hφ').2⟩
    obtain ⟨ha,hd,_⟩ := hQ b hb
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
      (scaled_fiber_bound _ (hv b hb) ha hd le_rfl)
  have hlog := log_count _ _ _ r hw hm hc
  rw [sum_add_distrib, ← le_neg_iff_add_nonpos_right, ← sum_neg_distrib] at hlog
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro φ hφ
  have h := (hQ (R φ) (mem_image_of_mem _ hφ)).2.2
  have hr : ((P (R φ) ∪ N (R φ)).card : ℝ) ≤ k * ((Q (R φ)).card : ℝ) := by
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left hr (mul_nonneg (by positivity) (log_nonneg (by norm_num)))).trans ?_
  simp only [r, Nat.cast_mul]
  exact le_of_eq (by ring)

section entries
variable {I C Ω : Type*} [Fintype I] [DecidableEq C]

lemma entry_cost (s : Finset Ω) (c : Ω → Option C) {u N : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hn : 1 ≤ N)
    (hc : (#{x ∈ s | c x ≠ none} : ℝ) ≤ s.card * u) :
    ∑ x ∈ s, -log (mass u N (c x)) ≤ s.card * (u * (1 + log (N / u))) := by
  have hp : 0 ≤ log (N/u) := log_nonneg ((one_le_div hu).mpr (hu'.trans hn))
  apply (sum_le_sum (s := s) (fun x _ => mass_cost hu hn (c x))).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hc hp]

theorem total_cost (s : Finset Ω) (R : Ω → I → Option C)
    (u N : I → ℝ) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1) (hn : ∀ i, 1 ≤ N i)
    (hc : ∀ i, (#{x ∈ s | R x i ≠ none} : ℝ) ≤ s.card * u i) :
    ∑ x ∈ s, -log (∏ i, mass (u i) (N i) (R x i)) ≤
      s.card * ∑ i, u i * (1 + log (N i / u i)) := by
  calc
    _ = ∑ x ∈ s, ∑ i, -log (mass (u i) (N i) (R x i)) := by
      apply sum_congr rfl
      intro x _
      rw [log_prod (fun i _ => (mass_pos (hu i) (hn i) (R x i)).ne'), sum_neg_distrib]
    _ ≤ _ := by
      rw [sum_comm, Finset.mul_sum]
      exact sum_le_sum fun i _ => entry_cost s (fun x => R x i) (hu i) (hu' i) (hn i) (hc i)
end entries

theorem counting {A : Finset G} {k d : ℕ}
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    {I C Y : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (T : Finset Y) (R : Y → (Fin d → Finset G) → I → Option C)
    (P N : Y → (I → Option C) → Finset G) (g : Y → (I → Option C) → Fin d → G)
    (he : ∀ y ∈ T, ∀ φ ∈ maps A d, (P y (R y φ),N y (R y φ)) ∈ patterns A ∧
      ∀ j, signed (P y (R y φ)) (N y (R y φ)) (φ j) = g y (R y φ) j)
    (u K : I → ℝ) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1) (hn : ∀ i, 1 ≤ K i)
    (S : Y → I → Finset C) (hS : ∀ y ∈ T, ∀ i, ((S y i).card : ℝ) ≤ K i)
    (hr : ∀ y ∈ T, ∀ φ ∈ maps A d, ∀ i, R y φ i ∈ (S y i).insertNone)
    (hc : ∀ i, (#{z ∈ T ×ˢ maps A d | R z.1 z.2 i ≠ none} : ℝ) ≤
      (↑(#(T ×ˢ maps A d)) : ℝ) * u i) :
    (d : ℝ) * log 2 * (∑ y ∈ T, ∑ φ ∈ maps A d,
      ((P y (R y φ) ∪ N y (R y φ)).card : ℝ)) ≤
      k * ((↑(#(T ×ˢ maps A d)) : ℝ) * ∑ i, u i * (1 + log (K i / u i))) := by
  have ht := total_cost (T ×ˢ maps A d) (fun z => R z.1 z.2) u K hu hu' hn hc
  rw [sum_product] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro y hy
  apply record_cost hA (R y) (P y) (N y) (g y) (he y hy)
    (fun r => ∏ i, mass (u i) (K i) (r i))
  · exact fun r => prod_pos fun i _ => mass_pos (hu i) (hn i) (r i)
  · apply prod_mass u K hu hn (S y) (hS y hy)
    intro r hh
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hh
    exact hr y hy φ hφ

end Sidon
end
end

-- Sidon.Average
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

open scoped Classical in
def ind (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
@[simp] theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind,h]
theorem ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ}

omit [Nonempty Ω] in
theorem avg_cons (F : (Fin (M+1) → Ω) → ℝ) :
    (𝔼 u, F u) = 𝔼 a, 𝔼 v : Fin M → Ω, F (Fin.cons a v) := by
  let e := Fin.consEquiv (fun _ : Fin (M+1) => Ω)
  rw [← Fintype.expect_equiv e (fun p => F (e p)) F (fun _ => rfl),
      ← univ_product_univ, expect_product]
  rfl

theorem avg_total (M : ℕ) (f : Ω → ℝ) :
    (𝔼 u : Fin M → Ω, ∑ b, f (u b)) = M * 𝔼 a, f a := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [avg_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      expect_add_distrib, Fintype.expect_const, ih]
    push_cast
    ring

def first (P Q : Ω → Prop) (u : Fin M → Ω) : Prop :=
  ∃ b, Q (u b) ∧ ∀ c < b, ¬P (u c)

omit [Fintype Ω] [Nonempty Ω] in
theorem first_cons {P Q : Ω → Prop} (hq : ∀ a, Q a → P a) (a : Ω) (u : Fin M → Ω) :
    ind (first P Q (Fin.cons a u)) =
      ind (Q a) + (1 - ind (P a)) * ind (first P Q u) := by
  have e : first P Q (Fin.cons a u) ↔ Q a ∨ (¬P a ∧ first P Q u) := by
    unfold first
    rw [Fin.exists_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ, Fin.succ_lt_succ_iff,
      Fin.not_lt_zero]
    grind
  rw [e]
  by_cases h : P a
  · simp [h]
  · have hq' : ¬Q a := fun q => h (hq a q)
    simp [h,hq']

theorem first_average (M : ℕ) {P Q : Ω → Prop} (hq : ∀ a, Q a → P a) :
    (𝔼 u : Fin M → Ω, ind (first P Q u)) * (𝔼 a, ind (P a)) =
      (1 - (1 - (𝔼 a, ind (P a))) ^ M) * (𝔼 a, ind (Q a)) := by
  induction M with
  | zero => simp [first,ind]
  | succ M ih =>
    rw [avg_cons]
    simp_rw [first_cons hq, expect_add_distrib, Fintype.expect_const, ← mul_expect]
    rw [← expect_mul, expect_sub_distrib, Fintype.expect_const, pow_succ]
    linear_combination (1 - (𝔼 a, ind (P a))) * ih

end Sidon
end
end

-- Sidon.Lower
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

lemma pow16 (m : ℕ) : (16:ℝ)^m = (4^m)^2 := by
  rw [← pow_mul,Nat.mul_comm m,pow_mul]
  norm_num

lemma threshold {r : ℝ} (hr : r ≤ 1) {T : ℕ} (hT : 1 ≤ 16^T*r) :
    ∃ t ≤ T, 1 ≤ 16^t*r ∧ 16^t*r ≤ 16 := by
  classical
  have he : ∃ t : ℕ, 1 ≤ 16^t*r := ⟨T,hT⟩
  refine ⟨Nat.find he, Nat.find_min' he hT, Nat.find_spec he, ?_⟩
  cases ht : Nat.find he with
  | zero => rw [pow_zero]; linarith
  | succ t =>
    have h := Nat.find_min he (show t < Nat.find he by omega)
    rw [pow_succ]
    linarith

lemma hit_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (m : ℕ) (hm : 1 ≤ m*r) :
    1/2 ≤ 1-(1-r)^m := by
  have h : 2 ≤ (1+r)^m :=
    le_trans (by linarith : (2:ℝ) ≤ 1 + m*r) (one_add_mul_le_pow (by linarith : -2 ≤ r) m)
  have hp : 0 ≤ 1-r := by linarith
  have hq := mul_le_mul_of_nonneg_left h (pow_nonneg hp m)
  rw [← mul_pow] at hq
  have hc : ((1-r)*(1+r))^m ≤ 1 :=
    pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg r])
  linarith

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def chance (P : Ω → Prop) := 𝔼 w, ind (P w)

omit [Nonempty Ω] in
theorem chance_nn (P : Ω → Prop) : 0 ≤ chance P := expect_nonneg (fun _ _ => ind_nn _)
theorem chance_le (P : Ω → Prop) : chance P ≤ 1 :=
  expect_le univ_nonempty (fun _ _ => ind_le _)

theorem chance_size {P : Ω → Prop} (hp : 0 < chance P) {T : ℕ} (hT : Fintype.card Ω ≤ T) :
    1 ≤ (16:ℝ)^T * chance P := by
  classical
  have count : (Fintype.card Ω : ℝ) * chance P = (#{w | P w} : ℝ) := by
    unfold chance ind
    rw [Fintype.card_mul_expect,sum_boole]
  have hn := Fintype.card_pos (α := Ω)
  have h : 0 < (#{w | P w} : ℝ) := count ▸ mul_pos (by positivity) hp
  have hh : 0 < #{w | P w} := by exact_mod_cast h
  have hb : (Fintype.card Ω : ℝ) ≤ 16^T := by
    exact_mod_cast hT.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hp.le)
  rw [count]
  exact_mod_cast hh

def wins (P Q : Ω → Prop) (t : ℕ) : ℝ :=
  𝔼 u : Fin (16^t) → Ω, ind (first P Q u)

theorem first_lower (P Q : Ω → Prop) (hq : ∀ a, Q a → P a) {T : ℕ}
    (hT : Fintype.card Ω ≤ T) :
    chance Q / √(chance P) ≤
      8 * ∑ t ∈ range (T+1), wins P Q t / 4^t := by
  have nn (t : ℕ) : 0 ≤ wins P Q t / 4^t :=
    div_nonneg (expect_nonneg fun _ _ => ind_nn _) (by positivity)
  rcases (chance_nn P).eq_or_lt with h | h
  · rw [← h,sqrt_zero,div_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun t _ => nn t))
  obtain ⟨t,ht,hl,hu⟩ := threshold (chance_le P) (chance_size h hT)
  have hh := hit_half h.le (chance_le P) (16^t) (by push_cast; exact hl)
  have h1 : wins P Q t * chance P =
      (1 - (1 - chance P)^(16^t)) * chance Q := first_average _ hq
  have h2 : chance Q ≤ 2 * (wins P Q t * chance P) := by
    rw [h1]
    nlinarith only [mul_le_mul_of_nonneg_right hh (chance_nn Q)]
  have hc : 4^t * √(chance P) ≤ 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt h.le,← pow16]
    norm_num
    exact hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (fun u _ => nn u) (mem_range.mpr (Nat.lt_succ_of_le ht))) (by norm_num))
  have hw : 0 ≤ wins P Q t := expect_nonneg (fun _ _ => ind_nn _)
  calc
    _ ≤ 2 * (wins P Q t * chance P) / √(chance P) :=
      div_le_div_of_nonneg_right h2 (sqrt_nonneg _)
    _ = 2 * wins P Q t * √(chance P) := by
      rw [div_eq_iff (sqrt_pos_of_pos h).ne']
      linear_combination -2 * wins P Q t * sq_sqrt h.le
    _ ≤ 8 * (wins P Q t / 4^t) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hc hw]

end Sidon
end
end

-- Sidon.Upper
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

def cost (u K : ℝ) := u * (1 + log (K/u))

theorem cost_zero (K : ℝ) : cost 0 K = 0 := by simp [cost]
theorem cost_single {u : ℝ} (hu : 0 ≤ u) : cost u 1 ≤ 1 := by
  rcases hu.eq_or_lt with h | h
  · rw [← h,cost_zero]; norm_num
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < 1/u)
  unfold cost
  nlinarith only [mul_le_mul_of_nonneg_left h1 hu, mul_one_div_cancel h.ne']

theorem cost_compare {u K : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hK : 1 ≤ K) : cost u K ≤ cost u 1 * (1 + log K) := by
  rcases hu.eq_or_lt with h | h
  · rw [← h,cost_zero,cost_zero,zero_mul]
  have h1 := log_nonneg ((one_le_div h).mpr hu')
  have hk := log_nonneg hK
  have eq : log (K/u) = log K + log (1/u) := by
    rw [← log_mul (by linarith : K ≠ 0) (by positivity),mul_one_div]
  unfold cost
  rw [eq]
  nlinarith only [mul_nonneg (mul_nonneg hu h1) hk]

private def B (x : ℝ) := if x ≤ 1 then 2*x - x*√x else 1

private lemma B_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ B x := by
  unfold B
  split
  · rename_i h
    have hh := sqrt_le_sqrt h
    rw [sqrt_one] at hh
    nlinarith
  · norm_num

private lemma B_le {x : ℝ} (hx : 0 ≤ x) : B x ≤ 2*x := by
  unfold B
  split
  · exact sub_le_self _ (by positivity)
  · linarith

private lemma small_cost {x : ℝ} (hx : 0 ≤ x) :
    cost (x^2) 1 ≤ 4 * x * √x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp [cost]
  have hy : 0 < √x := sqrt_pos_of_pos h
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < (√x)⁻¹)
  have hl : log (1/x^2) = 4 * log ((√x)⁻¹) := by
    rw [one_div,log_inv,log_inv,log_pow]
    have hh := log_pow (√x) 2
    rw [sq_sqrt hx] at hh
    push_cast at *
    linarith
  have h2 : x^2 * (√x)⁻¹ = x * √x := by
    rw [← div_eq_mul_inv,div_eq_iff hy.ne',mul_assoc,mul_self_sqrt hx,pow_two]
  unfold cost
  rw [hl]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg x),h2,sq_nonneg x]

private lemma cost_step {x : ℝ} (hx : 0 ≤ x) :
    cost (min 1 (x^2)) 1 ≤ 8 * (B x - B (4*x) / 4) := by
  by_cases h : 4*x ≤ 1
  · have h1 : x ≤ 1 := by linarith
    have h2 : x^2 ≤ 1 := by nlinarith
    have hs : √(4*x) = 2*√x := by
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 from by
        rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
    rw [min_eq_right h2]
    refine (small_cost hx).trans ?_
    simp only [B,h,h1,ite_true,hs]
    nlinarith only [mul_nonneg hx (sqrt_nonneg x)]
  · refine (cost_single (by positivity : 0 ≤ min 1 (x^2))).trans ?_
    have h1 : B (4*x) = 1 := by simp [B,h]
    rw [h1]
    unfold B
    split
    · rename_i ht
      have hs := sqrt_le_sqrt ht
      rw [sqrt_one] at hs
      have hh : 1/2 ≤ √x := by nlinarith [sq_sqrt hx,sqrt_nonneg x]
      have he : 3/8 ≤ 2*x-x*√x := by
        have hh' := mul_nonneg (show 0 ≤ 2*√x-1 by linarith)
          (show 0 ≤ 3+4*√x-4*(√x)^2 by nlinarith [sqrt_nonneg x])
        rw [sq_sqrt hx] at hh'
        nlinarith only [hh',sq_sqrt hx]
      linarith
    · norm_num

theorem dyadic_cost {a K : ℝ} (ha : 0 ≤ a) (hK : 1 ≤ K) (T : ℕ) :
    (∑ t ∈ range T, cost (min 1 (16^t*a)) K / 4^t) ≤
      16 * √a * (1 + log K) := by
  let z (t : ℕ) := 4^t * √a
  let F (t : ℕ) := 8 * B (z t) / 4^t
  have hn (t : ℕ) : 0 ≤ z t := by unfold z; positivity
  have hs (t : ℕ) : cost (min 1 (16^t*a)) 1 / 4^t ≤ F t - F (t+1) := by
    have h1 : z t ^ 2 = 16^t*a := by unfold z; rw [mul_pow,sq_sqrt ha,pow16]
    have h2 : z (t+1) = 4 * z t := by unfold z; rw [pow_succ]; ring
    rw [← h1]
    apply (div_le_div_of_nonneg_right (cost_step (hn t)) (by positivity : (0:ℝ) ≤ 4^t)).trans
    unfold F
    rw [h2,pow_succ]
    exact le_of_eq (by ring)
  have hlog : 0 ≤ 1 + log K := by have := log_nonneg hK; positivity
  calc
    _ ≤ ∑ t ∈ range T, (F t - F (t+1)) * (1 + log K) := by
      apply sum_le_sum
      intro t _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs t) hlog)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (cost_compare (by positivity) (min_le_left _ _) hK) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,sum_range_sub']
      apply mul_le_mul_of_nonneg_right _ hlog
      refine (sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (B_nn (hn T))) (by positivity))).trans ?_
      simp only [F,z,pow_zero,one_mul,div_one]
      linarith [B_le (sqrt_nonneg a)]

end Sidon
end
end

-- Sidon.Normalize
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G V : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} [Fintype V] [Inhabited V] (h : Fails A V)
include h

def reached (j : ℕ) (x : G) (w : Tape A V) := j ≤ h.process.height A.card w x

def r (j : ℕ) (x : G) := chance (h.reached j x)

def times (i j : ℕ) (x : G) (w : Tape A V) : Finset ℕ :=
  (range A.card).filter fun t => h.process.chosen t w = i ∧ x ∈ h.process.layer t w j

def m (i j : ℕ) (x : G) : ℝ := 𝔼 w, ((h.times i j x w).card : ℝ)

def scale (i : ℕ) := ∑ x : ↥A, √(h.r (i+1) x.val)

def support {M : ℕ} (i : ℕ) (u : Fin M → Tape A V) : ℝ :=
  ∑ x : ↥A, ind (first (h.reached i x.val) (h.reached (i+1) x.val) u)

lemma r_nn (j : ℕ) (x : G) : 0 ≤ h.r j x := chance_nn _
lemma m_nn (i j : ℕ) (x : G) : 0 ≤ h.m i j x :=
  expect_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem r_eq (j : ℕ) (x : G) :
    (Fintype.card (Tape A V) : ℝ) * h.r j x = h.process.reach A.card j x := by
  unfold r chance
  rw [Fintype.card_mul_expect]
  change _ = ∑ w : Tape A V, if j ≤ h.process.height A.card w x then (1:ℝ) else 0
  apply sum_congr rfl
  intro w _
  by_cases h0 : j ≤ h.process.height A.card w x <;> simp [ind,reached,h0]

theorem m_eq (i j : ℕ) (x : G) :
    (Fintype.card (Tape A V) : ℝ) * h.m i j x = h.process.occ A.card i j x := by
  unfold m LayerProcess.occ LayerProcess.count
  rw [Fintype.card_mul_expect,sum_comm (s := range _)]
  apply sum_congr rfl
  intro w _
  rw [sum_boole]
  rfl

theorem S_eq (j : ℕ) :
    h.process.S A.card j = √(Fintype.card (Tape A V) : ℝ) * ∑ x : ↥A, √(h.r j x.val) := by
  unfold LayerProcess.S
  rw [← Finset.sum_attach h.process.A _,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← h.r_eq,sqrt_mul (by positivity)]

def Selected (i : ℕ) : Prop :=
  i < A.card ∧ 0 < h.scale i ∧ ∀ j : ℕ,
    (2:ℝ)^j * (∑ x : ↥A, √(h.r j x.val)) ≤ 2^i * (2 * h.scale i) ∧
    (2:ℝ)^i * (∑ x : ↥A, √(h.m i j x.val)) ≤ 2^j * (2 * h.scale i)

theorem select : ∃ i, h.Selected i := by
  have ha : h.process.A.Nonempty :=
    (h.process.exists_point default (mem_univ _) 0).mono (h.process.valid default (mem_univ _) 0)
  obtain ⟨i,hi,hpos,hs⟩ := h.process.selection A.card rfl ha univ_nonempty
  let c := √(Fintype.card (Tape A V) : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have he : h.process.S A.card (i+1) = c * h.scale i := h.S_eq _
  rw [he] at hpos
  refine ⟨i,hi,pos_of_mul_pos_right hpos hc.le,?_⟩
  intro j
  obtain ⟨h₁,h₂⟩ := hs j
  rw [he,h.S_eq j] at h₁
  have e : (∑ x ∈ h.process.A, √(h.process.occ A.card i j x)) =
      c * ∑ x : ↥A, √(h.m i j x.val) := by
    rw [← Finset.sum_attach h.process.A _,Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← h.m_eq,sqrt_mul (by positivity)]
  rw [he,e] at h₂
  constructor
  · apply le_of_mul_le_mul_left _ hc
    rw [mul_left_comm c, mul_left_comm c, mul_left_comm c 2]
    exact h₁
  · apply le_of_mul_le_mul_left _ hc
    rw [mul_left_comm c, mul_left_comm c, mul_left_comm c 2]
    exact h₂

omit h in
private theorem compare_roots {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (he : s ≤ r) :
    4*√s ≤ √r + 4*(s/√r) := by
  rcases hr.eq_or_lt with h0 | h0
  · have es : s = 0 := by linarith
    simp [es,← h0]
  have hp := sqrt_pos_of_pos h0
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,mul_assoc (4:ℝ) (s/√r),div_mul_cancel₀ _ hp.ne']
  nlinarith only [sq_nonneg (√r - 2*√s),sq_sqrt hr,sq_sqrt hs]

theorem support_lower {i : ℕ} (hi : h.Selected i) {T : ℕ}
    (hT : Fintype.card (Tape A V) ≤ T) :
    h.scale i ≤ 16 * ∑ t ∈ range (T+1),
      (𝔼 u : Fin (16^t) → Tape A V, h.support i u) / 4^t := by
  have ht (x : ↥A) : ∀ w, h.reached (i+1) x.val w → h.reached i x.val w :=
    fun w hw => Nat.le_trans (Nat.le_succ i) hw
  have hr (x : ↥A) : h.r (i+1) x.val ≤ h.r i x.val := by
    apply expect_le_expect
    intro w _
    by_cases hw : h.reached (i+1) x.val w
    · rw [ind_true hw,ind_true (ht x w hw)]
    · rw [ind_false hw]; exact ind_nn _
  have hp := (hi.2.2 i).1
  have hp' := le_of_mul_le_mul_left hp (by positivity)
  have hsum := sum_le_sum (s := (univ : Finset ↥A)) (fun x _ =>
    compare_roots (h.r_nn i x.val) (h.r_nn (i+1) x.val) (hr x))
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hsum
  have hst : h.scale i ≤ 2 * ∑ x : ↥A, h.r (i+1) x.val / √(h.r i x.val) := by
    unfold scale at *
    linarith
  apply hst.trans
  have h1 := sum_le_sum (s := (univ : Finset ↥A)) fun x _ =>
    first_lower (h.reached i x.val) (h.reached (i+1) x.val) (ht x) hT
  apply (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_sum,← mul_assoc, sum_comm]
  norm_num
  unfold support wins
  simp_rw [expect_sum_comm,div_eq_mul_inv,← Finset.sum_mul]
  exact le_rfl

end Fails
end Sidon
end
end

-- Sidon.Levels
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

def gap (i j : ℕ) := (i-j)+(j-i)

private def remSum (i j : ℕ) : ℝ :=
  if i ≤ j then 4*(3/4:ℝ)^(j-i) else 7-3*(3/4:ℝ)^(i-j)

private theorem rem_le (i j : ℕ) : 0 ≤ remSum i j ∧ remSum i j ≤ 7 := by
  have h (m : ℕ) := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (n := m)
  unfold remSum
  split
  · constructor
    · positivity
    · linarith [h (j-i)]
  · constructor
    · linarith [h (i-j)]
    · exact sub_le_self _ (by positivity)

theorem geom_levels (i n : ℕ) :
    (∑ j ∈ range n, (3/4:ℝ)^(gap i j)) ≤ 7 := by
  have h (j : ℕ) : (3/4:ℝ)^gap i j = remSum i j - remSum i (j+1) := by
    unfold gap remSum
    split_ifs with h1 h2
    · rw [Nat.sub_eq_zero_of_le h1, zero_add,show j+1-i = (j-i)+1 by omega,pow_succ]
      ring
    · omega
    · rw [show i = j+1 by omega]
      simp
      norm_num
    · rw [show j-i = 0 by omega,add_zero,show i-j = i-(j+1)+1 by omega,pow_succ]
      ring
  simp_rw [h]
  rw [sum_range_sub']
  exact (sub_le_self _ (rem_le i n).1).trans (rem_le i 0).2

private theorem decay {l r : ℕ} (h : l ≤ r) :
    (1/2:ℝ)^r ≤ (3/4:ℝ)^(r+l) := by
  calc
    _ ≤ ((3/4:ℝ)^2)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma two_scales {r l : ℕ} {B U : ℝ} (hb : 0 ≤ B)
    (h₁ : (2:ℝ)^r * U ≤ B) (h₂ : 4^l * U ≤ 2^r * B) :
    U ≤ B * (3/4)^l * (3/4)^r := by
  rcases le_total l r with h | h
  · calc
      _ ≤ B * (1/2)^r := by
        rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
        exact h₁
      _ ≤ _ := by rw [mul_assoc,← pow_add,add_comm l]; gcongr; exact decay h
  · calc
      _ ≤ B * (1/2)^l := by
        rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^l)
        calc
          _ = (4:ℝ)^l * U := by
            rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]; ring
          _ ≤ _ := h₂
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hb
      _ ≤ _ := by rw [mul_assoc,← pow_add]; gcongr; exact decay h

namespace Fails
variable {G V : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} [Fintype V] [Inhabited V] (h : Fails A V)
include h

def rate (i j l : ℕ) (x : G) : ℝ :=
  min (min (h.r j x) (h.m i j x)) ((h.r j x + h.m i j x)/16^l)

theorem rate_nn (i j l : ℕ) (x : G) : 0 ≤ h.rate i j l x := by
  have := h.r_nn j x
  have := h.m_nn i j x
  unfold rate
  positivity

theorem at_level {i : ℕ} (hi : h.Selected i) (j l : ℕ) :
    (∑ x : ↥A, √(h.rate i j l x.val)) ≤
      4 * h.scale i * (3/4)^l * (3/4)^(gap i j) := by
  let U := ∑ x : ↥A, √(h.rate i j l x.val)
  let R := ∑ x : ↥A, √(h.r j x.val)
  let D := ∑ x : ↥A, √(h.m i j x.val)
  have ur : U ≤ R := sum_le_sum fun x _ =>
    sqrt_le_sqrt ((min_le_left _ _).trans (min_le_left _ _))
  have um : U ≤ D := sum_le_sum fun x _ =>
    sqrt_le_sqrt ((min_le_left _ _).trans (min_le_right _ _))
  have ub : (4:ℝ)^l * U ≤ R + D := by
    unfold U R D
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hr := h.r_nn j x.val
    have hm := h.m_nn i j x.val
    have ha : h.rate i j l x.val ≤ (h.r j x.val + h.m i j x.val) / (4^l)^2 := by
      rw [← pow16]
      exact min_le_right _ _
    have hb := (le_div_iff₀ (by positivity)).mp ha
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (h.rate_nn _ _ _ _)]
    nlinarith only [hb,sq_sqrt hr,sq_sqrt hm,mul_nonneg (sqrt_nonneg (h.r j x.val))
      (sqrt_nonneg (h.m i j x.val))]
  have hs := hi.2.1
  have hR : (2:ℝ)^j * R ≤ 2^i * (2 * h.scale i) := (hi.2.2 j).1
  have hD : (2:ℝ)^i * D ≤ 2^j * (2 * h.scale i) := (hi.2.2 j).2
  have hc : (2:ℝ)^i ≤ 2^j * 2^(gap i j) := by
    rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold gap; omega)
  have hd : (2:ℝ)^j ≤ 2^i * 2^(gap i j) := by
    rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold gap; omega)
  apply two_scales (by positivity)
  · rcases le_total i j with hij | hij
    · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^i)
      rw [← mul_assoc,←pow_add,show i + gap i j = j by unfold gap; omega]
      exact (mul_le_mul_of_nonneg_left ur (by positivity : (0:ℝ) ≤ 2^j)).trans
        (hR.trans (by gcongr; linarith))
    · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
      rw [← mul_assoc,←pow_add,show j + gap i j = i by unfold gap; omega]
      exact (mul_le_mul_of_nonneg_left um (by positivity : (0:ℝ) ≤ 2^i)).trans
        (hD.trans (by gcongr; linarith))
  · have hr : R ≤ 2^(gap i j) * (2 * h.scale i) := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
      rw [←mul_assoc]
      exact hR.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    have hm : D ≤ 2^(gap i j) * (2 * h.scale i) := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^i)
      rw [←mul_assoc]
      exact hD.trans (mul_le_mul_of_nonneg_right hd (by positivity))
    exact ub.trans (by linarith)

theorem sum_levels {i : ℕ} (hi : h.Selected i) (l n : ℕ) :
    (∑ j ∈ range n, ∑ x : ↥A, √(h.rate i j l x.val)) ≤
      28 * h.scale i * (3/4)^l := by
  have hs := hi.2.1
  refine (sum_le_sum (s := range n) (fun j _ => h.at_level hi j l)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom_levels i n) (by positivity)).trans (le_of_eq (by ring))

end Fails
end Sidon
end
end

-- Sidon.Tail
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

def block (l : ℕ) := 16^(l+1)

def capacity (d l : ℕ) : ℝ :=
  3 * (2 * (block l : ℝ) + 1) ^ min (block l) d

def width (d l : ℕ) := (3/4:ℝ)^l * (1 + log (capacity d l))

lemma block_pos (l : ℕ) : 0 < block l := by unfold block; positivity
lemma cap_one (d l : ℕ) : 1 ≤ capacity d l := by
  have hh : 1 ≤ (2 * (block l : ℝ) + 1) ^ min (block l) d :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (block l); linarith)
  unfold capacity
  linarith

lemma width_nn (d l : ℕ) : 0 ≤ width d l := by
  have := log_nonneg (cap_one d l)
  unfold width
  positivity

private lemma geom_width (l : ℕ) :
    (3/4:ℝ)^l * (l+1) ≤ 7 * (7/8)^l := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/6) l
  calc
    _ ≤ (3/4:ℝ)^l * (7 * (1+1/6:ℝ)^l) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by rw [mul_left_comm,←mul_pow]; norm_num

theorem width_le {d : ℕ} (hd : 0 < d) (l : ℕ) :
    width d l ≤ 168 * (7/8:ℝ)^l * min (block l : ℝ) (d : ℝ) := by
  have hb := block_pos l
  have hp : (1:ℝ) ≤ block l := by exact_mod_cast hb
  have hk : (1:ℝ) ≤ (↑(min (block l) d) : ℝ) := by
    exact_mod_cast (show 1 ≤ min (block l) d from le_min hb hd)
  have he : log (2 * (block l : ℝ) + 1) ≤ 19*(l+1) := by
    apply (log_le_log (by positivity) (show 2 * (block l : ℝ) + 1 ≤ 3 * block l by linarith)).trans
    rw [log_mul (by norm_num) (by positivity)]
    unfold block
    push_cast
    rw [log_pow]
    push_cast
    have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hm : 1 + log (capacity d l) ≤ 24 * (l+1) * (↑(min (block l) d) : ℝ) := by
    unfold capacity
    rw [log_mul (by norm_num) (by positivity), log_pow]
    have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ (↑(min (block l) d) : ℝ) by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg (α := ℝ) (min (block l) d))]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (3/4:ℝ)^l)).trans ?_
  rw [← Nat.cast_min]
  nlinarith only [mul_le_mul_of_nonneg_right (geom_width l) (Nat.cast_nonneg (α := ℝ) (min (block l) d))]

lemma geom_seven (n : ℕ) : (∑ l ∈ range n, (7/8:ℝ)^l) ≤ 8 := by
  have h (l : ℕ) : (7/8:ℝ)^l = 8*(7/8:ℝ)^l - 8*(7/8:ℝ)^(l+1) := by rw [pow_succ]; ring
  calc
    _ = ∑ l ∈ range n, (8*(7/8:ℝ)^l - 8*(7/8:ℝ)^(l+1)) :=
      sum_congr rfl (fun l _ => h l)
    _ ≤ 8 := by
      rw [sum_range_sub' (fun l => 8*(7/8:ℝ)^l),pow_zero,mul_one]
      exact sub_le_self _ (by positivity)

theorem choose_dimension (C : ℝ) (hc : 0 < C) :
    ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ,
      C * (∑ l ∈ range L, width d l) < d * log 2 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < log 2 / (2*C*168*8) by positivity) (by norm_num : (7/8:ℝ) < 1)
  let B := ∑ l ∈ range m, 168 * (7/8:ℝ)^l * block l
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => by positivity)
  obtain ⟨d,hd⟩ := exists_nat_gt (2*C*B/log 2)
  have hd' : 0 < d := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hd)
  refine ⟨d,hd',fun L => ?_⟩
  have hhead : (∑ l ∈ range m, width d l) ≤ B := by
    refine sum_le_sum fun l _ => (width_le hd' l).trans ?_
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have htail : (∑ l ∈ range L, width d (m+l)) ≤ 168 * (7/8:ℝ)^m * d * 8 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (geom_seven L) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    refine (width_le hd' _).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ (d:ℝ)) (by positivity))
    rw [pow_add]
    exact le_of_eq (by ring)
  have he : (∑ l ∈ range L, width d l) ≤ ∑ l ∈ range (m+L), width d l :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun l _ _ => width_nn d l)
  rw [sum_range_add] at he
  have h1 := (div_lt_iff₀ hlog).mp hd
  have h2 := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hm)
    (show (0:ℝ) < d by positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (he.trans (add_le_add hhead htail)) hc.le)
    (by linarith)

end Sidon
end
end

-- Sidon.Assemble
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G V : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} [Fintype V] [Inhabited V] (h : Fails A V)
include h

def budget (d i L t : ℕ) :=
  ∑ l ∈ range L, ∑ j ∈ range (A.card+1), ∑ x : ↥A,
    cost (min 1 (16^t * h.rate i j l x.val)) (capacity d l)

theorem budget_bound {i : ℕ} (hi : h.Selected i) (d L T : ℕ) :
    (∑ t ∈ range T, h.budget d i L t / 4^t) ≤
      16 * 28 * h.scale i * (∑ l ∈ range L, width d l) := by
  unfold budget
  simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [sum_comm, Finset.mul_sum]
  apply sum_le_sum
  intro l _
  rw [sum_comm]
  have hn : 0 ≤ 1 + log (capacity d l) := by
    have := log_nonneg (cap_one d l)
    positivity
  calc
    _ ≤ ∑ j ∈ range (A.card+1), ∑ x : ↥A,
        16 * √(h.rate i j l x.val) * (1 + log (capacity d l)) := by
      apply sum_le_sum
      intro j _
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      simpa only [div_eq_mul_inv] using
        dyadic_cost (h.rate_nn i j l x.val) (cap_one d l) T
    _ ≤ _ := by
      simp only [← Finset.sum_mul,← Finset.mul_sum]
      have hp := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.sum_levels hi l (A.card+1)) (by norm_num : (0:ℝ) ≤ 16)) hn
      refine hp.trans ?_
      unfold width
      exact le_of_eq (by ring)

theorem dimension_bound {i : ℕ} (hi : h.Selected i) (d k L T : ℕ)
    (hT : Fintype.card (Tape A V) ≤ T)
    (est : ∀ t ≤ T,
      (d : ℝ) * log 2 * (𝔼 u : Fin (16^t) → Tape A V, h.support i u) ≤
        k * h.budget d i L t) :
    (d : ℝ) * log 2 ≤ (16 * 16 * 28 * k) * (∑ l ∈ range L, width d l) := by
  have hd : 0 ≤ (d : ℝ) * log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  apply le_of_mul_le_mul_right _ hi.2.1
  apply le_trans (mul_le_mul_of_nonneg_left (h.support_lower hi hT) hd)
  rw [mul_left_comm,Finset.mul_sum ((range _)) _ ((d:ℝ)*log 2)]
  calc
    _ ≤ 16 * ∑ t ∈ range (T+1), (k:ℝ) * (h.budget d i L t / 4^t) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro t ht
      rw [← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (est t (Nat.le_of_lt_succ (mem_range.mp ht))) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h.budget_bound hi d L (T+1)) (Nat.cast_nonneg k))
        (by norm_num : (0:ℝ) ≤ 16)).trans ?_
      exact le_of_eq (by ring)

end Fails

abbrev VectorLabel (d : ℕ) := Fin d → Bool

def FixedEstimate (G : Type*) [AddCommGroup G] [DecidableEq G] : Prop :=
  ∀ (A : Finset G) (k d : ℕ),
    (∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) →
    ∀ (h : Fails A (VectorLabel d)) (i : ℕ), h.Selected i →
    ∀ t L : ℕ, 16^t * A.card ≤ L →
      (d : ℝ) * log 2 * (𝔼 u : Fin (16^t) → Tape A (VectorLabel d), h.support i u) ≤
        k * h.budget d i L t

theorem conclude {G : Type*} [AddCommGroup G] [DecidableEq G]
    (verify : FixedEstimate G) {d k : ℕ}
    (hd : ∀ L : ℕ, (16 * 16 * 28 * k : ℝ) * (∑ l ∈ range L, width d l) < d * log 2)
    (A : Finset G)
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) :
    ∃ f : G → VectorLabel d, ∀ v, AddDissociated {x | x ∈ A ∧ f x = v} := by
  by_contra bad
  have h : Fails A (VectorLabel d) := bad
  obtain ⟨i,hi⟩ := h.select
  let T := Fintype.card (Tape A (VectorLabel d))
  let L := 16^T * A.card
  exact (hd L).not_ge (h.dimension_bound hi d k L T le_rfl
    (fun t ht => verify A k d hA h i hi t L
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht))))

end Sidon
end
end

-- Sidon.Coefficients
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d : ℕ}
  (h : Fails A (VectorLabel d))
include h

def stepRel (w : Tape A (VectorLabel d)) (t : ℕ) :=
  h.witness (view w (h.process.height t w))

def eps (w : Tape A (VectorLabel d)) (t : ℕ) (x : G) : ℤ :=
  (if x ∈ (h.stepRel w t).pos then 1 else 0) -
    (if x ∈ (h.stepRel w t).neg then 1 else 0)

def coeff (i j : ℕ) (w : Tape A (VectorLabel d)) (x : G) : ℤ :=
  ∑ t ∈ h.times i j x w, h.eps w t x

lemma eps_abs (w : Tape A (VectorLabel d)) (t : ℕ) (x : G) :
    |h.eps w t x| ≤ 1 := by unfold eps; split_ifs <;> norm_num

lemma eps_ne {w : Tape A (VectorLabel d)} {t : ℕ} {x : G}
    (hx : x ∈ h.process.B w (h.process.height t w)) : h.eps w t x ≠ 0 := by
  change x ∈ (h.stepRel w t).pos ∪ (h.stepRel w t).neg at hx
  have hd : x ∈ (h.stepRel w t).pos → x ∉ (h.stepRel w t).neg :=
    fun hx => Finset.disjoint_left.mp (h.stepRel w t).disj hx
  rw [mem_union] at hx
  unfold eps
  split_ifs <;> grind

theorem coeff_abs (i j : ℕ) (w : Tape A (VectorLabel d)) (x : G) :
    |h.coeff i j w x| ≤ (h.times i j x w).card := by
  unfold coeff
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := h.times i j x w) (fun t _ => h.eps_abs w t x)

theorem times_reach {i j : ℕ} {w : Tape A (VectorLabel d)} {x : G}
    (hne : (h.times i j x w).Nonempty) : h.reached j x w := by
  obtain ⟨t,ht⟩ := hne
  obtain ⟨ht,_,hx⟩ := mem_filter.mp ht
  exact (mem_filter.mp hx).2.symm.le.trans (h.process.height_mono (mem_range.mp ht).le w x)

theorem times_card (i : ℕ) (w : Tape A (VectorLabel d)) (x : G) :
    (h.times i i x w).card = if i+1 ≤ h.process.height A.card w x then 1 else 0 := by
  have aux (n : ℕ) :
      ((range n).filter (fun t => h.process.chosen t w = i ∧
        x ∈ h.process.layer t w i)).card =
        if i+1 ≤ h.process.height n w x then 1 else 0 := by
    induction n with
    | zero => simp [LayerProcess.height]
    | succ n ih =>
      rw [range_add_one,filter_insert,h.process.height_step]
      have hnot : n ∉ (range n).filter (fun t => h.process.chosen t w = i ∧
          x ∈ h.process.layer t w i) := by simp
      split
      · rw [card_insert_of_notMem hnot,ih]
        simp only [LayerProcess.layer,mem_filter] at *
        split_ifs <;> grind
      · rw [ih]
        simp only [LayerProcess.layer,mem_filter] at *
        split_ifs <;> grind
  exact aux A.card

lemma self_le (i : ℕ) (w : Tape A (VectorLabel d)) (x : G) :
    |h.coeff i i w x| ≤ 1 := by
  apply (h.coeff_abs i i w x).trans
  rw [h.times_card]
  split <;> norm_num

lemma self_advances (i : ℕ) (w : Tape A (VectorLabel d)) (x : G) :
    h.coeff i i w x ≠ 0 ↔ h.reached (i+1) x w := by
  unfold reached
  by_cases ha : i+1 ≤ h.process.height A.card w x
  · have hc := h.times_card i w x
    rw [ite_eq_left ha] at hc
    obtain ⟨t,ht⟩ := card_eq_one.mp hc
    have hm : t ∈ h.times i i x w := by simp [ht]
    have hx := (mem_filter.mp (mem_filter.mp hm).2.2).1
    rw [coeff,ht,sum_singleton]
    exact iff_of_true (h.eps_ne hx) ha
  · have hc := h.times_card i w x
    rw [ite_eq_right ha, card_eq_zero] at hc
    simp [coeff,hc,ha]

theorem signed_step (w : Tape A (VectorLabel d)) (t : ℕ) :
    ∑ x : ↥A, h.eps w t x.val • x.val = (0 : G) := by
  have eq (S : Finset G) (hS : S ⊆ A) :
      (∑ x ∈ A, (if x ∈ S then (1:ℤ) else 0) • x) = ∑ x ∈ S, x := by
    simp only [ite_smul,one_smul,zero_smul]
    rw [sum_ite_mem,inter_eq_right.mpr hS]
  have hsub := union_subset_iff.mp (h.stepRel w t).sub
  change (∑ x ∈ A.attach, h.eps w t x.val • x.val) = 0
  rw [sum_attach A (fun x => h.eps w t x • x)]
  simp only [eps,sub_smul,sum_sub_distrib,eq _ hsub.1,eq _ hsub.2]
  exact sub_eq_zero.mpr (h.stepRel w t).relation

omit h in
def bit (v : VectorLabel d) (z : Fin d) : ℤ := if v z then 1 else 0

lemma at_step (w : Tape A (VectorLabel d)) (i t : ℕ) (ht : t < A.card)
    (x : ↥A) (z : Fin d) :
    (∑ j : Fin (A.card+1),
        (if h.process.chosen t w = i ∧ x.val ∈ h.process.layer t w j.val
         then h.eps w t x.val else 0) * bit (w (x,j)) z) =
      if h.process.chosen t w = i then
        h.eps w t x.val * bit (h.stepRel w t).value z else 0 := by
  have hj : h.process.height t w x.val < A.card+1 :=
    lt_of_le_of_lt (h.process.height_le _ _ _) (by omega)
  let a : Fin (A.card+1) := ⟨_,hj⟩
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · by_cases hi : h.process.chosen t w = i
    · by_cases hx : x.val ∈ h.process.B w (h.process.height t w)
      · have he : w (x,a) = (h.stepRel w t).value := by
          have he := (h.stepRel w t).common x.val hx
          change view w _ x.val = _ at he
          simpa only [view, dite_eq_left x.property, dite_eq_left hj] using he
        have hy : x.val ∈ h.process.layer t w a.val := mem_filter.mpr ⟨hx,rfl⟩
        rw [ite_eq_left ⟨hi,hy⟩,ite_eq_left hi,he]
      · have hy : x.val ∉ h.process.layer t w a.val := fun he => hx (mem_filter.mp he).1
        change x.val ∉ (h.stepRel w t).pos ∪ (h.stepRel w t).neg at hx
        simp only [mem_union,not_or] at hx
        simp [hy,eps,hx]
    · simp [hi]
  · intro j _ hne
    have hn : x.val ∉ h.process.layer t w j.val :=
      fun he => hne (Fin.ext (mem_filter.mp he).2.symm)
    simp [hn]

theorem aggregate (w : Tape A (VectorLabel d)) (i : ℕ) (z : Fin d) :
    (∑ x : ↥A, ∑ j : Fin (A.card+1),
      (h.coeff i j.val w x.val * bit (w (x,j)) z) • x.val) = (0 : G) := by
  simp only [coeff,times,sum_filter,Finset.sum_mul,Finset.sum_smul]
  simp_rw [sum_comm (t := range A.card)]
  refine sum_eq_zero ?_
  intro t ht
  have aux (x : ↥A) := congrArg (fun a : ℤ => a • x.val)
    (h.at_step w i t (mem_range.mp ht) x z)
  by_cases hc : h.process.chosen t w = i
  · have eq (x : ↥A) :
        (∑ j : Fin (A.card+1),
          ((if h.process.chosen t w = i ∧ x.val ∈ h.process.layer t w j.val
            then h.eps w t x.val else 0) * bit (w (x,j)) z) • x.val) =
        bit (h.stepRel w t).value z • (h.eps w t x.val • x.val) := by
      simpa only [sum_smul,ite_eq_left hc,←mul_smul,mul_comm (bit (h.stepRel w t).value z)]
        using aux x
    rw [sum_congr rfl (fun x _ => eq x), ← smul_sum, h.signed_step,smul_zero]
  · simp [hc]

end Fails
end Sidon
end
end

-- Sidon.Ordered
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

abbrev Trials {G : Type*} (A : Finset G) (d M : ℕ) := Fin M → Tape A (VectorLabel d)

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))
include h

open Requests

def requests (u : Trials A d M) (a : Address A) := (active h.readAt u a).card

def occurrences (i : ℕ) (u : Trials A d M) (a : Address A) :=
  ∑ b, (h.times i a.2.val a.1.val (u b)).card

def ordered (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M) : ℤ :=
  h.coeff i a.2.val (u ((reorder (active h.readAt u a)).symm b)) a.1.val

theorem ordered_abs (i : ℕ) (u : Trials A d M) (a : Address A) :
    ∑ b, |h.ordered i u a b| ≤ (h.occurrences i u a : ℤ) := by
  unfold ordered occurrences
  rw [Nat.cast_sum]
  rw [Equiv.sum_comp (reorder (active h.readAt u a)).symm
    (fun b => |h.coeff i a.2.val (u b) a.1.val|)]
  exact sum_le_sum fun b _ => h.coeff_abs _ _ _ _

theorem ordered_zero (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M)
    (hb : h.requests u a ≤ b.val) : h.ordered i u a b = 0 := by
  let s := active h.readAt u a
  let c := (reorder s).symm b
  have hn : c ∉ s := by
    intro hc
    have he := reorder_active hc
    rw [show reorder s c = b from Equiv.apply_symm_apply _ _] at he
    exact (before_lt hc).not_ge (he ▸ hb)
  have he : h.times i a.2.val a.1.val (u c) = ∅ := by
    by_contra he
    exact hn ((mem_active _ _ _ _).mpr (h.times_reach (nonempty_iff_ne_empty.mpr he)))
  change h.coeff _ _ (u c) _ = 0
  simp [coeff,he]

variable [NeZero M]

def sign (i : ℕ) (u : Trials A d M) (a : Address A) : ℤ :=
  if a.2.val = i then h.ordered i u a 0 else 0

def rest (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M) : ℤ :=
  if a.2.val = i ∧ b = 0 then 0 else h.ordered i u a b

def vec (i : ℕ) (u : Trials A d M) (a : Address A) (z : Fin d) : ℤ :=
  ∑ b, h.rest i u a b * bit (h.packed M u b a) z

def payload (i : ℕ) (u : Trials A d M) (a : Address A) : ℤ × (Fin d → ℤ) :=
  (h.sign i u a, h.vec i u a)

lemma sign_abs (i : ℕ) (u : Trials A d M) (a : Address A) : |h.sign i u a| ≤ 1 := by
  unfold sign
  split
  · rename_i he
    subst i
    exact h.self_le _ _ _
  · norm_num

lemma rest_le (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M) :
    |h.rest i u a b| ≤ |h.ordered i u a b| := by
  unfold rest
  split <;> simp

omit [NeZero M] in
lemma ordered_le (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M) :
    |h.ordered i u a b| ≤ (h.occurrences i u a : ℤ) :=
  (single_le_sum (f := fun c => |h.ordered i u a c|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans
    (h.ordered_abs i u a)

theorem vec_abs (i : ℕ) (u : Trials A d M) (a : Address A) (z : Fin d) :
    |h.vec i u a z| ≤ (h.occurrences i u a : ℤ) := by
  unfold vec
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.ordered_abs i u a))
  apply sum_le_sum
  intro b _
  apply le_trans _ (h.rest_le i u a b)
  unfold bit
  split <;> simp

theorem payload_zero {i : ℕ} {u : Trials A d M} {a : Address A}
    (he : h.occurrences i u a = 0) : h.payload i u a = 0 := by
  apply Prod.ext
  · change h.sign i u a = 0
    have hz := h.ordered_le i u a 0
    simp [he] at hz
    simp [sign,hz]
  · funext z
    have hz := h.vec_abs i u a z
    simpa [he,payload] using hz

lemma first_iff (u : Trials A d M) (a : Address A) (b : Fin M)
    (hb : h.readAt (u b) a) :
    reorder (active h.readAt u a) b = 0 ↔ ∀ c < b, ¬h.readAt (u c) a := by
  rw [Fin.ext_iff,reorder_active ((mem_active _ _ _ _).mpr hb),Fin.val_zero,
    before,card_eq_zero,filter_eq_empty_iff]
  simp only [mem_active]
  exact ⟨fun e c hc hr => e hr hc,fun e _ hr hc => e _ hc hr⟩

theorem sign_ne (u : Trials A d M) (x : ↥A) (q : Fin (A.card+1)) :
    h.sign q.val u (x,q) ≠ 0 ↔ first (h.reached q.val x.val) (h.reached (q.val+1) x.val) u := by
  let e := reorder (active h.readAt u (x,q))
  have act (b : Fin M) (hb : h.reached (q.val+1) x.val (u b)) :
      h.readAt (u b) (x,q) := (Nat.le_succ q.val).trans hb
  simp only [sign,ite_true,ordered,h.self_advances]
  constructor
  · intro hr
    exact ⟨e.symm 0,hr,(h.first_iff u (x,q) _ (act _ hr)).mp (e.apply_symm_apply 0)⟩
  · rintro ⟨b,hb,hc⟩
    have he : e b = 0 := (h.first_iff u (x,q) _ (act _ hb)).mpr hc
    change h.reached _ _ (u (e.symm 0))
    rwa [← he,e.symm_apply_apply]

theorem decompose (i : ℕ) (u : Trials A d M) (a : Address A) (z : Fin d) :
    (∑ b, h.coeff i a.2.val (u b) a.1.val * bit (u b a) z) =
      h.sign i u a * bit (h.packed M u 0 a) z + h.vec i u a z := by
  calc
    _ = ∑ b, h.ordered i u a b * bit (h.packed M u b a) z := by
      apply Fintype.sum_equiv (reorder (active h.readAt u a))
      intro b
      rw [h.packed_at,ordered,Equiv.symm_apply_apply]
    _ = _ := by
      have eq (b : Fin M) : h.ordered i u a b =
          (if b = 0 then h.sign i u a else 0) + h.rest i u a b := by
        by_cases hb : b = 0
        · subst b
          by_cases hi : a.2.val = i <;> simp [sign,rest,hi]
        · simp [rest,hb]
      simp_rw [eq,add_mul,ite_mul,zero_mul]
      rw [sum_add_distrib]
      simp [vec]

end Fails
end Sidon
end
end

-- Sidon.Equations
section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))

abbrev Contents (d : ℕ) := ℤ × (Fin d → ℤ)

def part (q : Fin (A.card+1)) (D : Address A → Contents d) (k : ℤ) :=
  A.filter fun x => ∃ hx : x ∈ A, (D (⟨x,hx⟩,q)).1 = k

def target (D : Address A → Contents d) (z : Fin d) : G :=
  -∑ x : ↥A, ∑ j : Fin (A.card+1), (D (x,j)).2 z • x.val

omit [AddCommGroup G] in
lemma mem_part (q : Fin (A.card+1)) (D : Address A → Contents d) (k : ℤ) (x : ↥A) :
    x.val ∈ part q D k ↔ (D (x,q)).1 = k := by
  simp [part,x.property]

omit [AddCommGroup G] in
lemma part_sub (q : Fin (A.card+1)) (D : Address A → Contents d) (k : ℤ) :
    part q D k ⊆ A := filter_subset _ _

omit [AddCommGroup G] in
lemma parts (q : Fin (A.card+1)) (D : Address A → Contents d) :
    (part q D 1,part q D (-1)) ∈ patterns A := by
  refine mem_patterns.mpr ⟨union_subset (part_sub _ _ _) (part_sub _ _ _),disjoint_left.mpr ?_⟩
  intro x hx hy
  let a : ↥A := ⟨x,part_sub _ _ _ hx⟩
  have e := (mem_part q D 1 a).mp hx
  have f := (mem_part q D (-1) a).mp hy
  omega

omit [AddCommGroup G] in
lemma card_by_ind (S : Finset G) (hs : S ⊆ A) :
    (S.card : ℝ) = ∑ x : ↥A, ind (x.val ∈ S) := by
  change _ = ∑ x ∈ A.attach, ind (x.val ∈ S)
  rw [sum_attach A (fun x => ind (x ∈ S))]
  trans ∑ x ∈ A, if x ∈ S then (1:ℝ) else 0
  · rw [sum_ite_mem,inter_eq_right.mpr hs]
    simp
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [hx]

lemma sum_over (S : Finset G) (hs : S ⊆ A) :
    (∑ x ∈ S, x) = ∑ x : ↥A, if x.val ∈ S then x.val else 0 := by
  change _ = ∑ x ∈ A.attach, if x.val ∈ S then x.val else 0
  rw [sum_attach A (fun x => if x ∈ S then x else 0),sum_ite_mem,inter_eq_right.mpr hs]

lemma signed_parts (q : Fin (A.card+1)) (D : Address A → Contents d)
    (hd : ∀ a, |(D a).1| ≤ 1) (φ : Fin d → Finset G) (z : Fin d) :
    signed (part q D 1) (part q D (-1)) (φ z) =
      ∑ x : ↥A, ((D (x,q)).1 * bit (assignment φ x.val) z) • x.val := by
  unfold signed
  rw [sum_over _ (inter_subset_left.trans (part_sub q D 1)),
    sum_over _ (inter_subset_left.trans (part_sub q D (-1))),←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have he := abs_le.mp (hd (x,q))
  have h0 : (D (x,q)).1 = 1 ∨ (D (x,q)).1 = -1 ∨ (D (x,q)).1 = 0 := by omega
  rcases h0 with e|e|e <;> by_cases hx : x.val ∈ φ z <;>
    simp [mem_part,bit,assignment,hx,e]

variable [NeZero M]
include h

theorem card_parts (q : Fin (A.card+1)) (u : Trials A d M) :
    (↑(#(part q (h.payload q.val u) 1 ∪ part q (h.payload q.val u) (-1))) : ℝ) =
      h.support q.val u := by
  rw [card_by_ind _ (union_subset (part_sub _ _ _) (part_sub _ _ _))]
  apply sum_congr rfl
  intro x _
  simp only [mem_union,mem_part,payload,←h.sign_ne]
  have := abs_le.mp (h.sign_abs q.val u (x,q))
  congr 1
  exact propext (by omega)

theorem recover (q : Fin (A.card+1)) (u : Trials A d M) (φ : Fin d → Finset G)
    (he : ∀ x : ↥A, h.packed M u 0 (x,q) = assignment φ x.val) (z : Fin d) :
    signed (part q (h.payload q.val u) 1) (part q (h.payload q.val u) (-1)) (φ z) =
      target (h.payload q.val u) z := by
  rw [signed_parts _ _ (h.sign_abs q.val u)]
  unfold target
  apply eq_neg_of_add_eq_zero_left
  have hz : (∑ b : Fin M, ∑ x : ↥A, ∑ j : Fin (A.card+1),
      (h.coeff q.val j.val (u b) x.val * bit (u b (x,j)) z) • x.val) = (0 : G) :=
    sum_eq_zero (fun b _ => h.aggregate (u b) q.val z)
  simp_rw [sum_comm (s := (univ : Finset (Fin M)))] at hz
  rw [←hz,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq (j : Fin (A.card+1)) :
      (∑ b, (h.coeff q.val j.val (u b) x.val * bit (u b (x,j)) z) • x.val) =
        (h.sign q.val u (x,j) * bit (h.packed M u 0 (x,j)) z) • x.val +
        h.vec q.val u (x,j) z • x.val := by
    rw [←Finset.sum_smul,←add_smul]
    exact congrArg (fun c : ℤ => c • x.val) (h.decompose q.val u (x,j) z)
  simp_rw [eq,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem q (mem_univ _),he]
  · rfl
  · intro j _ hj
    simp [sign,show j.val ≠ q.val from fun e => hj (Fin.ext e)]

end Fails
end Sidon
end
end

