import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Rows

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! A component with a high label must use a prescribed number of ports.
The inequalities below also handle the endpoint j = b. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree
open MvPolynomial (pderiv)
open scoped Classical

structure Window (b c j : ℕ) : Prop where
  high : b ≤ j
  force : ∀ a, a < c → b*a < j

variable {b j k c d : ℕ} {ρ : RTree → RTree} {s t : Bag} {m : Multiset Bag}

theorem Window.top (hb : 0 < b) (hc : 0 < c) : Window b c (b*c) := by
  constructor
  · simpa using Nat.mul_le_mul_left b hc
  exact fun a h => Nat.mul_lt_mul_of_pos_left h hb

theorem Window.one (hb : 0 < b) : Window b 1 b := by
  simpa using Window.top hb (Nat.zero_lt_succ 0)

theorem Window.inside (hc : 2 ≤ c) (hk : k < b) : Window b c (b*c-k) := by
  constructor
  · have h := Nat.mul_le_mul_left b hc
    rw [Nat.mul_two] at h
    omega
  intro a ha
  have h := Nat.mul_le_mul_left b ha
  rw [Nat.mul_succ] at h
  omega

theorem Window.zero (w : Window b c j) (h : Fit ρ b s) (hs : s.card < c) :
    (body ρ s).coeff j = 0 := h.vanish (w.force _ hs)

theorem d2_tiny (hf : Fit ρ b m.sum) (hv : Nonvoid m) (hm : m.sum.card ≤ 2)
    (hn : ¬ (m.card = 2 ∧ m.sum.card = 2)) :
    pderiv b (pderiv b (sealed ρ m)) = 0 := by
  have h : m.card ≤ 1 := by have := hv.bound; omega
  rcases Nat.eq_zero_or_pos m.card with he|he
  · rw [Multiset.card_eq_zero.mp he, sealed_zero, MvPolynomial.pderiv_one,map_zero]
  obtain ⟨s,rfl⟩ := Multiset.card_eq_one.mp (show m.card = 1 by omega)
  rw [Multiset.sum_singleton] at hf
  rw [show sealed ρ {s} = closeP (body ρ s) by simp [sealed], hf.mark le_rfl,
    hf.unmarked le_rfl]

theorem d2_singletons (hf : Fit ρ b m.sum) (hv : Nonvoid m)
    (hn : m.card = 2 ∧ m.sum.card = 2) :
    pderiv b (pderiv b (sealed ρ m)) = 2 := by
  obtain ⟨s,t,rfl⟩ := Multiset.card_eq_two.mp hn.1
  have hl := hv s (by simp)
  have hr := hv t (by simp)
  have hc := hn.2
  simp at hc hf
  have hs := hf.left.leading
  have ht := hf.right.leading
  rw [show s.card = 1 by omega, Nat.mul_one] at hs
  rw [show t.card = 1 by omega, Nat.mul_one] at ht
  rw [show sealed ρ {s,t} = closeP (body ρ s) * closeP (body ρ t) by simp [sealed],
    Derivation.leibniz, hf.left.mark le_rfl, hf.right.mark le_rfl, hs, ht, smul_eq_mul,
    smul_eq_mul, mul_one, mul_one, map_add, hf.left.mark le_rfl, hf.right.mark le_rfl, hs, ht,
    one_add_one_eq_two]

namespace Pack
variable {P : Pack} {a : State}

theorem top_filtered (hf : Fit ρ b P.labels) (wj : Window b P.size j) :
    pderiv j (P.realize ρ).U = over (P.marked.filter (fun z => z.2.card = 0))
      (fun a => (body ρ a.1).coeff j * sealed ρ a.2) := by
  rw [marked_U hf wj.high]
  apply over_filter
  intro z hz h
  have := (valid_mark hz).2.2.bound
  have := mass hz
  rw [wj.zero (split_fit hf hz).1 (by omega), zero_mul]

theorem twice_filtered (hf : Fit ρ b P.labels) (wj : Window b c j) (wk : Window b d k)
    (hcd : c+d = P.size) :
    pderiv k (pderiv j (P.realize ρ).U) =
      over (P.marked.filter (fun z => z.2.card = 1))
        (fun a => (body ρ a.1).coeff j * pderiv k (sealed ρ a.2)) := by
  rw [marked_twice hf wj.high wk.high]
  apply over_filter
  intro z hz h
  obtain ⟨hs,ht⟩ := split_fit hf hz
  by_cases hn : z.1.card < c
  · rw [wj.zero hs hn, zero_mul]
  have hc := mass hz
  rw [mark_sealed_pair ht (valid_mark hz).2.2 wk.high
    (fun i hi => wk.force _ (by omega)) h, mul_zero]

theorem triple_row (hf : Fit ρ b P.labels) (wj : Window b (P.size-2) j) :
    pderiv b (pderiv b (pderiv j (P.realize ρ).U)) =
      2 * (over P.triple (body ρ)).coeff j := by
  rw [marked_thrice hf wj.high le_rfl le_rfl,
    over_filter P.marked (fun z => z.2.card = 2 ∧ z.2.sum.card = 2), triple, over_map,
    over_coeff, over, over, ← Multiset.sum_map_mul_left]
  · apply over_congr
    intro a ha
    obtain ⟨hm,h⟩ := Multiset.mem_filter.mp ha
    rw [d2_singletons (split_fit hf hm).2 (valid_mark hm).2.2 h, mul_comm]
  intro a ha h
  have he := mass ha
  obtain ⟨hs,ht⟩ := split_fit hf ha
  by_cases hl : a.1.card < P.size - 2
  · rw [wj.zero hs hl, zero_mul]
  rw [d2_tiny ht (valid_mark ha).2.2 (by omega) h, mul_zero]

end Pack

theorem over_ite {ι K : Type} [AddCommMonoid K] (m : Multiset ι) (p : ι → Prop)
    [DecidablePred p] (f : ι → K) :
    over m (fun a => if p a then f a else 0) = over (m.filter p) f := by
  rw [over_filter m p _ (fun a _ h => ite_eq_right h)]
  exact over_congr fun _ h => ite_eq_left (Multiset.mem_filter.mp h).2

namespace Pack
variable {P : Pack}

theorem near_filtered (hf : Fit ρ b P.labels) (wj : Window b (P.size-1) j) :
    pderiv j (P.realize ρ).U =
    over (P.marked.filter (fun z => z.2.card = 0))
      (fun a => (body ρ a.1).coeff j * sealed ρ a.2) +
    over (P.marked.filter (fun z => z.2.card = 1))
      (fun a => if a.2.sum.card = 1 then (body ρ a.1).coeff j * sealed ρ a.2 else 0) := by
  rw [marked_U hf wj.high, ← over_ite, ← over_ite, over, over, over,
    ← Multiset.sum_map_add]
  refine over_congr fun z hz => ?_
  have h := (valid_mark hz).2.2.bound
  have hs := mass hz
  by_cases he : z.2.card = 0
  · simp [he]
  by_cases hc : z.2.sum.card = 1
  · simp [hc, show z.2.card = 1 by omega]
  rw [wj.zero (split_fit hf hz).1 (by omega)]
  simp

theorem pair_narrow {z : Bag × Bag} (hf : Fit ρ b P.labels)
    (wj : Window b c j) (wk : Window b d k) (hcd : c+d = P.size)
    (hz : z ∈ P.links) (hne : z.2.card ≠ d) :
    (body ρ z.1).coeff j * (body ρ z.2).coeff k = 0 := by
  have he := link_size hz
  rw [← (link_spec hz).1] at hf
  by_cases h : z.2.card < d
  · rw [wk.zero hf.right h, mul_zero]
  rw [wj.zero hf.left (by omega), zero_mul]

end Pack
end StanleyRed.Decoration
