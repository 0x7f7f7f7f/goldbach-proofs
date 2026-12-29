import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Components

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! A high mark chooses a block, and successive marks choose distinct
blocks even for repeated sizes. -/
noncomputable section
namespace StanleyRed.Decoration
open Polynomial RTree
open MvPolynomial (pderiv)
open scoped Classical
variable {ρ : RTree → RTree} {s t : Bag} {m : Multiset Bag} {b j k : ℕ}

theorem Fit.deriv_mul (h : Fit ρ b s) (hk : b ≤ k) (j : ℕ) (u : R) :
    pderiv k ((body ρ s).coeff j * u) = (body ρ s).coeff j * pderiv k u := by
  rw [Derivation.leibniz, h.unmarked hk, smul_eq_mul, smul_zero, add_zero]

theorem mark_sealed (h : Fit ρ b m.sum) (hj : b ≤ j) :
    pderiv j (sealed ρ m) =
      over m (fun s => (body ρ s).coeff j * sealed ρ (m.erase s)) := by
  induction m using Multiset.induction_on with
  | empty => simp [over]
  | cons a m ih =>
    rw [Multiset.sum_cons] at h
    rw [sealed_cons, Derivation.leibniz, h.left.mark hj, smul_eq_mul, smul_eq_mul,
      ih h.right, add_comm, mul_comm (sealed ρ m)]
    unfold over
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.erase_cons_head]
    congr 1
    rw [← Multiset.sum_map_mul_left]
    apply over_congr
    intro s hs
    have he : (a ::ₘ m).erase s = a ::ₘ (m.erase s) := by
      by_cases e : a = s
      · subst s; rw [Multiset.erase_cons_head, Multiset.cons_erase hs]
      exact Multiset.erase_cons_tail _ e
    rw [he, sealed_cons, mul_left_comm]

theorem mark_sealed_small (h : Fit ρ b m.sum) (hk : b ≤ k) (hw : b*m.sum.card < k) :
    pderiv k (sealed ρ m) = 0 := by
  rw [mark_sealed h hk]
  apply over_zero
  intro s hs
  have hc : b * s.card < k := lt_of_le_of_lt (Nat.mul_le_mul_left b
    (Multiset.card_le_card (Multiset.le_sum_of_mem hs))) hw
  rw [(h.inside hs).vanish hc, zero_mul]

theorem mark_sealed_pair (h : Fit ρ b m.sum) (hv : Nonvoid m) (hk : b ≤ k)
    (hw : ∀ d, d < m.sum.card → b*d < k) (hm : m.card ≠ 1) :
    pderiv k (sealed ρ m) = 0 := by
  rw [mark_sealed h hk]
  apply over_zero
  intro s hs
  have ht : s.card < m.sum.card := by
    obtain ⟨t,rfl⟩ := Multiset.exists_cons_of_mem hs
    have hpos : 0 < t.card := by rw [Multiset.card_cons] at hm; omega
    have he := Nonvoid.bound (m:=t) (fun z hz => hv z (by simp [hz]))
    rw [Multiset.sum_cons,Multiset.card_add]
    omega
  rw [(h.inside hs).vanish (hw _ ht), zero_mul]

namespace Pack

variable {P : Pack} {a : State}

theorem split_fit (hf : Fit ρ b P.labels) (ha : a ∈ P.marked) :
    Fit ρ b a.1 ∧ Fit ρ b a.2.sum := by
  rw [← (valid_mark ha).1] at hf
  exact ⟨hf.left,hf.right⟩

theorem marked_U (hf : Fit ρ b P.labels) (hj : b ≤ j) :
    pderiv j (P.realize ρ).U =
      over P.marked (fun a => (body ρ a.1).coeff j * sealed ρ a.2) := by
  rw [realize_U, over_hom, marked, over_bind]
  refine over_congr fun a ha => ?_
  rw [point, over_map]
  have hs : Fit ρ b (close a).sum := by rwa [(valid ha).1]
  exact mark_sealed hs hj

theorem marked_twice (hf : Fit ρ b P.labels) (hj : b ≤ j) (hk : b ≤ k) :
    pderiv k (pderiv j (P.realize ρ).U) =
      over P.marked (fun a => (body ρ a.1).coeff j * pderiv k (sealed ρ a.2)) := by
  rw [marked_U hf hj, over_hom]
  exact over_congr fun a ha => (split_fit hf ha).1.deriv_mul hk _ _

theorem marked_thrice (hf : Fit ρ b P.labels) (hj : b ≤ j) (hk : b ≤ k) {l : ℕ}
    (hl : b ≤ l) :
    pderiv l (pderiv k (pderiv j (P.realize ρ).U)) =
      over P.marked (fun a => (body ρ a.1).coeff j * pderiv l (pderiv k (sealed ρ a.2))) := by
  rw [marked_twice hf hj hk, over_hom]
  exact over_congr fun a ha => (split_fit hf ha).1.deriv_mul hl _ _

end Pack
end StanleyRed.Decoration
