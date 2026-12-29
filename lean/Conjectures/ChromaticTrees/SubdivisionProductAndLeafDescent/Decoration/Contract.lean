import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Packing

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.
/-! Contract all edges whose far side has nonzero residue. When b divides
the total order this is an unrooted operation. -/
noncomputable section
namespace StanleyRed.Decoration
open RTree

def keepChild (b : ℕ) (z : ℕ × Bag) := if b ∣ z.1 then ({node z.2} : Bag) else z.2

def shrink (b : ℕ) (s : Multiset (ℕ × Bag)) : ℕ × Bag :=
  ((s.map Prod.fst).sum + 1,(s.map (keepChild b)).sum)

def core (b : ℕ) (x : RTree) := node (fold (shrink b) x).2

theorem shrink_order (b : ℕ) (x : RTree) : (fold (shrink b) x).1 = x.order := by
  induction x using RTree.induction with
  | h s ih =>
    rw [fold_node, order_node]
    simp only [shrink, total, Multiset.map_map]
    congr 2
    exact Multiset.map_congr rfl ih

theorem core_graft (b : ℕ) (x y : RTree) :
    core b (graftR x y) =
      if b ∣ y.order then graftR (core b x) (core b y)
      else node ((core b y).children + (core b x).children) := by
  have h : (fold (shrink b) x).2 =
      ((x.children.map (fold (shrink b))).map (keepChild b)).sum := by
    conv_lhs => rw [← node_children x, fold_node]
    rfl
  unfold core
  rw [graftR, fold_node]
  simp only [shrink,Multiset.map_cons,Multiset.sum_cons,← h,keepChild,shrink_order,
    graftR,children_node]
  split <;> simp

theorem core_block {b : ℕ} (x : RTree) (h : x.order ≤ b) : core b x = node 0 := by
  induction x using graft_induction with
  | h => simp [core,shrink]
  | k x y hx hy =>
    rw [order_graftR] at h
    have hp := x.order_pos
    have hq := y.order_pos
    rw [core_graft, ite_eq_right (fun hd => (show y.order < b by omega).not_ge
      (Nat.le_of_dvd hq hd)), hx (by omega), hy (by omega)]
    simp

theorem core_decorate (B x : RTree) : core B.order (decorate B x) = x := by
  induction x using graft_induction with
  | h => rw [decorate_single,core_block B le_rfl]
  | k x y hx hy =>
    rw [decorate_graftR,core_graft,order_decorate,ite_eq_left (dvd_mul_right _ _),hx,hy]

theorem core_reroot {b : ℕ} {x y : RTree} (h : ReRoot x y) (hd : b ∣ x.order) :
    ReRoot (core b x) (core b y) := by
  induction h with
  | refl => exact .refl _
  | move x y =>
    rw [order_graftR] at hd
    rw [core_graft,core_graft b y x]
    by_cases h : b ∣ x.order
    · rw [ite_eq_left ((Nat.dvd_add_iff_right h).mpr hd),ite_eq_left h]
      exact .move _ _
    have k : ¬ b ∣ y.order := fun he => h ((Nat.dvd_add_iff_left he).mpr hd)
    rw [ite_eq_right k,ite_eq_right h,add_comm]
    exact .refl _
  | trans a _ h₁ h₂ => exact (h₁ hd).trans (h₂ (same_order a ▸ hd))

theorem reflect_iso {B B' x y : RTree} (hb : B.order = B'.order)
    (h : ReRoot (decorate B x) (decorate B' y)) : ReRoot x y := by
  have hr := core_reroot (b:=B.order) h (by rw [order_decorate]; exact dvd_mul_right _ _)
  rwa [core_decorate, hb, core_decorate] at hr

end StanleyRed.Decoration
