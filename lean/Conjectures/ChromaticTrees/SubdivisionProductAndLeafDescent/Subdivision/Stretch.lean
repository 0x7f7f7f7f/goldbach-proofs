import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Subdivision.Target

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.Subdivision
open RTree
open scoped Classical

def stick : ℕ → RTree → RTree
  | 0,x => x
  | k+1,x => branch tip (stick k x)

@[simp] theorem stick_zero (x : RTree) : stick 0 x = x := rfl

theorem stick_next (k : ℕ) (x : RTree) :
    stick (k+1) x = branch tip (stick k x) := rfl

theorem stick_swap (k : ℕ) (x : RTree) :
    stick k (branch tip x) = stick (k+1) x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [stick_next,ih]; rfl

theorem stick_order (k : ℕ) (x : RTree) :
    (stick k x).order = k+x.order := by
  induction k with
  | zero => simp
  | succ k ih => rw [stick_next,order_branch,order_tip,ih]; omega

/-- Subdivide every edge into b edges via a chain of b−1 new unary vertices. -/
def stretch (b : ℕ) : RTree → RTree :=
  fold fun s => node (s.map (stick (b-1)))

@[simp] theorem stretch_tip (b : ℕ) : stretch b tip = tip := by
  simp [tip,stretch]

theorem stretch_branch (b : ℕ) (x y : RTree) :
    stretch b (branch x y) = branch (stretch b x) (stick (b-1) (stretch b y)) := by
  have h : stretch b x = node ((x.children.map (stretch b)).map (stick (b-1))) :=
    (congrArg (stretch b) (node_children x).symm).trans (fold_node _ _)
  unfold branch
  conv_rhs => rw [h,children_node]
  unfold stretch
  rw [fold_node,Multiset.map_cons,Multiset.map_cons]

theorem branch_swap (x y z : RTree) : branch (branch x y) z = branch (branch x z) y := by
  simp only [branch,children_node,Multiset.cons_swap z y]

theorem reroot_chain (k : ℕ) (x y : RTree) :
    ReRoot (branch x (stick k y)) (branch y (stick k x)) := by
  induction k generalizing x with
  | zero => exact .move x y
  | succ k ih =>
    rw [stick_next]
    have h : ReRoot (branch x (branch tip (stick k y))) (branch (branch tip (stick k y)) x) :=
      .move _ _
    rw [branch_swap] at h
    have h' := ih (branch tip x)
    rw [stick_swap] at h'
    exact h.trans h'

theorem stretch_reroot (b : ℕ) {x y : RTree} (h : ReRoot x y) :
    ReRoot (stretch b x) (stretch b y) := by
  induction h with
  | refl x => exact .refl _
  | move x y =>
    change ReRoot (stretch b (branch x y)) (stretch b (branch y x))
    rw [stretch_branch,stretch_branch]
    exact reroot_chain _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem order_one {x : RTree} (h : x.order = 1) : x = tip := by
  induction x using branch_ind with
  | single => rfl
  | graft x y _ _ =>
    rw [order_branch] at h
    have := x.order_pos
    have := y.order_pos
    omega

variable {x : RTree} {b r k q : ℕ}

theorem Tiling.hit_iff (h : Tiling b x r k q) (hb : 2 ≤ b) :
    hit b x.order ↔ r=b ∨ r=1 := by
  obtain ⟨hr,hr'⟩ := h.range hb
  rw [hit,h.size,Nat.mul_add_mod]
  rcases hr'.eq_or_lt with rfl|hr'
  · simp
  rw [Nat.mod_eq_of_lt hr']
  omega

def fee (r : ℕ) := if r=1 then 0 else 1

theorem Tiling.bounds (h : Tiling b x r k q) (hb : 2 ≤ b) :
    2*k + fee r ≤ score b x ∧ k+q ≤ score b x := by
  induction h with
  | leaf => simp [fee]
  | @detach x y r k l q t hx hy ih jh =>
    rw [score_branch,ite_eq_left ((hy.hit_iff hb).mpr (.inl rfl))]
    rw [fee,ite_eq_right (by omega : b ≠ 1)] at jh
    split_ifs <;> omega
  | @attach x y r s k l q t hx hy hs ih jh =>
    have hp := (hx.range hb).1
    have hq := (hy.range hb).1
    rw [score_branch]
    have he : hit b y.order ↔ s=1 := (hy.hit_iff hb).trans (by omega)
    simp only [fee,he] at ih jh ⊢
    split_ifs at * <;> omega

end StanleyRed.Subdivision
