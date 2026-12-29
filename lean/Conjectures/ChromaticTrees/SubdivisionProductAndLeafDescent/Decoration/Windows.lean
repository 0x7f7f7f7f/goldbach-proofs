import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Capacity
import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Incidence.Points

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! Unwindowed products on the right, obtained from derivatives on the left
whenever a marked size forces all available ports to be used. -/
noncomputable section
namespace StanleyRed.Decoration.Pack
open Polynomial RTree
open MvPolynomial (pderiv)
open scoped Classical
variable {P : Pack} {ρ : RTree → RTree} {b j k c d : ℕ}

theorem top_row (hf : Fit ρ b P.labels) (wj : Window b P.size j) :
    pderiv j (P.realize ρ).U = (P.whole ρ).coeff j := by
  rw [top_filtered hf wj, marked_zero]
  simp [over,whole]

theorem outer_row (hf : Fit ρ b P.labels) (wj : Window b (P.size-1) j) :
    pderiv j (P.realize ρ).U = (P.outer ρ).coeff j := by
  rw [near_filtered hf wj, marked_zero, marked_one, over_map,
    outer, whole, coeff_add, over_coeff, tips, filter_over]
  congr 1
  · simp [over]
  refine over_congr fun z _ => ?_
  simp [sealed, mul_comm]

def orientations (P : Pack) (d : ℕ) := P.links.filter (fun z => z.2.card = d)

theorem orient_spec {z : Bag × Bag} (hz : z ∈ P.orientations d) (he : c+d=P.size) :
    z.1 + z.2 = P.labels ∧ z.1.card = c ∧ z.2.card = d := by
  obtain ⟨hl,hc⟩ := Multiset.mem_filter.mp hz
  have hs := link_size hl
  exact ⟨(link_spec hl).1, by omega, hc⟩

theorem pair_row (hf : Fit ρ b P.labels) (wj : Window b c j) (wk : Window b d k)
    (hcd : c+d = P.size) :
    pderiv k (pderiv j (P.realize ρ).U) =
      over (P.orientations d) (fun z => (body ρ z.1).coeff j * (body ρ z.2).coeff k) := by
  rw [twice_filtered hf wj wk hcd, marked_one, over_map, orientations,
    ← over_filter P.links (fun z => z.2.card = d) _ (fun _ hz hn =>
      pair_narrow hf wj wk hcd hz hn)]
  refine over_congr fun z hz => ?_
  have he := (link_spec hz).1
  rw [← he] at hf
  change (body ρ z.1).coeff j * pderiv k (sealed ρ {z.2}) = _
  rw [show sealed ρ {z.2} = closeP (body ρ z.2) by simp [sealed], hf.right.mark wk.high]

theorem side_row (hf : Fit ρ b P.labels) (hb : 0 < b) (wj : Window b c j)
    (hd : 0 < d) (hcd : c+d = P.size) :
    pderiv (b*d) (pderiv j (P.realize ρ).U) =
      (over (P.sides d) (body ρ)).coeff j := by
  rw [pair_row hf wj (Window.top hb hd) hcd,over_coeff,sides,over_map]
  apply over_congr (s:=P.orientations d)
  intro z hz
  obtain ⟨he,_,hd'⟩ := orient_spec hz hcd
  rw [← he] at hf
  rw [← hd',hf.right.leading,mul_one]

theorem leaf_row (hf : Fit ρ b P.labels) (hb : 0 < b) (wj : Window b (P.size-1) j) :
    pderiv b (pderiv j (P.realize ρ).U) = (P.leaves ρ).coeff j := by
  have h := side_row hf hb wj (Nat.zero_lt_succ 0) (Nat.sub_add_cancel P.size_pos)
  rw [leaves_eq]
  simpa using h

def double (P : Pack) (ρ : RTree → RTree) :=
  over P.triple (body ρ) - over (P.sides 2) (body ρ)

theorem double_row (hf : Fit ρ b P.labels) (hb : 0 < b) (hn : 2 ≤ P.size)
    (wj : Window b (P.size-2) j) :
    pderiv b (pderiv b (pderiv j (P.realize ρ).U)) -
      2 * pderiv (b*2) (pderiv j (P.realize ρ).U) = 2 * (P.double ρ).coeff j := by
  rw [triple_row hf wj, side_row hf hb wj (by decide : 0 < 2) (Nat.sub_add_cancel hn),
    double,coeff_sub,mul_sub]

end StanleyRed.Decoration.Pack
