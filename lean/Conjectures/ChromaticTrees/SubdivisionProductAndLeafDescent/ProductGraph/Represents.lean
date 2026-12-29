import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.ProductGraph.Basic

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.ProductGraph
open SimpleGraph Cuts RTree

variable {V W : Type} {F : SimpleGraph V} {K : SimpleGraph W} {v : V} {r : W}
  {G H L M : Model} {x y B : RTree}

def overL (G H : Model) (p : G.V × W) : (graft G H).V × W := (left G H p.1,p.2)
def overR (G H : Model) (p : H.V × W) : (graft G H).V × W := (right G H p.1,p.2)

theorem adj_overL (a b : G.V × W) :
    (product (whole (graft G H)) K r).Adj (overL G H a) (overL G H b) ↔
      (product (whole G) K r).Adj a b := by
  rw [product_adj,product_adj]
  dsimp only [overL]
  rw [left_adj]
  simp [left]

theorem adj_overR (a b : H.V × W) :
    (product (whole (graft G H)) K r).Adj (overR G H a) (overR G H b) ↔
      (product (whole H) K r).Adj a b := by
  rw [product_adj,product_adj]
  dsimp only [overR]
  rw [right_adj]
  simp [right]

theorem adj_across (a : G.V × W) (b : H.V × W) :
    (product (whole (graft G H)) K r).Adj (overL G H a) (overR G H b) ↔
      a = (G.root,r) ∧ b = (H.root,r) := by
  rw [product_adj]
  dsimp only [overL,overR]
  rw [bridge_adj]
  simp [left,right,Prod.ext_iff,and_assoc,and_left_comm]

def glueIso (e : whole L ≃g product (whole G) K r)
    (d : whole M ≃g product (whole H) K r)
    (he : e L.root = (G.root,r)) (hd : d M.root = (H.root,r)) :
    whole (graft L M) ≃g product (whole (graft G H)) K r := by
  let w := (Equiv.sumCongr e.toEquiv d.toEquiv).trans (Equiv.sumProdDistrib G.V H.V W).symm
  have el (a : L.V) : w (left L M a) = overL G H (e a) := by
    change (Equiv.sumProdDistrib G.V H.V W).symm (.inl (e a)) = _
    cases e a; rfl
  have er (b : M.V) : w (right L M b) = overR G H (d b) := by
    change (Equiv.sumProdDistrib G.V H.V W).symm (.inr (d b)) = _
    cases d b; rfl
  have crossing (a : L.V) (b : M.V) :
      (product (whole (graft G H)) K r).Adj (w (left L M a)) (w (right L M b)) ↔
      (whole (graft L M)).Adj (left L M a) (right L M b) := by
    rw [el,er,adj_across,bridge_adj,← he,← hd,e.injective.eq_iff,d.injective.eq_iff]
  refine ⟨w,?_⟩
  rintro (a|a) (b|b)
  · change (product _ _ _).Adj (w (left L M a)) (w (left L M b)) ↔ _
    rw [el,el,adj_overL,e.map_adj_iff]
    exact (left_adj _ _).symm
  · exact crossing a b
  · exact (adj_comm _ _ _).trans ((crossing b a).trans (adj_comm _ _ _))
  change (product _ _ _).Adj (w (right L M a)) (w (right L M b)) ↔ _
  rw [er,er,adj_overR,d.map_adj_iff]
  exact (right_adj _ _).symm

theorem glueIso_root (e : whole L ≃g product (whole G) K r)
    (d : whole M ≃g product (whole H) K r)
    (he : e L.root = (G.root,r)) (hd : d M.root = (H.root,r)) :
    glueIso e d he hd (graft L M).root = ((graft G H).root,r) := by
  change (Equiv.sumProdDistrib G.V H.V W).symm (.inl (e L.root)) = _
  rw [he]
  rfl

theorem combine (hx : Represents (product (whole G) K r) (G.root,r) x)
    (hy : Represents (product (whole H) K r) (H.root,r) y) :
    Represents (product (whole (graft G H)) K r) ((graft G H).root,r) (graftR x y) := by
  obtain ⟨L,hl,e,he⟩ := hx
  obtain ⟨M,hm,d,hd⟩ := hy
  exact ⟨_,hl.graftR hm,glueIso e d he hd,glueIso_root e d he hd⟩

theorem represents_whole (hx : Realizes G x) (hB : Represents K r B) :
    Represents (product (whole G) K r) (G.root,r) (decorate B x) := by
  induction hx with
  | single =>
    rw [decorate_single]
    exact hB.transport (onLeaf K r)
  | @attach G H s x hg hh ih ij =>
    have eq : node (x ::ₘ s) = graftR (node s) x := by rw [graftR,children_node]
    rw [eq,decorate_graftR]
    exact combine ih ij

/-- Graph-level rooted products compute the same tree as decoration in
the unordered rooted model. -/
theorem represents {G : SimpleGraph V} (hx : Represents G v x) (hB : Represents K r B) :
    Represents (product G K r) (v,r) (decorate B x) := by
  obtain ⟨J,hj,e,rfl⟩ := hx
  exact (represents_whole hj hB).transport (liftIso e K r)

end StanleyRed.ProductGraph
