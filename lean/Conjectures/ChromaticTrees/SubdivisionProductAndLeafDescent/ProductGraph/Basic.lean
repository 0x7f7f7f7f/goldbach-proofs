import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Substitution

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

noncomputable section
namespace StanleyRed.ProductGraph
open SimpleGraph Cuts RTree

variable {V W V' W' : Type} {G : SimpleGraph V} {K : SimpleGraph W}
  {G' : SimpleGraph V'} {K' : SimpleGraph W'} {r : W} {r' : W'}

/-- A copy of K over every vertex of G. Only the distinguished vertices
of the copies are joined along the skeleton edges. -/
def product (G : SimpleGraph V) (K : SimpleGraph W) (r : W) : SimpleGraph (V × W) where
  Adj a b := (a.1 = b.1 ∧ K.Adj a.2 b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = r ∧ b.2 = r)
  symm.symm := by
    rintro a b (⟨he,ha⟩|⟨ha,hx,hy⟩)
    · exact Or.inl ⟨he.symm,K.adj_symm ha⟩
    exact Or.inr ⟨G.adj_symm ha,hy,hx⟩
  loopless.irrefl := by
    rintro a (⟨_,ha⟩|⟨ha,_⟩)
    · exact K.loopless.irrefl _ ha
    exact G.loopless.irrefl _ ha

theorem product_adj {a b : V × W} :
    (product G K r).Adj a b ↔
      (a.1 = b.1 ∧ K.Adj a.2 b.2) ∨ (G.Adj a.1 b.1 ∧ a.2 = r ∧ b.2 = r) := Iff.rfl

@[simp] theorem adj_copy {v : V} {a b : W} :
    (product G K r).Adj (v,a) (v,b) ↔ K.Adj a b := by
  simp [product_adj]

@[simp] theorem adj_ports {v w : V} :
    (product G K r).Adj (v,r) (w,r) ↔ G.Adj v w := by
  simp [product_adj]

/-- Transport both the skeleton and the rooted decoration. -/
def productIso (e : G ≃g G') (d : K ≃g K') (hd : d r = r') :
    product G K r ≃g product G' K' r' where
  toEquiv := Equiv.prodCongr e.toEquiv d.toEquiv
  map_rel_iff' := by
    subst r'
    rintro ⟨v,a⟩ ⟨w,b⟩
    simp [product_adj,e.map_adj_iff,d.map_adj_iff]

@[simp] theorem productIso_apply (e : G ≃g G') (d : K ≃g K') (hd : d r = r') (v : V) (a : W) :
    productIso e d hd (v,a) = (e v,d a) := rfl

/-- A skeleton isomorphism acts on the first coordinate and leaves the
position within the rooted decoration unchanged. -/
def liftIso (e : G ≃g G') (K : SimpleGraph W) (r : W) :
    product G K r ≃g product G' K r := productIso e Iso.refl rfl

@[simp] theorem liftIso_apply (e : G ≃g G') (K : SimpleGraph W) (r : W)
    (v : V) (a : W) : liftIso e K r (v,a) = (e v,a) := rfl

theorem liftIso_refl (G : SimpleGraph V) (K : SimpleGraph W) (r : W) :
    liftIso (Iso.refl (G:=G)) K r = Iso.refl := by ext ⟨_,_⟩ <;> rfl

theorem liftIso_trans {V'' : Type} {G'' : SimpleGraph V''} (e : G ≃g G') (d : G' ≃g G'')
    (K : SimpleGraph W) (r : W) :
    liftIso (RelIso.trans e d) K r = RelIso.trans (liftIso e K r) (liftIso d K r) := by
  ext ⟨_,_⟩ <;> rfl

theorem liftIso_nonempty (h : Nonempty (G ≃g G')) (K : SimpleGraph W) (r : W) :
    Nonempty (product G K r ≃g product G' K r) :=
  h.map (fun e => liftIso e K r)

/-- The product over a one-vertex skeleton is the decoration itself. -/
def onLeaf (K : SimpleGraph W) (r : W) : K ≃g product (whole leaf) K r where
  toEquiv := (Equiv.uniqueProd W leaf.V).symm
  map_rel_iff' := by
    intro a b
    exact adj_copy

@[simp] theorem onLeaf_apply (K : SimpleGraph W) (r a : W) : onLeaf K r a = (leaf.root,a) :=
  rfl

end StanleyRed.ProductGraph
