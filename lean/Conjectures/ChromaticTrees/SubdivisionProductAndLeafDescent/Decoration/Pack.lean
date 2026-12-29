import Conjectures.ChromaticTrees.SubdivisionProductAndLeafDescent.Decoration.Barrier
import Mathlib.Data.Multiset.Bind

-- Copyright (c) 2026 Shuhao Yan (@top-ace). SPDX-License-Identifier: MIT
-- Source v1.0.0, doi:10.5281/zenodo.25647288. See entry file for license.

/-! A rooted skeleton built by joining two roots. Every vertex carries
a true rooted tree. No enumeration of isomorphism classes is involved. -/
noncomputable section
namespace StanleyRed.Decoration
open RTree

abbrev Bag := Multiset RTree
abbrev State := Bag × Multiset Bag

inductive Pack
  | atom (A : RTree)
  | join (P Q : Pack)

namespace Pack
open scoped Classical

def flat : Pack → RTree
  | atom A => A
  | join P Q => graftR P.flat Q.flat

def shape : Pack → RTree
  | atom _ => node 0
  | join P Q => graftR P.shape Q.shape

def labels : Pack → Bag
  | atom A => {A}
  | join P Q => P.labels + Q.labels

def size (P : Pack) := P.labels.card

@[simp] theorem size_atom (A : RTree) : (atom A).size = 1 := by simp [size,labels]
@[simp] theorem size_join (P Q : Pack) : (join P Q).size = P.size + Q.size := by
  simp [size,labels]
theorem size_pos (P : Pack) : 0 < P.size := by
  induction P with
  | atom => simp
  | join _ _ h _ => rw [size_join]; omega

def Good (P : Pack) (b : ℕ) := ∀ A ∈ P.labels, A.order = b

def close (a : State) : Multiset Bag := a.1 ::ₘ a.2
def keep (a c : State) : State := (a.1 + c.1, a.2 + c.2)
def drop (a c : State) : State := (a.1, a.2 + close c)

def cuts : Pack → Multiset State
  | atom A => {({A}, 0)}
  | join P Q => P.cuts.bind fun a => Q.cuts.bind fun c => keep a c ::ₘ {drop a c}

/-- Choose one of the quotient components, with multiplicity. -/
def point (m : Multiset Bag) : Multiset State := m.map (fun s => (s,m.erase s))
def marked (P : Pack) := P.cuts.bind fun a => point (close a)

/-- One cut, with root side first. -/
def edges : Pack → Multiset (Bag × Bag)
  | atom _ => 0
  | join P Q => (P.labels,Q.labels) ::ₘ
    (P.edges.map (fun z => (z.1 + Q.labels,z.2)) +
     Q.edges.map (fun z => (P.labels + z.1,z.2)))

def links (P : Pack) := P.edges + P.edges.map Prod.swap

/-- Marked component with exactly one complementary component of order i. -/
def sides (P : Pack) (i : ℕ) := (P.links.filter (fun z => z.2.card = i)).map Prod.fst

/-- Marked component with exactly two singleton components outside. -/
def triple (P : Pack) := (P.marked.filter (fun z =>
  z.2.card = 2 ∧ z.2.sum.card = 2)).map Prod.fst

end Pack
end StanleyRed.Decoration
