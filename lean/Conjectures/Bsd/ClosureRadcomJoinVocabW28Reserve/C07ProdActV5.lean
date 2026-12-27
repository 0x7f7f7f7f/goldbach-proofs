import Conjectures.Bsd.ClosureExportRadcomMegaC07C08

/- SPDX-License-Identifier: Apache-2.0
   Adapted from openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2,
   OAI/NumberTheory/BSD/RADCOM/{Pencil/Defs,Pencil/ProdDefs,Pencil/Core,
   Pencil/Action/Defs,C07/B/VMark/Joint,C07/B/VMark/Cuts}.
   Verbatim product along the right action: boxAct is the knit of the two
   slice families on the split grid boxDom F.dom G.dom, and prodAct is its
   completion to the upper closure. Only the split widths u + v with u in F.dom
   and v in G.dom constrain the product; no other decomposition is used.
   The arrow part of the right action is characterized through the vertex
   functors, exactly as the merged object part CohExt.rActOb. -/

noncomputable section
namespace Conjectures.Bsd.SpineP677.ProdActV5

open Conjectures.Bsd.SeedC03 Conjectures.Bsd.SeedC03.Sheet
open Conjectures.Bsd.SeedC04 Conjectures.Bsd.SeedC07
open Conjectures.Bsd.RadcomC06Faithful
open Conjectures.Bsd.RadcomMegaC07C08

section Pencil
variable {T : SeedEcTower.Tower} {C : Sheet}

/-- Restrict the domain (Pencil/Defs over). -/
def overDom (F : TowerUnified.Pen T C) (D : Set (SeedEcTower.HMat ℕ)) : TowerUnified.Pen T C :=
  { F with dom := D }

/-- On-grid input sufficient to complete to Ex on upper closure (Pencil/Defs). -/
structure RawEx (F : TowerUnified.Pen T C) : Prop
    extends TowerUnified.Pen.Grid F.supp F.dom, F.Act where
  exists_ex {i} : i ∈ F.supp →
    ∃ (q : ℚ) (s t : T.A), 0 < q ∧ T.Pencil (q • SeedEcTower.HMat.diagId {i}) s t ∧
    ∀ u, u ∈ F.dom → PenExt.ExAt F u (q • SeedEcTower.HMat.diagId {i}) s t

/-- Predicate for extending a raw pencil module (Pencil/Core). -/
structure Fills (G F : TowerUnified.Pen T C) : Prop extends G.EqOn F F.dom where
  lex : PenExt.Lex G
  supp : G.supp = F.supp
  dom : G.dom = TowerUnified.Pen.all F.supp
  ex : RawEx F → PenExt.Ex (overDom G (TowerUnified.Pen.hull F.supp F.dom))

open scoped Classical in
/-- Completion to all widths (Pencil/Core). -/
def fill (F : TowerUnified.Pen T C) : TowerUnified.Pen T C :=
  let G := if h : ∃ G, Fills G F then h.choose else F
  { G with supp := F.supp, dom := TowerUnified.Pen.all F.supp }

/-- Completion to upper closure (Pencil/Core). -/
def up (F : TowerUnified.Pen T C) : TowerUnified.Pen T C :=
  overDom (fill F) (TowerUnified.Pen.hull F.supp F.dom)

theorem up_supp (F : TowerUnified.Pen T C) : (up F).supp = F.supp := rfl
theorem up_dom (F : TowerUnified.Pen T C) :
    (up F).dom = TowerUnified.Pen.hull F.supp F.dom := rfl

/-- H agrees with prescribed slices on the box (Pencil/ProdDefs). -/
structure Slices (H : TowerUnified.Pen T C) (D E : Set (SeedEcTower.HMat ℕ))
    (X Y : SeedEcTower.HMat ℕ → TowerUnified.Pen T C) : Prop where
  mem {u v} : u ∈ D → v ∈ E → u + v ∈ H.dom
  obj_left {u v} : u ∈ D → v ∈ E → H.obj (u + v) = (X v).obj u
  obj_right {u v} : u ∈ D → v ∈ E → H.obj (u + v) = (Y u).obj v
  map_left {u u' v s} : u ∈ D → u' ∈ D → v ∈ E → s ∈ T.H (u' - u) →
    H.map (u + v) (u' + v) s = (X v).map u u' s
  map_right {u v v' s} : u ∈ D → v ∈ E → v' ∈ E → s ∈ T.H (v' - v) →
    H.map (u + v) (u + v') s = (Y u).map v v' s

/-- Knit of matching slice families on the split grid (Pencil/ProdDefs). -/
def knit (S U : Finset ℕ) (D E : Set (SeedEcTower.HMat ℕ))
    (X Y : SeedEcTower.HMat ℕ → TowerUnified.Pen T C) : TowerUnified.Pen T C :=
  haveI : Nonempty (TowerUnified.Pen T C) :=
    ⟨{ supp := ∅, dom := ∅, obj := fun _ => 0,
       map := fun _ _ _ => (0 : C.Ob).zero 0, map_on := fun _ _ _ => ⟨rfl, rfl⟩ }⟩
  let h := Classical.epsilon fun K : TowerUnified.Pen T C =>
    K.supp = S ∪ U ∧ K.dom = PenExt.boxDom D E ∧ K.Act ∧ Slices K D E X Y
  { h with supp := S ∪ U, dom := PenExt.boxDom D E }

theorem knit_supp (S U : Finset ℕ) (D E : Set (SeedEcTower.HMat ℕ))
    (X Y : SeedEcTower.HMat ℕ → TowerUnified.Pen T C) : (knit S U D E X Y).supp = S ∪ U := rfl
theorem knit_dom (S U : Finset ℕ) (D E : Set (SeedEcTower.HMat ℕ))
    (X Y : SeedEcTower.HMat ℕ → TowerUnified.Pen T C) :
    (knit S U D E X Y).dom = PenExt.boxDom D E := rfl

end Pencil

section Action
variable {T : SeedEcTower.Tower} {W : Coh} [W.Here] {P : GoodSet} [RRegular W P]

/-- Arrow part of the strict right action of the neutral category on R
    (C04/Exact/Action), characterized through every vertex functor. -/
def ractArr (f : (R W P).Arr) (g : (cohN W).Arr) : (R W P).Arr := by
  classical
  exact
    if h : ∃ k : (R W P).Arr,
        Arr.On k (CohExt.rActOb W P f.src g.src) (CohExt.rActOb W P f.tgt g.tgt) ∧
        ∀ i : SlotV, (CohExt.rVertexStrict W P i).arr k =
          (CohExt.rVertexStrict W P i).arr f * Narrow.widenArr g
    then h.choose
    else (CohExt.rActOb W P f.src g.src).zero (CohExt.rActOb W P f.tgt g.tgt)

theorem ractArr_on (f : (R W P).Arr) (g : (cohN W).Arr) :
    Arr.On (ractArr f g) (CohExt.rActOb W P f.src g.src) (CohExt.rActOb W P f.tgt g.tgt) := by
  unfold ractArr
  split_ifs with h
  · exact h.choose_spec.1
  · exact ⟨rfl, rfl⟩

theorem ractArr_src (f : (R W P).Arr) (g : (cohN W).Arr) :
    (ractArr f g).src = CohExt.rActOb W P f.src g.src := (ractArr_on f g).src

theorem ractArr_tgt (f : (R W P).Arr) (g : (cohN W).Arr) :
    (ractArr f g).tgt = CohExt.rActOb W P f.tgt g.tgt := (ractArr_on f g).tgt

/-- Acting by a fixed right object (Pencil/Action/Defs). -/
def actR (F : TowerUnified.Pen T (R W P)) (Y : (cohN W).Ob) : TowerUnified.Pen T (R W P) where
  supp := F.supp
  dom := F.dom
  obj u := CohExt.rActOb W P (F.obj u) Y
  map u v s := ractArr (F.map u v s) Y.id
  map_on u v s := ⟨by rw [ractArr_src, TowerUnified.Pen.src_map]; rfl,
    by rw [ractArr_tgt, TowerUnified.Pen.tgt_map]; rfl⟩

/-- Acting on a fixed left object (Pencil/Action/Defs). -/
def actL (G : TowerUnified.Pen T (cohN W)) (X : (R W P).Ob) : TowerUnified.Pen T (R W P) where
  supp := G.supp
  dom := G.dom
  obj v := CohExt.rActOb W P X (G.obj v)
  map u v s := ractArr X.id (G.map u v s)
  map_on u v s := ⟨by rw [ractArr_src, TowerUnified.Pen.src_map]; rfl,
    by rw [ractArr_tgt, TowerUnified.Pen.tgt_map]; rfl⟩

/-- External product via action on split widths (Pencil/Action/Defs). -/
def boxAct (F : TowerUnified.Pen T (R W P)) (G : TowerUnified.Pen T (cohN W)) :
    TowerUnified.Pen T (R W P) :=
  knit F.supp G.supp F.dom G.dom (fun v => actR F (G.obj v)) (fun u => actL G (F.obj u))

/-- External product (Pencil/Action/Defs). -/
def prodAct (F : TowerUnified.Pen T (R W P)) (G : TowerUnified.Pen T (cohN W)) :
    TowerUnified.Pen T (R W P) :=
  up (boxAct F G)

theorem boxAct_supp (F : TowerUnified.Pen T (R W P)) (G : TowerUnified.Pen T (cohN W)) :
    (boxAct F G).supp = F.supp ∪ G.supp := rfl
theorem boxAct_dom (F : TowerUnified.Pen T (R W P)) (G : TowerUnified.Pen T (cohN W)) :
    (boxAct F G).dom = PenExt.boxDom F.dom G.dom := rfl
theorem prodAct_supp (F : TowerUnified.Pen T (R W P)) (G : TowerUnified.Pen T (cohN W)) :
    (prodAct F G).supp = F.supp ∪ G.supp := rfl
theorem prodAct_dom (F : TowerUnified.Pen T (R W P)) (G : TowerUnified.Pen T (cohN W)) :
    (prodAct F G).dom =
      TowerUnified.Pen.hull (F.supp ∪ G.supp) (PenExt.boxDom F.dom G.dom) := rfl

end Action

end Conjectures.Bsd.SpineP677.ProdActV5
end
