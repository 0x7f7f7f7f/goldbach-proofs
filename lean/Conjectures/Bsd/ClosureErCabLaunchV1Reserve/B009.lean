import Conjectures.Bsd.ClosureErCabLaunchV1Reserve.B008
-- SPDX-License-Identifier: Apache-2.0
-- openai/math 25d68c071b4859f800ddbe07a3d51f37830104d2

open OAI.NumberTheory.RankCircuits.NSA
open OAI.NumberTheory.RankCircuits.NSA.Transfer OAI.NumberTheory.RankCircuits.NSA.Transfer.Prog

-- OAI.NumberTheory.EllipticRank.Low.Compiler
section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

variable {G : Scale} {K : Sig G}

set_option synthInstance.maxSize 2048 in
def Readout {I : Obj} (f : I → G.R) (W : I → G.R → Prop) :=
  ∃ r : (OAI.NumberTheory.RankCircuits.NSA.Arr I Oracle.Read), (∀ i, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq G.v (Oracle.master.eval (r i)) ((f i).val))) ∧
    Oracle.master.around.Eventually (fun t => ∀ i,
      G.Mod (t.eval (r i)) ∧ W i (G.res (t.eval (r i))))

set_option synthInstance.maxSize 2048 in
structure Compiler (C : HX G K) where
  Fast : ∀ {I : Obj.{3}}, (I → (fixed ℝ)) → ∀ {a : I → K.Wire}, (∀ i, C.Zone (a i)) → Prop

  mono {I : Obj.{3}} {d e} {a : I → K.Wire} {Z : ∀ i, C.Zone (a i)} :
    Fast d Z → (∀ i, d i ≤ e i) → Fast e Z
  pull {I J : Obj.{3}} {d} {a : I → K.Wire} {Z : ∀ i, C.Zone (a i)} (g : J → I) :
    IsInternal g → Fast d Z → Fast (fun j => d (g j)) (fun j => Z (g j))
  piece {I : Obj.{3}} {d dU dV : I → (fixed ℝ)} {a : I → K.Wire} {Z U V : ∀ i, C.Zone (a i)}
      (p : I → Prop) :
    IsPredicate p →
    (∀ i, p i → Z i = U i ∧ dU i ≤ d i) →
    (∀ i, ¬ p i → Z i = V i ∧ dV i ≤ d i) →
    Fast dU U → Fast dV V → Fast d Z

  split {I : Obj.{3}} {d : I → (fixed ℝ)} {a : I → K.Wire} {Z : ∀ i, C.Zone (a i)} (p q : IPred I) :
    (∀ i, i ∈ q ↔ i ∉ p) →
    Fast (fun j : ISub p => d (ival j)) (fun j => Z (ival j)) →
    Fast (fun j : ISub q => d (ival j)) (fun j => Z (ival j)) →
    Fast d Z

  sparse {P : Probe} {d} {a : P → K.Wire} {Z : ∀ i, C.Zone (a i)} :
    Legal a → Fast d Z → Legal Z

  bot {P : Probe} {a : P → K.Wire} :
    Legal a → Fast (fun _ => 0) (fun p => (⊥ : C.Zone (a p)))

  prod {I : Obj.{3}} {P : Probe} {d} {a b : P → K.Wire} (g : I → P)
      {U : ∀ i, C.Zone (a (g i))} {V : ∀ i, C.Zone (b (g i))} :
    IsInternal g → Legal a → Legal b → Fast d U → Fast d V →
    Fast (fun i => d i + 4) (fun i => (U i).prod (V i))

  imageKer {I : Obj.{3}} {P : Probe} {d} {a b : P → K.Wire} (g : I → P)
      (f : ∀ p, K.Arr (a p) (b p)) {U : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → Legal b → Legal f → Fast d U →
    Fast (fun i => d i + 4) (fun i => (U i).image (f (g i))) ∧
    Fast (fun i => d i + 4) (fun i => (U i).ker (f (g i)))

  pi {I : Obj.{3}} {P : Probe} {d : I → (fixed ℝ)}
      {D : P → Obj.{0}} [∀ p, G.Small (D p)] {a : ∀ p, D p → K.Wire}
      (g : I → P) (U : ∀ i k, C.Zone (a (g i) k)) :
    IsInternal g → Legal D → Legal a → (∀ i, 0 ≤ d i) →
    (∀ {J : Obj.{3}} (u : J → I) (_ : IsInternal u)
       (k : ∀ j, D (g (u j))), Boxed k →
       Fast (fun j => d (u j)) (fun j => U (u j) (k j))) →
    Fast (fun i => d i + 4) (fun i => C.piZone (U i))

  window {I : Obj.{3}} {P : Probe} {d} {a : P → K.Wire} (g : I → P)
      {U : ∀ i, C.Zone (a (g i))}
      (V W : ∀ p, C.Zone (a p)) :
    IsInternal g → Legal a → Fast d U → Legal V → Legal W →
    (∀ p, V p ≤ W p) → (∀ i, V (g i) ≤ U i ∧ U i ≤ W (g i)) →
    Readout (fun i => (U i).dim) (fun i x => (V (g i)).dim ≤ x ∧ x ≤ (W (g i)).dim)

variable {C H : HX G K}

set_option synthInstance.maxSize 2048 in
structure Catalog (q : Compiler C) {P : Probe} (d : P → (fixed ℝ)) (a : P → K.Wire) where
  code : P → Obj.{0}
  intern : IsInternal code
  zone : ∀ p, code p → C.Zone (a p)
  fast {I : Obj.{3}} (g : I → P) (k : ∀ i, code (g i)) :
    IsInternal g → Boxed k → q.Fast (fun i => d (g i)) (fun i => zone (g i) (k i))
  cover {I : Obj.{3}} (g : I → P) (Z : ∀ i, C.Zone (a (g i))) :
    IsInternal g → q.Fast (fun i => d (g i)) Z →
    ∃ k : ∀ i, code (g i), Boxed k ∧ ∀ i, zone (g i) (k i) = Z i

set_option synthInstance.maxSize 2048 in
structure Cold (C : HX G K) extends Compiler C where
  A : (fixed ℝ)
  pos : 0 < A
  supply {P : Probe} {a : P → K.Wire} {Z : ∀ p, C.Zone (a p)} :
    Legal a → Legal Z → ∃ n : ℕ, Fast (fun _ => A * (n : (fixed ℝ))) Z
  catalog {P : Probe} {d : P → (fixed ℝ)} {a : P → K.Wire} :
    IsInternal d → Legal a → (∀ p, 0 ≤ d p ∧ (OAI.NumberTheory.RankCircuits.Growth.Grow 2 (d p) A)) →
    Nonempty (Catalog toCompiler d a)

set_option synthInstance.maxSize 2048 in
structure Hot (H : HX G K) [H.Rolls] extends Compiler H where
  supply {P : Probe} {a : P → K.Wire} {Z : ∀ p, H.Zone (a p)} :
    Legal a → Legal Z → Fast (fun _ => 0) Z
  reset {I : Obj.{3}} {d} {a : I → K.Wire} {Z : ∀ i, H.Zone (a i)} :
    Fast d Z → Fast (fun _ => 0) Z
  roll {I : Obj.{3}} {P : Probe} {a : P → K.Wire} (g : I → P) (t : P → G.R)
      {U V : ∀ i, H.Zone (a (g i))} :
    IsInternal g → Legal a → Legal t → Fast (fun _ => 0) U → Fast (fun _ => 0) V →
    Fast (fun _ => 0) (fun i => (U i).roll (t (g i))) ∧
    Fast (fun _ => 0) (fun i => (U i).rollPre (t (g i)) (V i))

set_option synthInstance.maxSize 2048 in
structure Pairing (C H : HX G K) [H.Rolls] {L : Obj.{0}}
    (red : L → ∀ {w}, C.Zone w → H.Zone w)
    (ht : ∀ {w}, C.Zone w → G.R)
    where
  cold : Cold C
  hot : Hot H
  reduce {I : Obj.{3}} {P : Probe} {d} {a : P → K.Wire} (g : I → P) (l : P → L)
      {U : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → Legal l → cold.Fast d U →
    hot.Fast (fun _ => 0) (fun i => red (l (g i)) (U i))
  price {I : Obj.{3}} {P : Probe} {d} {a : P → K.Wire} (g : I → P)
      {U : ∀ i, C.Zone (a (g i))} :
    IsInternal g → Legal a → cold.Fast d U →
    Readout (fun i => ht (U i)) (fun _ x => 0 ≤ x)

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.RankCircuits.Chip.Book
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Chip

open Set
open scoped RealInnerProductSpace

variable {X Y : Type}

structure Pair (X : Type) where
  site : X
  score : ℝ

theorem Pair.ext {X : Type} {x y : Pair X}
    (h0 : x.site = y.site) (h1 : x.score = y.score) : x = y := by
  cases x
  cases y
  simp_all

namespace Pair

def Fits (p q : Pair X) : Prop :=
  p.site = q.site ∧ p.score ≤ q.score

def map (f : X → Y) (p : Pair X) : Pair Y := ⟨f p.site, p.score⟩

def profile [NormedAddCommGroup X] [InnerProductSpace ℝ X] (p : Pair X) (k : X) : ℝ :=
  p.score + ⟪p.site,k⟫

end Pair

structure Book (X : Type) where
  row : Pair X
  other : Finset (Pair X)
  strict : ∀ p ∈ other, p.score < row.score

theorem Book.ext {X : Type} {x y : Book X}
    (h0 : x.row = y.row) (h1 : x.other = y.other) : x = y := by
  cases x
  cases y
  simp_all

namespace Book

open scoped Classical

def single (p : Pair X) : Book X := ⟨p, ∅, by simp⟩

def pairs (A : Book X) : Finset (Pair X) := insert A.row A.other

theorem pairs_nonempty (A : Book X) : A.pairs.Nonempty :=
  Finset.insert_nonempty ..

def sites (A : Book X) : Set X := Pair.site '' A.pairs

def Fits (A B : Book X) : Prop :=
  ∀ p ∈ A.pairs, ∃ q ∈ B.pairs, p.Fits q

def map (f : X → Y) (A : Book X) : Book Y :=
  ⟨A.row.map f, A.other.image (Pair.map f), by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hq
    exact A.strict p hp⟩

def profile [NormedAddCommGroup X] [InnerProductSpace ℝ X] (A : Book X) (k : X) : ℝ :=
  A.pairs.sup' A.pairs_nonempty fun p => p.profile k

end Book

end OAI.NumberTheory.RankCircuits.Chip
end
end

-- OAI.NumberTheory.EllipticRank.Low.Fast
section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

variable {G : Scale} {K : Sig G} {C : HX G K}

namespace Compiler

variable {q : Compiler C} {I : Obj.{3}} {d : I → (fixed ℝ)}

set_option synthInstance.maxSize 2048 in
theorem Fast.pull {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    {J : Obj.{3}} (g : J → I) (hg : IsInternal g := by first | assumption | solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app]) :
    q.Fast (fun j => d (g j)) (fun j => U (g j)) :=
  q.pull g hg hU

set_option synthInstance.maxSize 2048 in
theorem Fast.relax {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    {e : I → (fixed ℝ)} (le : ∀ i, d i ≤ e i) : q.Fast e U :=
  q.mono hU le

set_option synthInstance.maxSize 2048 in
theorem Fast.legal {a : I → K.Wire} {U : ∀ i, C.Zone (a i)} (hU : q.Fast d U)
    (ha : Legal a := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) : Legal U := by
  (apply legal_fun; intro P g hg)
  apply plot_iff_legal.mpr
  exact q.sparse (legal_fun fun _ _ h => ha.map (hg.asLegal.map h)) (hU.pull g hg.internal)

variable {P : Probe} (g : I → P)
  (a b : P → K.Wire) {U : ∀ i, C.Zone (a (g i))}

set_option synthInstance.maxSize 2048 in
theorem Fast.product {V : ∀ i, C.Zone (b (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app])
    (ha : Legal a := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (hb : Legal b := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    q.Fast (fun i => d i + 4) (fun i => (U i).prod (V i)) :=
  q.prod g hg ha hb hU hV

set_option synthInstance.maxSize 2048 in
theorem Fast.image (f : ∀ p, K.Arr (a p) (b p)) (hU : q.Fast d U)
    (hg : IsInternal g := by first | assumption | solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app])
    (ha : Legal a := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (hb : Legal b := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun])
    (hf : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    q.Fast (fun i => d i + 4) (fun i => (U i).image (f (g i))) :=
  (q.imageKer g f hg ha hb hf hU).1

set_option synthInstance.maxSize 2048 in
theorem Fast.ker (f : ∀ p, K.Arr (a p) (b p)) (hU : q.Fast d U)
    (hg : IsInternal g := by first | assumption | solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app])
    (ha : Legal a := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (hb : Legal b := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun])
    (hf : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    q.Fast (fun i => d i + 4) (fun i => (U i).ker (f (g i))) :=
  (q.imageKer g f hg ha hb hf hU).2

set_option synthInstance.maxSize 2048 in
theorem Fast.sup {V : ∀ i, C.Zone (a (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app]) (ha : Legal a := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    q.Fast (fun i => d i + 8) (fun i => U i ⊔ V i) :=
  ((hU.product g a a hV hg ha ha).image g _ a (fun _ => Knobs.add _) hg
    (legal_fun fun _ _ h => (Knobs.Coherent.legal_prod.map (ha.map h)).app (ha.map h)) ha
    (legal_fun fun _ _ h => Knobs.legal_add.map (ha.map h))).relax (by intro; linarith)

set_option synthInstance.maxSize 2048 in
theorem Fast.inf {V : ∀ i, C.Zone (a (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app]) (ha : Legal a := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    q.Fast (fun i => d i + 12) (fun i => U i ⊓ V i) :=
  let hp : Legal (fun p => Knobs.prod (a p) (a p)) :=
    legal_fun fun _ _ h => (Knobs.Coherent.legal_prod.map (ha.map h)).app (ha.map h)
  (((hU.product g a a hV hg ha ha).ker g _ a (fun _ => Knobs.sub _) hg hp ha
    (legal_fun fun _ _ h => Knobs.legal_sub.map (ha.map h))).image
    g _ a (fun _ => Knobs.fst _ _) hg hp ha
    (legal_fun fun _ _ h => (Knobs.Coherent.legal_fst.map (ha.map h)).app (ha.map h))).relax
      (by intro; linarith)

set_option maxHeartbeats 750000 in
set_option synthInstance.maxSize 2048 in
theorem Fast.whereIn (f : ∀ p, K.Arr (a p) (b p)) {V : ∀ i, C.Zone (b (g i))}
    (hU : q.Fast d U) (hV : q.Fast d V)
    (hg : IsInternal g := by first | assumption | solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app])
    (ha : Legal a := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (hb : Legal b := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun])
    (hf : Legal f := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    q.Fast (fun i => d i + 12) (fun i => (U i).whereIn (f (g i)) (V i)) :=
  let hp : Legal (fun p => Knobs.prod (a p) (b p)) :=
    legal_fun fun _ _ h => (Knobs.Coherent.legal_prod.map (ha.map h)).app (hb.map h)
  let fst : Legal (fun p => Knobs.fst (a p) (b p)) :=
    legal_fun fun _ _ h => (Knobs.Coherent.legal_fst.map (ha.map h)).app (hb.map h)
  (((hU.product g a b hV hg ha hb).ker g _ b
    (fun p => (f p).comp (Knobs.fst ..) - Knobs.snd _ _) hg hp hb (by
      refine legal_fun fun T _ h => ?_
      have x := ha.map h
      have y := hb.map h
      have e := ((((Knobs.Coherent.legal_comp.map (hp.map h)).app x).app y).app (hf.map h)).app (fst.map h)
      exact (((Knobs.Coherent.legal_hsub.map (hp.map h)).app y).app e).app
        ((Knobs.Coherent.legal_snd.map x).app y))).image
    g _ a (fun _ => Knobs.fst _ _) hg hp ha fst).relax (by intro; linarith)

set_option synthInstance.maxSize 2048 in
theorem fast_pi (q : Compiler C) {D : P → Obj.{0}} [∀ p, G.Small (D p)]
    (A : ∀ p, D p → K.Wire) (U : ∀ i k, C.Zone (A (g i) k))
    (hd : ∀ i, 0 ≤ d i)
    (h : ∀ {J : Obj.{3}} (u : J → I) (_ : IsInternal u)
       (k : ∀ j, D (g (u j))), Boxed k →
       q.Fast (fun j => d (u j)) (fun j => U (u j) (k j)))
    (hg : IsInternal g := by first | assumption | solve_by_elim [isInternal_arr,isInternal_const,Legal.internal,legal_all,legal_ieval_const,Legal.app])
    (hD : Legal D := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) (hA : Legal A := by solve_by_elim [legal_all,legal_ieval_const,Legal.app,Legal.map,Legal.plot,Plot.app,legal_fun,plot_fun]) :
    q.Fast (fun i => d i + 4) (fun i => Zone.pi (U i)) := by
  have leg (i) : Legal (U i) := by
    (apply legal_fun; intro Q k hk)
    exact plot_iff_legal.mpr
      ((h (fun _ => i) (isInternal_const Q i) k hk.asLegal.isBoxed).legal
        (legal_fun fun _ _ v => ((hA.map (plot_id P)).legal (g i)).map (hk.asLegal.map v)))
  have law (i:I) : Legal (A (g i)) := (hA.map (plot_id P)).legal (g i)
  simp only [Zone.pi, ite_eq_left (And.intro (law _) (leg _))]
  exact q.pi g U hg hD hA hd h

end Compiler

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.EllipticRank.Low.Result
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

open OAI.NumberTheory.RankCircuits.Square

set_option synthInstance.maxSize 2048 in
structure Ask (z : Plates false) (r : Scope z.toParams) where
  grid : GridAction z.toSheets
  pages : Pages z
  total : Total z
  W : (fixed ℕ)
  mod : r.L.Mod W
  top : z.C.Zone z.w
  bounded : Bounded z grid W top
  pos : 0 < z.unit
  discount : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much z.h.v z.rate.val 1)
  strict : r.L < z.G
  thin : Oracle.Thin z.G.v
  low : Oracle.Low r.L
  compiler : Pairing z.C z.H z.Q.red z.Q.ht
  room : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much r.L.v 1 compiler.cold.A)

  S : Obj.{0}
  menu : S → z.C.Zone z.w
  legal_menu : Legal menu
  range (i) : z.den ≤ menu i ∧ menu i ≤ top

variable {z : Plates false} {r : Scope z.toParams}

set_option synthInstance.maxSize 2048 in
structure Outcome (a : Ask z r) where
  b : KitParts r.drop
  pages : Pages b.out
  render : Render z r b
  discount : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much b.out.h.v b.out.rate.val 1)

  grid : GridAction b.out.toSheets
  menu : a.S → b.out.C.Zone b.out.w
  legal_menu : Legal menu
  menu_matches (i x) : (render.V x).Matches
    (z.restrict (a.menu i) x) (b.out.restrict (menu i) x)
  good (i) : GoodCut z a.grid (a.menu i) → GoodCut b.out grid (menu i)

  top : b.out.C.Zone b.out.w
  top_all (u) : u ≤ top
  bounded : Bounded b.out grid a.W top
  total : Total b.out

  strut (x y M) (h : Descends (z.V x) (z.V y) (a.grid.strut M)) :
    ∃ h' : Descends (b.out.V x) (b.out.V y) (grid.strut M),
      (render.V x).Maps (render.V y) h.hom h'.hom

  ht_MM (s x y A) :
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE r.L.v ((b.out.height (b.out.MM s x y A)).val) ((z.height (z.MM s x y A) / z.unit).val))

namespace Outcome

variable {a : Ask z r} (o : Outcome a)

set_option synthInstance.maxSize 2048 in
abbrev trial : Trial true := ⟨o.b.out,o.pages⟩

set_option synthInstance.maxSize 2048 in
abbrev factory (p : PricePage o.b.out) : Factory :=
  ⟨o.trial,o.render.one,o.discount,p⟩

open ScaleSeq

set_option synthInstance.maxSize 2048 in
theorem meshSale (q : QuoteSheet) (h : MeshSale z q) (e : r.L = SlackS 600000000) :
    MeshSale o.b.out q := by
  intro j c hx hy A hA
  rw [o.render.one,div_one]
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE (Slack 600000000) _ (z.limit c))
  have H := h j hx hy A hA
  have K := o.ht_MM c.s c.x c.y A
  rw [e] at K
  subst c
  refine OAI.NumberTheory.RankCircuits.Growth.AlmostLE.trans ?_ H
  exact fun w => K (Grow.change w (SlackS_cmp 600000000).2)

end Outcome

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.EllipticRank.Desk.Luxury
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Desk
open OAI.NumberTheory.RankCircuits NSA Growth ScaleSeq HX Square

set_option synthInstance.maxSize 2048 in
def Luxury :=
  ∀ {z : Plates false} {r : Low.Scope z.toParams} (a : Low.Ask z r),
    r.L.Pocket → ∃ o : Low.Outcome a, ∀ p, Anchorage (o.factory p)

end OAI.NumberTheory.EllipticRank.Desk

end
end

-- OAI.NumberTheory.EllipticRank.Low.Drawer
section
noncomputable section
namespace OAI.NumberTheory.EllipticRank.Low

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.NSA OAI.NumberTheory.RankCircuits.Growth
open OAI.NumberTheory.RankCircuits.HX

variable {G : Scale} {K : Sig G} {C : HX G K}

set_option synthInstance.maxSize 2048 in
structure Drawer (q : Compiler C) {P : Probe} (d : P → (fixed ℝ)) (A : P → K.Wire) where
  T : Obj.{3}
  ne : Nonempty T
  zone : ∀ p, T → C.Zone (A p)
  fast {I : Obj.{3}} (g : I → P) (k : I → T) :
    IsInternal g → IsInternal k → q.Fast (fun i => d (g i)) (fun i => zone (g i) (k i))
  cover {I : Obj.{3}} (g : I → P) (Z : ∀ i, C.Zone (A (g i))) :
    IsInternal g → q.Fast (fun i => d (g i)) Z →
    ∃ k : I → T, IsInternal k ∧ ∀ i, zone (g i) (k i) = Z i

section
open ShelfModel Filter
variable {P I : Obj} {D : P → Obj} (h : IsInternal D)

set_option maxHeartbeats 900000 in
set_option synthInstance.maxSize 2048 in
theorem open_section {g : I → P} (hg : IsInternal g) {t : I → ISections D}
    (ht : IsInternal t) :
    Boxed (fun i => h.sec (t i) (g i)) := by
  obtain ⟨g,rfl⟩ := hg
  obtain ⟨t,rfl⟩ := ht
  obtain ⟨j,A,B,ha,hb⟩ := pair_rep_hy I P
  obtain ⟨r,V,hv⟩ := (rep_arr hb (rep_std j (Type _))).exists_rep (opack D)
  obtain ⟨s,G,hg⟩ := (rep_arr (ha.reidx r) (hb.reidx r)).exists_rep g
  obtain ⟨u,T,ht⟩ := (rep_arr ((ha.reidx r).reidx s)
    (rep_darr ((hb.reidx r).reidx s) (hv.reidx s))).exists_rep t
  have a := ((ha.reidx r).reidx s).reidx u
  have b := ((hb.reidx r).reidx s).reidx u
  have v := (hv.reidx s).reidx u
  obtain ⟨k,hk⟩ := (rep_arr a (rep_std _ (GermKit.D))).exists_represented
    (fun n i => GermKit.D.mk (V (s (u n)) (G (u n) i)) (T n i (G (u n) i)))
  refine ⟨k,funext fun i => ?_⟩
  obtain ⟨w,X,hx⟩ := a.exists_rep i
  have m := rep_ieval (a.reidx w) (b.reidx w) ((hg.reidx u).reidx w) hx
  have n := rep_ieval (a.reidx w) (rep_darr (b.reidx w) (v.reidx w)) (ht.reidx w) hx
  unfold IsInternal.sec
  rw [ibox_itransport]
  exact (rep_ibox (rep_ieval (b.reidx w) (rep_std _ (Type _)) (v.reidx w) m)
    (rep_deval (b.reidx w) (v.reidx w) n m)).unique
    (rep_ieval (a.reidx w) (rep_std _ GermKit.D) (hk.reidx w) hx)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 2048 in
theorem fill_section (base : ISections D) {g : I → P} (hg : IsInternal g)
    {x : ∀ i, D (g i)} (hx : Boxed x) :
    ∃ t : (OAI.NumberTheory.RankCircuits.NSA.Arr I (ISections D)), ∀ i, h.sec (t i) (g i) = x i := by
  classical
  obtain ⟨g,rfl⟩ := hg
  obtain ⟨f,ef⟩ := hx
  obtain ⟨j,A,B,ha,hb⟩ := pair_rep_hy I P
  obtain ⟨r,V,hv⟩ := (rep_arr hb (rep_std j (Type _))).exists_rep (opack D)
  obtain ⟨s,G,hg⟩ := (rep_arr (ha.reidx r) (hb.reidx r)).exists_rep g
  obtain ⟨u,F,hf⟩ := (rep_arr ((ha.reidx r).reidx s) (rep_std _ GermKit.D)).exists_rep f
  obtain ⟨t,Y,hy⟩ := (rep_darr (((hb.reidx r).reidx s).reidx u)
    ((hv.reidx s).reidx u)).exists_rep base
  have a := (((ha.reidx r).reidx s).reidx u).reidx t
  have b := (((hb.reidx r).reidx s).reidx u).reidx t
  have v := ((hv.reidx s).reidx u).reidx t
  have l := (hg.reidx u).reidx t
  let Q := fun n => V (s (u (t n)))
  let H := fun n => G (u (t n))
  have e : ∀ i,Dyn.type (f i) = ieval (A:=P) (B:=fixed (Type _)) (opack D) (g i) := by
    intro i
    rw [← congrFun ef i,Dyn.type_ibox,h.opack_apply]
  have d := (tr_all _ _ (fun i => Dyn.type (f i) = ieval (A:=P) (B:=fixed (Type _)) (opack D) (g i)) (fun n i => (F (t n) i).type = Q n (H n i)) a
    (fun _ w _ hx => (rep_dyn (rep_ieval (a.reidx w) (rep_std _ GermKit.D)
      ((hf.reidx t).reidx w) hx)).eq_iff (rep_ieval (b.reidx w) (rep_std _ (Type _))
      (v.reidx w) (rep_ieval (a.reidx w) (b.reidx w) (l.reidx w) hx)))).mp e
  obtain ⟨c,_,hc⟩ := reindex_of_eventually d
  have pick (n:Sample) (i:A (r (s (u (t (c n)))))) :
      ∃ y:Q (c n) (H (c n) i),GermKit.D.mk _ y=F (t (c n)) i := by
    rw [← hc n i]
    exact ⟨_,rfl⟩
  choose y ey using pick
  obtain ⟨k,hk⟩ := (rep_arr (a.reidx c) (rep_darr (b.reidx c) (v.reidx c))).exists_represented
    (fun n i => Function.update (Y (c n)) (H (c n) i) (y n i))
  refine ⟨k,fun i => ibox_inj ?_⟩
  unfold IsInternal.sec
  rw [ibox_itransport,congrFun ef i]
  obtain ⟨w,X,hx⟩ := (a.reidx c).exists_rep i
  have m := rep_ieval ((a.reidx c).reidx w) ((b.reidx c).reidx w) ((l.reidx c).reidx w) hx
  have n := rep_ieval ((a.reidx c).reidx w)
    (rep_darr ((b.reidx c).reidx w) ((v.reidx c).reidx w)) (hk.reidx w) hx
  refine ((rep_ibox (rep_ieval ((b.reidx c).reidx w) (rep_std _ (Type _)) ((v.reidx c).reidx w) m)
    (rep_deval ((b.reidx c).reidx w) ((v.reidx c).reidx w) n m)).eq_iff
    (rep_ieval ((a.reidx c).reidx w) (rep_std _ GermKit.D) (((hf.reidx t).reidx c).reidx w) hx)).mpr ?_
  exact .of_forall fun z => by
    dsimp only [H]
    rw [Function.update_self]
    exact ey (w z) (X z)

end

set_option synthInstance.maxSize 2048 in
theorem Cold.drawer (q : Cold C) {P : Probe} {d : P → (fixed ℝ)} {A : P → K.Wire}
    (hd : Legal d) (hA : Legal A) (ok : ∀ p, 0 ≤ d p ∧ Grow 2 (d p) q.A) :
    Nonempty (Drawer q.toCompiler d A) := by
  obtain ⟨c⟩ := q.catalog hd.internal hA ok
  obtain ⟨_,b,_⟩ := c.cover (fun p => p) _ (plot_id P).internal
    ((q.bot hA).relax (fun p => (ok p).1))
  exact ⟨{
    T := ISections c.code
    ne := ⟨b.code⟩
    zone := fun p t => c.zone p (c.intern.sec t p)
    fast := fun g _ hg ht => c.fast g _ hg (open_section _ hg ht)
    cover := fun g Z hg hZ => by
      obtain ⟨x,hx,e⟩ := c.cover g Z hg hZ
      obtain ⟨t,w⟩ := fill_section c.intern b.code hg hx
      exact ⟨t,isInternal_arr _,fun i => by rw [w]; exact e i⟩
    }⟩

set_option synthInstance.maxSize 2048 in
structure PairDrawer (q : Compiler C) {P : Probe} {J : Obj.{0}}
    (d : J → (fixed ℝ)) (A : P → K.Wire) where
  T : Obj.{3}
  ne : Nonempty T
  zone : ∀ p, J → T → C.Zone (A p)
  fast {I : Obj.{3}} (g : I → P) (j : I → J) (k : I → T) :
    IsInternal g → IsInternal j → IsInternal k →
    q.Fast (fun i => d (j i)) (fun i => zone (g i) (j i) (k i))
  cover {I : Obj.{3}} (g : I → P) (j : I → J) :
    IsInternal g → IsInternal j → ∀ Z : ∀ i, C.Zone (A (g i)),
    q.Fast (fun i => d (j i)) Z →
    ∃ k : I → T, IsInternal k ∧ ∀ i, zone (g i) (j i) (k i) = Z i

set_option synthInstance.maxSize 2048 in
theorem pair_in {I P J : Obj} (R : (I → P) → (I → J) → Prop)
    {g : I → P} {j : I → J} (hg : IsInternal g) (hj : IsInternal j)
    (h : ∀ f : (OAI.NumberTheory.RankCircuits.NSA.Arr I ((OAI.NumberTheory.RankCircuits.NSA.ProdObj P J))), R (fun i => ifst (f i)) (fun i => isnd (f i))) :
    R g j := by
  obtain ⟨g,rfl⟩ := hg; obtain ⟨j,rfl⟩ := hj
  obtain ⟨f,e⟩ := pair_internal g j
  specialize h f
  rw [← e] at h
  simpa only [ifst_ipair,isnd_ipair] using h

set_option maxHeartbeats 550000 in
set_option synthInstance.maxSize 2048 in
theorem Cold.pairDrawer (q : Cold C) {P : Probe} {J : Obj.{0}} [Testable J]
    {d : J → (fixed ℝ)} {A : P → K.Wire}
    (hd : Legal d) (hA : Legal A) (ok : ∀ j, 0 ≤ d j ∧ Grow 2 (d j) q.A) :
    Nonempty (PairDrawer q.toCompiler d A) := by
  obtain ⟨c⟩ := q.drawer (P := ⟨(OAI.NumberTheory.RankCircuits.NSA.ProdObj P J),inferInstance⟩)
    (d := fun x => d (isnd x)) (A := fun x => A (ifst x))
    (legal_fun fun _ _ a => hd.map (legal_isnd.map a))
    (legal_fun fun _ _ a => hA.map (legal_ifst.map a)) (fun _ => ok _)
  let X (p : P) := c.T → C.Zone (A p)
  let z : ∀ p, J → X p := fun p j =>
    cast (congrArg X (ifst_ipair p j)) (c.zone (ipair p j))
  have e (v : (OAI.NumberTheory.RankCircuits.NSA.ProdObj P J)) : z (ifst v) (isnd v) = c.zone v := by
    apply eq_of_heq
    unfold z
    refine (cast_heq _ _).trans ?_
    rw [ipair_eta]
  refine ⟨⟨_,c.ne,z,?_,?_⟩⟩
  · intro I g j k hg hj hk
    refine pair_in (fun g j => q.Fast (fun i => d (j i)) (fun i => z (g i) (j i) (k i)))
      hg hj (fun f => ?_)
    simp only [e]; exact c.fast f k (isInternal_arr _) hk

  · intro I g j hg hj
    refine pair_in (fun g j => ∀ U : ∀ i, C.Zone (A (g i)), q.Fast (fun i => d (j i)) U →
      ∃ k, IsInternal k ∧ ∀ i, z (g i) (j i) (k i) = U i) hg hj (fun f U => ?_)
    simp only [e]
    exact c.cover f U (isInternal_arr _)

end OAI.NumberTheory.EllipticRank.Low
end
end

-- OAI.NumberTheory.RankCircuits.Analytic.HW.Local
noncomputable section
namespace OAI_S2Pin.NumberTheory.RankCircuits.HW
open OAI.NumberTheory.RankCircuits.HW (pFact den basePow res_card)
open Polynomial
local instance (p : Nat.Primes) : Fact p.val.Prime := pFact p

private lemma quad {p a : ℝ} {z : ℂ} (hp : 1 < p) (ha : |a| ≤ p) (hz : ‖z‖ ≤ p⁻¹) :
    1 - (a:ℂ)*z + p*z^2 ≠ 0 := by
  intro e
  have hr := congrArg Complex.re e
  have hi := congrArg Complex.im e
  simp [pow_two] at hr hi
  have h₁ := Complex.abs_re_le_norm z
  by_cases him : z.im = 0
  · rw [him] at hr
    have hzre : |z.re| ≤ p⁻¹ := h₁.trans hz
    have hprod : a * z.re ≤ 1 := by
      have h0 : |a| * |z.re| ≤ p * p⁻¹ := mul_le_mul ha hzre (abs_nonneg _) (by linarith)
      rw [mul_inv_cancel₀ (by linarith)] at h0
      exact (le_abs_self _).trans (by rwa [abs_mul])
    have hz0 : z.re ≠ 0 := by intro h0; rw [h0] at hr; norm_num at hr
    have hsq : 0 < p * (z.re * z.re) := mul_pos (by linarith) (mul_self_pos.mpr hz0)
    linarith
  have hr' : 2*p*z.re = a := mul_right_cancel₀ him (by linarith)
  have hs : ‖z‖^2 = z.re*z.re + z.im*z.im := by rw [Complex.sq_norm]; rfl
  have hnorm : p*‖z‖^2 = 1 := by rw [← hr'] at hr; nlinarith
  have hle : p*‖z‖ ≤ 1 := by
    rw [← mul_inv_cancel₀ (show p ≠ 0 by linarith)]
    exact mul_le_mul_of_nonneg_left hz (by linarith)
  have : ‖z‖ < 1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  rw [sq, ← mul_assoc] at hnorm
  exact (not_le_of_gt this) (hnorm ▸ (mul_le_of_le_one_left (norm_nonneg _) hle))

lemma den_ne (E : WeierstrassCurve ℚ) (p : Nat.Primes) {s : ℂ} (hs : 1 ≤ s.re) :
    den E p s ≠ 0 := by
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  have hz : ‖basePow p s‖ ≤ (p.val : ℝ)⁻¹ := by
    rw [basePow, Complex.norm_natCast_cpow_of_pos p.property.pos, Complex.neg_re, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hp.le (neg_le_neg hs)
  have hz1 := hz.trans_lt (inv_lt_one_of_one_lt₀ hp)
  unfold den OAI.NumberTheory.RankCircuits.HW.lp WeierstrassCurve.localPolynomial
  rw [res_card]
  split
  · let W := ((E.baseChange (Padic p.val)).minimal (PadicInt p.val)).reduction (PadicInt p.val)
    have : Finite (IsLocalRing.ResidueField (PadicInt p.val)) :=
      Nat.finite_of_card_ne_zero ((res_card p).symm ▸ p.property.ne_zero)
    have h := OAI.NumberTheory.RankCircuits.HW.VC.point_card_bound W
    rw [res_card] at h
    have ha : |(p.val : ℝ) + 1 - Nat.card W.toAffine.Point| ≤ p.val := by
      have h1 : (1 : ℝ) ≤ Nat.card W.toAffine.Point := by exact_mod_cast h.1
      have h2 : (Nat.card W.toAffine.Point : ℝ) ≤ 2 * p.val + 1 := by exact_mod_cast h.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simpa [W, eval₂_mul] using quad hp ha hz

  · split
    · rw [eval₂_sub, eval₂_one, eval₂_X]
      intro h
      rw [← sub_eq_zero.mp h] at hz1
      simp at hz1
    split
    · rw [eval₂_add, eval₂_one, eval₂_X]
      intro h
      rw [eq_neg_of_add_eq_zero_right h] at hz1
      simp at hz1
    · simp

end OAI_S2Pin.NumberTheory.RankCircuits.HW
end

-- OAI.NumberTheory.RankCircuits.Analytic.HW.Mass
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open Window MeasureTheory Set Real

def cut (S : Set Nat.Primes) (x : ℝ) : Finset PPIdx :=
  ((finite_shift_le x).subset
    (show {i : PPIdx | i.1 ∈ S ∧ shift i ≤ x} ⊆ _ from fun _ hi => hi.2)).toFinset

variable (S : Set Nat.Primes)

lemma mem_cut {x : ℝ} {i : PPIdx} : i ∈ cut S x ↔ i.1 ∈ S ∧ shift i ≤ x :=
  Set.Finite.mem_toFinset _

lemma cut_sum {x y : ℝ} (h : x ≤ y) (a : PPIdx → ℝ) :
    ∑ i ∈ cut S x, a i = ∑ i ∈ cut S y, if shift i ≤ x then a i else 0 := by
  classical
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, mem_cut]
  exact ⟨fun ⟨hi,hl⟩ => ⟨⟨hi,hl.trans h⟩,hl⟩, fun ⟨⟨hi,_⟩,hl⟩ => ⟨hi,hl⟩⟩

def mass (x : ℝ) : ℝ := ∑ i ∈ cut S x, weight i
def raw (x : ℝ) : ℝ := ∑ i ∈ cut S x, logp i.1

lemma cut_mono {x y : ℝ} (h : x ≤ y) : cut S x ⊆ cut S y := by
  intro i hi
  rw [mem_cut] at *
  exact ⟨hi.1, hi.2.trans h⟩

lemma mass_mono : Monotone (mass S) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (cut_mono S h) (fun i _ _ => (weight_pos i).le)

lemma raw_mono : Monotone (raw S) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg (cut_mono S h) (fun i _ _ => (logp_pos i.1).le)

lemma raw_all (x : ℝ) : raw univ x = PNT.W x + PNT.W (x/2) := by
  classical
  let u := (PNT.primesLE x) ×ˢ ({false} : Finset Bool)
  let v := (PNT.primesLE (x/2)) ×ˢ ({true} : Finset Bool)
  have e : cut univ x = u ∪ v := by
    ext ⟨p,b⟩
    cases b <;> simp [mem_cut, Window.ppow, shift, u, v, PNT.logp, logp]
    exact (le_div_iff₀' (by norm_num)).symm
  have hd : Disjoint u v := Finset.disjoint_left.mpr fun i hi hj => by
    simp [u,v] at hi hj
    grind
  rw [raw, e, Finset.sum_union hd, PNT.W_eq_sum, PNT.W_eq_sum]
  simp [u,v,PNT.logp,logp]

lemma raw_gap (hS : Sᶜ.Finite) : ∃ B, 0 ≤ B ∧ ∀ x, |raw univ x - raw S x| ≤ B := by
  classical
  refine ⟨∑ i ∈ hS.toFinset ×ˢ Finset.univ, logp (i : PPIdx).1,
    Finset.sum_nonneg (fun i _ => (logp_pos _).le), fun x => ?_⟩
  have hsub : cut S x ⊆ cut univ x := fun i hi => by
    rw [mem_cut] at *
    exact ⟨trivial, hi.2⟩
  unfold raw
  rw [← Finset.sum_sdiff_eq_sub hsub, abs_of_nonneg (Finset.sum_nonneg (fun i _ => (logp_pos _).le))]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (logp_pos _).le)
  intro i hi
  simp [mem_cut] at hi ⊢
  exact fun h => (hi.2 h).not_ge hi.1

lemma raw_est (hS : Sᶜ.Finite) (hp : PNT.Effective) :
    ∃ C, 0 < C ∧ ∀ x, 0 ≤ x → |raw S x - exp x| ≤ C * exp (x/2) * (1+x)^2 := by
  obtain ⟨A,hA,h⟩ := hp
  obtain ⟨B,hB,h'⟩ := raw_gap S hS
  refine ⟨2*A+1+B, by positivity, fun x hx => ?_⟩
  have h1 := h' x
  rw [raw_all] at h1
  have he : |raw S x - exp x| ≤
      B + A*exp (x/2)*(1+x)^2 + (exp (x/2) + A*exp (x/2/2)*(1+x/2)^2) := by
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp h1, abs_le.mp (h x hx),
      abs_le.mp (h (x/2) (by positivity)), exp_pos (x/2)]
  have h2 : A*exp (x/2/2)*(1+x/2)^2 ≤ A*exp (x/2)*(1+x)^2 := by
    gcongr <;> linarith
  refine he.trans ?_
  have hex : 1 ≤ exp (x/2) := one_le_exp (by positivity)
  have hsq : 1 ≤ (1+x)^2 := one_le_pow₀ (by linarith)
  linarith only [h2, le_mul_of_one_le_right hB (one_le_mul_of_one_le_of_one_le hex hsq),
    le_mul_of_one_le_right (exp_pos (x/2)).le hsq]

private lemma int_weight (i : PPIdx) (x : ℝ) (hi : shift i ≤ x) :
    (∫ t in Ioc 0 x, (if shift i ≤ t then logp i.1 else 0) * (exp (-t/2)/2)) =
      weight i - logp i.1 * exp (-x/2) := by
  have he (t : ℝ) : (if shift i ≤ t then logp i.1 else 0) * (exp (-t/2)/2) =
      (Ici (shift i)).indicator (fun t => logp i.1 * (exp (-t/2)/2)) t := by
    simp [indicator, ite_mul]
  have hlo := width_pos.trans (width_lt_shift i)
  have hi' : Ioc 0 x ∩ Ici (shift i) = Icc (shift i) x := by
    ext t; exact ⟨fun h => ⟨h.2,h.1.2⟩, fun h => ⟨⟨hlo.trans_le h.1,h.2⟩,h.1⟩⟩
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Ici, hi', integral_Icc_eq_integral_Ioc,
    integral_const_mul, ← intervalIntegral.integral_of_le hi]
  have hd (t : ℝ) : HasDerivAt (fun y => -exp (-y/2)) (exp (-t/2)/2) t :=
    ((hasDerivAt_id' t).neg.div_const 2).exp.neg.congr_deriv (by simp only [Pi.neg_apply]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  unfold weight; ring

lemma mass_int (x : ℝ) :
    (∫ t in Ioc 0 x, raw S t * (exp (-t/2)/2)) =
      mass S x - raw S x * exp (-x/2) := by
  unfold raw mass
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
  have he : ∀ t ∈ Ioc 0 x, (∑ i ∈ cut S t, logp i.1) * (exp (-t/2)/2) =
      ∑ i ∈ cut S x, (if shift i ≤ t then logp i.1 else 0) * (exp (-t/2)/2) := by
    intro t ht; rw [cut_sum S ht.2, Finset.sum_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc he, integral_finsetSum]
  · exact Finset.sum_congr rfl (fun i hi => int_weight i x ((mem_cut S).mp hi).2)
  · intro i _
    have hmono : Monotone (fun t => if shift i ≤ t then logp i.1 else 0) := by
      intro t u h; dsimp; split_ifs <;> linarith [logp_pos i.1]
    exact (hmono.intervalIntegrable.mul_continuousOn
      (g := fun t => exp (-t/2)/2) (by fun_prop)).1

lemma mass_est (hS : Sᶜ.Finite) (hp : PNT.Effective) :
    ∃ C, 0 < C ∧ ∀ x, |mass S x - 2*exp (x/2)| ≤ C * (1+max x 0)^3 := by
  obtain ⟨A,hA,h⟩ := raw_est S hS hp
  refine ⟨A+2, by positivity, fun x => ?_⟩
  rcases le_total x 0 with hx|hx
  · have hc : cut S x = ∅ := Finset.eq_empty_of_forall_notMem
      (fun i hi => (width_pos.trans (width_lt_shift i)).not_ge (((mem_cut S).mp hi).2.trans hx))
    rw [mass, hc, Finset.sum_empty, max_eq_right hx]
    rw [abs_le]
    constructor <;> linarith [exp_pos (x/2), exp_le_one_iff.mpr (show x/2 ≤ 0 by linarith)]
  rw [max_eq_left hx]
  have hrt (t) (ht : 0 ≤ t) : |raw S t * exp (-t/2) - exp (t/2)| ≤ A*(1+t)^2 := by
    rw [neg_div, exp_neg, ← div_eq_mul_inv, div_sub' (exp_pos _).ne', abs_div,
      abs_of_pos (exp_pos _), div_le_iff₀ (exp_pos _), ← exp_add, add_halves]
    linarith only [h t ht]
  have hd (t : ℝ) : HasDerivAt (fun t => exp (t/2)) (exp (t/2)/2) t :=
    ((hasDerivAt_id' t).div_const 2).exp.congr_deriv (by ring)
  have hc : Continuous (fun t => exp (t/2)/2) := by fun_prop
  have hn (t : ℝ) (ht : t ∈ Ioc 0 x) :
      ‖raw S t * (exp (-t/2)/2) - exp (t/2)/2‖ ≤ A*(1+x)^2 := by
    have hle : A*(1+t)^2 ≤ A*(1+x)^2 := by
      have := ht.1; gcongr; exact ht.2
    rw [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (hrt t ht.1.le), hle, show 0 ≤ A*(1+x)^2 by positivity]
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ioc_lt_top hn
  rw [integral_sub (((raw_mono S).intervalIntegrable.mul_continuousOn (by fun_prop)).1)
      (hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self),
    mass_int, ← intervalIntegral.integral_of_le hx,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t) (hc.intervalIntegrable 0 x),
    zero_div, exp_zero, Real.norm_eq_abs, volume_real_Ioc_of_le hx, sub_zero] at hi
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp hi, abs_le.mp (hrt x hx),
    one_le_pow₀ (show 1 ≤ 1+x by linarith) (n := 3)]

lemma patch_bound (hS : Sᶜ.Finite) (hp : PNT.Effective) :
    ∃ C, 0 < C ∧ ∀ d, ∑ q ∈ patch S d, weight q ≤ C * exp (d/2) := by
  obtain ⟨A,hA,h⟩ := mass_est S hS hp
  obtain ⟨B,hB,h'⟩ := sub_exp (f := fun t => mass S t - 2*exp (t/2))
    ⟨A, 3, hA, fun t ht => by simpa [max_eq_left ht] using h t⟩ (show (0:ℝ)<1/2 by norm_num)
  have hm (t) : mass S t ≤ (B+2)*exp (t/2) := by
    by_cases ht : 0 ≤ t
    · specialize h' t ht
      rw [one_div, inv_mul_eq_div] at h'
      linarith only [(abs_le.mp h').2]
    have hc : cut S t = ∅ := Finset.eq_empty_of_forall_notMem
      (fun i hi => ht ((width_pos.trans (width_lt_shift i)).le.trans ((mem_cut S).mp hi).2))
    rw [mass,hc,Finset.sum_empty]
    positivity
  refine ⟨(B+2)*exp (1/2), by positivity, fun d => ?_⟩
  rw [mul_assoc, ← exp_add, ← add_div]
  refine le_trans ?_ (hm _)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => (weight_pos i).le)
  intro i hi
  obtain ⟨hp',hd⟩ := (mem_patch S).mp hi
  exact (mem_cut S).mpr ⟨hp', by linarith only [(abs_le.mp hd).1]⟩

lemma ker_mass (x : ℝ) :
    kernel S (fun _ => 1) x =
      ∫ u in Ico 0 width, mass S (x+u) - mass S (x+u-width) := by
  rw [kernel_eq_sum _ _ _ (cut S (x+width)) (fun i hi => ((mem_cut S).mp hi).1)
    (fun i hi he => (mem_cut S).mpr ⟨hi, by linarith only [(abs_lt.mp he).1]⟩)]
  have h (u : ℝ) (hu : u ∈ Ico 0 width) : mass S (x+u) - mass S (x+u-width) =
      ∑ i ∈ cut S (x+width), slice x (shift i) (weight i) u := by
    unfold mass
    rw [cut_sum S (show x+u ≤ x+width by linarith [hu.2]),
      cut_sum S (show x+u-width ≤ x+width by linarith [hu.2,width_pos]),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold slice
    split_ifs <;> grind [width_pos]
  rw [setIntegral_congr_fun measurableSet_Ico h,
    integral_finsetSum _ (fun i _ => slice_integrable _ _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [slice_integral, smul_eq_mul]
  ring

private lemma pole_int (x : ℝ) :
    (∫ u in Ico 0 width, 2*exp ((x+u)/2) - 2*exp ((x+u-width)/2)) =
      tentMoment * exp (x/2) := by
  have hd (u : ℝ) : HasDerivAt (fun t => -2*exp (-(1/2)*t)) (exp (-(1/2)*u)) u :=
    (((hasDerivAt_id' u).const_mul _).exp.const_mul _).congr_deriv (by ring)
  have hb : boxR (-(1/2)) = 2 - 2*exp (-(1/2)*width) := by
    rw [boxR, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_zero, exp_zero]
    ring
  rw [integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le width_pos.le,
    tentMoment_eq, momentR, hb, boxR, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_mul_const]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [show (x+u-width)/2=(x+u)/2+-(1/2)*width by ring,
    show (x+u)/2=x/2+(1/2)*u by ring, exp_add, exp_add, exp_add]
  ring

lemma z_poly (hS : Sᶜ.Finite) (hp : PNT.Effective) : polyBound (Z S) := by
  obtain ⟨A,hA,h⟩ := mass_est S hS hp
  refine ⟨16*A+|tentMoment|, 3, by positivity, fun x hx => ?_⟩
  have ht (t : ℝ) (ht : t ≤ x+width) : |mass S t - 2*exp (t/2)| ≤ 8*A*(1+x)^3 := by
    rw [show 8*A*(1+x)^3 = A*(2*(1+x))^3 by ring]
    refine (h t).trans ?_
    gcongr
    rcases max_choice t 0 with h|h <;> rw [h] <;> linarith [width_lt_half]
  have hb (u : ℝ) (hu : u ∈ Ico 0 width) :
      ‖mass S (x+u) - mass S (x+u-width) -
        (2*exp ((x+u)/2)-2*exp ((x+u-width)/2))‖ ≤ 16*A*(1+x)^3 := by
    rw [Real.norm_eq_abs]
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp (ht (x+u) (by linarith [hu.2])),
      abs_le.mp (ht (x+u-width) (by linarith [hu.2,width_pos]))]
  have hi := norm_setIntegral_le_of_norm_le_const (μ := volume) measure_Ico_lt_top hb
  have hm : Monotone (fun u => mass S (x+u)) := fun a b h => mass_mono _ (by linarith)
  have hm' : Monotone (fun u => mass S (x+u-width)) := fun a b h => mass_mono _ (by linarith)
  rw [integral_sub, ← ker_mass, pole_int, Real.norm_eq_abs, volume_real_Ico_of_le width_pos.le,
    sub_zero] at hi

  · rw [Z, mul_add, ← sub_sub, add_mul]
    refine (abs_sub _ _).trans (add_le_add (hi.trans (mul_le_of_le_one_right (by positivity)
      (by linarith [width_lt_half]))) ?_)
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left ((exp_le_one_iff.mpr (by linarith)).trans
      (one_le_pow₀ (by linarith))) (abs_nonneg _)
  · exact ((hm.intervalIntegrable (a := -1) (b := width)).sub hm'.intervalIntegrable).1.mono_set
      (fun u hu => ⟨by linarith [hu.1], hu.2.le⟩)
  · exact (by fun_prop : Continuous
      (fun u => 2*exp ((x+u)/2)-2*exp ((x+u-width)/2))).integrableOn_Icc.mono_set Ico_subset_Icc_self

end OAI.NumberTheory.RankCircuits.HW

end
end

-- OAI.NumberTheory.RankCircuits.Analytic.HW.Table
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open DirSeries Window MeasureTheory Set Filter

structure Table where
  a : PP → ℝ
  bound : ∀ q, |a q| ≤ 2

namespace Table

variable (T : Table)

def coeff (q : PP) : ℂ := T.a q / q.k

lemma coeff_norm (q : PP) : ‖T.coeff q‖ ≤ 2 := by
  have hp : (1:ℝ) ≤ q.k := by exact_mod_cast q.k_pos
  simp [coeff]
  exact (div_le_self (abs_nonneg _) hp).trans (T.bound q)

lemma coeff_diff (q : PP) : diff T.coeff q = (T.a q : ℂ) * (logp q.p : ℂ) := by
  unfold diff coeff PP.y
  change _ * ((q.k * logp q.p : ℝ) : ℂ) = _
  push_cast
  have hp : (q.k : ℂ) ≠ 0 := by exact_mod_cast q.k_pos.ne'
  field_simp

lemma coeff_abs {σ : ℝ} (h : 1 < σ) : Abs T.coeff σ :=
  abs_of_bound h 2 (by norm_num) T.coeff_norm

variable (S : Set Nat.Primes)

def lo : Table where
  a := {q : PP | q.p ∈ S ∧ q.k ≤ 2}.indicator T.a
  bound q := by unfold indicator; split; exact T.bound _; norm_num

def hi : Table where
  a := {q : PP | q.p ∈ S ∧ q.k ≤ 2}ᶜ.indicator T.a
  bound q := by unfold indicator; split; exact T.bound _; norm_num

lemma split (q : PP) : (T.lo S).a q + (T.hi S).a q = T.a q := by
  simp [lo, hi]

lemma hi_abs (hS : Sᶜ.Finite) : Abs (T.hi S).coeff (2/5) := by
  have hf : {q : PP | q.p ∈ Sᶜ ∧ q.k ≤ 2}.Finite :=
    hS.prod ((Set.finite_Iic 2).preimage (Subtype.val_injective (p := fun n : ℕ => 0 < n)).injOn)
  have h : Abs (T.hi univ).coeff (2/5) := by
    refine OAI_S2Pin.NumberTheory.RankCircuits.DirSeries.abs_of_power_bound 3 (by norm_num) (by norm_num) 2 (by norm_num) (fun q hq => ⟨?_, coeff_norm _ _⟩)
    have hnot : ¬ q.k ≤ 2 := fun h => hq (by simp [coeff, hi, h])
    exact_mod_cast Nat.lt_of_not_ge hnot
  unfold Abs at h ⊢
  refine h.congr_cofinite ?_
  refine hf.subset ?_
  intro q hq
  contrapose! hq
  by_cases hp : q.p ∈ S
  · simp [coeff, hi, indicator, hp]
  · have hk : ¬ q.k ≤ 2 := fun hk => hq ⟨hp,hk⟩
    simp [coeff, hi, indicator, hk, not_le.mp hk]

def tone (s : ℂ) : ℂ := total (diff T.coeff) (s+1/2)

lemma tone_abs {s : ℂ} (hs : 1/2 < s.re) : Abs (diff T.coeff) (s+1/2).re := by
  obtain ⟨u,hu,h⟩ := exists_between (show 1 < (s+1/2).re by simp; linarith)
  exact (T.coeff_abs hu).diff h

lemma tone_split {s : ℂ} (hs : 1/2 < s.re) :
    (T.lo S).tone s + (T.hi S).tone s = T.tone s := by
  refine (((T.lo S).tone_abs hs).hasSum.add ((T.hi S).tone_abs hs).hasSum).unique ?_
  refine ((T.tone_abs hs).hasSum).congr_fun (fun q => ?_)
  simp only [term, coeff_diff, ← add_mul, ← Complex.ofReal_add, split]

lemma hi_tone_diff (hS : Sᶜ.Finite) {s : ℂ} (hs : 0 ≤ s.re) :
    DifferentiableAt ℂ (T.hi S).tone s := by
  have ha := (T.hi_abs S hS).diff (show (2:ℝ)/5 < 9/20 by norm_num)
  have h : 9/20 < (s+1/2).re := by simp; linarith
  exact (ha.hasDerivAt h).differentiableAt.comp s (differentiableAt_id.add_const _)

end Table

def inc (i : PPIdx) : PP := (i.1, ⟨Window.ppow i, by unfold Window.ppow; split <;> decide⟩)

lemma inc_inj : Function.Injective inc := by
  rintro ⟨p,_|_⟩ ⟨q,_|_⟩ <;> simp [inc, Window.ppow]

lemma inc_small (i : PPIdx) : (inc i).k ≤ 2 := by
  change Window.ppow i ≤ 2
  unfold Window.ppow; split <;> decide

lemma inc_exists (q : PP) (h : q.k ≤ 2) : ∃ i, inc i = q := by
  obtain h₁ | h₂ : q.k = 1 ∨ q.k = 2 := by have := q.k_pos; omega
  · exact ⟨(q.p,false), Prod.ext rfl (Subtype.ext h₁.symm)⟩
  · exact ⟨(q.p,true), Prod.ext rfl (Subtype.ext h₂.symm)⟩

namespace Table

variable (T : Table) (S : Set Nat.Primes) (f : PPIdx → ℝ)

def ampl (q : PP) : ℝ := T.a q * logp q.p * Real.exp (-q.y/2)

lemma ker_sum (hf : ∀ i : PPIdx, i.1 ∈ S → T.a (inc i) = f i) (x : ℝ) :
    HasSum (fun q => (T.lo S).ampl q * tent (x-q.y)) (kernel S f x) := by

  classical
  let s := (patch S x).image inc
  have he : kernel S f x = ∑ q ∈ s, (T.lo S).ampl q * tent (x-q.y) := by
    rw [Finset.sum_image inc_inj.injOn]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have hp := ((mem_patch S).mp hi).1
    have hlo : (T.lo S).a (inc i) = f i :=
      (indicator_of_mem (show inc i ∈ {q : PP | q.p ∈ S ∧ q.k ≤ 2} from ⟨hp, inc_small i⟩) _).trans
        (hf i hp)
    rw [weight, ampl, hlo, show (inc i).y = shift i from rfl, show (inc i).p = i.1 from rfl]
    ring
  rw [he]
  refine hasSum_sum_of_ne_finset_zero (fun q h => ?_)
  by_cases hp : q.p ∈ S ∧ q.k ≤ 2
  · obtain ⟨i,rfl⟩ := inc_exists q hp.2
    rw [show (inc i).y = shift i from rfl, tent_eq_zero (not_lt.mp (fun he => h (Finset.mem_image_of_mem _
      (patch_mem_of_small S (q := i) hp.1 he)))), mul_zero]
  · have hlo : (T.lo S).a q = 0 :=
      indicator_of_notMem (show q ∉ {q : PP | q.p ∈ S ∧ q.k ≤ 2} from hp) _
    simp [ampl, hlo]

lemma ampl_term (s : ℂ) (q : PP) :
    (T.ampl q : ℂ) * Complex.exp (-s*q.y) = term (diff T.coeff) (s+1/2) q := by
  rw [ampl, term, coeff_diff]
  push_cast
  rw [mul_assoc, ← Complex.exp_add, show -(q.y : ℂ)/2 + -s*q.y = -(s+1/2)*q.y by ring]

lemma ker_lap (hf : ∀ i : PPIdx, i.1 ∈ S → T.a (inc i) = f i) {s : ℂ} (hs : 1/2 < s.re) :
    xlap (kernel S f) s = (T.lo S).tone s * moment s := by
  let L := T.lo S
  have hy (q : PP) : width < q.y := by
    change width < q.k * logp q.p
    exact width_lt_half.trans_le ((half_le_logp _).trans
      (le_mul_of_one_le_left (logp_pos _).le (by exact_mod_cast q.k_pos)))
  have hs0 : 0 < s.re := by linarith
  let F (q : PP) (x : ℝ) := (L.ampl q : ℂ) * test (fun x => tent (x-q.y)) s x
  have he (x : ℝ) : test (kernel S f) s x = ∑' q, F q x := by
    unfold test
    rw [← (T.ker_sum S f hf x).tsum_eq, Complex.ofReal_tsum, ← tsum_mul_left]
    refine tsum_congr fun q => ?_
    simp only [F, L, test, Complex.ofReal_mul]
    ring

  have hi (q) : IntegrableOn (F q) (Ioi 0) := (tent_test_int hs0 _).const_mul _
  have hn : Summable fun q => ∫ x in Ioi 0, ‖F q x‖ := by
    refine ((L.tone_abs hs).sum.norm.mul_right (momentR s.re)).congr fun q => ?_
    simp_rw [F, norm_mul, integral_const_mul, tent_test_norm hs0 (hy q)]
    rw [← ampl_term, norm_mul, Complex.norm_exp, mul_assoc]
    simp
  unfold xlap
  simp_rw [he]
  refine (hasSum_integral_of_summable_integral_norm hi hn).unique
    (((L.tone_abs hs).hasSum.mul_right (moment s)).congr_fun (fun q => ?_))
  have hl := tent_lap hs0 (hy q)
  unfold xlap at hl
  unfold F
  rw [integral_const_mul, hl, ← mul_assoc, ampl_term]

end Table
end OAI.NumberTheory.RankCircuits.HW

end
end

-- OAI.NumberTheory.RankCircuits.Assembly.HSpan
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open Growth NSA
open scoped Topology

namespace HSpan

def Bdd {I : Type*} (F : I → ℝ) : Prop := ∃ c, ∀ i, |F i| ≤ c

lemma Bdd.neg {I : Type*} {F : I → ℝ} (h : Bdd F) : Bdd (-F) :=
  h.imp fun _ hc i => by simpa using hc i

def Space (I : Type*) : Submodule ℝ (I → ℝ)  := {
  carrier := {F | Bdd F}, add_mem' := by
    rintro _ _ ⟨c,hc⟩ ⟨d,hd⟩
    exact ⟨c+d, fun i => (abs_add_le ..).trans (add_le_add (hc i) (hd i))⟩
  zero_mem' := ⟨0, by simp⟩
  smul_mem' := by
    rintro a _ ⟨c,hc⟩
    exact ⟨|a| *c, fun i => by rw [Pi.smul_apply,smul_eq_mul,abs_mul]; gcongr; exact hc i⟩

}
variable {I : Obj} [Testable I] (μ : HMeasure I)

set_option maxHeartbeats 650000 in
def cone : PointedCone ℝ (Space I × ℝ)  := {
  carrier := {p | ∃ f : I → (fixed ℝ), Legal f ∧ (∀ i, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (std (p.1.val i)) (f i))) ∧
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (heval μ f) (std p.2))}, add_mem' := by
    rintro p q ⟨f,hf,lf,h⟩ ⟨g,hg,lg,e⟩
    refine ⟨fun i => f i + g i,legalR₂ (· + ·) hf hg,fun i => ?_,?_⟩
    · change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (std (p.1.val i + q.1.val i)) _)
      rw [std_add]
      exact AlmostLE.add (lf i) (lg i)
    · rw [heval_add μ hf hg, Prod.snd_add,std_add]
      exact AlmostLE.add h e
  zero_mem' :=
    ⟨fun _ => 0,legalK _,fun _ => AlmostLE.refl _,by rw [heval_zero]; exact AlmostLE.refl _⟩
  smul_mem' := by
    rintro ⟨a,ha⟩ p ⟨f,hf,lf,h⟩
    have pos : (0:Hy ℝ) ≤ std a := std_le.mpr ha
    have lift {x y : Hy ℝ} (k : OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 x y) : OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (std a*x) (std a*y) :=
      AlmostLE.mul_left_nonneg k pos (grow_std a)
    refine ⟨fun i => std a * f i,legalR₂ (· * ·) (legalK _) hf,fun i => ?_,?_⟩
    · change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (std (a * p.1.val i)) _)
      rw [std_mul]
      exact lift (lf i)
    · change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (heval μ _) (std (a * p.2)))
      rw [std_mul,heval_mul μ _ hf]
      exact lift h

}
open HMeasure

lemma cone_zero (hm : OAI.NumberTheory.RankCircuits.Growth.Grow 2 (mass μ) 1) (a) : (0,a) ∈ cone μ → 0 ≤ a := by
  rintro ⟨f,hf,h,e⟩
  change (∀ i, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (0:(fixed ℝ)) (f i))) at h
  change (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (heval μ f) (std a)) at e
  have q := heval_ale μ hm (legalK (0:Hy ℝ)) hf (fun i _ => h i)
  rw [heval_zero] at q
  exact (HasSt.zero.le (HasSt.of_std a)).mpr (AlmostLE.trans q e)

lemma cone_dense (hm : OAI.NumberTheory.RankCircuits.Growth.Grow 2 (mass μ) 1) (x : Space I) :
    ∃ t, (x,t) ∈ cone μ := by
  obtain ⟨c,hc⟩ := x.property
  refine ⟨sts (mass μ) * c,fun _ => std c,legalK _,
    fun i => AlmostLE.of_le (std_strictMono.monotone (le_of_abs_le (hc i))), ?_⟩
  rw [heval_const]
  exact AlmostEq.le ((has_sts hm).mul (HasSt.of_std c))

lemma separator (hm : OAI.NumberTheory.RankCircuits.Growth.Grow 2 (mass μ) 1) :
    ∃ g : (I → ℝ) →ₗ[ℝ] ℝ, ∀ (x : Space I) (t : ℝ), (x,t) ∈ cone μ → g x.val ≤ t := by
  let p := (LinearMap.snd ℝ (Space I) ℝ).toPMap (LinearMap.fst ..).ker
  have pos (z : p.domain) : z.val ∈ cone μ → 0 ≤ p z := by
    rcases z with ⟨⟨x,t⟩,h⟩
    change x = 0 at h
    subst x
    exact cone_zero μ hm t
  have d (z : Space I × ℝ) : ∃ w : p.domain, w.val + z ∈ cone μ := by
    rcases z with ⟨x,t⟩
    obtain ⟨a,h⟩ := cone_dense μ hm x
    exact ⟨⟨(0,a-t),rfl⟩, by simpa⟩
  obtain ⟨f,hf,nonneg⟩ := riesz_extension _ _ pos d
  obtain ⟨g,hg⟩ := (-(f.comp (LinearMap.inl ..))).exists_extend
  refine ⟨g,fun x t h => ?_⟩
  have z := nonneg (x,t) h
  rw [show (x,t)=(x,0)+(0,t) by simp,map_add] at z
  have : g x.val = - f (x,0) := DFunLike.congr_fun hg x
  rw [this, neg_le_iff_add_nonneg]
  simpa [show f (0,t) = t from hf ⟨_,rfl⟩,add_comm] using z

def Extends (M : Span I) : Prop :=
  ∀ (F : I → ℝ), Bdd F → ∀ (f : I → (fixed ℝ)), Legal f → (∀ i, (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (std (F i)) (f i))) →
    (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostLE 2 (std (M.eval F)) (heval μ f))

theorem exists_extends (hm : OAI.NumberTheory.RankCircuits.Growth.Grow 2 (mass μ) 1) : ∃ M, Extends μ M := by
  obtain ⟨g,hg⟩ := separator μ hm
  have pos F C (h : ∀ i, 0 ≤ F i ∧ F i ≤ C) : 0 ≤ g F := by
    have b : Bdd F := ⟨C,fun i => by rw [abs_of_nonneg (h i).1]; exact (h i).2⟩
    rw [← neg_nonpos, ← map_neg]
    refine hg ⟨-F,b.neg⟩ _ ⟨fun _ => 0,legalK _,
      fun i => AlmostLE.of_le (std_strictMono.monotone (neg_nonpos.mpr (h i).1)), ?_⟩
    rw [heval_zero]
    exact AlmostLE.refl _
  refine ⟨⟨g,pos⟩,fun F hF f hf h => tiny_of_le_real ?_⟩
  intro c hc
  change |max (std (g F) - heval μ f) 0| ≤ std c
  have hi : ¬ heval μ f ≤ std (g F-c) :=
    fun hx => (sub_lt_self _ hc).not_ge (hg ⟨F,hF⟩ _ ⟨f,hf,h,AlmostLE.of_le hx⟩)
  rw [std_sub] at hi
  have p : (0:Hy ℝ) < std c := std_lt.mpr hc
  rw [abs_of_nonneg (le_max_right ..)]
  exact max_le (by linarith [lt_of_not_ge hi]) p.le

variable {μ}

omit [Testable I] in
lemma bdd_of_st (F : I → ℝ) (f : I → (fixed ℝ)) (hf : Legal f) (h : ∀ i, HasSt (f i) (F i)) :
    Bdd F := by
  obtain ⟨c,hc,_,b⟩ := hf.exists_mod_bound (G:=⊥) (fun i => by
    rw [Scale.Mod,Scale.v_bot]
    exact (h i).bdd)
  rw [Scale.Mod,Scale.v_bot] at hc
  exact ⟨sts c,fun i => ((h i).abs.le (has_sts hc)).mpr (AlmostLE.of_le (b i))⟩

lemma Extends.eq {M : Span I} (hm : Extends μ M)
    (F : I → ℝ) (f : I → (fixed ℝ)) (hf : Legal f) (h : ∀ i, HasSt (f i) (F i)) :
    HasSt (heval μ f) (M.eval F) := by
  have b := bdd_of_st F f hf h
  have l := hm F b f hf (fun i => AlmostEq.le (AlmostEq.symm (h i)))
  have r := hm (-F) b.neg (fun i => 0 - f i) (legalR₂ (· - ·) (legalK _) hf)
    (fun i => by
      rw [Pi.neg_apply,std_neg,zero_sub]
      exact AlmostEq.le (AlmostEq.neg (AlmostEq.symm (h i))))
  rw [map_neg,std_neg,heval_sub _ (legalK _) hf,heval_zero,zero_sub] at r
  apply AlmostLE.antisymm _ l
  change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (max (heval μ f - std (M.eval F)) 0) 1
  rw [show heval μ f - std (M.eval F) = -std (M.eval F) - -heval μ f by ring]
  exact r

end HSpan
end OAI.NumberTheory.RankCircuits.Assembly
end
end

-- OAI.NumberTheory.RankCircuits.Torque.Prism.Band
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Matrix Pas

namespace Rail

variable {S : Type*} [Fintype S] [DecidableEq S] {m : ℕ} (R : Rail S m)

def conjugate {A : Type*} [Ring A] (k : ℕ) (f : S → A) : Matrix S S A :=
  icast A (R.decode k) * diagonal f * icast A R.encode

section

variable {A : Type*} [Ring A]

lemma conjugate_eq (k : ℕ) (f : S → A) :
    R.conjugate k f =
      R.strip.vary (fun s =>
        icast A (decCell m k (R.gap s)) *
        diagonal (fun i => f (R.strip.put s i)) *
        icast A (binCell m (R.gap s))) := by
  unfold conjugate icast encode decode
  rw [R.strip.vary_mul, R.strip.vary_mul, R.strip.vary_diagonal,
    R.strip.vary_map, R.strip.vary_map]
  · simp
  · simp
  · simp
  · intro s i
    simp
  · intro s i
    simp

lemma conjugate_fiber (k : ℕ) (f : S → A) {s t} (h : R.strip.Fiber s t) :
    R.conjugate k f s t =
      (icast A (decoder m k (R.gap s)) *
       diagonal (fun i => f (R.strip.put s i)) *
       icast A (binM (2*m) (twinZ (m := m) (R.gap s)))) (R.index s) (R.index t) := by
  rw [conjugate_eq, R.strip.vary_of_fiber _ h]
  rfl

lemma conjugate_mahler {k} (hk : R.Fits k) {f : S → A} {s t} {g : ℤ → A} {d}
    (hg : IsMahler d g)
    (h : ∀ i, f (R.strip.put s i) = g (R.node (R.strip.put s i)))
    (wide : (R.index t).val + d ≤ (R.index s).val) :
    R.conjugate k f s t = 0 := by
  by_cases p : R.strip.Fiber s t
  · simp_rw [conjugate_fiber _ _ _ p, h, node_put]
    exact conjugate_band (decoder_spec (hk s)).2 hg _ _ wide
  · rw [conjugate_eq, R.strip.vary_of_not _ p]

end

lemma conjugate_ideal {A : Type*} [CommRing A] {k} (hk : R.Fits k)
    {power} (hp : R.Affine power) (I : Ideal A) (u : Aˣ) (hu : (u-1 : A) ∈ I)
    (s t : S) :
    R.conjugate k (fun v => (↑(u ^ power v) : A)) s t ∈
      I ^ ((R.index s).val - (R.index t).val) := by
  by_cases p : R.strip.Fiber s t
  · obtain ⟨a,b,h⟩ := hp s
    simp_rw [conjugate_fiber _ _ _ p, h, node_put]
    exact conjugate_unit_mem (decoder_spec (hk s)).2 I u hu a b _ _
  · rw [conjugate_eq, R.strip.vary_of_not _ p]
    exact Ideal.zero_mem _

lemma conjugate_periodic {A : Type*} [Ring A] {k} (hk : R.Fits k)
    {power} (hp : R.Affine power) {p e : ℕ} (pp : p.Prime) (kill : (p : A)^e = 0)
    {f : S → A} {s t}
    {g : ℤ → A} (per : ∀ z, g (z+p) = g z)
    (h : ∀ i, f (R.strip.put s i) = g (power (R.strip.put s i)))
    (wide : (R.index t).val + p*e ≤ (R.index s).val) :
    R.conjugate k f s t = 0 := by
  obtain ⟨a,b,ha⟩ := hp s
  have mah : IsMahler (p*e) g := isMahler_periodic pp per (by
    funext z
    simp [nsmul_eq_mul, kill])
  exact R.conjugate_mahler hk (mah.affine a b) (fun i => by rw [h, ha]) wide

end Rail
end OAI.NumberTheory.RankCircuits.Prism
end
end

-- OAI.NumberTheory.RankCircuits.Torque.Prism.Spoke
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Window Pas

def spoke {m : ℕ} (r : ℕ) (θ : ℝ) (i : Fin (2*m)) :=
  clip 1 ((1 - center m r i) / θ)

lemma spoke_abs {m : ℕ} (r θ) (i : Fin (2*m)) : |spoke r θ i| ≤ 1 :=
  (clip_le_left ..).trans (abs_one ..).le

lemma spoke_mono {m : ℕ} (r) {θ} (h : 0 ≤ θ) : Antitone (spoke (m := m) r θ) := by
  intro i j l
  unfold spoke
  rw [clip_eq_min_max zero_le_one, clip_eq_min_max zero_le_one]
  exact min_le_min le_rfl <| max_le_max le_rfl <|
    div_le_div_of_nonneg_right (sub_le_sub le_rfl (Teeth.center_mono _ _ l)) h

namespace Teeth

variable {m r : ℕ}

lemma spoke_one (h : Teeth m r) (i : Fin (2*m)) :
    spoke r 1 i = 1 - center m r i := by
  have p := h.center_le i.isLt
  norm_num at p
  rw [spoke, div_one]
  apply clip_of_abs_le
  rw [abs_le]; constructor <;> linarith [center_nonneg m r i]

lemma spoke_fst (h : Teeth m r) (i : Fin m) :
    2 * spoke r 1 (fstRow i) = 1 - jitter r i := by
  rw [h.spoke_one, val_fstRow, jitter]; ring

lemma spoke_snd (h : Teeth m r) (i : Fin m) :
    2 * spoke r 1 (sndRow i) = -1 - jitter r i := by
  rw [h.spoke_one, val_sndRow, h.center_add, jitter]; ring

lemma spoke_rev (h : Teeth m r) (θ) (i : Fin (2*m)) :
    spoke r θ i.rev = -spoke r θ i := by
  unfold spoke
  rw [← clip_neg, ← neg_div]
  have f := h.center_flip (i := i.rev) (j := i) (k := 2) (by rw [Fin.val_rev]; omega)
  rw [Nat.cast_ofNat] at f
  rw [show 1 - center m r i.rev = -(1-center m r i) from by linarith]

lemma spoke_sum (h : Teeth m r) (θ) : ∑ i : Fin (2*m), spoke r θ i = 0 := by
  have e := Equiv.sum_comp (Fin.revPerm (n := 2*m)) (spoke r θ)
  change ∑ i : Fin (2*m), spoke r θ i.rev = _ at e
  simp only [h.spoke_rev, Finset.sum_neg_distrib] at e
  linarith

lemma spoke_sub (h : Teeth m r) {θ} (p : 0 < θ) {i j : Fin (2*m)} {d : ℕ} (l : j.val ≤ i.val + d) :
    spoke r θ i - spoke r θ j ≤ (d / (m:ℝ) + 1 / (r:ℝ)) / θ := by
  by_cases ji : j ≤ i
  · exact (sub_nonpos.mpr (spoke_mono _ p.le ji)).trans (by positivity)
  unfold spoke
  apply ((le_abs_self _).trans (clip_sub_le ..)).trans
  rw [← sub_div, sub_sub_sub_cancel_left, abs_div, abs_of_pos p,
    abs_of_nonneg (sub_nonneg.mpr (center_mono m r (lt_of_not_ge ji).le))]
  apply div_le_div_of_nonneg_right _ p.le
  have : ((j:ℕ):ℝ)/m ≤ i.val/m + d/(m:ℝ) := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast l) (by positivity)
  linear_combination this + (abs_le.mp (h.center_error i)).1 + (abs_le.mp (h.center_error j)).2

lemma spoke_away (h : Teeth m r) {θ} (p : 0 < θ) (i : Fin (2*m))
    (l : |((i:ℕ):ℝ)-m| ≥ (m:ℝ)*(θ + 1 / (r:ℝ))) :
    spoke r θ i = if i.val < m then 1 else -1 := by
  classical
  rw [spoke, clip_eq_min_max zero_le_one]
  have m0 : 0 < (m:ℝ) := by exact_mod_cast h.1
  have z : θ + 1 / r ≤ |((i:ℕ):ℝ)/m - 1| := by
    rw [div_sub_one m0.ne', abs_div, abs_of_pos m0, le_div_iff₀' m0]
    exact l
  have u := abs_le.mp (h.center_error i)
  have w : 0 ≤ 1 / (r:ℝ) := by positivity
  rw [div_right_comm] at u
  split
  next l =>
    rw [abs_of_nonpos (sub_nonpos.mpr ((div_le_one m0).mpr (by exact_mod_cast l.le)))] at z
    apply min_eq_left
    suffices 1 ≤ (1-center m r i)/θ by exact this.trans (le_max_right ..)
    rw [le_div_iff₀ p]; linarith
  next l =>
    rw [abs_of_nonneg (sub_nonneg.mpr ((one_le_div m0).mpr
      (by exact_mod_cast (le_of_not_gt l))))] at z
    have : (1-center m r i)/θ ≤ -1 := by rw [div_le_iff₀ p]; linarith
    rw [max_eq_left this, min_eq_right (by norm_num : (-1:ℝ) ≤ 1)]

lemma spoke_gap (h : Teeth m r) {θ} (p : 0 < θ) :
    (∑ i : Fin (2*m), (spoke r θ i - if i.val < m then 1 else -1)^2) ≤
      16*m*(θ + 1 / (r:ℝ)) := by
  let d := (m:ℝ)*(θ+1/r)
  have d1 : 1 ≤ d := by
    unfold d
    have rr : 0 < (r:ℝ) := by exact_mod_cast h.pos
    rw [mul_add, ← mul_div_assoc, mul_one]
    exact le_add_of_nonneg_of_le (by positivity)
      ((one_le_div rr).mpr (by exact_mod_cast Nat.le_of_dvd h.1 h.2))
  let s : Finset (Fin (2*m)) := Finset.univ.filter fun i => |((i:ℕ):ℝ)-m| < d
  have card : (s.card : ℝ) ≤ 4*d := by
    let a := ⌈d⌉₊
    have da : d ≤ a := Nat.le_ceil _
    have sub : s.image Fin.val ⊆ Finset.Ico (m-a) (m+a) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨lo,up⟩ := abs_lt.mp ((Finset.mem_filter.mp hj).2.trans_le da)
      rw [Finset.mem_Ico, Nat.sub_le_iff_le_add]
      constructor
      · exact_mod_cast show (m:ℝ) ≤ j.val + (a:ℝ) from by linarith
      · exact_mod_cast show (j.val:ℝ) < m + (a:ℝ) from by linarith
    have c := Finset.card_le_card sub
    rw [Finset.card_image_of_injective _ Fin.val_injective, Nat.card_Ico] at c
    have w : (s.card:ℝ) ≤ 2*(a:ℝ) := by exact_mod_cast show s.card ≤ 2*a by omega
    have ad : (a:ℝ) < d+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  calc
    _ ≤ ∑ i : Fin (2*m), if |((i:ℕ):ℝ)-m| < d then 4 else (0:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      split_ifs with x y y
      · have z := abs_le.mp (spoke_abs r θ i)
        nlinarith
      · rw [h.spoke_away p i (le_of_not_gt y), ite_eq_left x]; norm_num
      · have z := abs_le.mp (spoke_abs r θ i)
        nlinarith
      · rw [h.spoke_away p i (le_of_not_gt y), ite_eq_right x]; norm_num
    _ = s.card * 4 := by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by unfold d at card; linear_combination 4*card

end Teeth

namespace Rail

variable {S : Type*} {m : ℕ} (R : Rail S m) {r : S → Route}

def routed (hr : R.strip.Free r) : Port S (Fin (2*m)) where
  get := R.pos r
  put s i := R.strip.put s ((r s).pos.symm i)
  get_put s i := by rw [R.pos_put hr, Equiv.apply_symm_apply]
  put_get s := by rw [pos, Equiv.symm_apply_apply, Port.put_get]
  put_put s i j := by rw [hr, Port.put_put]

lemma pos_chunk (s : S) : (R.pos r s).val < m ↔ R.bit.get s = (r s).first := by
  rw [pos, R.get_eq, Route.pos_apply]
  split
  · rename_i e; simp [e]
  · rename_i e; simp [e]

end Rail

end OAI.NumberTheory.RankCircuits.Prism

end
end

-- OAI.NumberTheory.RankCircuits.Torque.Prism.Warp
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Prism

open Matrix Pas

variable {S : Type*}

def cross (b : Port S Bool) (i j : Bool) : Matrix S S ℤ :=
  b.infM (single i j 1)

section

variable (b : Port S Bool)

lemma cross_ne {i j s t} (h : cross b i j s t ≠ 0) :
    b.Fiber s t ∧ b.get s = i ∧ b.get t = j ∧ cross b i j s t = 1 := by
  unfold cross Port.infM at *
  have f := b.fiber_of_vary_ne _ h
  rw [b.vary_of_fiber _ f, single_apply] at *
  split at h
  · rename_i p
    exact ⟨f, p.1.symm, p.2.symm, ite_eq_left p⟩
  · contradiction

lemma cross_diag [DecidableEq S] (i) :
    cross b i i = diagonal (fun s => if b.get s = i then 1 else 0) := by
  unfold cross Port.infM
  rw [show single i i (1:ℤ) = diagonal (fun j => if j=i then 1 else 0) from ?_]
  · exact b.vary_diagonal _
  · ext u v
    cases i <;> cases u <;> cases v <;> rfl

lemma cross_sum [DecidableEq S] :
    cross b false false + cross b true true = 1 := by
  unfold cross Port.infM
  rw [← b.vary_add, show single false false (1:ℤ) + single true true 1 = 1 from ?_, b.vary_one]
  ext u v
  cases u <;> cases v <;> rfl

variable [Fintype S]

lemma cross_mul (i j k l) :
    cross b i j * cross b k l = if j=k then cross b i l else 0 := by
  rw [cross, cross, ← b.infM_mul]
  split
  · subst k
    rw [single_mul_single_same, one_mul]
    rfl
  · rename_i ne
    rw [single_mul_single_of_ne _ _ _ _ ne]
    exact b.vary_zero

lemma cross_mulVec (i j) (v : S → ℤ) (s : S) :
    (cross b i j *ᵥ v) s = if b.get s = i then v (b.put s j) else 0 := by
  rw [cross, Port.infM, b.vary_mulVec]
  simp only [single_apply]
  rw [Finset.sum_eq_single j]
  · simp [eq_comm (a := i)]
  · intro a _ ne
    rw [ite_eq_right (fun p => ne p.2.symm), zero_mul]
  · simp

lemma cross_mul_apply (i j) (M : Matrix S S ℤ) (s t) :
    (cross b i j * M) s t = if b.get s = i then M (b.put s j) t else 0 :=
  cross_mulVec b i j (M · t) s

end

namespace Rail

variable {m : ℕ} (R : Rail S m)

def warp : Matrix S S ℤ :=
  R.page.vary (fun s => shiftM m (R.gap s))

variable [Fintype S]

lemma warp_cross (i j) : R.warp * cross R.bit i j = cross R.bit i j * R.warp :=
  R.orth.symm.vary_comm (by intro s b; simp) (Port.free_const _)

lemma warp_encode (s t) (ht : R.bit.get t = false) :
    (R.warp * R.encode) (R.bit.put s false) t = R.encode (R.bit.put s true) t := by
  change (R.warp *ᵥ (R.encode · t)) (R.bit.put s false) = _
  rw [warp, R.page.vary_mulVec, put_bit, put_bit]
  simp only [put_page, bit_put, Port.put_put, shiftM_apply, page_put, gap_put]
  by_cases f : R.strip.Fiber s t
  · have ef a := R.encode_eq ((R.strip.fiber_put s a).symm.trans f)
    simp_rw [ef, node_put, twinZ_false, twinZ_true]
    have h : (R.index t).val < m := by
      rw [index, get_eq, ht, ← fstRow, val_fstRow]
      exact (R.page.get t).isLt
    exact ((isMahler_choose (R.index t)).mono h).interp_int _
  · have ef a : R.encode (R.strip.put s a) t = 0 := by
      by_contra nz
      exact f ((R.strip.fiber_put ..).trans (R.encode_fiber nz))
    simp [ef]

lemma warp_identity (i) :
    R.warp * cross R.bit i false * R.encode * cross R.bit false false =
      cross R.bit i true * R.encode * cross R.bit false false := by
  classical
  rw [warp_cross, Matrix.mul_assoc (cross R.bit i false), cross_diag]
  ext s t
  rw [mul_diagonal, mul_diagonal, cross_mul_apply, cross_mul_apply]
  by_cases h : R.bit.get t = false
  · rw [warp_encode R _ _ h]
  · simp [h]

end Rail
end OAI.NumberTheory.RankCircuits.Prism

end
end

-- OAI.NumberTheory.RankCircuits.Torque.Sticky.Path
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sticky

open Bin Window Filter
open scoped Topology

structure Round where

  k : ℝ

  c : ℝ

  η : ℝ

  N : ℝ
  k_nn : 0 ≤ k
  c_pos : 0 < c
  many : k+1 ≤ N
  jitter : |η| ≤ 1

namespace Round

variable (q : Round)

lemma many' : 1 ≤ q.N := (le_add_of_nonneg_left q.k_nn).trans q.many
lemma N_pos : 0 < q.N := zero_lt_one.trans_le q.many'

def ramp (t : ℝ) := 2 * (q.k*q.c + t) / q.N

lemma ramp_nn {t} (ht : 0 ≤ t) : 0 ≤ q.ramp t := by
  have := q.k_nn; have := q.c_pos; have := q.N_pos
  unfold ramp
  positivity

lemma ramp_le {t} (ht : t ≤ q.c) : q.ramp t ≤ 2*q.c := by
  unfold ramp
  rw [div_le_iff₀ q.N_pos]
  have := q.c_pos
  linear_combination 2*ht + 2*q.c*q.many

lemma ramp_add (t h) : q.ramp (t+h) = q.ramp t + 2*h / q.N := by unfold ramp; ring

lemma ramp_sub (t u) : |q.ramp t - q.ramp u| ≤ 2*|t-u| := by
  conv_lhs => rw [show t = u+(t-u) by ring, ramp_add, add_sub_cancel_left]
  rw [abs_div, abs_of_pos q.N_pos, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_self (by positivity) q.many'

def θ (t : ℝ) : Bin → ℝ
  | main => t
  | store => q.k*q.c + t

lemma θ_ge (t i) : t ≤ q.θ t i := by
  cases i
  · exact le_rfl
  · exact le_add_of_nonneg_left (mul_nonneg q.k_nn q.c_pos.le)

def slice (t v : ℝ) : Card :=
  ⟨(fun
    | main => (q.k+3)*v - clip t v
    | store => q.k * clip q.c v + clip t v),
   fun i => soft (q.θ t i) (q.η*v)⟩

def path (t : ℝ) : Label := fun i v z => (q.slice t v).b i + (q.slice t v).m i*z

lemma path_main (t v z) : q.path t main v z =
    (q.k+3)*v - clip t v + soft t (q.η*v)*z := rfl

lemma path_store (t v z) : q.path t store v z =
    q.k*clip q.c v + clip t v + soft (q.k*q.c+t) (q.η*v)*z := rfl

lemma jitter_bound (v : ℝ) : |q.η*v| ≤ |v| := by
  rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg v) q.jitter

private lemma diff_bound (A B : Card) (i) {z : ℝ} (hz : |z| ≤ 1) :
    |(A.b i + A.m i*z) - (B.b i + B.m i*z)| ≤ |A.b i - B.b i| + |A.m i - B.m i| := by
  rw [add_sub_add_comm, ← sub_mul]
  apply (abs_add_le ..).trans
  apply add_le_add le_rfl
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) hz

lemma tick_bound (t u i v) {z} (hz : |z| ≤ 1) :
    |q.path t i v z - q.path u i v z| ≤ 2*|t-u| := by
  apply (diff_bound _ _ _ hz).trans
  rw [two_mul]
  apply add_le_add
  · cases i
    · dsimp [slice]
      rw [sub_sub_sub_cancel_left, abs_sub_comm]
      exact clip_sub_left_le ..
    · dsimp [slice]
      rw [add_sub_add_left_eq_sub]
      exact clip_sub_left_le ..
  · apply (soft_sub_left ..).trans
    have h : q.θ t i - q.θ u i = t-u := by cases i <;> simp [θ]
    rw [h]

def lip := q.k+6

lemma lip_pos : 0 < q.lip := add_pos_of_nonneg_of_pos q.k_nn (by norm_num)

lemma lip_bound (t i v w) {z} (hz : |z| ≤ 1) :
    |q.path t i v z - q.path t i w z| ≤ q.lip*|v-w| := by
  apply (diff_bound _ _ _ hz).trans
  have := q.k_nn
  rw [show q.lip = q.k+3+1+2 by unfold lip; ring, add_mul]
  apply add_le_add
  · rw [add_mul, one_mul]
    cases i
    · dsimp [slice]
      rw [sub_sub_sub_comm, ← mul_sub]
      apply (abs_sub ..).trans
      rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ q.k+3)]
      exact add_le_add le_rfl (clip_sub_le ..)
    · dsimp [slice]
      rw [add_sub_add_comm, ← mul_sub]
      apply (abs_add_le ..).trans
      rw [abs_mul, abs_of_nonneg q.k_nn]
      apply add_le_add _ (clip_sub_le ..)
      exact mul_le_mul (by linarith) (clip_sub_le ..) (abs_nonneg _) (by positivity)
  · apply (soft_sub ..).trans
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (q.jitter_bound _) (by norm_num)

def strand (k r t v : ℝ) := (q.slice t v).lift (r-k*v)

def line (k r t v : ℝ) := (q.strand k r t v).stripe k

lemma line_eq (k r t v i w z) :
    q.line k r t v i w z = q.path t i v z + r + k*(w-v) := by
  simp only [line, strand, Card.lift, Card.stripe, path]; ring

def direction {s} (hs : IsSign s) (t v : ℝ) : Dir :=
  ⟨aim s t v, fun i => aim s (q.θ t i) (q.η*v), aim_sign hs .., fun _ => aim_sign hs ..⟩

lemma strand_tilt (k r t v s h) :
    ((q.strand k r t v).pulse s t h).b main - ((q.strand k r t v).pulse s t h).b store =
      v + 2*soft t v + q.k*soft q.c v + s*(t+2*h) := by
  dsimp [strand, Card.lift, Card.pulse, slice, bump, soft]
  ring

lemma tilt_gap {s} (hs : IsSign s) {t} (ht : 0 ≤ t) (lt : t ≤ q.c) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 2*(|soft t v| + h) ≤
      aim s t v * (v + 2*soft t v + q.k*soft q.c v + s*(t+2*h)) := by
  rcases le_or_gt |v| t with u|u
  · filter_upwards with h
    rw [soft_eq u, soft_eq (u.trans lt), aim_eq s u, abs_zero]
    rcases hs with rfl|rfl <;> linarith [abs_le.mp u]
  apply eventually_walk
  · fun_prop
  · fun_prop
  have z : -1 ≤ aim s t v * s := by
    apply (abs_le.mp _).1
    rw [abs_mul, (aim_sign hs ..).abs, hs.abs, one_mul]
  linear_combination u - aim_v ht u s - 2*aim_soft ht le_rfl s v -
    q.k*aim_soft ht lt s v + t*z + (mul_nonneg q.k_nn (abs_nonneg (soft q.c v)))

lemma strand_sorted {s} (hs : IsSign s) {t} (ht : 0 ≤ t) (lt : t ≤ q.c) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k r, ((q.strand k r t v).pulse s t h).Sorted (q.direction hs t v) h := by
  have sl (i) := aim_slope (ht.trans (q.θ_ge t i)) (q.η*v) hs
  filter_upwards [self_mem_nhdsWithin, sl main, sl store, q.tilt_gap hs ht lt v]
    with h (hp : 0 < h) p r f k b
  constructor
  · rw [q.strand_tilt]
    have bound i : |soft (q.θ t i) (q.η*v) + s*h| ≤ |soft t v| + h := by
      apply (abs_add_le ..).trans
      rw [abs_mul, hs.abs, one_mul, abs_of_pos hp]
      exact add_le_add (abs_soft_mono ht (q.θ_ge ..) (q.jitter_bound v)) le_rfl
    rw [two_mul] at f
    exact (add_le_add (bound main) (bound store)).trans f
  · rintro (_|_)
    · exact p
    · exact r

def leg (k r t v h : ℝ) {s} (hs : IsSign s) :=
  (q.strand k r t v).kick s t h (q.direction hs t v)

lemma leg_slope {t} (ht : 0 ≤ t) (v i) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k r,
      ((q.leg k r t v h (Or.inl rfl)).m i + (q.leg k r t v h (Or.inr rfl)).m i)/2 =
        (q.strand k r (t+h) v).m i := by
  filter_upwards [aim_tick (ht.trans (q.θ_ge t i)) (q.η*v)] with h e k r
  simp only [leg, Card.m_kick, direction, strand, slice, Card.lift]
  rw [show q.θ (t+h) i = q.θ t i + h by cases i <;> simp [θ, add_assoc], e]
  ring

lemma leg_b {t} (ht : 0 ≤ t) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k r i,
      ((q.leg k r t v h (Or.inl rfl)).b i + (q.leg k r t v h (Or.inr rfl)).b i)/2 =
        (q.strand k r (t+h) v).b i := by
  filter_upwards [aim_tick ht v] with h e k r i
  unfold soft at e
  cases i <;> simp only [leg, Card.b_kick, Dir.b, direction, strand, slice, Card.lift]
  · linear_combination -e
  · linear_combination e

lemma tick {t} (ht : 0 ≤ t) (v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ k r,
      halfSum ((q.leg k r t v h (Or.inl rfl)).stripe k)
        ((q.leg k r t v h (Or.inr rfl)).stripe k) =
      q.line k r (t+h) v := by
  filter_upwards [q.leg_slope ht v main, q.leg_slope ht v store, q.leg_b ht v] with h p u b k r
  funext i w z
  simp only [halfSum, Card.stripe, line]
  rw [← b]
  cases i
  · rw [← p]; ring
  · rw [← u]; ring

end Round
end OAI.NumberTheory.RankCircuits.Sticky
end
end

-- OAI.NumberTheory.RankCircuits.Torque.Velocity.Branch
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Velo

structure Frame (P : Type*) [Lattice P] [Zero P] [Kit P] where
  V : Type
  [add : AddCommGroup V]
  [mul : Module ℝ V]
  f : V → P
  flat : Flat f

instance {P : Type*} [Lattice P] [Zero P] [Kit P] (a : Frame P) : AddCommGroup a.V := a.add
instance {P : Type*} [Lattice P] [Zero P] [Kit P] (a : Frame P) : Module ℝ a.V := a.mul

variable {P : Type*} [Lattice P] [Zero P] [Kit P]

namespace Frame

def ray (R : Frame P) (v : R.V) : ℝ → P := fun t => R.f (t • v)

@[simp] lemma ray_one (R : Frame P) (v : R.V) : R.ray v 1 = R.f v := by simp [ray]

def rays (R : Frame P) : Set (ℝ → P) := Set.range R.ray

def Good (R : Frame P) (x : ℝ → P) : Prop :=
  ∀ S : Frame P, R.rays ⊆ S.rays → ∃ T : Frame P, S.rays ⊆ T.rays ∧ x ∈ T.rays

lemma good (R : Frame P) (v : R.V) : R.Good (R.ray v) :=
  fun S h => ⟨S, Set.Subset.rfl, h ⟨v,rfl⟩⟩

namespace Good

variable {R : Frame P} {x y z : ℝ → P}

lemma one (hx : R.Good x) : ∃ S : Frame P, x ∈ S.rays := by
  obtain ⟨S,-,e⟩ := hx R Set.Subset.rfl
  exact ⟨S,e⟩

lemma both (hx : R.Good x) (hy : R.Good y) (S : Frame P) (h : R.rays ⊆ S.rays) :
    ∃ T : Frame P, S.rays ⊆ T.rays ∧ x ∈ T.rays ∧ y ∈ T.rays := by
  obtain ⟨U,g,e⟩ := hx S h
  obtain ⟨T,k,j⟩ := hy U (h.trans g)
  exact ⟨T,g.trans k,k e,j⟩

lemma pair_scale (hx : R.Good x) (hy : R.Good y) (s : ℝ) :
    pair (x s) (y 1) = s*pair (x 1) (y 1) := by
  obtain ⟨T,-,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx.both hy R Set.Subset.rfl
  rw [ray_one, ray_one]
  exact T.flat.pair_smul ..

lemma pair_seg (hx : R.Good x) (hy : R.Good y) (hz : R.Good z)
    {s} (hs : UnitSeg s) :
    pair (seg (x 1) (y 1) s) (z 1) = (1-s)*pair (x 1) (z 1)+s*pair (y 1) (z 1) := by
  obtain ⟨S,g,e⟩ := hz R Set.Subset.rfl
  obtain ⟨T,h,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx.both hy S g
  obtain ⟨u,rfl⟩ := h e
  simp only [ray_one]
  rw [T.flat.seg_eq v w hs, T.flat.pair_chord]

lemma flip (hx : R.Good x) : seg (x 1) (x (-1)) (1/2) = 0 := by
  obtain ⟨T,v,rfl⟩ := hx.one
  unfold ray
  rw [T.flat.seg_eq _ _ half]
  convert T.flat.base using 2
  module

lemma scale (hx : R.Good x) (s : ℝ) : R.Good (fun t => x (t*s)) := by
  intro S h
  obtain ⟨T,k,v,rfl⟩ := hx S h
  refine ⟨T,k,s • v,?_⟩
  ext t
  exact congrArg T.f (smul_smul ..)

lemma segment (hx : R.Good x) (hy : R.Good y) {s} (hs : UnitSeg s) :
    R.Good (fun t => seg (x t) (y t) s) := by
  intro S h
  obtain ⟨T,k,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx.both hy S h
  refine ⟨T,k,(1-s) • v + s • w,?_⟩
  ext t
  unfold ray
  rw [T.flat.seg_eq _ _ hs]
  exact congrArg T.f (by module)

lemma join (hx : R.Good x) (hy : R.Good y) :
    R.Good (fun t => fold t (x t) (y t)) := by
  intro S h
  obtain ⟨T,k,⟨v,rfl⟩,⟨w,rfl⟩⟩ := hx.both hy S h
  let m := (1/2:ℝ) • (v-w)
  refine ⟨⟨_,band T.f m,T.flat.band_flat _⟩,k.trans ?_,((1/2:ℝ) • (v+w),1),
    funext fun t => band_join T.f v w t⟩
  rintro f ⟨u,rfl⟩
  refine ⟨(u,0), ?_⟩
  ext t
  change band T.f m (t • (u,(0:ℝ))) = _
  rw [Prod.smul_mk, smul_zero, band_zero]; rfl

end Good

variable {R : Frame P} {x y z : P}

def Core (R : Frame P) (x : P) : Prop := ∃ a, R.Good a ∧ a 1 = x

lemma core (R : Frame P) (v : R.V) : R.Core (R.f v) :=
  ⟨_,R.good v,ray_one ..⟩

lemma Core.shifted (hx : R.Core x) (s : ℝ) : R.Core (shift x s) := by
  obtain ⟨a,h,rfl⟩ := hx
  refine ⟨fun t => shift (a t) (t • s), ?_, by simp⟩
  intro S g
  obtain ⟨T,k,v,rfl⟩ := h S g
  refine ⟨⟨_,_,T.flat.unit⟩, k.trans ?_, (v,s), rfl⟩
  rintro f ⟨u,rfl⟩
  exact ⟨(u,0), funext fun t => show shift (T.ray u t) (t • (0:ℝ)) = _ by simp⟩

lemma Core.zero : R.Core 0 := R.flat.base ▸ R.core 0

lemma Core.segment (hx : R.Core x) (hy : R.Core y) {s} (hs : UnitSeg s) :
    R.Core (seg x y s) := by
  obtain ⟨a,h,rfl⟩ := hx; obtain ⟨b,g,rfl⟩ := hy
  exact ⟨_,h.segment g hs,rfl⟩

lemma Core.pair_seg (hx : R.Core x) (hy : R.Core y) (hz : R.Core z) {s} (hs : UnitSeg s) :
    pair (seg x y s) z = (1-s)*pair x z + s*pair y z := by
  obtain ⟨a,h,rfl⟩ := hx; obtain ⟨b,g,rfl⟩ := hy
  obtain ⟨c,k,rfl⟩ := hz
  exact h.pair_seg g k hs

lemma Core.scale (hx : R.Core x) (s : ℝ) :
    ∃ y, R.Core y ∧ ∀ z, R.Core z → pair y z = s*pair x z := by
  obtain ⟨a,h,rfl⟩ := hx
  refine ⟨a s, ⟨_,h.scale s,by simp⟩, ?_⟩
  rintro _ ⟨b,g,rfl⟩
  exact h.pair_scale g s

lemma Core.sup (hx : R.Core x) (hy : R.Core y) : R.Core (x ⊔ y) := by
  obtain ⟨a,h,rfl⟩ := hx; obtain ⟨b,g,rfl⟩ := hy
  exact ⟨_,h.join g,by simp [fold]⟩

lemma Core.inf (hx : R.Core x) (hy : R.Core y) : R.Core (x ⊓ y) := by
  obtain ⟨a,h,rfl⟩ := hx; obtain ⟨b,g,rfl⟩ := hy
  exact ⟨_,((h.scale (-1)).join (g.scale (-1))).scale (-1),by simp [fold]⟩

lemma Core.pair_sort (hx : R.Core x) (hy : R.Core y) (hz : R.Core z) :
    pair (x ⊓ y) z + pair (x ⊔ y) z = pair x z + pair y z := by
  have e := fold_seg x y half
  rw [show (1-1/2:ℝ) = 1/2 by norm_num, fold_self] at e
  have h := hx.pair_seg hy hz half
  rw [e, (hx.inf hy).pair_seg (hx.sup hy) hz half] at h
  linear_combination 2*h

def Dense (R : Frame P) (p : P → Prop) : Prop :=
  ∀ x, R.Core x → 0 < x → ∃ y, R.Core y ∧ 0 < y ∧ y ≤ x ∧
    ∀ z, R.Core z → 0 < z → z ≤ y → p z

lemma dense_of {p : P → Prop} (h : ∀ x, R.Core x → 0 < x → p x) :
    R.Dense p :=
  fun x hx px => ⟨x,hx,px,le_rfl, fun _ hz pz _ => h _ hz pz⟩

lemma Dense.and {p q} (h : R.Dense p) (g : R.Dense q) : R.Dense (fun x => p x ∧ q x) := by
  intro x hx px
  obtain ⟨y,hy,py,l,a⟩ := h x hx px
  obtain ⟨z,hz,pz,m,b⟩ := g y hy py
  exact ⟨z,hz,pz,m.trans l, fun _ hw pw n => ⟨a _ hw pw (n.trans m), b _ hw pw n⟩⟩

lemma Dense.imp {p q} (h : R.Dense p)
    (g : ∀ x, R.Core x → 0 < x → p x → q x) : R.Dense q := by
  intro x hx px
  obtain ⟨y,hy,py,l,a⟩ := h x hx px
  exact ⟨y,hy,py,l,fun _ hz pz n => g _ hz pz (a _ hz pz n)⟩

lemma Core.positive_diff (hx : R.Core x) (hy : R.Core y) (h : y ≤ x) :
    ∃ w, R.Core w ∧ 0 ≤ w ∧
      ∀ z, R.Core z → 2*pair w z = pair x z - pair y z := by
  obtain ⟨a,g,rfl⟩ := hy
  have n : R.Core (a (-1)) := ⟨_,g.scale (-1),by simp⟩
  refine ⟨_,hx.segment n half, (g.flip ▸ seg_mono half h le_rfl : _),
    fun z hz => ?_⟩
  rw [hx.pair_seg n hz half]
  obtain ⟨b,k,rfl⟩ := hz
  rw [g.pair_scale k]
  ring

lemma Core.dense_sup (hx : R.Core x) (hy : R.Core y) :
    R.Dense (fun z => pair (x ⊔ y) z = max (pair x z) (pair y z)) := by
  obtain ⟨w,hw,pw,d⟩ := (hx.sup hy).positive_diff hy le_sup_right
  have e : pair (x ⊔ y) w - pair x w = 0 := by
    rw [pair_sym _ w, pair_sym x]
    have k := d x hx
    have m := d _ (hx.sup hy)
    rw [pair_sym (x ⊔ y) x, pair_sym y x] at k
    rw [pair_sym y] at m
    linear_combination (m - k + pair_orth_sup x y)/2
  intro u hu pu
  have lo z (h : 0 < z) : max (pair x z) (pair y z) ≤ pair (x ⊔ y) z :=
    max_le (pair_mono le_sup_left h.le) (pair_mono le_sup_right h.le)
  rcases (le_inf pw pu.le).eq_or_lt with b|b
  · refine ⟨u,hu,pu,le_rfl,fun z hz pz l => le_antisymm ?_ (lo z pz)⟩
    have j : w ⊓ z = 0 :=
      le_antisymm ((inf_le_inf_left w l).trans b.ge) (le_inf pw pz.le)
    have k := d z hz
    rw [pair_disjoint j] at k
    exact le_trans (show _ ≤ pair y z by linarith only [k]) (le_max_right ..)
  · refine ⟨_,hw.inf hu,b,inf_le_right,fun z _ pz l => le_antisymm ?_ (lo z pz)⟩
    exact (sub_nonpos.mp
      ((pair_diff_mono le_sup_left (l.trans inf_le_left)).trans e.le)).trans (le_max_left ..)

lemma Core.le_of_dense (hx : R.Core x) (hy : R.Core y)
    (h : R.Dense (fun z => pair x z ≤ pair y z)) : x ≤ y := by
  obtain ⟨w,hw,pw,d⟩ := (hx.sup hy).positive_diff hy le_sup_right
  rcases pw.eq_or_lt with g|g
  · refine sup_eq_right.mp (eq_of_D ?_)
    have k := d y hy
    have m := d _ (hx.sup hy)
    rw [← g, zero_pair] at k m
    unfold pair at k m
    rw [D_self] at k m
    rw [D_sym y (x ⊔ y)] at m
    linarith only [k,m]
  · obtain ⟨z,hz,pz,l,e⟩ := h.and (hx.dense_sup hy) w hw g
    obtain ⟨k,m⟩ := e z hz pz le_rfl
    rw [max_eq_right k] at m
    exfalso
    linarith only [m, d z hz, pair_pos pz, pair_mono l pz.le]

end Frame
end OAI.NumberTheory.RankCircuits.Velo
end
end

-- OAI.NumberTheory.RankCircuits.Torque.Velocity.Realize
section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Velo
open Arena Growth NSA St
variable {g : Scale} {A : Arena g} {V : A.Obj}
lemma UnitSeg.cast {t} (h : UnitSeg t) (g : Scale) :
    0 ≤ g.ofReal t ∧ g.ofReal t ≤ 1 := by
  exact ⟨by simpa only [cast_zero] using (cast_le g ..).mpr h.1,
    by simpa only [cast_one] using (cast_le g ..).mpr h.2⟩
namespace Focus.Tang
variable {C : Focus V} {X Y : V.Pt} {x y : C.Tang}
private lemma Seen.eq_of {X Y : V.Pt} (h : x.Seen X) (k : y.Seen Y) (e : X = Y) : x = y :=
  h.unique (e ▸ k)
set_option maxHeartbeats 800000 in
private lemma folded (x y : C.Tang) {t} (ht : UnitSeg t) :
    fold (t-1/2) (x.segment y t) (x.segment y (1-t)) =
      (x ⊓ y).segment (x ⊔ y) t := by
  have h := x.rep.segment y.rep t
  have h' := x.rep.segment y.rep (1-t)
  have k := (x.rep.inf y.rep).segment (x.rep.sup y.rep) t
  have a := ht.cast g
  have b := ht.compl.cast g
  rw [St.cast_sub, St.cast_one] at h' b
  unfold fold
  split
  next w =>
    have o := (cast_lt g ..).mpr (sub_neg.mp w)
    rw [cast_div,cast_one,cast_ofNat] at o
    apply (h.inf h').eq_of k
    let j:= x.out.joint y.out
    apply (j.rep_eq (j.rep_inf (j.rep_seg _ j.rep_X j.rep_Y) (j.rep_seg _ j.rep_X j.rep_Y))
      (j.rep_seg _ (j.rep_inf j.rep_X j.rep_Y) (j.rep_sup j.rep_X j.rep_Y))).mpr
    apply j.of_all
    intro u v
    simp only [max_eq_left a.1, min_eq_left a.2, max_eq_left b.1, min_eq_left b.2]
    rcases le_total u v with m | m
    · rw [min_eq_left m,max_eq_right m]
      simp only [min_def]; split <;> nlinarith
    · rw [min_eq_right m,max_eq_left m]
      simp only [min_def]; split <;> nlinarith
  next w =>
    have o := (cast_le g ..).mpr (sub_nonneg.mp (le_of_not_gt w))
    rw [cast_div,cast_one,cast_ofNat] at o
    apply (h.sup h').eq_of k
    let j:= x.out.joint y.out
    apply (j.rep_eq (j.rep_sup (j.rep_seg _ j.rep_X j.rep_Y) (j.rep_seg _ j.rep_X j.rep_Y))
      (j.rep_seg _ (j.rep_inf j.rep_X j.rep_Y) (j.rep_sup j.rep_X j.rep_Y))).mpr
    apply j.of_all
    intro u v
    simp only [max_eq_left a.1, min_eq_left a.2, max_eq_left b.1, min_eq_left b.2]
    rcases le_total u v with m | m
    · rw [min_eq_left m,max_eq_right m]
      simp only [max_def]; split <;> nlinarith
    · rw [min_eq_right m,max_eq_left m]
      simp only [max_def]; split <;> nlinarith
private lemma kbound {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (u v z : K) :
    |(max (u+z) v-v)^2 - (max u v-v)^2 - 2*z*(max u v-v)| ≤ z^2 := by
  simp only [max_def]
  split_ifs <;> apply abs_le.mpr <;> constructor <;> nlinarith [sq_nonneg (u+z-v)]
private lemma taylor (x y : C.Tang) (c : ℝ) :
    |(x.translate c ⊔ y).square y - (x ⊔ y).square y -
      2*c*((x ⊔ y).trace - y.trace)| ≤ c^2 := by
  have h := x.rep.sup y.rep
  have p := HasSt.ofReal g c
  have l := ((((x.rep.translate c).sup y.rep).sq y.rep).sub (h.sq y.rep)).sub
    (((HasSt.ofNat 2).mul p).mul (h.diff y.rep))
  apply (l.abs.le (p.pow 2)).mpr
  apply AlmostLE.of_le
  let j:= x.out.joint y.out
  have b:= j.rep_sup j.rep_X j.rep_Y
  have r:= j.stat_sub (j.stat_sub (j.stat_d (j.rep_sup (j.rep_shift (g.ofReal c) j.rep_X) j.rep_Y) j.rep_Y)
    (j.stat_d b j.rep_Y)) (j.stat_mul (2*g.ofReal c) (j.stat_sub (j.stat_tr b) (j.stat_tr j.rep_Y)))
  have k:= j.stat_const C.mass (g.ofReal c ^ 2)
  exact abs_le.mpr ⟨j.stat_le (j.stat_neg k) r (j.of_all fun _ _ => (abs_le.mp (kbound ..)).1),
    j.stat_le r k (j.of_all fun _ _ => (abs_le.mp (kbound ..)).2)⟩
private lemma tight (x y : C.Tang) (ε : ℝ) (h : 0 < ε) :
    ∃ T : ℝ, ∀ t ≥ T, (x.translate (-t) ⊔ y).square y ≤ ε := by
  let r := Real.sqrt ε
  have rp : 0 < r := Real.sqrt_pos.2 h
  have req : r^2 = ε := Real.sq_sqrt h.le
  have pr : 0 < g.ofReal r := by simpa only [cast_zero] using (cast_lt g ..).mpr rp
  have er := congrArg g.ofReal req
  rw [cast_pow] at er
  obtain ⟨a,pa,ma,tail⟩ := (x.rep.ui₂ y.rep).pos.cut pr ((St.estimates g r).2.resolve_left pr.ne')
  obtain ⟨b,hb⟩ := bdd_by_real ma
  change |a| ≤ g.ofReal b at hb
  refine ⟨b,fun t ht => ?_⟩
  apply (((x.rep.translate (-t)).sup y.rep).sq y.rep |>.le (HasSt.ofReal g ε)).mpr
  apply AlmostLE.of_le
  rw [← Pt.tail_eq, St.cast_neg, ← er]
  apply pow_le_pow_left₀ (Pt.tail_nonneg ..)
  have lt:= (le_abs_self _).trans (hb.trans ((cast_le g ..).mpr ht))
  exact (x.out.tail_mono _ _ _ le_rfl le_rfl (neg_le_neg lt)).trans tail
private theorem promote {a b : g.R} (e : a = b) : (OAI_S2Pin.NumberTheory.RankCircuits.Growth.AlmostEq 2 a b) := by rw [e]; exact AlmostEq.refl _
instance : Kit C.Tang where
  D := square
  seg := segment
  shift := translate
  tr := trace
  D_nn _ _ := sq_nonneg _
  D_zero {x y} := by
    rw [x.rep.eq y.rep,square,sq_eq_zero_iff,(x.rep.delta y.rep).eq HasSt.zero]
    change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (x.out.d y.out-0) 1 ↔ _
    rw [sub_zero]
  D_sym x y := by
    apply ((x.rep.sq y.rep).eq (y.rep.sq x.rep)).mpr
    apply promote
    rw [x.out.d_comm]
  cat x y z {t} ht := by
    have p:= HasSt.ofReal g t
    have q:= HasSt.one.sub p
    apply (((x.rep.segment y.rep t).sq z.rep).le
      (((q.mul (x.rep.sq z.rep)).add (p.mul (y.rep.sq z.rep))).sub ((p.mul q).mul (x.rep.sq y.rep)))).mpr
    apply AlmostLE.of_le
    exact Pt.d_seg_sq _ _ _ (ht.cast g).1 (ht.cast g).2
  D_seg x y {s t} hs ht := by
    apply (((x.rep.segment y.rep s).sq (x.rep.segment y.rep t)).eq
      ((((HasSt.ofReal g s).sub (HasSt.ofReal g t)).pow 2).mul (x.rep.sq y.rep))).mpr
    apply promote
    rw [Pt.d_seg_same _ _ (hs.cast g).1 (hs.cast g).2 (ht.cast g).1 (ht.cast g).2,
      mul_pow, sq_abs]
  seg_mono {x y u v t} _ h k := by
    obtain ⟨_,_,p,p',m⟩ := reps_le h
    obtain ⟨_,_,q,q',l⟩ := reps_le k
    exact (p.segment q t).mono (p'.segment q' t) (Pt.seg_mono m l _)
  sorting x y u v := by
    apply ((((x.rep.inf y.rep).sq (u.rep.inf v.rep)).add ((x.rep.sup y.rep).sq (u.rep.sup v.rep))).le
      ((x.rep.sq u.rep).add (y.rep.sq v.rep))).mpr
    exact AlmostLE.of_le (Pt.d_sort ..)
  D_top x y := by
    have h := x.rep.sup y.rep
    apply (((x.rep.sq h).add (h.sq y.rep)).eq (x.rep.sq y.rep)).mpr
    apply promote
    let j:= x.out.joint y.out
    have b:= j.rep_sup j.rep_X j.rep_Y
    apply j.stat_eq (j.stat_add (j.stat_d j.rep_X b) (j.stat_d b j.rep_Y)) (j.stat_d j.rep_X j.rep_Y)
    apply j.of_all
    intro u v
    simp only [max_def,min_def]; split_ifs <;> ring
  D_bot x y := by
    have h := x.rep.inf y.rep
    apply (((x.rep.sq h).add (h.sq y.rep)).eq (x.rep.sq y.rep)).mpr
    apply promote
    let j:= x.out.joint y.out
    have b:= j.rep_inf j.rep_X j.rep_Y
    apply j.stat_eq (j.stat_add (j.stat_d j.rep_X b) (j.stat_d b j.rep_Y)) (j.stat_d j.rep_X j.rep_Y)
    apply j.of_all
    intro u v
    simp only [max_def,min_def]; split_ifs <;> ring
  D_sort x y := by
    apply (((x.rep.inf y.rep).sq (x.rep.sup y.rep)).eq (x.rep.sq y.rep)).mpr
    apply promote
    let j:= x.out.joint y.out
    have b:= j.rep_sup j.rep_X j.rep_Y
    apply j.stat_eq (j.stat_d (j.rep_inf j.rep_X j.rep_Y) b) (j.stat_d j.rep_X j.rep_Y)
    apply j.of_all
    intro u v
    simp only [max_def,min_def]; split_ifs <;> ring
  fold_seg x y := by apply folded
  D_shift x y c := by
    have p:= HasSt.ofReal g c
    apply (((x.rep.translate c).sq y.rep).eq (((x.rep.sq y.rep).add
      (((HasSt.ofNat 2).mul p).mul (x.rep.diff y.rep))).add (p.pow 2))).mpr
    apply promote
    rw [Pt.d_shift_sq,C.mass,mul_one]
  tr_shift x c := by
    apply ((x.rep.translate c).trace.eq (x.rep.trace.add (HasSt.ofReal g c))).mpr
    apply promote
    rw [Pt.tr_shift,C.mass,mul_one]
    ring
  tr_zero := by
    apply ((seen_zero C).trace.eq HasSt.zero).mpr
    apply promote
    exact sub_self _
  tr_strict {x y} h := by
    have l := (x.rep.le_owe y.rep).mp h.le
    have n := (y.rep.le_owe x.rep).not.mp h.not_ge
    have p : HasSt (x.out.owe y.out 0) 0 := by
      rw [HasSt,EmbedStd.zero]
      change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (x.out.owe y.out 0 - 0) 1
      rw [sub_zero]
      exact l
    have t := x.out.owe_neg y.out 0
    rw [neg_zero, zero_mul,add_zero] at t
    have r:= p.sub (x.rep.diff y.rep)
    rw [← t,sub_sub_cancel] at r
    have e : 0 ≤ 0 - (x.trace-y.trace) := (HasSt.zero.le r).mpr (AlmostLE.of_le (Pt.owe_nonneg ..))
    by_contra! z
    have a := (r.eq HasSt.zero).mp (by linarith)
    change OAI_S2Pin.NumberTheory.RankCircuits.Growth.Much 2 (y.out.owe x.out 0 - 0) 1 at a
    rw [sub_zero] at a
    exact n a
  D_taylor := by apply taylor
  D_tail := by apply tight
lemma Seen.seg (h : x.Seen X) (k : y.Seen Y) (t : ℝ) :
    (Kit.seg x y t).Seen (X.seg Y (g.ofReal t)) :=
  h.segment k t
lemma Seen.shift (h : x.Seen X) (c : ℝ) :
    (Kit.shift x c).Seen (X.shift (g.ofReal c)) :=
  h.translate c
lemma Seen.D (h : x.Seen X) (k : y.Seen Y) :
    HasSt (X.d Y ^ 2) (Kit.D x y) := h.sq k
lemma Seen.tr (h : x.Seen X) :
    HasSt (X.tr - C.center.tr) (Kit.tr x) := h.trace
lemma Seen.owe (h : x.Seen X) (k : y.Seen Y) (c : ℝ) :
    HasSt (X.owe Y (g.ofReal c)) (Kit.tr (Kit.shift x c ⊔ y) - Kit.tr y) :=
  ((h.shift c).sup k).diff k
lemma Seen.tail (h : x.Seen X) (k : y.Seen Y) (c : ℝ) :
    HasSt (X.tail Y (g.ofReal c) ^ 2) (Kit.D (Kit.shift x c ⊔ y) y) :=
  ((h.shift c).sup k).D k
end Focus.Tang
end OAI.NumberTheory.RankCircuits.Velo
end
end
-- OAI.NumberTheory.RankCircuits.Window.Cell.Mean
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

inductive ShiftMean : (ℝ → ℝ) → ℝ → Prop
  | const (c) : ShiftMean (fun _ => c) c
  | step {f c} (d : ℝ) : ShiftMean (fun t => (f t + f (t+d)) / 2) c → ShiftMean f c

namespace ShiftMean

variable {f g : ℝ → ℝ} {c b : ℝ}

lemma of_eq (h : ∀ t, f t = c) : ShiftMean f c := by
  rw [show f = (fun _ => c) by ext; apply h]
  exact const c

lemma of_step (d : ℝ) (h : ∀ t, (f t + f (t+d))/2 = c) : ShiftMean f c :=
  step d (of_eq h)

lemma congr (h : ShiftMean f c) (he : ∀ t, g t = f t) : ShiftMean g c := funext he ▸ h

lemma le (h : ShiftMean f c) (hb : ∀ t, f t ≤ b) : c ≤ b := by
  induction h with
  | const => exact hb 0
  | step d _ ih => exact ih (fun t => by linarith [hb t, hb (t+d)])

lemma affine (h : ShiftMean f c) (a z : ℝ) :
    ShiftMean (fun t => z + a * f t) (z+a*c) := by
  induction h with
  | const => exact const _
  | step d _ ih => exact step d (ih.congr (by intro; ring))

lemma avg (h : ShiftMean f c) (d : ℝ) :
    ShiftMean (fun t => (f t + f (t+d))/2) c := by
  induction h with
  | const => exact of_eq (by intro; ring)
  | step e _ ih =>
      exact step e (ih.congr (by intro t; rw [add_right_comm t e d]; ring))

lemma add (h : ShiftMean f c) (k : ShiftMean g b) :
    ShiftMean (fun t => f t + g t) (c+b) := by
  induction h generalizing g with
  | const z => simpa using k.affine 1 z
  | step d _ ih => exact step d ((ih (k.avg d)).congr (by intro; ring))

lemma mul (h : ShiftMean f c) (a : ℝ) : ShiftMean (fun t => a * f t) (a*c) := by
  simpa using h.affine a 0

lemma sum {ι : Type*} {s : Finset ι} {f : ι → ℝ → ℝ} {c : ι → ℝ}
    (h : ∀ i ∈ s, ShiftMean (f i) (c i)) :
    ShiftMean (fun t => ∑ i ∈ s, f i t) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const 0
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (by simp)).add (ih (fun j hj => h j (by simp [hj])))

end ShiftMean

variable {Ω : Type*} [MeasurableSpace Ω]

structure TwinMean (μ : Measure Ω) (f : ℝ → Ω × Ω → ℝ) (c : ℝ) : Prop where
  int : ∀ t, Integrable (f t) (μ.prod μ)
  mean : ShiftMean (fun t => ∫ a, f t a ∂μ.prod μ) c

namespace TwinMean

variable {μ : Measure Ω} {f g : ℝ → Ω × Ω → ℝ} {c b : ℝ}

lemma const (μ : Measure Ω) [IsProbabilityMeasure μ] (c : ℝ) : TwinMean μ (fun _ _ => c) c :=
  ⟨fun _ => integrable_const _, ShiftMean.of_eq (by simp)⟩

lemma add (h : TwinMean μ f c) (k : TwinMean μ g b) :
    TwinMean μ (fun t a => f t a + g t a) (c+b) :=
  ⟨fun t => (h.int t).add (k.int t),
    (h.mean.add k.mean).congr (fun _ => integral_add (h.int _) (k.int _))⟩

lemma mul (h : TwinMean μ f c) (w : ℝ) :
    TwinMean μ (fun t a => w * f t a) (w*c) :=
  ⟨fun t => (h.int t).const_mul _, (h.mean.mul w).congr (fun _ => integral_const_mul ..)⟩

lemma sub (h : TwinMean μ f c) (k : TwinMean μ g b) :
    TwinMean μ (fun t a => f t a - g t a) (c-b) := by
  simpa [sub_eq_add_neg] using h.add (k.mul (-1))

lemma swap [SFinite μ] (h : TwinMean μ f c) :
    TwinMean μ (fun t a => f t a.swap) c :=
  let mp : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := ⟨by fun_prop, Measure.prod_swap⟩
  ⟨fun t => mp.integrable_comp_of_integrable (h.int t),
    h.mean.congr (fun t => int_map mp (f t) (h.int t).aestronglyMeasurable)⟩

variable {ι : Type*} {s : Finset ι} {F : ι → ℝ → Ω × Ω → ℝ} {C : ι → ℝ}

lemma sum (h : ∀ i ∈ s, TwinMean μ (F i) (C i)) :
    TwinMean μ (fun t a => ∑ i ∈ s, F i t a) (∑ i ∈ s, C i) :=
  ⟨fun t => integrable_finsetSum _ (fun i hi => (h i hi).int t),
    (ShiftMean.sum (fun i hi => (h i hi).mean)).congr
      (fun t => integral_finsetSum _ (fun i hi => (h i hi).int t))⟩

lemma random [IsProbabilityMeasure μ] {α : Type*} [Fintype α]
    (u v : ι → α) (hne : ∀ i ∈ s, u i ≠ v i)
    (h : ∀ i ∈ s, TwinMean μ (F i) (C i))
    (hb : ∀ t (a : α → Ω), ∑ i ∈ s, F i t (a (u i), a (v i)) ≤ b) :
    ∑ i ∈ s, C i ≤ b :=
  (ShiftMean.sum (fun i hi => (h i hi).mean)).le
    (fun t => random_pairs (fun _ => μ) s u v hne (fun i => F i t)
      (fun i hi => (h i hi).int t) (hb t))

end TwinMean

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Echo.Sparse
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

namespace Echo

private def tag (A x : ℝ) : Bool := by
  classical
  exact decide (∃ u, 0 < u ∧ u < x ∧ sin u = A * cos u)

private lemma tag_sep {A B x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (hlt : x < y)
    (ht : tag A x = tag A y)
    (he : exp (A*x+B) * cos x = exp (A*y+B) * cos y) : False := by
  have hd (z : ℝ) : HasDerivAt (fun z => exp (A*z+B) * cos z)
      (exp (A*z+B) * (A * cos z - sin z)) z := by
    convert! ((((hasDerivAt_id' z).const_mul A).add_const B).exp.mul (hasDerivAt_cos z)) using 1
    ring
  obtain ⟨v, ⟨hv,hv'⟩, he'⟩ := exists_hasDerivAt_eq_zero hlt
    (fun z _ => (hd z).continuousAt.continuousWithinAt) he (fun z _ => hd z)
  have h₁ := (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (exp_ne_zero _))).symm
  simp only [tag, decide_eq_decide] at ht
  obtain ⟨u, hu, hu', h₂⟩ := ht.mpr ⟨v, hx.trans_lt hv, hv', h₁⟩
  have := sin_pos_of_pos_of_lt_pi (x := v-u) (by linarith) (by linarith)
  rw [sin_sub, h₁, h₂] at this
  linarith

private def coverWeight (A b : ℝ) (i : ℤ × ℤ × Bool) : ℝ :=
  ((|(i.1:ℝ)| + 1)/3)^(-(3:ℝ)/2) * (exp ((|A| * π - |b| * |(i.2.1:ℝ)|)/2) * 1)

private lemma summable_coverWeight {A b : ℝ} (hb : b ≠ 0) : Summable (coverWeight A b) := by
  have h₁ : Summable (fun k : ℤ => ((|(k:ℝ)| + 1)/3)^(-(3:ℝ)/2)) := by
    simp_rw [show ∀ k : ℝ, ((|k| + 1)/3)^(-(3:ℝ)/2) =
        (|k| + 1)^(-(3:ℝ)/2) / (3:ℝ)^(-(3:ℝ)/2) from
      fun _ => Real.div_rpow (by positivity) (by norm_num) _]
    apply Summable.div_const
    rw [summable_int_iff_summable_nat_and_neg]
    have := (summable_nat_add_iff 1).mpr
      (summable_nat_rpow.mpr (by norm_num : -(3:ℝ)/2 < -1))
    constructor <;> simpa using this
  have h₂ : Summable (fun k : ℤ => exp ((|A| * π - |b| * |(k:ℝ)|)/2)) := by
    have h : Summable (fun n : ℕ => exp ((|A| * π - |b| * n)/2)) := by
      have ht : exp (-|b| / 2) < 1 := exp_lt_one_iff.mpr (by linarith [abs_pos.mpr hb])
      refine ((summable_geometric_of_lt_one (exp_pos _).le ht).mul_left (exp (|A| * π/2))).congr ?_
      intro n
      rw [← exp_nat_mul, ← exp_add]
      ring_nf
    simpa [summable_int_iff_summable_nat_and_neg] using h
  have h₃ : Summable (fun _ : Bool => (1:ℝ)) := (hasSum_fintype _).summable
  have h₄ := h₂.mul_of_nonneg h₃ (fun _ => (exp_pos _).le) (fun _ => zero_le_one)
  have h₅ := h₁.mul_of_nonneg h₄
  apply h₅ <;> intro x <;> simp only [Pi.zero_apply] <;> positivity

private lemma exp_half (p : Nat.Primes) :
    exp (logp p / 2) = √(p.val:ℝ) := by
  rw [Real.exp_half, logp, exp_log (by exact_mod_cast p.property.pos)]

private lemma cover_le {A b x : ℝ} {p : Nat.Primes} {a m : ℤ} (t : Bool)
    (hx : x ∈ Set.Icc 0 π) (ha : 2 * √(p.val:ℝ) * cos x = a)
    (hm : logp p / 2 = A*x + b*m) :
    1 / (p.val:ℝ) ≤ coverWeight A b (a, m, t) := by
  let y := logp p / 2
  have hy : 0 ≤ y := by unfold y; linarith [logp_pos p]
  have h₁ : (|(a:ℝ)| + 1)/3 ≤ exp y := by
    have : |(a:ℝ)| ≤ 2 * exp y := by
      rw [← ha, ← exp_half, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    linarith [one_le_exp_iff.mpr hy]
  have h₂ : |b| * |(m:ℝ)| ≤ y + |A| * π := calc
    _ = |y - A*x| := by rw [← abs_mul]; congr 1; unfold y; linarith
    _ ≤ |y| + |A*x| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hy, abs_mul, abs_of_nonneg hx.1]; gcongr; exact hx.2
  simp only [coverWeight, mul_one]
  calc
    _ = exp (-logp p) := by rw [exp_neg, logp, exp_log, one_div]; exact_mod_cast p.property.pos
    _ = exp y ^ (-(3:ℝ)/2) * exp (-y/2) := by
      rw [← exp_mul, ← exp_add]; unfold y; ring_nf
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by norm_num))
      (exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

def reciproc (p : Nat.Primes) : ℝ := 1 / (p.val:ℝ)

private lemma recip_nonneg (p : Nat.Primes) : 0 ≤ reciproc p := by unfold reciproc; positivity

private lemma resonant_sparse (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (ht : ∀ p ∈ S, TraceAngle p (θ p))
    {A b : ℝ} (hb : b ≠ 0)
    (hr : ∀ p ∈ S, ∃ m : ℤ, logp p / 2 = A * θ p + b*m) :
    Summable (S.indicator reciproc) := by
  choose a ha using fun p : S => (ht p p.property).integral
  choose m hm using fun p : S => hr p p.property
  have he (p : S) :
      exp (A * θ p + b * (m p : ℝ)) * cos (θ p) = (a p : ℝ)/2 := by
    rw [← hm, exp_half]
    linarith only [ha p]
  let f (p : S) := (a p, m p, tag A (θ p))
  have hf : Function.Injective f := by
    intro p q h
    simp only [f, Prod.mk.injEq] at h
    have hx := (ht p p.property).mem
    have hy := (ht q q.property).mem
    have he' := he p
    rw [h.1, h.2.1, ← he] at he'
    rcases lt_trichotomy (θ p) (θ q) with hlt|heq|hgt
    · exact (tag_sep hx.1 hy.2 hlt h.2.2 he').elim
    · have hlog := hm p
      rw [heq, h.2.1, ← hm] at hlog
      have hlog' : exp (logp p) = exp (logp q) := congrArg exp (by linarith only [hlog])
      rw [logp, logp, exp_log (by exact_mod_cast p.val.property.pos),
        exp_log (by exact_mod_cast q.val.property.pos)] at hlog'
      exact Subtype.ext (Subtype.ext (by exact_mod_cast hlog'))
    · exact (tag_sep hy.1 hx.2 hgt h.2.2.symm he'.symm).elim
  rw [← summable_subtype_iff_indicator]
  refine ((summable_coverWeight (A := A) hb).comp_injective hf).of_nonneg_of_le
    (fun p => recip_nonneg p) (fun p => ?_)
  exact cover_le (tag A (θ p)) (ht p p.property).mem (ha p) (hm p)

def abundant : Filter Nat.Primes where
  sets := {s | Summable (sᶜ.indicator reciproc)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs h
    change Summable (sᶜ.indicator reciproc) at hs
    exact hs.of_nonneg_of_le (Set.indicator_nonneg (fun p _ => recip_nonneg p))
      (Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.mpr h) recip_nonneg)
  inter_sets := by
    intro s t hs ht
    change Summable (sᶜ.indicator reciproc) at hs
    refine (hs.add ht).of_nonneg_of_le (Set.indicator_nonneg (fun p _ => recip_nonneg p)) ?_
    intro p
    by_cases h : p ∈ s <;> by_cases h' : p ∈ t <;>
      simp [Set.indicator, h, h', recip_nonneg]

instance : abundant.NeBot := by
  constructor
  intro h
  have : ∅ ∈ abundant := by rw [h]; trivial
  change Summable ((∅ : Set Nat.Primes)ᶜ.indicator reciproc) at this
  rw [Set.compl_empty, Set.indicator_univ] at this
  exact Nat.Primes.not_summable_one_div this

lemma abundant_le_cofinite : abundant ≤ cofinite := by
  intro s (hs : sᶜ.Finite)
  change Summable (sᶜ.indicator reciproc)
  exact summable_of_ne_finset_zero (s := hs.toFinset) (fun p h =>
    Set.indicator_of_notMem (mt hs.mem_toFinset.mpr h) _)

lemma no_resonance (θ : Nat.Primes → ℝ) {l β : ℝ} (hb : β ≠ 0) :
    ∀ᶠ p in abundant, TraceAngle p (θ p) →
      ∀ m : ℤ, β * logp p + l * (θ p / π) ≠ m := by
  apply resonant_sparse _ θ _ (A := -l / (π * 2 * β))
    (b := 1/(2*β)) (by simp [hb])
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    push Not
    rintro p ⟨_, m, hm⟩
    refine ⟨m, ?_⟩
    rw [← hm]
    field_simp; ring
  · intro p h
    exact (Classical.not_imp.mp h).1

end Echo

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Heat.Pair
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

def phase (x : ℝ) : ℂ := Complex.exp (x * Complex.I)

lemma continuous_phase : Continuous phase := by unfold phase; fun_prop
lemma measurable_phase : Measurable phase := continuous_phase.measurable

lemma phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, add_mul, Complex.exp_add]

lemma gauss_phase (t : ℝ) : ∫ x, phase (t*x) ∂gauss = exp (-t^2) := by
  unfold phase
  push_cast
  rw [← charFun_apply_real, gauss, ProbabilityTheory.charFun_gaussianReal]
  push_cast
  ring_nf

def char₂ (μ : Measure (ℝ × ℝ)) (s t : ℝ) : ℂ :=
  ∫ z, phase (s * z.1 + t * z.2) ∂μ

lemma char₂_ext {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ s t, char₂ μ s t = char₂ ν s t) : μ = ν := by
  apply Measure.ext_of_charFunDual
  funext L
  have heq (z : ℝ × ℝ) : L z = L (1,0) * z.1 + L (0,1) * z.2 := calc
    _ = L (z.1 • (1,0) + z.2 • (0,1)) := by congr; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]; ring
  rw [charFunDual_apply, charFunDual_apply]

  generalize L (1,0) = s, L (0,1) = t at heq
  simp_rw [heq]
  exact h s t

lemma char₂_map {α : Type*} [MeasurableSpace α] {f : α → ℝ × ℝ}
    (hf : Measurable f) (μ : Measure α) (s t : ℝ) :
    char₂ (μ.map f) s t = ∫ x, phase (s * (f x).1 + t * (f x).2) ∂μ :=
  integral_map hf.aemeasurable (by fun_prop [phase])

lemma mp_swap {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ s t, char₂ μ s t = char₂ μ t s) : MeasurePreserving Prod.swap μ μ := by
  refine ⟨by fun_prop, char₂_ext fun s t => ?_⟩
  rw [char₂_map (by fun_prop), h, char₂]
  simp only [Prod.fst_swap, Prod.snd_swap]
  simp_rw [add_comm (s * _)]

lemma gauss_prod_char (s t : ℝ) :
    char₂ (gauss.prod gauss) s t = exp (-(s^2 + t^2)) := by
  unfold char₂
  simp_rw [phase_add]
  rw [integral_prod_mul (fun x => phase (s*x)) (fun y => phase (t*y)),
    gauss_phase, gauss_phase, ← Complex.ofReal_mul, ← exp_add]
  ring_nf

def pairAt (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, cos θ * z.1 + sin θ * z.2)

lemma measurable_pairAt (θ : ℝ) : Measurable (pairAt θ) := by
  unfold pairAt; fun_prop

def pair (θ : ℝ) : Measure (ℝ × ℝ) := (gauss.prod gauss).map (pairAt θ)

instance (θ : ℝ) : IsProbabilityMeasure (pair θ) := by
  unfold pair
  infer_instance

lemma pair_mp (θ : ℝ) : MeasurePreserving (pairAt θ) (gauss.prod gauss) (pair θ) :=
  ⟨measurable_pairAt θ, rfl⟩

lemma pair_char (θ s t : ℝ) :
    char₂ (pair θ) s t = exp (-(s^2 + t^2 + 2 * cos θ * s * t)) := by
  rw [pair, char₂_map (measurable_pairAt θ)]
  calc
    _ = char₂ (gauss.prod gauss) (s + t * cos θ) (t * sin θ) := by
      unfold char₂ pairAt
      congr 1
      funext z
      congr 1
      dsimp
      ring
    _ = _ := by
      rw [gauss_prod_char]
      congr 2
      linear_combination -(t^2) * sin_sq_add_cos_sq θ

lemma pair_swap (θ : ℝ) : MeasurePreserving Prod.swap (pair θ) (pair θ) := by
  apply mp_swap
  intro s t
  rw [pair_char, pair_char]
  ring_nf

lemma pair_fst (θ : ℝ) : MeasurePreserving Prod.fst (pair θ) gauss := by
  refine ⟨by fun_prop, ?_⟩
  rw [pair, Measure.map_map (by fun_prop) (measurable_pairAt θ)]
  exact measurePreserving_fst.map_eq

lemma pair_snd (θ : ℝ) : MeasurePreserving Prod.snd (pair θ) gauss :=
  (pair_fst θ).comp (pair_swap θ)

def heatPair (θ t u : ℝ) : Measure (ℝ × ℝ) :=
  (gauss.prod (pair θ)).map fun p =>
    (p.2.1, (p.2.2 + t * p.1) / u)

instance (θ t u : ℝ) : IsProbabilityMeasure (heatPair θ t u) := by
  unfold heatPair
  infer_instance

lemma heatPair_char (θ : ℝ) {t u : ℝ} (hu : u^2 = 1 + t^2) (a b : ℝ) :
    char₂ (heatPair θ t u) a b = exp (-(a^2+b^2+2 * cos θ * a * b / u)) := by
  have hu' : u ≠ 0 := by intro h; rw [h] at hu; nlinarith
  rw [heatPair, char₂_map (by fun_prop)]
  calc
    _ = (∫ x, phase (b*t/u * x) ∂gauss) * char₂ (pair θ) a (b/u) := by
      rw [char₂, ← integral_prod_mul]
      congr 1
      funext z
      rw [← phase_add]
      congr 1
      ring
    _ = _ := by
      rw [gauss_phase, pair_char, ← Complex.ofReal_mul, ← exp_add]
      congr 2
      field_simp
      linear_combination b^2 * hu

lemma heatPair_swap (θ : ℝ) {t u : ℝ} (hu : u^2 = 1 + t^2) :
    MeasurePreserving Prod.swap (heatPair θ t u) (heatPair θ t u) := by
  apply mp_swap
  intro a b
  rw [heatPair_char θ hu, heatPair_char θ hu]
  ring_nf

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Rail.Basic
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology

abbrev RailPoint := ℝ × ℝ × ℝ

def rot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (cos θ * v.1 + sin θ * v.2, -sin θ * v.1 + cos θ * v.2)

lemma continuous_rot : Continuous (Function.uncurry rot) := by
  unfold Function.uncurry rot; fun_prop

lemma measurable_rot : Measurable (Function.uncurry rot) :=
  continuous_rot.measurable

lemma rot_rot (θ φ : ℝ) (v : ℝ × ℝ) : rot θ (rot φ v) = rot (θ + φ) v := by
  simp only [rot, cos_add, sin_add]
  congr 1 <;> ring

lemma rot_zero (v : ℝ × ℝ) : rot 0 v = v := by simp [rot]

def railShift (d θ : ℝ) (z : RailPoint) : RailPoint :=
  (z.1 + d, rot θ z.2)

lemma continuous_railShift (d θ : ℝ) : Continuous (railShift d θ) := by
  unfold railShift; fun_prop [rot]

lemma measurable_railShift (d θ : ℝ) : Measurable (railShift d θ) :=
  (continuous_railShift _ _).measurable

structure Rail (d θ : ℝ) where
  μ : Measure RailPoint
  marginal : MeasurePreserving (fun z => (z.1,z.2.1)) μ (volume.prod gauss)
  invariant : MeasurePreserving (railShift d θ) μ μ

namespace Rail

variable {d θ : ℝ} (R : Rail d θ)

lemma fst : MeasurePreserving Prod.fst R.μ volume := by
  have h := measurePreserving_fst.comp R.marginal
  exact h

instance : SigmaFinite R.μ := R.fst.sigmaFinite

lemma step (n : ℕ) : MeasurePreserving (railShift (n*d) (n*θ)) R.μ R.μ := by
  induction n with
  | zero =>
    have : railShift ((0:ℕ)*d) ((0:ℕ)*θ) = id := by
      funext z; simp [railShift, rot_zero]
    rw [this]
    exact MeasurePreserving.id _
  | succ n ih =>
    have : railShift (n.succ*d) (n.succ*θ) = railShift (n*d) (n*θ) ∘ railShift d θ := by
      funext z
      simp [railShift, add_mul, rot_rot]
      ring
    rw [this]
    exact ih.comp R.invariant

lemma rot_marginal (n : ℕ) :
    MeasurePreserving (fun z => (z.1,(rot (n*θ) z.2).1)) R.μ (volume.prod gauss) := by
  have h := ((measurePreserving_add_right volume (-(n*d))).prod
    (MeasurePreserving.id gauss)).comp (R.marginal.comp (R.step n))
  simpa only [Function.comp_def, Prod.map_apply, railShift, id_eq, add_neg_cancel_right] using h

def strip (s : Set ℝ) : Measure RailPoint := R.μ.restrict (Prod.fst ⁻¹' s)

lemma strip_fst {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving Prod.fst (R.strip s) (volume.restrict s) :=
  R.fst.restrict_preimage hs

lemma strip_univ {s : Set ℝ} (hs : MeasurableSet s) :
    R.strip s Set.univ = volume s := by
  rw [strip, Measure.restrict_apply_univ]
  exact R.fst.measure_preimage hs.nullMeasurableSet

lemma strip_finite {s : Set ℝ} (hs : MeasurableSet s) (hf : volume s ≠ ⊤) :
    IsFiniteMeasure (R.strip s) :=
  ⟨by rw [R.strip_univ hs]; exact hf.lt_top⟩

instance (a b : ℝ) : IsFiniteMeasure (R.strip (Set.Ioc a b)) :=
  R.strip_finite measurableSet_Ioc measure_Ioc_lt_top.ne

lemma strip_rot {s : Set ℝ} (hs : MeasurableSet s) (n : ℕ) :
    MeasurePreserving (fun z => (z.1,(rot (n*θ) z.2).1))
      (R.strip s) ((volume.restrict s).prod gauss) := by
  have h := (R.rot_marginal n).restrict_preimage (hs.preimage measurable_fst)
  rw [show (volume.prod gauss).restrict (Prod.fst ⁻¹' s)
    = (volume.restrict s).prod gauss by
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set ℝ) by ext; simp,
      ← Measure.prod_restrict, Measure.restrict_univ]] at h
  exact h

lemma strip_marginal {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving (fun z => (z.1,z.2.1))
      (R.strip s) ((volume.restrict s).prod gauss) := by
  simpa [rot_zero] using R.strip_rot hs 0

lemma strip_step (n : ℕ) {s : Set ℝ} (hs : MeasurableSet s) :
    MeasurePreserving (railShift (n*d) (n*θ))
      (R.strip ((fun x => x+n*d) ⁻¹' s)) (R.strip s) :=
  (R.step n).restrict_preimage (hs.preimage measurable_fst)

lemma strip_step_Ioc (n : ℕ) (a b : ℝ) :
    MeasurePreserving (railShift (n*d) (n*θ))
      (R.strip (Set.Ioc a b)) (R.strip (Set.Ioc (a+n*d) (b+n*d))) := by
  rw [show Set.Ioc a b = (fun x => x+n*d) ⁻¹' Set.Ioc (a+n*d) (b+n*d) by ext; simp]
  exact R.strip_step n measurableSet_Ioc

end Rail

end OAI.NumberTheory.RankCircuits.Window

end
end

-- OAI.NumberTheory.RankCircuits.Window.Thin.Sparsify
noncomputable section

section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter Real
open scoped Topology

namespace Thin

open Finset

section

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

private lemma card_affine (s : Finset K) {x y : K} (h : x ≠ y) :
    #{g : K × K | g.1 ≠ 0 ∧ g.1*x + g.2 ∈ s ∧ g.1*y + g.2 ∈ s} = #s.offDiag := by
  apply card_bij (fun g _ => (g.1*x + g.2, g.1*y + g.2))
  · intro g hg
    obtain ⟨h0,hx,hy⟩ := (mem_filter.mp hg).2
    exact mem_offDiag.mpr ⟨hx, hy, fun he =>
      h (mul_left_cancel₀ h0 (add_right_cancel he))⟩
  · intro g _ k _ he
    obtain ⟨hx,hy⟩ := Prod.mk.inj he
    have h₁ : g.1 = k.1 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr h)
      linear_combination hx - hy
    rw [h₁] at hx
    exact Prod.ext h₁ (add_left_cancel hx)
  · rintro ⟨u,v⟩ huv
    obtain ⟨hu,hv,hne⟩ := mem_offDiag.mp huv
    let a := (u-v)/(x-y)
    have ha : a*(x-y) = u-v := div_mul_cancel₀ _ (sub_ne_zero.mpr h)
    have hx : a*x + (u-a*x) = u := by ring
    have hy : a*y + (u-a*x) = v := by linear_combination -ha
    refine ⟨(a,u-a*x), mem_filter.mpr ⟨mem_univ _, ?_, ?_, ?_⟩, Prod.ext hx hy⟩
    · exact div_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr h)
    · simpa only [hx] using hu
    · simpa only [hy] using hv

end

variable {p : ℕ}

private abbrev Keep (s : Finset (ZMod p)) (g : Pattern → ZMod p × ZMod p) (x : ℝ) : Prop :=
  ∀ f, (g f).1 ≠ 0 ∧ (g f).1 * hash p f x + (g f).2 ∈ s

private lemma card_keep [Fact p.Prime] (s : Finset (ZMod p)) {x y : ℝ}
    (h : ∀ f, hash p f x ≠ hash p f y) :
    #{g | Keep s g x ∧ Keep s g y} = #s.offDiag ^ Fintype.card Pattern := by
  have heq : ({g | Keep s g x ∧ Keep s g y} : Finset _) =
      Fintype.piFinset fun f =>
        {a : ZMod p × ZMod p | a.1 ≠ 0 ∧ a.1 * hash p f x + a.2 ∈ s ∧ a.1 * hash p f y + a.2 ∈ s} := by
    ext
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    exact ⟨fun h f => ⟨(h.1 f).1,(h.1 f).2,(h.2 f).2⟩,
      fun h => ⟨fun f => ⟨(h f).1,(h f).2.1⟩, fun f => ⟨(h f).1,(h f).2.2⟩⟩⟩
  rw [heq, Fintype.card_piFinset]
  simp_rw [fun f => card_affine s (h f), prod_const, card_univ]

universe u
variable {ι : Type u}

private lemma keep_separated [Fact p.Prime] {s : Finset (ZMod p)} (hs : Avoid s)
    (g : Pattern → ZMod p × ZMod p)
    {t : Finset ι} {x : ι → ℝ} (ht : Spaced t x)
    (hx : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → ∀ f, hash p f (x i) ≠ hash p f (x j)) :
    Separated (t.filter (fun i => Keep s g (x i))) x := by
  refine ⟨ht.subset (filter_subset ..), ?_⟩
  intro i hi j hj k hk hne a b ha hb hab
  by_contra! h
  obtain ⟨f,hf⟩ := hash_detect p ha hb hab h
  obtain ⟨hi, hi'⟩ := mem_filter.mp hi
  obtain ⟨hj, hj'⟩ := mem_filter.mp hj
  obtain ⟨-, hk'⟩ := mem_filter.mp hk
  apply hx i hi j hj hne f
  apply mul_left_cancel₀ (hi' f).1
  have he := hs _ (hi' f).2 _ (hj' f).2 _ (hk' f).2 a b ha hb hab
  exact add_right_cancel (he (by linear_combination (g f).1 * hf))

private lemma thin_sum {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → ι → Prop) [∀ w i, Decidable (P w i)]
    (t : Finset ι) (F : ι × ι → ℝ) (n : ℕ) {X D : ℝ}
    (hc : ∀ i ∈ t, ∀ j ∈ t, i ≠ j → #{w | P w i ∧ P w j} = n)
    (hn : (Fintype.card Ω : ℝ) ≤ n * X)
    (hD : 0 ≤ D)
    (h : ∀ w, ∑ ij ∈ (t.filter (P w)).offDiag, F ij ≤ D) :
    ∑ ij ∈ t.offDiag, F ij ≤ X * D := by
  have he (w) : (t.filter (P w)).offDiag =
      t.offDiag.filter (fun ij => P w ij.1 ∧ P w ij.2) := by
    ext
    simp only [mem_offDiag, mem_filter]
    tauto
  have hn' : n ≠ 0 := by
    intro he
    rw [he, Nat.cast_zero, zero_mul] at hn
    exact (not_lt.mpr hn) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < (n:ℝ) by positivity)
  calc
    _ = ∑ w, ∑ ij ∈ (t.filter (P w)).offDiag, F ij := by
      simp_rw [he, sum_filter]
      rw [sum_comm, mul_sum]
      refine sum_congr rfl ?_
      rintro ⟨i,j⟩ hij
      obtain ⟨hi,hj,hne⟩ := mem_offDiag.mp hij
      rw [← sum_filter, sum_const, hc i hi j hj hne, nsmul_eq_mul]
    _ ≤ ∑ _w : Ω, D := sum_le_sum fun w _ => h w
    _ ≤ _ := by
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc]
      gcongr

theorem sparsify (A : ℕ) :
    ∀ᶠ X : ℝ in atTop, ∀ {ι : Type u} (t : Finset ι) (x : ι → ℝ) (F : ι × ι → ℝ) (D : ℝ),
      0 ≤ D → (∀ i ∈ t, x i ∈ Set.Icc 0 (X^A)) → Spaced t x →
      (∀ s ⊆ t, Separated s x → ∑ ij ∈ s.offDiag, F ij ≤ D) →
      ∑ ij ∈ t.offDiag, F ij ≤ X * D := by
  filter_upwards [eventually_ge_atTop 64, behrend (A+1) (Fintype.card Pattern)] with X hX hb
  obtain ⟨p,s,L,hp,hp',hs,_,hL,hc⟩ := hb
  have hp'' : 8*X^A + 56 < p := by
    have h₁ := one_le_pow₀ (n := A) (show 1 ≤ X by linarith)
    rw [pow_succ] at hp'
    linarith [mul_le_mul_of_nonneg_left hX (zero_le_one.trans h₁)]
  let : Fact p.Prime := ⟨hp⟩
  intro I t x F D hD hx ht h
  have hxy (i) (hi : i ∈ t) (j) (hj : j ∈ t) (hne : i ≠ j) (f) :=
    hash_ne hp'' f (hx i hi) (hx j hj) (ht i hi j hj hne)
  refine thin_sum (fun g i => Keep s g (x i)) t F (#s.offDiag ^ Fintype.card Pattern)
    (fun i hi j hj hne => card_keep s (hxy i hi j hj hne)) ?_ hD
    (fun g => h _ (filter_subset ..) (keep_separated hs g ht hxy))
  rw [Fintype.card_fun, Fintype.card_prod, ZMod.card, Nat.cast_pow, Nat.cast_mul,
    ← sq, Nat.cast_pow]
  apply (pow_le_pow_left₀ (by positivity) hc _).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left hL (pow_nonneg (Nat.cast_nonneg _) _)

end Thin

end OAI.NumberTheory.RankCircuits.Window

end
end
