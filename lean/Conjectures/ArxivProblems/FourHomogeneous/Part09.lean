import Conjectures.ArxivProblems.FourHomogeneous.Part01
import Conjectures.ArxivProblems.FourHomogeneous.Part02
import Conjectures.ArxivProblems.FourHomogeneous.Part04
import Conjectures.ArxivProblems.FourHomogeneous.Part05
import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part07

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- BorderJoin -/
section
/-! A matching three-edge cut in a cubic frame. The seven requirements
on the left and four on the right give a compatible pair of colourings. -/
namespace Chroma.Frame.PortCut
open Border Border.ThreeCut
variable {V : Type} {G : Frame V} {a b : Fin 3 → V}

private theorem meets_middle {i : Fin 3} (h : ∃ p, G.Offers a p ∧ p.Middle i) :
    Meets (G.Offers a) (middleMask i) := by
  obtain ⟨p, hp, hi⟩ := h
  obtain ⟨w, hw, rfl⟩ := read_surjective p
  exact ⟨w, hw, hp, middle_bit hw hp.good hi⟩

private theorem meets_mutual {i j : Fin 3} (h : ∃ p, G.Offers a p ∧ p.Mutual i j) :
    Meets (G.Offers a) (mutualMask i j) := by
  obtain ⟨p, hp, hi⟩ := h
  obtain ⟨w, hw, rfl⟩ := read_surjective p
  exact ⟨w, hw, hp, mutual_bit hw hp.good hi⟩

private theorem meets_face (h : ∃ p, G.Offers a p ∧ p.Face) :
    Meets (G.Offers a) triangle := by
  obtain ⟨p, hp, hi⟩ := h
  obtain ⟨w, hw, rfl⟩ := read_surjective p
  refine ⟨w, hw, hp, ?_⟩
  rw [triangle, Nat.testBit_and, Bool.and_eq_true, goodMask_iff hw, faceMask_iff hw]
  exact ⟨hp.good, hi⟩

theorem paint_of_three [DecidableEq V] {S : Finset V} (h : G.PortCut S a b) (hc : G.Cubic)
    (ml : ∀ i, ∃ p, (G.restrict S).Offers a p ∧ p.Middle i)
    (fl : ∃ p, (G.restrict S).Offers a p ∧ p.Face)
    (mr : ∀ i, ∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ p.Middle i)
    (fr : ∃ p, (G.restrict (G.verts \ S)).Offers b p ∧ p.Face)
    (dl : ∀ i j, i ≠ j → ∃ p, (G.restrict S).Offers a p ∧ p.Mutual i j) :
    G.Paint := by
  refine (h.paint_iff hc).mpr (ThreeCut.pair ?_ (fun _ hp e => h.swap.offers_permute hc hp e)
    (fun i => meets_middle (mr i)) (meets_face fr))
  intro m hm
  simp only [requirements, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact meets_middle (ml 0)
  · exact meets_middle (ml 1)
  · exact meets_middle (ml 2)
  · exact meets_mutual (dl 0 1 (by decide))
  · exact meets_mutual (dl 0 2 (by decide))
  · exact meets_mutual (dl 1 2 (by decide))
  · exact meets_face fl

end Chroma.Frame.PortCut
end

/- PieceDef -/
section
namespace Chroma.Frame
open Finset
variable {V : Type} [DecidableEq V]

/-- A colouring on S with outgoing edges reading values from q. -/
def OnPiece (G : Frame V) (S : Finset V) (c q : V → Hue) : Prop :=
  let f := fun v => if v ∈ S then c v else q v
  ∀ x ∈ S, (∀ y ∈ G.nb x, f x ≠ f y) ∧ G.Local f x

/-- A bridge branch accepts a finite colour at a, apart from a ban f.
It allows a single change on each of the other contact vertices. -/
structure Flexible (G : Frame V) (S : Finset V) (r a : V)
    (c alt : V → Hue) (f : Hue) : Prop where
  root : c r = topHue
  ban : f ≠ topHue
  tips : ∀ z ∈ G.cutTips S, z ≠ r → c z ≠ topHue ∧ alt z ≠ topHue ∧ c z ≠ alt z
  works : ∀ q : V → Hue, q a ≠ topHue → q a ≠ f →
    (∀ z ∈ G.cutTips S, z ≠ r → ∀ w ∈ G.nb z \ S, q w ≠ topHue →
      q w = alt z ∧ ∀ w' ∈ G.nb z \ S, w' ≠ w → q w' = topHue) → G.OnPiece S c q

/-- All components outside a chosen block, indexed by their attachment vertices. -/
structure Branches (H : Frame V) (Z : Finset V) where
  root : V → V
  part : V → Finset V
  bridge : ∀ u ∈ H.cutTips Z, H.Bridge (part u) (root u) u
  away : ∀ u ∈ H.cutTips Z, Disjoint Z (part u)
  separate : ∀ u ∈ H.cutTips Z, ∀ v ∈ H.cutTips Z, u ≠ v → Disjoint (part u) (part v)
  cover : H.verts = Z ∪ (H.cutTips Z).biUnion part

end Chroma.Frame
end

/- PortPlan -/
section
namespace Chroma.PortAtlas

/-- A numbered attachment of a block and up to two branches to a moving region.
The number of slots is the type of region, four, five, or six. -/
structure Plan where
  r : ℕ
  roots : List ℕ
  slots : List ℕ
deriving DecidableEq

def Plan.b (l : Plan) := l.slots.length
def Plan.atSlot (l : Plan) (i : ℕ) := l.slots[i]?.getD 0
def Plan.atRoot (l : Plan) (i : ℕ) := l.roots[i]?.getD 0
def Plan.active (l : Plan) (k : ℕ) : List ℕ :=
  ((l.slots.drop (2*k)).take 2).filter fun j => j < l.r

def digit3 (z i : ℕ) := z / 3^i % 3

/-- Assignment to the internal neighbours of the exit vertices. The single
port of a triangular region records the forbidden colour instead. -/
structure Interface where
  tone : List ℕ
  marks : ℕ
deriving DecidableEq

def Interface.val (t : Interface) (i : ℕ) := t.tone[i]?.getD 0

end Chroma.PortAtlas
end

/- PortDisk -/
section
namespace Chroma.PortAtlas

def rows40 : List Interface :=
  [⟨[1,0],1⟩,
   ⟨[2,0],1⟩]

def rows41 : List Interface :=
  [⟨[0,1],1⟩,
   ⟨[0,2],1⟩]

def rows60 : List Interface :=
  [⟨[1,0,0],8⟩,
   ⟨[1,0,1],18⟩,
   ⟨[1,0,2],4⟩,
   ⟨[1,1,0],33⟩,
   ⟨[1,1,2],64⟩,
   ⟨[1,2,0],4⟩,
   ⟨[1,2,1],64⟩,
   ⟨[1,2,2],68⟩,
   ⟨[2,0,0],8⟩,
   ⟨[2,0,1],4⟩,
   ⟨[2,0,2],18⟩,
   ⟨[2,1,0],4⟩,
   ⟨[2,1,1],68⟩,
   ⟨[2,1,2],64⟩,
   ⟨[2,2,0],33⟩,
   ⟨[2,2,1],64⟩]

def rows61 : List Interface :=
  [⟨[0,1,0],2⟩,
   ⟨[0,1,1],12⟩,
   ⟨[0,1,2],16⟩,
   ⟨[0,2,0],2⟩,
   ⟨[0,2,1],16⟩,
   ⟨[0,2,2],12⟩,
   ⟨[1,1,0],33⟩,
   ⟨[1,1,2],64⟩,
   ⟨[1,2,0],16⟩,
   ⟨[1,2,1],80⟩,
   ⟨[1,2,2],64⟩,
   ⟨[2,1,0],16⟩,
   ⟨[2,1,1],64⟩,
   ⟨[2,1,2],80⟩,
   ⟨[2,2,0],33⟩,
   ⟨[2,2,1],64⟩]

def rows62 : List Interface :=
  [⟨[0,0,1],1⟩,
   ⟨[0,0,2],1⟩,
   ⟨[0,1,1],12⟩,
   ⟨[0,1,2],32⟩,
   ⟨[0,2,1],32⟩,
   ⟨[0,2,2],12⟩,
   ⟨[1,0,1],18⟩,
   ⟨[1,0,2],32⟩,
   ⟨[1,1,2],96⟩,
   ⟨[1,2,1],64⟩,
   ⟨[1,2,2],64⟩,
   ⟨[2,0,1],32⟩,
   ⟨[2,0,2],18⟩,
   ⟨[2,1,1],64⟩,
   ⟨[2,1,2],64⟩,
   ⟨[2,2,1],96⟩]

def rows50 : List Interface :=
  [⟨[1,0,0],25318912⟩,
   ⟨[1,0,1],9450596⟩,
   ⟨[1,0,2],26220032⟩,
   ⟨[1,1,0],34116888⟩,
   ⟨[1,1,1],40115328⟩,
   ⟨[1,1,2],38343811⟩,
   ⟨[1,2,0],42075432⟩,
   ⟨[1,2,1],44308584⟩,
   ⟨[1,2,2],44440896⟩,
   ⟨[2,0,0],25318912⟩,
   ⟨[2,0,1],26220032⟩,
   ⟨[2,0,2],9450596⟩,
   ⟨[2,1,0],42075432⟩,
   ⟨[2,1,1],44440896⟩,
   ⟨[2,1,2],44308584⟩,
   ⟨[2,2,0],34116888⟩,
   ⟨[2,2,1],38343811⟩,
   ⟨[2,2,2],40115328⟩]

def rows51 : List Interface :=
  [⟨[0,1,0],26228768⟩,
   ⟨[0,1,1],16931396⟩,
   ⟨[0,1,2],25303072⟩,
   ⟨[0,2,0],26228768⟩,
   ⟨[0,2,1],25303072⟩,
   ⟨[0,2,2],16931396⟩,
   ⟨[1,1,0],33659272⟩,
   ⟨[1,1,1],40115216⟩,
   ⟨[1,1,2],38344723⟩,
   ⟨[1,2,0],51383048⟩,
   ⟨[1,2,1],53746700⟩,
   ⟨[1,2,2],52696836⟩,
   ⟨[2,1,0],51383048⟩,
   ⟨[2,1,1],52696836⟩,
   ⟨[2,1,2],53746700⟩,
   ⟨[2,2,0],33659272⟩,
   ⟨[2,2,1],38344723⟩,
   ⟨[2,2,2],40115216⟩]

def rows52 : List Interface :=
  [⟨[0,0,1],4227072⟩,
   ⟨[0,0,2],4227072⟩,
   ⟨[0,1,1],64⟩,
   ⟨[0,1,2],8421504⟩,
   ⟨[0,1,3],8388608⟩,
   ⟨[0,2,1],8421504⟩,
   ⟨[0,2,2],64⟩,
   ⟨[0,2,3],8388608⟩,
   ⟨[1,0,1],4⟩,
   ⟨[1,0,2],16810000⟩,
   ⟨[1,0,3],16777216⟩,
   ⟨[1,1,1],33554432⟩,
   ⟨[1,1,2],33587744⟩,
   ⟨[1,1,3],33555240⟩,
   ⟨[1,2,1],33562632⟩,
   ⟨[1,2,2],33571072⟩,
   ⟨[1,2,3],33555240⟩,
   ⟨[2,0,1],16810000⟩,
   ⟨[2,0,2],4⟩,
   ⟨[2,0,3],16777216⟩,
   ⟨[2,1,1],33571072⟩,
   ⟨[2,1,2],33562632⟩,
   ⟨[2,1,3],33555240⟩,
   ⟨[2,2,1],33587744⟩,
   ⟨[2,2,2],33554432⟩,
   ⟨[2,2,3],33555240⟩]

def diskRows (b k : ℕ) : List Interface :=
  match b,k with
  | 4,0 => rows40
  | 4,1 => rows41
  | 6,0 => rows60
  | 6,1 => rows61
  | 6,2 => rows62
  | 5,0 => rows50
  | 5,1 => rows51
  | 5,2 => rows52
  | _,_ => []

def marks (b : ℕ) : List (List ℕ) :=
  match b with
  | 4 => [[2]]
  | 6 => [[0,0,1],[0,1,0],[0,1,1],[1,0,0],[1,0,1],[1,1,0],[1,1,1]]
  | 5 => [[0,0,0,0,1],[0,0,0,1,0],[0,0,1,0,0],[0,0,1,0,1],[0,0,1,1,0],[0,0,1,1,1],[0,1,0,0,0],[0,1,0,0,1],[0,1,0,1,0],[0,1,0,1,1],[0,1,1,0,1],[0,1,1,1,0],[0,1,1,1,1],[1,0,0,0,1],[1,0,0,1,0],[1,0,0,1,1],[1,0,1,0,0],[1,0,1,0,1],[1,0,1,1,1],[1,1,0,0,0],[1,1,0,1,0],[1,1,0,1,1],[1,1,1,0,0],[1,1,1,0,1],[1,1,1,1,0],[1,1,1,1,1]]
  | _ => []

def outColor (k i : ℕ) : Hue := if i = k then 0 else topHue

def Ready (b k : ℕ) (t : Interface) (c : ℕ → Hue) : Prop :=
  (∀ i < b, c i ≠ outColor k (i/2)) ∧
  (∀ j < b/2, ((c (2*j)).val + (c (2*j+1)).val + t.val j) % 3 ≠ 0) ∧
  (b = 5 → (c 4).val % 3 ≠ t.val 2 % 3)
end Chroma.PortAtlas
end

/- PortPlans -/
section
namespace Chroma.PortAtlas

def plans42 : List Plan :=
  [⟨4,[],[0,1,2,3]⟩,
   ⟨4,[],[0,2,1,3]⟩,
   ⟨4,[],[0,3,1,2]⟩]

def plans41 : List Plan :=
  [⟨4,[0],[1,2,3,4,4,4]⟩,
   ⟨4,[0],[1,3,2,4,4,4]⟩,
   ⟨4,[0],[1,4,2,3,4,4]⟩,
   ⟨4,[0],[1,4,2,4,3,4]⟩,
   ⟨4,[1],[0,2,3,4,4,4]⟩,
   ⟨4,[1],[0,3,2,4,4,4]⟩,
   ⟨4,[1],[0,4,2,3,4,4]⟩,
   ⟨4,[1],[0,4,2,4,3,4]⟩,
   ⟨4,[2],[0,1,3,4,4,4]⟩,
   ⟨4,[2],[0,3,1,4,4,4]⟩,
   ⟨4,[2],[0,4,1,3,4,4]⟩,
   ⟨4,[2],[0,4,1,4,3,4]⟩,
   ⟨4,[3],[0,1,2,4,4,4]⟩,
   ⟨4,[3],[0,2,1,4,4,4]⟩,
   ⟨4,[3],[0,4,1,2,4,4]⟩,
   ⟨4,[3],[0,4,1,4,2,4]⟩,
   ⟨4,[0,1],[2,3,4,5,4,5]⟩,
   ⟨4,[0,1],[2,4,3,5,4,5]⟩,
   ⟨4,[0,1],[2,5,3,4,4,5]⟩,
   ⟨4,[0,2],[1,3,4,5,4,5]⟩,
   ⟨4,[0,2],[1,4,3,5,4,5]⟩,
   ⟨4,[0,2],[1,5,3,4,4,5]⟩,
   ⟨4,[0,3],[1,2,4,5,4,5]⟩,
   ⟨4,[0,3],[1,4,2,5,4,5]⟩,
   ⟨4,[0,3],[1,5,2,4,4,5]⟩,
   ⟨4,[1,2],[0,3,4,5,4,5]⟩,
   ⟨4,[1,2],[0,4,3,5,4,5]⟩,
   ⟨4,[1,2],[0,5,3,4,4,5]⟩,
   ⟨4,[1,3],[0,2,4,5,4,5]⟩,
   ⟨4,[1,3],[0,4,2,5,4,5]⟩,
   ⟨4,[1,3],[0,5,2,4,4,5]⟩,
   ⟨4,[2,3],[0,1,4,5,4,5]⟩,
   ⟨4,[2,3],[0,4,1,5,4,5]⟩,
   ⟨4,[2,3],[0,5,1,4,4,5]⟩,
   ⟨4,[0],[1,2,3,4,4]⟩,
   ⟨4,[0],[1,2,4,4,3]⟩,
   ⟨4,[0],[1,3,2,4,4]⟩,
   ⟨4,[0],[1,3,4,4,2]⟩,
   ⟨4,[0],[1,4,2,3,4]⟩,
   ⟨4,[0],[1,4,2,4,3]⟩,
   ⟨4,[0],[1,4,3,4,2]⟩,
   ⟨4,[0],[2,3,4,4,1]⟩,
   ⟨4,[0],[2,4,3,4,1]⟩,
   ⟨4,[1],[0,2,3,4,4]⟩,
   ⟨4,[1],[0,2,4,4,3]⟩,
   ⟨4,[1],[0,3,2,4,4]⟩,
   ⟨4,[1],[0,3,4,4,2]⟩,
   ⟨4,[1],[0,4,2,3,4]⟩,
   ⟨4,[1],[0,4,2,4,3]⟩,
   ⟨4,[1],[0,4,3,4,2]⟩,
   ⟨4,[1],[2,3,4,4,0]⟩,
   ⟨4,[1],[2,4,3,4,0]⟩,
   ⟨4,[2],[0,1,3,4,4]⟩,
   ⟨4,[2],[0,1,4,4,3]⟩,
   ⟨4,[2],[0,3,1,4,4]⟩,
   ⟨4,[2],[0,3,4,4,1]⟩,
   ⟨4,[2],[0,4,1,3,4]⟩,
   ⟨4,[2],[0,4,1,4,3]⟩,
   ⟨4,[2],[0,4,3,4,1]⟩,
   ⟨4,[2],[1,3,4,4,0]⟩,
   ⟨4,[2],[1,4,3,4,0]⟩,
   ⟨4,[3],[0,1,2,4,4]⟩,
   ⟨4,[3],[0,1,4,4,2]⟩,
   ⟨4,[3],[0,2,1,4,4]⟩,
   ⟨4,[3],[0,2,4,4,1]⟩,
   ⟨4,[3],[0,4,1,2,4]⟩,
   ⟨4,[3],[0,4,1,4,2]⟩,
   ⟨4,[3],[0,4,2,4,1]⟩,
   ⟨4,[3],[1,2,4,4,0]⟩,
   ⟨4,[3],[1,4,2,4,0]⟩]

def plans51 : List Plan :=
  [⟨5,[0],[1,2,3,4,5,5]⟩,
   ⟨5,[0],[1,2,3,5,4,5]⟩,
   ⟨5,[0],[1,3,2,4,5,5]⟩,
   ⟨5,[0],[1,3,2,5,4,5]⟩,
   ⟨5,[0],[1,4,2,3,5,5]⟩,
   ⟨5,[0],[1,4,2,5,3,5]⟩,
   ⟨5,[0],[1,5,2,3,4,5]⟩,
   ⟨5,[0],[1,5,2,4,3,5]⟩,
   ⟨5,[0],[1,5,2,5,3,4]⟩,
   ⟨5,[1],[0,2,3,4,5,5]⟩,
   ⟨5,[1],[0,2,3,5,4,5]⟩,
   ⟨5,[1],[0,3,2,4,5,5]⟩,
   ⟨5,[1],[0,3,2,5,4,5]⟩,
   ⟨5,[1],[0,4,2,3,5,5]⟩,
   ⟨5,[1],[0,4,2,5,3,5]⟩,
   ⟨5,[1],[0,5,2,3,4,5]⟩,
   ⟨5,[1],[0,5,2,4,3,5]⟩,
   ⟨5,[1],[0,5,2,5,3,4]⟩,
   ⟨5,[2],[0,1,3,4,5,5]⟩,
   ⟨5,[2],[0,1,3,5,4,5]⟩,
   ⟨5,[2],[0,3,1,4,5,5]⟩,
   ⟨5,[2],[0,3,1,5,4,5]⟩,
   ⟨5,[2],[0,4,1,3,5,5]⟩,
   ⟨5,[2],[0,4,1,5,3,5]⟩,
   ⟨5,[2],[0,5,1,3,4,5]⟩,
   ⟨5,[2],[0,5,1,4,3,5]⟩,
   ⟨5,[2],[0,5,1,5,3,4]⟩,
   ⟨5,[3],[0,1,2,4,5,5]⟩,
   ⟨5,[3],[0,1,2,5,4,5]⟩,
   ⟨5,[3],[0,2,1,4,5,5]⟩,
   ⟨5,[3],[0,2,1,5,4,5]⟩,
   ⟨5,[3],[0,4,1,2,5,5]⟩,
   ⟨5,[3],[0,4,1,5,2,5]⟩,
   ⟨5,[3],[0,5,1,2,4,5]⟩,
   ⟨5,[3],[0,5,1,4,2,5]⟩,
   ⟨5,[3],[0,5,1,5,2,4]⟩,
   ⟨5,[4],[0,1,2,3,5,5]⟩,
   ⟨5,[4],[0,1,2,5,3,5]⟩,
   ⟨5,[4],[0,2,1,3,5,5]⟩,
   ⟨5,[4],[0,2,1,5,3,5]⟩,
   ⟨5,[4],[0,3,1,2,5,5]⟩,
   ⟨5,[4],[0,3,1,5,2,5]⟩,
   ⟨5,[4],[0,5,1,2,3,5]⟩,
   ⟨5,[4],[0,5,1,3,2,5]⟩,
   ⟨5,[4],[0,5,1,5,2,3]⟩,
   ⟨5,[],[0,1,2,3,4]⟩,
   ⟨5,[],[0,1,2,4,3]⟩,
   ⟨5,[],[0,1,3,4,2]⟩,
   ⟨5,[],[0,2,1,3,4]⟩,
   ⟨5,[],[0,2,1,4,3]⟩,
   ⟨5,[],[0,2,3,4,1]⟩,
   ⟨5,[],[0,3,1,2,4]⟩,
   ⟨5,[],[0,3,1,4,2]⟩,
   ⟨5,[],[0,3,2,4,1]⟩,
   ⟨5,[],[0,4,1,2,3]⟩,
   ⟨5,[],[0,4,1,3,2]⟩,
   ⟨5,[],[0,4,2,3,1]⟩,
   ⟨5,[],[1,2,3,4,0]⟩,
   ⟨5,[],[1,3,2,4,0]⟩,
   ⟨5,[],[1,4,2,3,0]⟩]

def plans61 : List Plan :=
  [⟨6,[],[0,1,2,3,4,5]⟩,
   ⟨6,[],[0,1,2,4,3,5]⟩,
   ⟨6,[],[0,1,2,5,3,4]⟩,
   ⟨6,[],[0,2,1,3,4,5]⟩,
   ⟨6,[],[0,2,1,4,3,5]⟩,
   ⟨6,[],[0,2,1,5,3,4]⟩,
   ⟨6,[],[0,3,1,2,4,5]⟩,
   ⟨6,[],[0,3,1,4,2,5]⟩,
   ⟨6,[],[0,3,1,5,2,4]⟩,
   ⟨6,[],[0,4,1,2,3,5]⟩,
   ⟨6,[],[0,4,1,3,2,5]⟩,
   ⟨6,[],[0,4,1,5,2,3]⟩,
   ⟨6,[],[0,5,1,2,3,4]⟩,
   ⟨6,[],[0,5,1,3,2,4]⟩,
   ⟨6,[],[0,5,1,4,2,3]⟩]

def plans (r d : ℕ) : List Plan :=
  match r, d with
  | 4, 2 => plans42
  | 4, 1 => plans41
  | 5, 1 => plans51
  | 6, 1 => plans61
  | _, _ => []

end Chroma.PortAtlas
end

/- PlanSuccess -/
section
namespace Chroma.PortAtlas

def Plan.extra (l : Plan) : ℕ :=
  if l.roots.isEmpty then 0 else if l.roots.length = 2 then 2 else l.b + 1 - l.r

def Plan.block (l : Plan) := 3 ^ l.r
def Plan.states (l : Plan) := 3 ^ l.extra

/-- A base-three digit names a finite colour, except on the modified slots,
where the digit zero names the top colour. -/
def Plan.port (l : Plan) (k z j : ℕ) : Hue :=
  if digit3 z j = 0 ∧ j ∈ l.active k then topHue
  else ⟨digit3 z j, lt_trans (Nat.mod_lt _ (by decide : 0 < 3)) (by decide)⟩

def Plan.read (l : Plan) (k z : ℕ) (w : ℕ → Hue) (e : ℕ → Equiv.Perm Hue) (i : ℕ) : Hue :=
  if l.atSlot i < l.r then l.port k z (l.atSlot i)
  else e (l.atSlot i - l.r) (w i)

def Plan.Accept (l : Plan) (k z : ℕ) (t : Interface)
    (f w x : ℕ → Hue) (e : ℕ → Equiv.Perm Hue) : Prop :=
  (∀ j < l.roots.length, e j topHue = topHue ∧ e j (f j) ≠ l.port k z (l.atRoot j)) ∧
  (∀ i < l.b, l.r ≤ l.atSlot i → i / 2 = k → e (l.atSlot i - l.r) (x i) = 0) ∧
  Ready l.b k t (l.read k z w e)

/-- Feasibility for every choice of branch colours and alternative neighbours. -/
def Plan.Success (l : Plan) (p : List ℕ) (ws : List Ink) (m : ℕ) : Prop :=
  ∃ k < (l.b + 1) / 2, l.active k ≠ [] ∧
  ∀ f w x : ℕ → Hue, (∀ j < l.roots.length, f j ≠ topHue) →
    (∀ i < l.b, l.r ≤ l.atSlot i → w i ≠ topHue ∧ x i ≠ topHue ∧ w i ≠ x i) →
    ∃ z < l.block, (palette p (activeMask p (l.active k)) ws).testBit z = true ∧
      ∃ t ∈ diskRows l.b k, t.marks.testBit m = true ∧
        ∃ e, l.Accept k z t f w x e

/-- Coefficient code, constant term first, evaluated modulo three. -/
def affineValue (n c w : ℕ) : ℕ :=
  (c % 3 + ∑ i ∈ Finset.range n, digit3 c (i+1) * digit3 w i) % 3

end Chroma.PortAtlas
end

/- PlanBits -/
section
namespace Chroma.PortAtlas

/-- Each of the three slices uses all the assignments of the lower digits. -/
private def prependBits (w a b : ℕ) := a % (1 <<< w) ||| (b <<< w)

private def threeSlices (w a b c : ℕ) := prependBits w a (prependBits w b c)

private structure Slices where
  z : ℕ
  o : ℕ
  t : ℕ

private def Slices.get (s : Slices) (v : ℕ) :=
  if v = 0 then s.z else if v = 1 then s.o else s.t

private def Slices.step (s : Slices) (w a : ℕ) : Slices :=
  let row := fun v => threeSlices w (s.get v)
    (s.get ((v+a) % 3)) (s.get ((v+2*a) % 3))
  ⟨row 0, row 1, row 2⟩

/-- The three entries encode nonvanishing at the three choices of constant term. -/
private def slices (c : ℕ) : ℕ → Slices
  | 0 => ⟨0,1,1⟩
  | n+1 => (slices c n).step (3^n) (digit3 c (n+1))

def nonzeroBits (n c : ℕ) : ℕ := (slices c n).get (c % 3)

/-- Evaluate the argument first so that equal indices share a computed bitset. -/
def bitsetAt (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => f 0
  | k+1 => f (k+1)

theorem bitsetAt_eq (f : ℕ → ℕ) (k : ℕ) : bitsetAt f k = f k := by
  cases k <;> rfl

private def evalForm (n c : ℕ) := bitsetAt (fun i => bitsetAt (nonzeroBits i) c) n

def formBits (n : ℕ) : List ℕ → ℕ
  | [] => (1 <<< (3^n)) - 1
  | c :: cs => evalForm n c &&& formBits n cs

private theorem prependBits_low {r w : ℕ} (hr : r < w) (a b : ℕ) :
    (prependBits w a b).testBit r = a.testBit r := by
  rw [prependBits, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft]
  simp [hr, Nat.not_le.mpr hr]

private theorem prependBits_high (r w a b : ℕ) :
    (prependBits w a b).testBit (r+w) = b.testBit r := by
  rw [prependBits, Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftLeft]
  simp

private theorem Slices.step_bit (s : Slices) (a : ℕ) {w r d v : ℕ}
    (hr : r < w) (hd : d < 3) (hv : v < 3) :
    ((s.step w a).get v).testBit (r + w*d) =
      (s.get ((v+d*a) % 3)).testBit r := by
  have hs : (s.step w a).get v =
      threeSlices w (s.get v) (s.get ((v+a) % 3)) (s.get ((v+2*a) % 3)) := by
    interval_cases v <;> rfl
  rw [hs, threeSlices]
  interval_cases d
  · rw [Nat.mul_zero, Nat.add_zero, Nat.zero_mul, Nat.add_zero,
      Nat.mod_eq_of_lt hv, prependBits_low hr]
  · rw [Nat.mul_one, Nat.one_mul, prependBits_high, prependBits_low hr]
  · rw [Nat.mul_two w, ← Nat.add_assoc, prependBits_high, prependBits_high]

private theorem slices_bit (n c x : ℕ) {v : ℕ} (hv : v < 3) :
    ((slices c n).get v).testBit (x % 3^n) = true ↔
      (v + ∑ i ∈ Finset.range n, digit3 c (i+1) * digit3 x i) % 3 ≠ 0 := by
  induction n generalizing v with
  | zero =>
    simp only [slices, pow_zero, Nat.mod_one, Finset.range_zero, Finset.sum_empty,
      Nat.add_zero]
    interval_cases v <;> decide
  | succ n ih =>
    rw [slices, pow_succ, Nat.mod_mul, Slices.step_bit _
      _ (Nat.mod_lt _ (Nat.pow_pos (by decide))) (Nat.mod_lt _ (by decide)) hv,
      ih (Nat.mod_lt _ (by decide)), Nat.mod_add_mod, Finset.sum_range_succ,
      Nat.mul_comm (x / 3^n % 3), Nat.add_right_comm v, Nat.add_assoc]
    rfl

theorem nonzeroBits_iff {n c x : ℕ} (hx : x < 3^n) :
    (nonzeroBits n c).testBit x = true ↔ affineValue n c x ≠ 0 := by
  have h := slices_bit n c x (Nat.mod_lt c (by decide : 0 < 3))
  rw [Nat.mod_eq_of_lt hx] at h
  exact h

theorem formBits_iff {n x : ℕ} {cs : List ℕ} (hx : x < 3^n) :
    (formBits n cs).testBit x = true ↔ ∀ c ∈ cs, affineValue n c x ≠ 0 := by
  induction cs with
  | nil => simp [formBits, Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one, hx]
  | cons c cs ih =>
    rw [formBits, evalForm, bitsetAt_eq, bitsetAt_eq, Nat.testBit_and, Bool.and_eq_true,
      nonzeroBits_iff hx, ih]
    simp

theorem formBits_lt (n : ℕ) (cs : List ℕ) : formBits n cs < 2^(3^n) := by
  induction cs with
  | nil =>
    rw [formBits, Nat.one_shiftLeft]
    exact Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos
  | cons c cs ih =>
    rw [formBits]
    exact lt_of_le_of_lt Nat.and_le_right ih

end Chroma.PortAtlas
end

/- PlanForms -/
section
namespace Chroma.PortAtlas

namespace Plan

/-- Contacts with two determined neighbours, one determined neighbour,
a modified branch, or a free branch. -/
inductive Contact where
  | pair (i j : ℕ)
  | single (i : ℕ)
  | adjusted (i : ℕ)
  | mixed (i : ℕ)
  | bare
  | away
deriving DecidableEq

def unitCode (i : ℕ) : ℕ := 3 ^ (i+1)

def Contact.fixed (s : Contact) (x : ℕ) : List ℕ :=
  match s with
  | .pair a b => [x % 3 + unitCode a + unitCode b]
  | .single a => [2*x % 3 + unitCode a]
  | .adjusted a => [(1+x) % 3 + unitCode a]
  | _ => []

def Contact.free (s : Contact) : Bool :=
  match s with
  | .mixed _ | .bare => true
  | _ => false

def Contact.offset (s : Contact) (x : ℕ) : ℕ :=
  match s with
  | .mixed _ => 2*x
  | _ => x

def Contact.weight (s : Contact) : ℕ :=
  match s with
  | .mixed i => 2 * unitCode i
  | _ => 0

def changed (l : Plan) (k : ℕ) := l.atSlot (2*k+1)

def others (l : Plan) (k : ℕ) : List ℕ :=
  (List.range l.b).filter fun i => i != 2*k+1 && l.atSlot i == l.changed k

def coord (l : Plan) (k i : ℕ) : ℕ :=
  let a := l.atSlot i
  if a < l.r then a else
  if a = l.changed k then l.r + 1 + (l.others k).idxOf i
  else l.r + l.extra

def contact (l : Plan) (k j : ℕ) : Contact :=
  let a := l.coord k (2*j)
  let b := l.coord k (2*j+1)
  let n := l.r + l.extra
  if l.b ≤ 2*j then .away else
  if j = k ∧ l.r ≤ l.changed k then .adjusted a else
  if l.b = 2*j+1 then (if a < n then .single a else .bare) else
  if a < n then (if b < n then .pair a b else .mixed a)
  else if b < n then .mixed b else .bare

def leftOf (k : ℕ) : ℕ := if k = 0 then 1 else 0
def rightOf (k : ℕ) : ℕ := if k = 2 then 1 else 2

def spare (l : Plan) (k : ℕ) : ℕ := if l.changed k = l.r then 1 else 0

def rootForms (l : Plan) (k : ℕ) : List ℕ :=
  if l.r ≤ l.changed k then
    [unitCode l.r + 2 * unitCode (l.atRoot (l.changed k - l.r))]
  else []

def hallForms (l : Plan) (k : ℕ) (t : Interface) : List ℕ :=
  let i := leftOf k
  let j := rightOf k
  let a := l.contact k i
  let b := l.contact k j
  if l.roots.length = (if l.r ≤ l.changed k then 2 else 1) ∧ a.free ∧ b.free then
    [(a.offset (t.val i) + b.offset (t.val j)) % 3 +
      unitCode (l.atRoot (l.spare k)) + a.weight + b.weight]
  else []

/-- Coefficient codes with the constant at the least significant trit. -/
def forms (l : Plan) (k : ℕ) (t : Interface) : List ℕ :=
  l.rootForms k ++ (l.contact k 0).fixed (t.val 0) ++
    (l.contact k 1).fixed (t.val 1) ++ (l.contact k 2).fixed (t.val 2) ++ l.hallForms k t

def Win (l : Plan) (p : List ℕ) (ws : List Ink) (m : ℕ) : Prop :=
  ∃ k < (l.b + 1) / 2, l.active k ≠ [] ∧
  ∀ u < l.states, ∃ z < l.block,
    (palette p (activeMask p (l.active k)) ws).testBit z = true ∧
    ∃ t ∈ diskRows l.b k, t.marks.testBit m = true ∧
      ∀ c ∈ l.forms k t, affineValue (l.r + l.extra) c (z + l.block * u) ≠ 0
end Plan

end Chroma.PortAtlas
end

/- PlanDigits -/
section
namespace Chroma.PortAtlas.Plan

theorem lowTrit {i r : ℕ} (h : i < r) (z u : ℕ) :
    digit3 (z + 3^r * u) i = digit3 z i := by
  have hd := Nat.pow_dvd_pow 3 (show i + 1 ≤ r from h)
  unfold digit3
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self z, ← pow_succ,
    ← Nat.mod_mod_of_dvd _ hd, Nat.add_mul_mod_self_left, Nat.mod_mod_of_dvd _ hd]

theorem highTrit {z r : ℕ} (h : z < 3^r) (u i : ℕ) :
    digit3 (z + 3^r * u) (r+i) = digit3 u i := by
  unfold digit3
  rw [pow_add, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt h, zero_add]

theorem packTrit (n : ℕ) (c : ℕ → ℕ) :
    ∃ u < 3^n, ∀ i < n, digit3 u i = c i % 3 := by
  induction n generalizing c with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,h⟩ := ih fun i => c (i+1)
    have h0 : c 0 % 3 < 3^1 := Nat.mod_lt _ (by decide)
    refine ⟨c 0 % 3 + 3^1 * u,?_,?_⟩
    · rw [pow_succ]
      norm_num at h0 ⊢
      omega
    · rintro (_ | i) hi
      · rw [lowTrit (by decide : 0 < 1)]
        simp [digit3]
      · rw [Nat.add_comm i 1, highTrit h0, Nat.add_comm 1 i]
        exact h i (Nat.lt_of_succ_lt_succ hi)

private theorem addTrit {i c v : ℕ} (h : digit3 c i + v < 3) (j : ℕ) :
    digit3 (c + 3^i * v) j = digit3 c j + if i = j then v else 0 := by
  have hp : 0 < 3^i := by positivity
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [ite_eq_right hij.ne,add_zero]
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ j from hij)
    unfold digit3 at h ⊢
    rw [pow_add,pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul c,
      ← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul c, Nat.add_mul_div_left _ _ hp]
    congr 2
    omega
  · rw [ite_eq_left rfl]
    unfold digit3 at h ⊢
    rw [Nat.add_mul_div_left _ _ hp]
    omega
  · rw [ite_eq_right hji.ne', add_zero, lowTrit hji]

private def total (n w c : ℕ) :=
  c % 3 + ∑ i ∈ Finset.range n, digit3 c (i+1) * digit3 w i

private theorem raiseTrit {n i c v : ℕ} (hi : i < n)
    (h : digit3 c (i+1) + v < 3) (w : ℕ) :
    total n w (c + unitCode i * v) = total n w c + v * digit3 w i := by
  have hc : (c + unitCode i * v) % 3 = c % 3 := by
    simpa [digit3,unitCode] using lowTrit (by omega : 0 < i+1) c v
  unfold total
  rw [hc,add_assoc]
  simp only [unitCode,addTrit h, Nat.add_right_cancel_iff, add_mul,ite_mul,
    zero_mul,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_range,ite_eq_left hi]

private theorem clearTrit (x i : ℕ) : digit3 (x % 3) (i+1) = 0 := by
  have hx : x % 3 < 3^(i+1) := lt_of_lt_of_le (Nat.mod_lt _ (by decide : 0 < 3))
    (show 3^1 ≤ 3^(i+1) from Nat.pow_le_pow_right (by decide) (by omega))
  simp [digit3,Nat.div_eq_of_lt hx]

private theorem secondClear {i j : ℕ} (x : ℕ) (h : i ≠ j) :
    digit3 (x % 3 + unitCode i) (j+1) = 0 := by
  have hd := addTrit (show digit3 (x % 3) (i+1) + 1 < 3 by rw [clearTrit]; decide) (j+1)
  simpa [unitCode,h,clearTrit] using hd

private theorem thirdClear {i j k : ℕ} (x : ℕ) (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) :
    digit3 (x % 3 + unitCode i + 2 * unitCode j) (k+1) = 0 := by
  have hd := addTrit
    (show digit3 (x % 3 + unitCode i) (j+1) + 2 < 3 by rw [secondClear x h]; decide) (k+1)
  rw [Nat.mul_comm 2]
  exact hd.trans (by rw [secondClear x h', ite_eq_right (by omega : j+1 ≠ k+1)])

private theorem totalSingle {n i : ℕ} (hi : i < n) (x w : ℕ) :
    total n w (x % 3 + unitCode i) = x % 3 + digit3 w i := by
  have h := raiseTrit hi (show digit3 (x % 3) (i+1) + 1 < 3 by rw [clearTrit]; decide) w
  simpa [total, clearTrit] using h

theorem valueSingle {n i : ℕ} (hi : i < n) (x w : ℕ) :
    affineValue n (x % 3 + unitCode i) w = (x + digit3 w i) % 3 := by
  change total _ _ _ % 3 = _
  rw [totalSingle hi]
  omega

theorem valuePair {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) (x w : ℕ) :
    affineValue n (x % 3 + unitCode i + unitCode j) w =
      (x + digit3 w i + digit3 w j) % 3 := by
  have h := raiseTrit hj
    (show digit3 (x % 3 + unitCode i) (j+1) + 1 < 3 by rw [secondClear x hne]; decide) w
  rw [mul_one,one_mul,totalSingle hi] at h
  change total _ _ _ % 3 = _
  rw [h]
  omega

private theorem totalTwo {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) (x w : ℕ) :
    total n w (x % 3 + unitCode i + 2 * unitCode j) =
      x % 3 + digit3 w i + 2 * digit3 w j := by
  rw [Nat.mul_comm 2 (unitCode j),
    raiseTrit hj (by rw [secondClear x hne]; decide), totalSingle hi]

theorem valueTwo {n i j : ℕ} (hi : i < n) (hj : j < n) (hne : i ≠ j) (x w : ℕ) :
    affineValue n (x % 3 + unitCode i + 2 * unitCode j) w =
      (x + digit3 w i + 2 * digit3 w j) % 3 := by
  change total _ _ _ % 3 = _
  rw [totalTwo hi hj hne]
  omega

theorem valueThree {n i j k : ℕ} (hi : i < n) (hj : j < n) (hk : k < n)
    (h : i ≠ j) (h' : i ≠ k) (h'' : j ≠ k) (x w : ℕ) :
    affineValue n (x % 3 + unitCode i + 2 * unitCode j + 2 * unitCode k) w =
      (x + digit3 w i + 2 * digit3 w j + 2 * digit3 w k) % 3 := by
  change total _ _ _ % 3 = _
  rw [Nat.mul_comm 2 (unitCode k),raiseTrit hk (by rw [thirdClear x h h' h'']; decide),
    totalTwo hi hj h]
  omega

end Chroma.PortAtlas.Plan
end

/- PlanHit -/
section
namespace Chroma.PortAtlas

/-- Lowest bit of each of n consecutive w-bit blocks. -/
def rep (w n : ℕ) : ℕ := ((1 <<< (w*n)) - 1) / ((1 <<< w) - 1)

/-- Highest bit of each block. -/
def peak (w n : ℕ) : ℕ := rep w n <<< (w-1)

/-- Fill only the high bit of each nonempty block. In the addition,
each summand omits every high bit, so carries stay inside a block. -/
def occupied (w n x : ℕ) : ℕ :=
  let t := peak w n
  let d := t - rep w n
  (x ||| ((x &&& d) + d)) &&& t

def missed (H Q M S F : ℕ) : ℕ :=
  let x := F &&& (S * rep H (Q*M))
  let bad := peak H (Q*M) ^^^ occupied H (Q*M) x
  occupied (H*Q) M bad

def retainMissing (H Q M : ℕ) (B : List ℕ → ℕ) (left : ℕ) :
    List (List ℕ × ℕ) → ℕ
  | [] => left
  | (a, F) :: cs =>
    bif left == 0 then 0 else retainMissing H Q M B (left &&& missed H Q M (B a) F) cs

/-- The flag at H*Q-1 + H*Q*m is set when every choice of a disk
contact leaves some state without a compatible word. -/
def missing (H Q M : ℕ) (B : List ℕ → ℕ) (cells : List (List ℕ × ℕ)) : ℕ :=
  retainMissing H Q M B (peak (H*Q) M) cells

def Plan.cells (l : Plan) (F : ℕ → ℕ) : List (List ℕ × ℕ) :=
  ((List.range ((l.b + 1)/2)).filter fun k => !(l.active k).isEmpty).map
    fun k => (l.active k, F k)

end Chroma.PortAtlas
end

/- PlanMatrix -/
section
namespace Chroma.PortAtlas

def Plan.mask (l : Plan) (k : ℕ) (t : Interface) : ℕ :=
  formBits (l.r + l.extra) (l.forms k t)

/-- Stretch each marking bit to the low position of a whole block. -/
private def liftMarks (w : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, m => m % 2 + (liftMarks w n (m / 2) <<< w)

private def markStride (w m : ℕ) :=
  bitsetAt (fun x => bitsetAt (fun y => liftMarks x (y.log2 + 1) y) m) w

private def Plan.unionRows (l : Plan) (k : ℕ) : List Interface → ℕ
  | [] => 0
  | t :: ts => l.mask k t * markStride (l.block*l.states) t.marks |||
      l.unionRows k ts

def Plan.matrix (l : Plan) (k : ℕ) := l.unionRows k (diskRows l.b k)

theorem Plan.mask_iff {l : Plan} {k x : ℕ} {t : Interface} (hx : x < l.block * l.states) :
    (l.mask k t).testBit x = true ↔ ∀ c ∈ l.forms k t, affineValue (l.r + l.extra) c x ≠ 0 := by
  exact formBits_iff (by rw [pow_add]; exact hx)

theorem Plan.mask_lt (l : Plan) (k : ℕ) (t : Interface) :
    l.mask k t < 2^(l.block*l.states) := by
  rw [Plan.block, Plan.states, ← pow_add]
  exact formBits_lt _ _

private theorem liftMarks_bit {w x a n y : ℕ} (hx : x < w) (ha : a < 2^w)
    (hy : y < 2^n) (m : ℕ) :
    (a * liftMarks w n y).testBit (x + w*m) = true ↔
      y.testBit m = true ∧ a.testBit x = true := by
  induction n generalizing y m with
  | zero =>
    rw [pow_zero] at hy
    simp [liftMarks, show y = 0 by omega]
  | succ n ih =>
    have hb : a * (y % 2) < 2^w := by
      rcases Nat.mod_two_eq_zero_or_one y with h|h
      · rw [h, Nat.mul_zero]
        exact Nat.two_pow_pos _
      · rw [h, Nat.mul_one]
        exact ha
    rw [liftMarks, Nat.shiftLeft_eq, Nat.mul_add, ← Nat.mul_assoc a _ (2^w),
      Nat.mul_comm _ (2^w), Nat.add_comm (a * _), Nat.testBit_two_pow_mul_add _ hb]
    cases m with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero, ite_eq_left hx, Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one y with h|h <;> simp [h]
    | succ m =>
      rw [Nat.mul_succ, ← Nat.add_assoc, ite_eq_right (by omega), Nat.add_sub_cancel,
        Nat.testBit_succ]
      apply ih
      rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]
      rwa [pow_succ] at hy

private theorem Plan.unionRows_iff {l : Plan} {k x m : ℕ} (ts : List Interface)
    (hx : x < l.block * l.states) :
    (l.unionRows k ts).testBit (x + l.block * l.states * m) = true ↔
      ∃ t ∈ ts, t.marks.testBit m = true ∧
        ∀ c ∈ l.forms k t, affineValue (l.r + l.extra) c x ≠ 0 := by
  induction ts with
  | nil => simp [unionRows]
  | cons t ts ih =>
    rw [unionRows, markStride, bitsetAt_eq, bitsetAt_eq, Nat.testBit_or, Bool.or_eq_true,
      liftMarks_bit hx (l.mask_lt k t) Nat.lt_log2_self, mask_iff hx, ih]
    simp

theorem Plan.matrix_iff {l : Plan} {k x m : ℕ} (hx : x < l.block * l.states) :
    (l.matrix k).testBit (x + l.block * l.states * m) = true ↔
      ∃ t ∈ diskRows l.b k, t.marks.testBit m = true ∧
        ∀ c ∈ l.forms k t, affineValue (l.r + l.extra) c x ≠ 0 :=
  Plan.unionRows_iff _ hx

theorem Plan.matrix_iff_cell {l : Plan} {k z u m : ℕ} (hz : z < l.block) (hu : u < l.states) :
    (l.matrix k).testBit (z + l.block * (u + l.states * m)) = true ↔
      ∃ t ∈ diskRows l.b k, t.marks.testBit m = true ∧
        ∀ c ∈ l.forms k t, affineValue (l.r + l.extra) c (z + l.block * u) ≠ 0 := by
  rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc]
  apply Plan.matrix_iff
  have h := Nat.mul_le_mul_left l.block hu
  rw [Nat.mul_succ] at h
  omega

end Chroma.PortAtlas
end

/- PlanBare -/
section
namespace Chroma.PortAtlas

/-- The unique marked spoke meets the arm opposite the root. -/
def barePlans : List (Plan × ℕ) :=
  [(⟨4,[0],[1,4,2,4,3,4]⟩,1),
   (⟨4,[1],[0,4,2,4,3,4]⟩,0),
   (⟨4,[2],[0,4,1,4,3,4]⟩,3),
   (⟨4,[3],[0,4,1,4,2,4]⟩,1)]

end Chroma.PortAtlas
end

/- OSPairActive -/
section
namespace Chroma.PortAtlas

theorem Plan.active_witness {l : Plan} {k : ℕ} (ha : l.active k ≠ []) :
    ∃ i < l.b, i/2 = k ∧ l.atSlot i < l.r := by
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ ha
  obtain ⟨hm,he⟩ := List.mem_filter.mp hx
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hm
  have hj' := hj
  rw [List.length_take,List.length_drop] at hj'
  refine ⟨2*k+j,by unfold Plan.b; omega,by omega,?_⟩
  rw [List.getElem_take,List.getElem_drop,decide_eq_true_eq] at he
  rw [Plan.atSlot,List.getElem?_eq_getElem (by omega)]
  exact he

theorem Plan.active_other {l : Plan} {k i j : ℕ} (ha : l.active k ≠ [])
    (hi : i/2 = k) (hj : j/2 = k) (hne : i ≠ j) (hbr : l.r ≤ l.atSlot i) :
    l.atSlot j < l.r := by
  obtain ⟨z,_,hz,ht⟩ := active_witness ha
  have hzi : z ≠ i := by rintro rfl; omega
  rwa [show j = z by omega]

theorem Plan.active_unique {l : Plan} {k i j : ℕ} (ha : l.active k ≠ [])
    (hi : i/2 = k) (hj : j/2 = k) (hbr : l.r ≤ l.atSlot i) (hbr' : l.r ≤ l.atSlot j) :
    i = j := by
  by_contra e
  exact (active_other ha hi hj e hbr).not_ge hbr'

end Chroma.PortAtlas
end

/- OSPairPlan -/
section
namespace Chroma.PortAtlas
open OS

private def direct (r : ℕ) (z : List ℕ) :=
  (List.range r).filter fun x => !z.contains x

private def attached (r n q : ℕ) :=
  if n = 0 then [] else if n = 1 then List.replicate q r else [r,r,r+1,r+1]

/-- Complete finite checks for the seven admissible combinations of
port count, branch count and number of slots belonging to branch zero. -/
private def recorded (r n q : ℕ) : Prop :=
  ∀ z ∈ (List.range r).sublistsLen n,
    let l := direct r z ++ attached r n q
    l.Pairwise (· ≤ ·) ∧
    ∀ w ∈ pairs l.length l,
      (n = 2 → ∀ i < l.length/2, w.getD (2*i) 0 ≠ w.getD (2*i+1) 0) →
      (⟨r,z,w⟩ : Plan) ∈ plans r (if l.length = 4 then 2 else 1)

private theorem entry400 : recorded 4 0 0 := by unfold recorded; decide +kernel
private theorem entry412 : recorded 4 1 2 := by unfold recorded; decide +kernel
private theorem entry413 : recorded 4 1 3 := by unfold recorded; decide +kernel
private theorem entry422 : recorded 4 2 2 := by unfold recorded; decide +kernel
private theorem entry500 : recorded 5 0 0 := by unfold recorded; decide +kernel
private theorem entry512 : recorded 5 1 2 := by unfold recorded; decide +kernel
private theorem entry600 : recorded 6 0 0 := by unfold recorded; decide +kernel

private theorem ordered_roots {r : ℕ} {z : List ℕ}
    (hs : z.Pairwise (· < ·)) (hm : ∀ x ∈ z, x < r) :
    z.Sublist (List.range r) ∧ z.length + (direct r z).length = r := by
  have hp : z.Perm ((List.range r).filter z.contains) := by
    rw [List.perm_ext_iff_of_nodup hs.nodup (List.nodup_range.filter _)]
    intro x
    simp only [List.mem_filter,List.mem_range,List.contains_iff_mem]
    exact ⟨fun h => ⟨hm x h,h⟩,And.right⟩
  have he := hp.eq_of_pairwise (fun _ _ _ _ h h' => Nat.le_antisymm h.le h'.le)
    hs (List.pairwise_lt_range.filter _)
  have hl := (List.filter_append_perm z.contains (List.range r)).length_eq
  rw [List.length_append,List.length_range,← he] at hl
  exact ⟨he.symm ▸ List.filter_sublist,hl⟩

private theorem direct_count (r : ℕ) (z : List ℕ) (v : ℕ) :
    (direct r z).count v = if v < r ∧ v ∉ z then 1 else 0 := by
  by_cases h : v ∈ z
  · have hn : v ∉ direct r z := by simp [direct,h]
    simp [List.count_eq_zero.mpr hn,h]
  unfold direct
  rw [List.count_filter (by simp [h]),List.count_range]
  simp [h]

private theorem slot_perm {l : Plan}
    (hn : l.roots.length ≤ 2)
    (hslot : ∀ v ∈ l.slots, v < l.r + l.roots.length)
    (hcount : ∀ v < l.r, l.slots.count v = if v ∈ l.roots then 0 else 1)
    (hbranch : ∀ j < l.roots.length, 2 ≤ l.slots.count (l.r+j) ∧
      l.slots.count (l.r+j) ≤ 3 ∧ (l.roots.length = 2 → l.slots.count (l.r+j) = 2)) :
    l.slots.Perm (direct l.r l.roots ++ attached l.r l.roots.length (l.slots.count l.r)) := by
  have ho (v : ℕ) (hv : l.r + l.roots.length ≤ v) : l.slots.count v = 0 :=
    List.count_eq_zero.mpr fun e => hv.not_gt (hslot v e)
  apply List.perm_iff_count.mpr
  intro v
  rw [List.count_append,direct_count]
  by_cases h : v < l.r
  · have hm : v ∉ attached l.r l.roots.length (l.slots.count l.r) := by
      unfold attached
      split_ifs <;> simp [h.ne,show v ≠ l.r+1 by omega]
    rw [hcount v h,List.count_eq_zero.mpr hm,Nat.add_zero]
    split_ifs <;> simp_all only [not_true_eq_false,not_false_eq_true,and_self]
  rw [ite_eq_right (fun e => h e.1),Nat.zero_add]
  rcases (show l.roots.length = 0 ∨ l.roots.length = 1 ∨ l.roots.length = 2 by omega)
    with e|e|e
  · rw [ho v (by omega),attached,ite_eq_left e,List.count_nil]
  · rw [attached,ite_eq_right (by omega),ite_eq_left e]
    simp only [List.count_replicate,beq_iff_eq]
    by_cases t : l.r = v
    · rw [ite_eq_left t,← t]
    rw [ite_eq_right t,ho v (by omega)]
  rw [attached,ite_eq_right (by omega),ite_eq_right (by omega)]
  by_cases h₁ : v = l.r
  · subst v
    have hq : l.slots.count l.r = 2 := (hbranch 0 (by omega)).2.2 e
    rw [hq]
    simp
  by_cases h₂ : v = l.r + 1
  · subst v
    rw [(hbranch 1 (by omega)).2.2 e]
    simp
  rw [ho v (by omega)]
  exact (List.count_eq_zero.mpr (by simp [h₁,h₂])).symm

private theorem recorded_of_counts {r b n q : ℕ}
    (hr : 4 ≤ r) (hrb : r ≤ b) (hb : b ≤ 6) (hn : n ≤ 2)
    (hl : b + n = r + (attached r n q).length)
    (h₀ : n = 0 → q = 0) (h₁ : n = 1 → 2 ≤ q ∧ q ≤ 3) (h₂ : n = 2 → q = 2) :
    recorded r n q := by
  have := hrb.trans hb
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with e|e|e
  · rw [h₀ e,e]
    rcases (show r = 4 ∨ r = 5 ∨ r = 6 by omega) with e|e|e
    · rw [e]
      exact entry400
    · rw [e]
      exact entry500
    · rw [e]
      exact entry600
  · have hc := h₁ e
    rw [e] at hl ⊢
    simp [attached] at hl
    by_cases hq : q = 2
    · rw [hq]
      rcases (show r = 4 ∨ r = 5 by omega) with he|he
      · rw [he]
        exact entry412
      rw [he]
      exact entry512
    rw [show q = 3 by omega,show r = 4 by omega]
    exact entry413
  · have hc := h₂ e
    rw [e] at hl ⊢
    simp [attached] at hl
    rw [hc,show r = 4 by omega]
    exact entry422

theorem Plan.mem_plans {l : Plan} {d : ℕ}
    (hr : 4 ≤ l.r) (hrb : l.r ≤ l.b) (hb : l.b ≤ 6)
    (hd : d = if l.b = 4 then 2 else 1)
    (hroot : l.roots.Pairwise (· < ·)) (hsmall : ∀ v ∈ l.roots, v < l.r)
    (hn : l.roots.length ≤ 2)
    (hslot : ∀ v ∈ l.slots, v < l.r + l.roots.length)
    (hcount : ∀ v < l.r, l.slots.count v = if v ∈ l.roots then 0 else 1)
    (hbranch : ∀ j < l.roots.length, 2 ≤ l.slots.count (l.r+j) ∧
      l.slots.count (l.r+j) ≤ 3 ∧ (l.roots.length = 2 → l.slots.count (l.r+j) = 2))
    (hdiff : l.roots.length = 2 → ∀ i < l.b/2, l.atSlot (2*i) ≠ l.atSlot (2*i+1))
    (hinner : ∀ i < l.b/2, l.atSlot (2*i) ≤ l.atSlot (2*i+1))
    (hlex : ∀ i j, i < j → j < l.b/2 → l.atSlot (2*i) < l.atSlot (2*j) ∨
      (l.atSlot (2*i) = l.atSlot (2*j) ∧ l.atSlot (2*i+1) ≤ l.atSlot (2*j+1))) :
    l ∈ plans l.r d := by
  obtain ⟨hsub,hcard⟩ := ordered_roots hroot hsmall
  have hp := slot_perm hn hslot hcount hbranch
  have ht : l.b + l.roots.length =
      l.r + (attached l.r l.roots.length (l.slots.count l.r)).length := by
    rw [Plan.b,hp.length_eq,List.length_append]
    omega
  have book := recorded_of_counts hr hrb hb hn ht
    (fun e => List.count_eq_zero.mpr fun h => by have := hslot _ h; omega)
    (fun e => ⟨(hbranch 0 (by omega)).1,(hbranch 0 (by omega)).2.1⟩)
    (fun e => (hbranch 0 (by omega)).2.2 e)
  obtain ⟨hs,hcover⟩ := book l.roots (List.mem_sublistsLen.mpr ⟨hsub,rfl⟩)
  have hm := ordered_pairs (b := l.b) ⟨hr.trans hrb,hb⟩ rfl hp hs hinner (by
    intro i j hij hj
    exact (hlex i j hij hj).elim Nat.le_of_lt (fun h => h.1.le))
  rw [← hp.length_eq] at hcover
  subst d
  exact hcover l.slots hm hdiff

end Chroma.PortAtlas
end

/- PlanStructure -/
section
namespace Chroma.PortAtlas.Plan

abbrev Selected (l : Plan) (k : ℕ) := l.r ≤ l.changed k

def target (l : Plan) (k : ℕ) := l.changed k - l.r

/-- The slot is supplied by a trit, either from an ordinary port or
from an output of the chosen branch away from the changed contact. -/
abbrev FromTrit (l : Plan) (k i a : ℕ) : Prop :=
  a < l.r + l.extra ∧
  (l.atSlot i < l.r ∧ a = l.atSlot i ∨
    l.Selected k ∧ l.atSlot i = l.changed k ∧ i ∈ l.others k ∧
    a = l.r + 1 + (l.others k).idxOf i)

abbrev Out (l : Plan) (i h : ℕ) : Prop :=
  i < l.b ∧ l.r ≤ l.atSlot i ∧ l.atSlot i - l.r = h

def Fixed (l : Plan) (k j : ℕ) : Contact → Prop
  | .away => l.b ≤ 2*j
  | .pair x y => l.FromTrit k (2*j) x ∧ l.FromTrit k (2*j+1) y ∧ x ≠ y ∧ 2*j+1 < l.b
  | .single x => l.FromTrit k (2*j) x ∧ 2*j+1 = l.b
  | .adjusted x => l.FromTrit k (2*j) x ∧ j = k ∧ l.Selected k ∧ 2*j+1 < l.b
  | _ => False

instance (l : Plan) (k j : ℕ) (c : Contact) : Decidable (l.Fixed k j c) := by
  cases c <;> unfold Fixed <;> infer_instance

def Free (l : Plan) (k j : ℕ) : Contact → Prop
  | .bare => l.Out (2*j) (l.spare k) ∧
      (2*j+1 = l.b ∨ l.Out (2*j+1) (l.spare k))
  | .mixed x => 2*j+1 < l.b ∧
      ((l.FromTrit k (2*j) x ∧ l.Out (2*j+1) (l.spare k)) ∨
       (l.Out (2*j) (l.spare k) ∧ l.FromTrit k (2*j+1) x))
  | _ => False

instance (l : Plan) (k j : ℕ) (c : Contact) : Decidable (l.Free k j c) := by
  cases c <;> unfold Free <;> infer_instance

def Separate (u : ℕ) : Contact → Contact → Prop
  | .mixed a, .mixed b => u ≠ a ∧ u ≠ b ∧ a ≠ b
  | .mixed a, _ | _, .mixed a => u ≠ a
  | _, _ => True

instance (u : ℕ) (a b : Contact) : Decidable (Separate u a b) := by
  cases a <;> cases b <;> unfold Separate <;> infer_instance

abbrev Crossed (l : Plan) (j : ℕ) : Prop :=
  l.Out (2*j) 0 ∧ l.Out (2*j+1) 1

abbrev Rooted (l : Plan) (k h : ℕ) : Prop := l.Selected k ∧ h = l.target k

abbrev NoSpare (l : Plan) (k i j : ℕ) : Prop :=
  (∀ h < l.roots.length, l.Rooted k h) ∧
    l.Fixed k i (l.contact k i) ∧ l.Fixed k j (l.contact k j)

abbrev OneSpare (l : Plan) (k i j : ℕ) : Prop :=
  l.roots.length = (if l.Selected k then 2 else 1) ∧ l.spare k < l.roots.length ∧
    (l.Selected k → l.target k ≠ l.spare k) ∧
    (∀ h < l.roots.length, h = l.spare k ∨ l.Rooted k h) ∧
    Separate (l.atRoot (l.spare k)) (l.contact k i) (l.contact k j) ∧
    (l.Fixed k i (l.contact k i) ∨ l.Free k i (l.contact k i)) ∧
    (l.Fixed k j (l.contact k j) ∨ l.Free k j (l.contact k j))

abbrev TwoSpare (l : Plan) (k i j : ℕ) : Prop :=
  ¬ l.Selected k ∧ l.roots.length = 2 ∧ l.Crossed i ∧ l.Crossed j

abbrev Placement (l : Plan) (k : ℕ) : Prop :=
  l.NoSpare k (leftOf k) (rightOf k) ∨
    l.OneSpare k (leftOf k) (rightOf k) ∨ l.TwoSpare k (leftOf k) (rightOf k)

abbrev PortData (l : Plan) (k : ℕ) : Prop :=
  (∀ h < l.roots.length, l.atRoot h < l.r ∧ l.atRoot h ∉ l.active k) ∧
    (∀ i < l.b, (l.atSlot i < l.r → (l.atSlot i ∈ l.active k ↔ i / 2 = k)) ∧
      (l.r ≤ l.atSlot i → l.atSlot i - l.r < l.roots.length ∧ (i / 2 = k → i = 2*k+1)))

instance (l : Plan) (k : ℕ) : Decidable (l.PortData k) := by
  unfold PortData
  exact instDecidableAnd

abbrev Dimensions (l : Plan) (k : ℕ) : Prop :=
  l.b ≤ 6 ∧ k < 3 ∧
    (l.Selected k → 2*k+1 < l.b ∧ l.target k < l.roots.length ∧
      (l.others k).length < l.extra)

structure Structured (l : Plan) (k : ℕ) : Prop where
  dims : l.Dimensions k
  ports : l.PortData k
  fixed : l.Fixed k k (l.contact k k)
  branches : l.Placement k

def inspect (l : Plan) (k : ℕ) : Bool :=
  decide (l.Dimensions k) && decide (l.PortData k) &&
    decide (l.Fixed k k (l.contact k k)) && decide (l.Placement k)

theorem sound_inspect {l : Plan} {k : ℕ} (h : l.inspect k = true) : l.Structured k := by
  simp only [inspect, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

def regular (l : Plan) : Bool :=
  (List.range ((l.b+1)/2)).all fun k => (l.active k).isEmpty || l.inspect k

end Chroma.PortAtlas.Plan
end

/- HitMask -/
section
namespace Chroma.PortAtlas

private theorem rep_step {w : ℕ} (hw : 0 < w) (n : ℕ) :
    rep w (n+1) = 1 + 2^w * rep w n := by
  have hp : 0 < 2^w - 1 := by
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hw
    simpa using this
  have hm (i : ℕ) : 2^(w*(i+1)) - 1 = (2^w - 1) + 2^w * (2^(w*i) - 1) := by
    rw [Nat.mul_succ,pow_add,Nat.mul_comm (2^(w*i)),Nat.mul_sub,Nat.mul_one]
    have := Nat.mul_le_mul_left (2^w) (Nat.two_pow_pos (w*i))
    rw [Nat.mul_one] at this
    omega
  have he (i : ℕ) : rep w i * (2^w - 1) = 2^(w*i) - 1 := by
    induction i with
    | zero => simp [rep]
    | succ i ih =>
      have hs : 2^(w*(i+1)) - 1 = (1 + 2^w * rep w i) * (2^w - 1) := by
        rw [hm,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,ih]
      rw [rep,Nat.one_shiftLeft,Nat.one_shiftLeft,hs,Nat.mul_div_cancel _ hp]
  rw [rep,Nat.one_shiftLeft,Nat.one_shiftLeft]
  apply Nat.div_eq_of_eq_mul_left hp
  rw [hm,Nat.add_mul,Nat.one_mul,Nat.mul_assoc,he]

private theorem mul_rep_step {w : ℕ} (hw : 0 < w) (n b : ℕ) :
    b * rep w (n+1) = b + 2^w * (b * rep w n) := by
  rw [rep_step hw,Nat.mul_add,Nat.mul_one,Nat.mul_left_comm]

private theorem head_bit {z w : ℕ} (hz : z < w) (a b : ℕ) :
    (a + 2^w*b).testBit z = a.testBit z := by
  have he := congrArg (fun x : ℕ => x.testBit z) (Nat.add_mul_mod_self_left a (2^w) b)
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true hz,Bool.true_and] using he

theorem mul_rep_bit {w n b i z : ℕ} (hb : b < 2^w) (hi : i < n) (hz : z < w) :
    (b * rep w n).testBit (z+w*i) = b.testBit z := by
  have hw : 0 < w := Nat.zero_lt_of_lt hz
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [mul_rep_step hw]
    cases i with
    | zero => rw [Nat.mul_zero,Nat.add_zero,head_bit hz]
    | succ i =>
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.testBit_div_two_pow,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hb,Nat.zero_add]
      exact ih (Nat.lt_of_succ_lt_succ hi)

private theorem peak_eq (w n : ℕ) : peak w n = 2^(w-1) * rep w n := by
  rw [peak,Nat.shiftLeft_eq,Nat.mul_comm]

theorem peak_bit {w n i : ℕ} (hw : 0 < w) (hi : i < n) :
    (peak w n).testBit (w-1+w*i) = true := by
  have hl : w-1 < w := by omega
  rw [peak_eq,mul_rep_bit (Nat.pow_lt_pow_right (by decide) hl) hi hl,Nat.testBit_two_pow]
  simp

private def liftLow (h n : ℕ) := (2^h-1) * rep (h+1) n
private def liftSum (h n x : ℕ) := (x &&& liftLow h n) + liftLow h n

private theorem low_add_lt (h x : ℕ) : x % 2^h + (2^h-1) < 2^(h+1) := by
  rw [Nat.pow_succ]
  have := Nat.mod_lt x (Nat.two_pow_pos h)
  omega

private theorem liftSum_step (h n x : ℕ) :
    liftSum h (n+1) x = (x % 2^h + (2^h-1)) + 2^(h+1) * liftSum h n (x / 2^(h+1)) := by
  have hl : 2^h-1 < 2^(h+1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos h; omega
  have hs : liftLow h (n+1) = (2^h-1) + 2^(h+1) * liftLow h n :=
    mul_rep_step (Nat.succ_pos h) n _
  have hd : (x &&& liftLow h (n+1)) / 2^(h+1) = x / 2^(h+1) &&& liftLow h n := by
    rw [← Nat.shiftRight_eq_div_pow,Nat.shiftRight_and_distrib,
      Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,hs,
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt hl,Nat.zero_add]
  have hm : (x &&& liftLow h (n+1)) % 2^(h+1) = x % 2^h := by
    rw [Nat.and_mod_two_pow,hs,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hl,
      Nat.and_two_pow_sub_one_eq_mod,Nat.pow_succ,Nat.mod_mul_right_mod]
  have he := Nat.mod_add_div (x &&& liftLow h (n+1)) (2^(h+1))
  rw [hd,hm] at he
  rw [liftSum,← he,hs,liftSum,Nat.mul_add]
  omega

private theorem low_nonempty (h x : ℕ) :
    (x % 2^h + (2^h-1)).testBit h = true ↔ ∃ z < h, x.testBit z = true := by
  have hh := Nat.two_pow_pos h
  have hx := Nat.mod_lt x hh
  by_cases h0 : x % 2^h = 0
  · rw [h0,Nat.zero_add,Nat.testBit_lt_two_pow (by omega)]
    constructor
    · simp
    · rintro ⟨z,hz,hb⟩
      have he := congrArg (fun a : ℕ => a.testBit z) h0
      simp [Nat.testBit_mod_two_pow,hz,hb] at he
  · have he : ∃ z < h, x.testBit z = true := by
      by_contra! hn
      apply h0
      apply Nat.eq_of_testBit_eq
      intro z
      by_cases hz : z < h
      · simp [Nat.testBit_mod_two_pow,hz,hn z hz]
      · simp [Nat.testBit_mod_two_pow,hz]
    rw [show x % 2^h + (2^h-1) = 2^h + (x % 2^h-1) by omega,Nat.testBit_two_pow_add_eq,
      Nat.testBit_lt_two_pow (by omega)]
    exact iff_of_true rfl he

private theorem liftSum_bit {n i : ℕ} (hi : i < n) (h x : ℕ) :
    (liftSum h n x).testBit (h+(h+1)*i) = true ↔
      ∃ z < h, x.testBit (z+(h+1)*i) = true := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    rw [liftSum_step]
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.add_zero,head_bit (Nat.lt_succ_self h),low_nonempty]
    | succ i =>
      rw [Nat.mul_succ,← Nat.add_assoc,← Nat.testBit_div_two_pow,
        Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (low_add_lt h x),
        Nat.zero_add,ih (Nat.lt_of_succ_lt_succ hi)]
      simp only [Nat.testBit_div_two_pow,Nat.add_assoc]

theorem occupied_bit {w n i : ℕ} (hw : 0 < w) (hi : i < n) (x : ℕ) :
    (occupied w n x).testBit (w-1+w*i) = true ↔ ∃ z < w, x.testBit (z+w*i) = true := by
  rw [occupied,Nat.testBit_and,peak_bit hw hi,Bool.and_true,Nat.testBit_or,Bool.or_eq_true]
  cases w with
  | zero => omega
  | succ h =>
    have he : peak (h+1) n - rep (h+1) n = liftLow h n := by
      rw [peak_eq,Nat.add_sub_cancel,liftLow,Nat.sub_mul,Nat.one_mul]
    rw [he]
    change _ ∨ (liftSum h n x).testBit (h+(h+1)*i) = true ↔ _
    rw [liftSum_bit hi]
    constructor
    · rintro (h1|⟨z,hz,hb⟩)
      · exact ⟨h,Nat.lt_succ_self _,h1⟩
      · exact ⟨z,Nat.lt_succ_of_lt hz,hb⟩
    · rintro ⟨z,hz,hb⟩
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hz) with rfl|hz'
      · exact Or.inl hb
      · exact Or.inr ⟨z,hz',hb⟩

end Chroma.PortAtlas
end

/- PlanSample -/
section
namespace Chroma.PortAtlas.Plan

variable {l : Plan} {k : ℕ}

private theorem port_mod (l : Plan) (k z i : ℕ) : digit3 z i = (l.port k z i).val % 3 := by
  unfold port
  split
  · next h => rw [h.1]; rfl
  · exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide : 0 < 3))).symm

theorem port_finite {i : ℕ} (hi : i ∉ l.active k) (z : ℕ) :
    l.port k z i ≠ topHue := by
  rw [port,ite_eq_right (fun h => hi h.2)]
  intro h
  have he : digit3 z i = 3 := congrArg Fin.val h
  have hlt : digit3 z i < 3 := Nat.mod_lt _ (by decide)
  omega

theorem port_active {i : ℕ} (hi : i ∈ l.active k) (z : ℕ) :
    l.port k z i ≠ 0 := by
  rw [port]
  split
  · decide
  · next h => exact fun he => h ⟨congrArg Fin.val he,hi⟩

/-- Branch data and the permutation on the changed branch, chosen before
reading a projection of the block. -/
structure Setup (l : Plan) (k : ℕ) where
  rule : l.Structured k
  f : ℕ → Hue
  w : ℕ → Hue
  x : ℕ → Hue
  hf : ∀ j < l.roots.length, f j ≠ topHue
  hw : ∀ i < l.b, l.r ≤ l.atSlot i → w i ≠ topHue ∧ x i ≠ topHue ∧ w i ≠ x i
  p : Equiv.Perm Hue
  keep : p topHue = topHue
  norm : l.Selected k → p (x (2*k+1)) = 0 ∧ p (w (2*k+1)) = 1

theorem select_perm (h : l.Structured k) {w x : ℕ → Hue}
    (hw : ∀ i < l.b, l.r ≤ l.atSlot i → w i ≠ topHue ∧ x i ≠ topHue ∧ w i ≠ x i) :
    ∃ p : Equiv.Perm Hue, p topHue = topHue ∧
      (l.Selected k → p (x (2*k+1)) = 0 ∧ p (w (2*k+1)) = 1) := by
  by_cases hs : l.Selected k
  · obtain ⟨hw',hx,hwx⟩ := hw _ (h.dims.2.2 hs).1 hs
    obtain ⟨p,hp,hpx,hpw⟩ := hallFix hx hw' hwx
    exact ⟨p,hp,fun _ => ⟨hpx,hpw⟩⟩
  · exact ⟨Equiv.refl _,rfl,fun h' => (hs h').elim⟩

def Setup.feed (s : Setup l k) (i : ℕ) : ℕ :=
  if i = 0 then (s.p (s.f (l.target k))).val
  else (s.p (s.w ((l.others k)[i-1]?.getD 0))).val

/-- The outcome of the mask test at the chosen extra digits. -/
structure Sample (l : Plan) (k : ℕ) extends Setup l k where
  z : ℕ
  q : ℕ
  t : Interface
  ports : ∀ i < l.r, digit3 q i = (l.port k z i).val % 3
  root : l.Selected k → digit3 q l.r = (p (f (l.target k))).val % 3
  outputs : ∀ i ∈ l.others k, l.Selected k →
    digit3 q (l.r+1+(l.others k).idxOf i) = (p (w i)).val % 3
  good : ∀ c ∈ l.forms k t, affineValue (l.r + l.extra) c q ≠ 0

def Setup.sample (s : Setup l k) {u z : ℕ} {t : Interface}
    (hu : ∀ i < l.extra, digit3 u i = s.feed i % 3)
    (hz : z < l.block) (hg : ∀ c ∈ l.forms k t,
      affineValue (l.r+l.extra) c (z + l.block * u) ≠ 0) : Sample l k where
  toSetup := s
  z := z
  q := z + l.block * u
  t := t
  ports := by
    intro i hi
    exact (lowTrit hi z u).trans (port_mod _ _ _ _)
  root := by
    intro h
    have hx := (s.rule.dims.2.2 h).2.2
    exact (highTrit hz u 0).trans (hu 0 (by omega))
  outputs := by
    intro i hi hs
    have hx := (s.rule.dims.2.2 hs).2.2
    have hi' := List.idxOf_lt_length_iff.mpr hi
    rw [Nat.add_assoc,block,highTrit hz,hu _ (by omega)]
    simp [feed, Nat.add_comm 1, List.getElem?_idxOf hi]
  good := hg

namespace Sample

variable (s : Sample l k)

def Aligned (e : ℕ → Equiv.Perm Hue) : Prop :=
  l.Selected k → e (l.target k) = s.p

def Banned (j : ℕ) (p : Equiv.Perm Hue) : Prop :=
  p topHue = topHue ∧ p (s.f j) ≠ l.port k s.z (l.atRoot j)

def Served (e : ℕ → Equiv.Perm Hue) (j : ℕ) : Prop :=
  let c := l.read k s.z s.w e
  (2*j+1 < l.b → ((c (2*j)).val + (c (2*j+1)).val + s.t.val j) % 3 ≠ 0) ∧
    (2*j+1 = l.b → (c (2*j)).val % 3 ≠ s.t.val j % 3)

theorem root_finite {j : ℕ} (hj : j < l.roots.length) :
    l.port k s.z (l.atRoot j) ≠ topHue := port_finite (s.rule.ports.1 j hj).2 s.z

theorem target_ban (h : l.Selected k) : s.Banned (l.target k) s.p := by
  refine ⟨s.keep,?_⟩
  have hd := (s.rule.dims.2.2 h).2
  have hr := (s.rule.ports.1 _ hd.1).1
  have hc : 0 % 3 + unitCode l.r + 2 * unitCode (l.atRoot (l.target k)) ∈ l.forms k s.t := by
    simp only [forms,rootForms,ite_eq_left h,List.mem_append,List.mem_singleton,target,
      Nat.zero_mod,zero_add,true_or]
  have hv := s.good _ hc
  rw [valueTwo (by omega) (by omega) (by omega), s.root h, s.ports _ hr] at hv
  intro he
  rw [he] at hv
  omega

theorem read_out {i j : ℕ} (hi : l.Out i j) (e : ℕ → Equiv.Perm Hue) :
    l.read k s.z s.w e i = e j (s.w i) := by
  rw [read,ite_eq_right (not_lt_of_ge hi.2.1),hi.2.2]

theorem read_active (h : l.Selected k) {e : ℕ → Equiv.Perm Hue} (he : s.Aligned e) :
    l.read k s.z s.w e (2*k+1) = 1 := by
  rw [s.read_out (j := l.target k) ⟨(s.rule.dims.2.2 h).1,h,rfl⟩,
    he h,(s.norm h).2]

theorem read_trit {e : ℕ → Equiv.Perm Hue} (he : s.Aligned e) {i a : ℕ}
    (hi : l.FromTrit k i a) :
    digit3 s.q a = (l.read k s.z s.w e i).val % 3 := by
  rcases hi.2 with ⟨hlt,rfl⟩ | ⟨hs,hi',ho,rfl⟩
  · rw [read,ite_eq_left hlt,s.ports _ hlt]
  · rw [read,hi',ite_eq_right (not_lt_of_ge hs),s.outputs _ ho hs]
    have eh : e (l.changed k - l.r) = s.p := he hs
    rw [eh]

theorem out_finite {i j : ℕ} (hi : l.Out i j) : s.w i ≠ topHue :=
  (s.hw i hi.1 hi.2.1).1

end Sample

end Chroma.PortAtlas.Plan
end

/- HitWin -/
section
namespace Chroma.PortAtlas

/-- Location in a row-major array of equal-sized blocks. -/
private theorem block_lt {w z m n : ℕ} (hz : z < w) (hm : m < n) :
    z + w*m < w*n := by
  have := Nat.mul_le_mul_left w (Nat.succ_le_of_lt hm)
  rw [Nat.mul_succ] at this
  omega

private theorem missed_sound {H Q M m S F : ℕ}
    (hH : 0 < H) (hQ : 0 < Q) (hm : m < M) (hs : S < 2^H)
    (h : (missed H Q M S F).testBit (H*Q-1 + H*Q*m) = false) :
    ∀ u < Q, ∃ z < H, S.testBit z = true ∧ F.testBit (z + H*(u + Q*m)) = true := by
  intro u hu
  have hi := block_lt hu hm
  have hz : H-1 < H := by omega
  let x := F &&& (S * rep H (Q*M))
  have he : (occupied H (Q*M) x).testBit (H-1 + H*(u + Q*m)) = true := by
    by_contra hn
    suffices (missed H Q M S F).testBit (H*Q-1 + H*Q*m) = true by simp [h] at this
    unfold missed
    apply (occupied_bit (Nat.mul_pos hH hQ) hm _).mpr
    refine ⟨_,block_lt hz hu,?_⟩
    rw [Nat.add_assoc,Nat.mul_assoc,← Nat.mul_add,Nat.testBit_xor,
      peak_bit hH hi,Bool.xor_iff_ne]
    exact Ne.symm hn
  obtain ⟨z,hz',hb⟩ := (occupied_bit hH hi x).mp he
  rw [show x = _ from rfl,Nat.testBit_and,mul_rep_bit hs hi hz',Bool.and_eq_true] at hb
  exact ⟨z,hz',hb.2,hb.1⟩

private theorem retainMissing_witness {H Q M i left : ℕ} {B : List ℕ → ℕ}
    {cs : List (List ℕ × ℕ)}
    (hl : left.testBit i = true) (h : (retainMissing H Q M B left cs).testBit i = false) :
    ∃ a F, (a,F) ∈ cs ∧ (missed H Q M (B a) F).testBit i = false := by
  induction cs generalizing left with
  | nil => simp [retainMissing,hl] at h
  | cons c cs ih =>
    obtain ⟨a,F⟩ := c
    have hn : left ≠ 0 := by intro he; simp [he] at hl
    simp only [retainMissing,beq_eq_false_iff_ne.mpr hn,Bool.cond_false] at h
    cases he : (missed H Q M (B a) F).testBit i with
    | false => exact ⟨a,F,List.mem_cons_self,he⟩
    | true =>
      obtain ⟨b,G,hb,hg⟩ := ih (by rw [Nat.testBit_and,hl,he]; rfl) h
      exact ⟨b,G,List.mem_cons_of_mem _ hb,hg⟩

theorem missing_sound {H Q M m : ℕ} {B : List ℕ → ℕ} {cs : List (List ℕ × ℕ)}
    (hH : 0 < H) (hQ : 0 < Q) (hm : m < M) (hB : ∀ a, B a < 2^H)
    (h : (missing H Q M B cs).testBit (H*Q-1 + H*Q*m) = false) :
    ∃ a F, (a,F) ∈ cs ∧ ∀ u < Q, ∃ z < H,
      (B a).testBit z = true ∧ F.testBit (z + H*(u + Q*m)) = true := by
  obtain ⟨a,F,ha,hf⟩ := retainMissing_witness (peak_bit (Nat.mul_pos hH hQ) hm) h
  exact ⟨a,F,ha,missed_sound hH hQ hm (hB a) hf⟩

theorem Plan.win_matrix {l : Plan} {p : List ℕ} {ws : List Ink} {m : ℕ} {F : ℕ → ℕ}
    (hp : p.length = l.r) (hm : m < (marks l.b).length)
    (h : (missing l.block l.states (marks l.b).length
       (fun a => palette p (activeMask p a) ws) (l.cells F)).testBit
        (l.block * l.states - 1 + l.block * l.states * m) = false) :
    ∃ k < (l.b+1)/2, l.active k ≠ [] ∧ ∀ u < l.states, ∃ z < l.block,
      (palette p (activeMask p (l.active k)) ws).testBit z = true ∧
      (F k).testBit (z + l.block * (u + l.states * m)) = true := by
  have hH : 0 < l.block := Nat.pow_pos (by decide)
  have hQ : 0 < l.states := Nat.pow_pos (by decide)
  obtain ⟨a,G,ha,hg⟩ := missing_sound hH hQ hm
    (fun a => by simpa only [Plan.block,hp] using palette_lt p (activeMask p a) ws) h
  obtain ⟨k,hk,he⟩ := List.mem_map.mp ha
  simp only [List.mem_filter,List.mem_range,Bool.not_eq_true',List.isEmpty_eq_false_iff] at hk
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  exact ⟨k,hk.1,hk.2,hg⟩

end Chroma.PortAtlas
end

/- PlanLayouts -/
section
namespace Chroma.PortAtlas.Plan

private theorem regular42 : plans42.all regular = true := by decide +kernel
private theorem regular61 : plans61.all regular = true := by decide +kernel
private theorem regular41 : plans41.all regular = true := by decide +kernel
private theorem regular51 : plans51.all regular = true := by decide +kernel

private theorem all_regular (r d : ℕ) : (plans r d).all regular = true := by
  unfold plans
  split
  · exact regular42
  · exact regular41
  · exact regular51
  · exact regular61
  · rfl

theorem structured_of_mem {r d : ℕ} {l : Plan} {k : ℕ} (hl : l ∈ plans r d)
    (hk : k < (l.b + 1) / 2) (ha : l.active k ≠ []) : l.Structured k := by
  have h := List.all_eq_true.mp (all_regular r d) l hl
  have hk' := List.all_eq_true.mp h k (List.mem_range.mpr hk)
  apply sound_inspect
  simpa [ha] using hk'

end Chroma.PortAtlas.Plan
end

/- PlanFixed -/
section
namespace Chroma.PortAtlas.Plan.Sample

variable {l : Plan} {k : ℕ} (s : Sample l k) {e : ℕ → Equiv.Perm Hue}

private theorem contained {j c : ℕ} {t : Interface} (hj : j < 3)
    (hc : c ∈ (l.contact k j).fixed (t.val j)) : c ∈ l.forms k t := by
  interval_cases j <;> simp only [forms,List.mem_append] <;> tauto

theorem serve_fixed (he : s.Aligned e) {j : ℕ} (hj : j < 3)
    (hf : l.Fixed k j (l.contact k j)) : s.Served e j := by
  have hg : ∀ c ∈ (l.contact k j).fixed (s.t.val j),
      affineValue (l.r+l.extra) c s.q ≠ 0 := fun _ hc => s.good _ (contained hj hc)
  unfold Served
  cases h : l.contact k j <;> simp only [h,Fixed,Contact.fixed] at hf hg
  case away => constructor <;> intro <;> omega
  case pair a b =>
    obtain ⟨ha,hb,hne,hlt⟩ := hf
    have hh := hg _ (List.mem_singleton_self _)
    rw [valuePair ha.1 hb.1 hne, s.read_trit he ha, s.read_trit he hb] at hh
    constructor <;> intro <;> omega
  case single a =>
    obtain ⟨ha,heq⟩ := hf
    have hh := hg _ (List.mem_singleton_self _)
    rw [valueSingle ha.1, s.read_trit he ha] at hh
    constructor <;> intro <;> omega
  case adjusted a =>
    obtain ⟨ha,rfl,hs,hlt⟩ := hf
    have hh := hg _ (List.mem_singleton_self _)
    rw [valueSingle ha.1, s.read_trit he ha] at hh
    refine ⟨fun _ => ?_,fun h' => (hlt.ne h').elim⟩
    rw [s.read_active hs he]
    change (_ + 1 + _) % 3 ≠ 0
    omega

private theorem changed_x (he : s.Aligned e) {i : ℕ} (hi : i < l.b)
    (ha : l.r ≤ l.atSlot i) (hk : i / 2 = k) : e (l.atSlot i - l.r) (s.x i) = 0 := by
  obtain rfl := ((s.rule.ports.2 _ hi).2 ha).2 hk
  change e (l.target k) _ = 0
  rw [he ha,(s.norm ha).1]

private theorem proper (he : s.Aligned e) (hb : ∀ j < l.roots.length, s.Banned j (e j))
    (i : ℕ) (hi : i < l.b) : l.read k s.z s.w e i ≠ outColor k (i/2) := by
  obtain ⟨hp,hs⟩ := s.rule.ports.2 i hi
  by_cases ha : l.atSlot i < l.r
  · rw [read,ite_eq_left ha,outColor]
    split
    · next h => exact port_active ((hp ha).mpr h) _
    · next h => exact port_finite (mt (hp ha).mp h) _
  have hx := le_of_not_gt ha
  by_cases hk : i / 2 = k
  · obtain rfl := (hs hx).2 hk
    rw [s.read_active hx he,outColor,ite_eq_left hk]
    decide
  · rw [read,ite_eq_right ha,outColor,ite_eq_right hk]
    have hh := (hb _ (hs hx).1).1
    exact hh ▸ (e _).injective.ne (s.hw _ hi hx).1

theorem accept (he : s.Aligned e) (hb : ∀ j < l.roots.length, s.Banned j (e j))
    (ha : s.Served e (leftOf k)) (hc : s.Served e (rightOf k)) :
    l.Accept k s.z s.t s.f s.w s.x e := by
  have hd := s.rule.dims
  have h₀ := s.serve_fixed he hd.2.1 s.rule.fixed
  have hall (j : ℕ) (hj : j < 3) : s.Served e j := by
    have h : j = k ∨ j = leftOf k ∨ j = rightOf k := by
      unfold leftOf rightOf
      split_ifs <;> omega
    rcases h with rfl | rfl | rfl
    · exact h₀
    · exact ha
    · exact hc
  refine ⟨hb,fun _ hi => s.changed_x he hi, s.proper he hb, ?_, ?_⟩
  · intro j hj
    exact (hall j (by omega)).1 (by omega)
  · intro h5
    exact (hall 2 (by decide)).2 h5.symm

end Chroma.PortAtlas.Plan.Sample
end

/- PlanWin -/
section
namespace Chroma.PortAtlas

def Plan.missing (l : Plan) (p : List ℕ) (ws : List Ink) : ℕ :=
  PortAtlas.missing l.block l.states (marks l.b).length
    (fun a => palette p (activeMask p a) ws) (l.cells l.matrix)

theorem Plan.win_of_missing {l : Plan} {p : List ℕ} {ws : List Ink} {m : ℕ}
    (hp : p.length = l.r) (hm : m < (marks l.b).length)
    (h : (l.missing p ws).testBit (l.block * l.states - 1 + l.block * l.states * m) = false) :
    l.Win p ws m := by
  obtain ⟨k,hk,ha,hwin⟩ := Plan.win_matrix (F := l.matrix) hp hm h
  refine ⟨k,hk,ha,fun u hu => ?_⟩
  obtain ⟨z,hz,hc,ht⟩ := hwin u hu
  exact ⟨z,hz,hc,(Plan.matrix_iff_cell hz hu).mp ht⟩

theorem Plan.win_of_zero {l : Plan} {p : List ℕ} {ws : List Ink} {m : ℕ}
    (hp : p.length = l.r) (hm : m < (marks l.b).length)
    (h : l.missing p ws = 0) : l.Win p ws m := by
  apply Plan.win_of_missing hp hm
  rw [h,Nat.zero_testBit]

end Chroma.PortAtlas
end

/- PlanFree -/
section
namespace Chroma.PortAtlas.Plan

variable {l : Plan} {k : ℕ}

def Contact.ban (a : Contact) (x q : ℕ) : ℕ :=
  match a with
  | .mixed i => 2*x + 2*digit3 q i
  | _ => x

private theorem free_cases {j : ℕ} {a : Contact} (h : l.Free k j a) :
    a = .bare ∨ ∃ i < l.r + l.extra, a = .mixed i := by
  cases a <;> simp only [Free] at h
  case bare => exact Or.inl rfl
  case mixed i =>
    rcases h.2 with ⟨ha,_⟩ | ⟨_,ha⟩ <;> exact Or.inr ⟨i,ha.1,rfl⟩

private theorem is_free {j : ℕ} {a : Contact} (h : l.Free k j a) : a.free = true := by
  rcases free_cases h with rfl | ⟨_,_,rfl⟩ <;> rfl

private theorem ban_sum {i j u x y q : ℕ} {a b : Contact}
    (hu : u < l.r) (ha : l.Free k i a) (hb : l.Free k j b) (hs : Separate u a b)
    (hg : affineValue (l.r+l.extra)
      ((a.offset x + b.offset y) % 3 + unitCode u + a.weight + b.weight) q ≠ 0) :
    (digit3 q u + a.ban x q + b.ban y q) % 3 ≠ 0 := by
  have h' : u < l.r+l.extra := by omega
  rcases free_cases ha with rfl | ⟨v,hv,rfl⟩ <;>
    rcases free_cases hb with rfl | ⟨w,hw,rfl⟩ <;>
      simp only [Contact.offset,Contact.ban,Contact.weight,add_zero] at hg ⊢
  · rw [valueSingle h'] at hg
    omega
  · rw [valueTwo h' hw hs] at hg
    omega
  · rw [valueTwo h' hv hs] at hg
    omega
  · change u ≠ v ∧ u ≠ w ∧ v ≠ w at hs
    rw [valueThree h' hv hw hs.1 hs.2.1 hs.2.2] at hg
    omega

namespace Sample

variable (s : Sample l k)

def forbid (j : ℕ) : ℕ := (l.contact k j).ban (s.t.val j) s.q

theorem hall_sum (h : l.OneSpare k (leftOf k) (rightOf k))
    (hi : l.Free k (leftOf k) (l.contact k (leftOf k)))
    (hj : l.Free k (rightOf k) (l.contact k (rightOf k))) :
    ((l.port k s.z (l.atRoot (l.spare k))).val +
      s.forbid (leftOf k) + s.forbid (rightOf k)) % 3 ≠ 0 := by
  let i := leftOf k
  let j := rightOf k
  let a := l.contact k i
  let b := l.contact k j
  have hc : (a.offset (s.t.val i) + b.offset (s.t.val j)) % 3 +
      unitCode (l.atRoot (l.spare k)) + a.weight + b.weight ∈ l.forms k s.t := by
    simp only [forms,List.mem_append]
    right
    unfold hallForms
    exact (ite_eq_left (And.intro h.1 (And.intro (is_free hi) (is_free hj)))).symm ▸
      List.mem_singleton_self _
  have hu := (s.rule.ports.1 _ h.2.1).1
  have hh := ban_sum (x := s.t.val i) (y := s.t.val j) hu hi hj h.2.2.2.2.1 (s.good _ hc)
  rw [s.ports _ hu] at hh
  change (_ + a.ban (s.t.val i) s.q + b.ban (s.t.val j) s.q) % 3 ≠ 0
  dsimp only [a,b,i,j] at hh ⊢
  omega

/-- Each free row can be served by avoiding one value of the permutation
on a finite colour. A double contact on the same branch uses its third colour. -/
theorem serve_free {j : ℕ} (hj : l.Free k j (l.contact k j)) :
    ∃ v : Hue, v ≠ topHue ∧ ∀ e : ℕ → Equiv.Perm Hue, s.Aligned e →
      e (l.spare k) topHue = topHue →
      (e (l.spare k) v).val % 3 ≠ s.forbid j % 3 → s.Served e j := by
  unfold forbid Served
  cases h : l.contact k j <;> simp only [h,Free] at hj
  case bare =>
    obtain ⟨ha,hb⟩ := hj
    rcases hb with hlast | hb
    · refine ⟨s.w (2*j),s.out_finite ha,fun e _ _ he => ⟨fun h' => (h'.ne hlast).elim,?_⟩⟩
      rw [s.read_out ha]
      exact fun _ => he
    · refine ⟨hallPhi (s.w (2*j)) (s.w (2*j+1)),hallPhi_ne _ _,
        fun e _ hp he => ⟨fun _ => ?_,fun h' => (hb.1.ne h').elim⟩⟩
      rw [s.read_out ha,s.read_out hb]
      exact (hallPhi_iff _ hp (s.out_finite ha) (s.out_finite hb)).mp he
  case mixed a =>
    obtain ⟨hlt,ha⟩ := hj
    rcases ha with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · refine ⟨s.w (2*j+1),s.out_finite hy,fun e he _ hg =>
        ⟨fun _ => ?_,fun h' => (hlt.ne h').elim⟩⟩
      rw [s.read_out hy]
      simp only [Contact.ban,s.read_trit he hx] at hg
      omega
    · refine ⟨s.w (2*j),s.out_finite hy,fun e he _ hg =>
        ⟨fun _ => ?_,fun h' => (hlt.ne h').elim⟩⟩
      rw [s.read_out hy]
      simp only [Contact.ban,s.read_trit he hx] at hg
      omega

end Sample

end Chroma.PortAtlas.Plan
end

/- PlanRealize -/
section
namespace Chroma.PortAtlas.Plan

private theorem avoid_when {P Q : Prop} {f u a b : Hue} {x y : ℕ}
    (hf : f ≠ topHue) (hu : u ≠ topHue) (ha : a ≠ topHue) (hb : b ≠ topHue)
    (h : P → Q → (u.val + x + y) % 3 ≠ 0) :
    ∃ p : Equiv.Perm Hue, p topHue = topHue ∧ p f ≠ u ∧
      (P → (p a).val % 3 ≠ x % 3) ∧ (Q → (p b).val % 3 ≠ y % 3) := by
  by_cases hp : P
  · by_cases hq : Q
    · obtain ⟨p,ht,hr,hl,hd⟩ := hallThree hf hu ha hb (h hp hq)
      exact ⟨p,ht,hr,fun _ => hl, fun _ => hd⟩
    · obtain ⟨p,ht,hr,hl⟩ := hallTwo x hf hu ha
      exact ⟨p,ht,hr,fun _ => hl, fun h' => (hq h').elim⟩
  · obtain ⟨p,ht,hr,hd⟩ := hallTwo y hf hu hb
    exact ⟨p,ht,hr,fun h' => (hp h').elim, fun _ => hd⟩

private theorem lt_left (k : ℕ) : leftOf k < 3 := by unfold leftOf; split <;> decide
private theorem lt_right (k : ℕ) : rightOf k < 3 := by unfold rightOf; split <;> decide

namespace Sample

variable {l : Plan} {k : ℕ} (s : Sample l k)

private theorem requested {j : ℕ} (hj : j < 3)
    (h : l.Fixed k j (l.contact k j) ∨ l.Free k j (l.contact k j)) :
    ∃ v : Hue, v ≠ topHue ∧ ∀ e : ℕ → Equiv.Perm Hue, s.Aligned e →
      e (l.spare k) topHue = topHue →
      (l.Free k j (l.contact k j) → (e (l.spare k) v).val % 3 ≠ s.forbid j % 3) →
      s.Served e j := by
  rcases h with hf | hf
  · exact ⟨0,by decide,fun _ he _ _ => s.serve_fixed he hj hf⟩
  obtain ⟨v,hv,hv'⟩ := s.serve_free hf
  exact ⟨v,hv,fun e he hp hh => hv' e he hp (hh hf)⟩

private theorem realize_one (h : l.OneSpare k (leftOf k) (rightOf k)) :
    ∃ e, l.Accept k s.z s.t s.f s.w s.x e := by
  obtain ⟨a,ha,ha'⟩ := s.requested (lt_left k) h.2.2.2.2.2.1
  obtain ⟨b,hb,hb'⟩ := s.requested (lt_right k) h.2.2.2.2.2.2
  obtain ⟨p,ht,hr,hl,hd⟩ := avoid_when (s.hf _ h.2.1) (s.root_finite h.2.1)
    ha hb (s.hall_sum h)
  let e : ℕ → Equiv.Perm Hue := fun j => if j = l.spare k then p else s.p
  have hp : e (l.spare k) = p := ite_eq_left rfl
  have he : s.Aligned e := fun hs => ite_eq_right (h.2.2.1 hs)
  refine ⟨e,s.accept he ?_ (ha' _ he (hp.symm ▸ ht) ?_) (hb' _ he (hp.symm ▸ ht) ?_)⟩
  · intro j hj
    rcases h.2.2.2.1 _ hj with rfl | ⟨hs,rfl⟩
    · rw [hp]
      exact ⟨ht,hr⟩
    · rw [he hs]
      exact s.target_ban hs
  · rwa [hp]
  · rwa [hp]

private theorem realize_two (h : l.TwoSpare k (leftOf k) (rightOf k)) :
    ∃ e, l.Accept k s.z s.t s.f s.w s.x e := by
  obtain ⟨hs,hl,⟨ha,hb⟩,⟨hc,hd⟩⟩ := h
  have h₀ : 0 < l.roots.length := by omega
  have h₁ : 1 < l.roots.length := by omega
  obtain ⟨p,q,hp,hq,hf,hg,hx,hy⟩ := hallCross
    (s.t.val (leftOf k)) (s.t.val (rightOf k)) (s.hf _ h₀) (s.hf _ h₁)
    (s.root_finite h₀) (s.root_finite h₁) (s.out_finite ha) (s.out_finite hb)
    (s.out_finite hc) (s.out_finite hd)
  let e : ℕ → Equiv.Perm Hue := fun j => if j = 0 then p else q
  refine ⟨e,s.accept (fun h' => (hs h').elim) ?_
    ⟨fun _ => ?_,fun h' => (hb.1.ne h').elim⟩
    ⟨fun _ => ?_,fun h' => (hd.1.ne h').elim⟩⟩
  · intro j hj
    rcases (show j = 0 ∨ j = 1 by omega) with rfl | rfl
    · exact ⟨hp,hf⟩
    · exact ⟨hq,hg⟩
  · rw [s.read_out ha,s.read_out hb]
    exact hx
  · rw [s.read_out hc,s.read_out hd]
    exact hy

theorem realize : ∃ e, l.Accept k s.z s.t s.f s.w s.x e := by
  rcases s.rule.branches with ⟨hr,hi,hj⟩ | h | h
  · let e : ℕ → Equiv.Perm Hue := fun _ => s.p
    have he : s.Aligned e := fun _ => rfl
    refine ⟨e,s.accept he ?_ (s.serve_fixed he (lt_left k) hi)
      (s.serve_fixed he (lt_right k) hj)⟩
    intro j ht
    obtain ⟨hs,rfl⟩ := hr _ ht
    exact s.target_ban hs
  · exact s.realize_one h
  · exact s.realize_two h

end Sample

/-- Realize the linear tests by colour permutations, after choosing the
active contact and before choosing the remaining free branch permutations. -/
theorem Win.success {l : Plan} {p : List ℕ} {ws : List Ink} {m r d : ℕ}
    (hw : l.Win p ws m) (hl : l ∈ plans r d) : l.Success p ws m := by
  obtain ⟨k,hk,ha,h⟩ := hw
  have h' := structured_of_mem hl hk ha
  refine ⟨k,hk,ha,?_⟩
  intro f w x hf hx
  obtain ⟨π,hπ,hn⟩ := select_perm h' hx
  let s : Setup l k := ⟨h',f,w,x,hf,hx,π,hπ,hn⟩
  obtain ⟨u,hu,hu'⟩ := packTrit l.extra s.feed
  obtain ⟨z,hz,hp,t,ht,hm,hg⟩ := h u hu
  exact ⟨z,hz,hp,t,ht,hm,(s.sample hu' hz hg).realize⟩

end Chroma.PortAtlas.Plan
end

/- FullOffer -/
section
/-! Certificates for a cubic shore. Every vertex away from its three
ports is full, so all twenty-four colour permutations are available. -/
namespace Chroma
open Finset Border Border.ThreeCut

def FullPorts (s : Table) (b : Fin 3 → ℕ) : Prop :=
  WellFormed s ∧ (∀ i, b i < s.length) ∧ (∀ i j, b i = b j → i = j) ∧
  (∀ i, (typed s (b i)).card = 2) ∧
  ∀ i < s.length, (∀ j, i ≠ b j) → (typed s i).card = 3

def fullOffer (s : Table) (b : Fin 3 → ℕ) (face : Bool) (cs : List (ℕ × ℕ)) : Bool :=
  cs.all (fun cw => checkOffer s b cw.1 cw.2) &&
    (demand face &&& unionBits (fun cw => compatible cw.2) cs == demand face)

namespace Frame
variable {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}
    {s : Table} {b : Fin 3 → ℕ}

theorem Models.offers_stable (h : G.Models s f) (hr : FullPorts s b) :
    Stable (G.Offers (f ∘ b)) := by
  obtain ⟨hw,hb,_,hp,he⟩ := hr
  intro q hq e
  apply hq.permute_of_full e
  · intro i
    rw [Function.comp_apply,h.nb _ (hb i),h.copy.card (hb i) hw,hp]
  · intro x hx hn
    rw [h.verts] at hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have hl := mem_range.mp hi
    rw [h.nb i hl,h.copy.card hl hw]
    exact he i hl fun j eq => hn j (congrArg f eq)

theorem Models.covers_fullOffer (h : G.Models s f) (hr : FullPorts s b)
    {face : Bool} {cs : List (ℕ × ℕ)} (hc : fullOffer s b face cs = true) :
    G.Covers (f ∘ b) (if face then Border.Face else Border.Point) := by
  rw [fullOffer,Bool.and_eq_true,beq_iff_eq] at hc
  have ho := h.offer_all hr.1 hr.2.1 (fun {_ _} => hr.2.2.1 _ _) hc.1
  intro p hp ht
  obtain ⟨w,hw,rfl⟩ := read_surjective p
  have ht' : (demand face &&& unionBits (fun cw => compatible cw.2) cs).testBit w = true := by
    rw [hc.2,demand_iff face hw]
    exact ⟨hp,ht⟩
  rw [Nat.testBit_and,Bool.and_eq_true,unionBits_iff] at ht'
  obtain ⟨cw,hm,hf⟩ := ht'.2
  exact (h.offers_stable hr).compatible (ho cw hm) w hw hf

end Frame
end Chroma
end

/- HouseCert -/
section
/-! For each four-hole restoration, record a colouring after attaching
the opposite house. Thirteen rows also cover every point pattern. -/
namespace Chroma.House

private def draws : List (Row × ℕ × List (ℕ × ℕ)) :=
  [
  (a23, 4854420, [(2356, 2243), (2340, 3266)]),
  (a24, 13661076, [(15156, 1907)]),
  (a25, 13782548, [(10532, 1762)]),
  (q45, 31959364, [(101668, 989), (239572, 2491)]),
  (q47, 39921988, [(165396, 3822)]),
  (d67, 1620580752, [(2468368, 3682)]),
  (d68, 1620580752, [(1644692, 3549)]),
  (d69, 1282939280, [(1317520, 3357)]),
  (d86, 1636309392, [(1644692, 3549)]),
  (d89, 2441615760, [(1419792, 3485)]),
  (d96, 1214781840, [(1317520, 3357)]),
  (d98, 2422741392, [(1419792, 3485)]),
  (pt02, 303396, []),
  (pt20, 502916, []),
  (tt12, 5012580, []),
  (tt14, 2398308, [(8792, 3822)])]

private theorem whole_ok : ∀ z ∈ draws,
    WellFormed z.1.whole ∧
    PaintTest.rows (PaintTest.row (PaintTest.unpack z.2.1)) 0 z.1.whole = true := by
  unfold WellFormed
  decide +kernel

private theorem shore_ok : ∀ z ∈ draws,
    (FullPorts z.1.shore z.1.ports ∧ fullOffer z.1.shore z.1.ports false z.2.2 = true) ∨
    z.1 = pt02 ∨ z.1 = pt20 ∨ z.1 = tt12 := by
  unfold FullPorts WellFormed
  decide +kernel

variable {V : Type} [DecidableEq V] {G : Frame V} {r : Row} {f : ℕ → V}

theorem paint_whole (hr : r ∈ rows) (h : G.Has r.whole) : G.Paint := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (show r ∈ draws.map Prod.fst from hr)
  obtain ⟨_,hf⟩ := h
  obtain ⟨hw,hc⟩ := whole_ok z hz
  refine hf.paint hw (c := PaintTest.unpack z.2.1) ?_
  intro i hi
  have hi' := PaintTest.rows_sound hc i hi
  rw [Nat.zero_add] at hi'
  exact PaintTest.row_sound hi'

theorem cover_point (hr : r ∈ rows) (h : G.Models r.shore f) :
    G.Covers (f ∘ r.ports) Border.Point ∨ r = pt02 ∨ r = pt20 ∨ r = tt12 := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (show r ∈ draws.map Prod.fst from hr)
  rcases shore_ok z hz with ⟨hs,hc⟩ | he
  · exact .inl (h.covers_fullOffer hs hc)
  · exact .inr he

theorem cover_shore (hr : r ∈ rows) (h : G.Models r.shore f) :
    G.Covers (f ∘ r.ports) Border.Point ∨ G.Covers (f ∘ r.ports) Border.Face ∨
      r = pt02 ∨ r = pt20 ∨ r = tt12 :=
  (cover_point hr h).imp_right Or.inr

end Chroma.House
end

/- HouseMiddle -/
section
/-! The house accepts any pattern whose second port colour is allowed
at both remaining ports, by a recolouring of the single string 01202. -/
namespace Chroma.House
open Border Border.ThreeCut

private theorem home_ports : FullPorts home ![2,3,4] := by
  unfold FullPorts WellFormed
  decide +kernel

private theorem home_check :
    checkOffer home ![2,3,4] 548 718 = true ∧
    middleMask 1 &&& compatible 718 = middleMask 1 := by
  decide +kernel

theorem cover_middle {V : Type} [DecidableEq V] {G : Frame V} {f : ℕ → V}
    (h : G.Models home f) : G.Covers (f ∘ ![2,3,4]) (fun p => p.Middle 1) := by
  have ho := h.offer home_ports.1 home_ports.2.1 (fun {_ _} => home_ports.2.2.1 _ _) home_check.1
  intro p hp hm
  obtain ⟨w,hw,rfl⟩ := read_surjective p
  have ht : (middleMask 1 &&& compatible 718).testBit w = true := by
    rw [home_check.2]
    exact middle_bit hw hp hm
  rw [Nat.testBit_and,Bool.and_eq_true] at ht
  exact (h.offers_stable home_ports).compatible ho w hw ht.2

end Chroma.House
end

/- QuadMult -/
section
namespace Chroma.Board.Quad
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} (R : G.Routes)
  {x y : V} {S : Finset V}

/-- The number of different exits from x leading to y. -/
def mult (x y : V) : ℕ := ((G.nb x).filter (fun a => R.dst x a = y)).card

theorem mult_symm (hx : x ∈ G.joints) (hy : y ∈ G.joints) :
    mult R x y = mult R y x := by
  have reach {u w a : V} (hu : u ∈ G.joints)
      (ha : a ∈ (G.nb u).filter (fun b => R.dst u b = w)) :
      R.back u a ∈ (G.nb w).filter (fun b => R.dst w b = u) ∧
      R.back w (R.back u a) = a := by
    obtain ⟨ha₁,rfl⟩ := mem_filter.mp ha
    exact ⟨mem_filter.mpr ⟨R.back_mem hu ha₁,(R.undo hu ha₁).1⟩,R.back_back hu ha₁⟩
  exact card_bij' (fun a _ => R.back x a) (fun a _ => R.back y a)
    (fun _ h => (reach hx h).1) (fun _ h => (reach hy h).1)
    (fun _ h => (reach hx h).2) (fun _ h => (reach hy h).2)

theorem mult_diag (hx : x ∈ G.joints) : mult R x x = 0 := by
  rw [mult,card_eq_zero,filter_eq_empty_iff]
  exact fun _ ha he => (R.arm hx ha).ne he.symm

theorem mult_degree (hx : x ∈ G.joints) : ∑ y ∈ G.joints, mult R x y = 3 := by
  rw [← Frame.mem_joints.mp hx]
  exact (card_eq_sum_card_fiberwise (f := R.dst x)
    (s := G.nb x) (t := G.joints) (fun _ ha => R.dst_joint hx ha)).symm

theorem mult_cross (hs : S ⊆ G.joints) :
    R.crossing S = ∑ x ∈ S, ∑ y ∈ G.joints \ S, mult R x y := by
  apply sum_congr rfl
  intro x hx
  rw [card_eq_sum_card_fiberwise (f := R.dst x) (t := G.joints \ S)
    (fun _ ha => mem_sdiff.mpr ⟨R.dst_joint (hs hx) (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩)]
  refine sum_congr rfl fun y hy => ?_
  unfold mult
  congr 1
  ext a
  rw [mem_filter,mem_filter,mem_filter]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,
    fun h => ⟨⟨h.1,by rw [h.2]; exact (mem_sdiff.mp hy).2⟩,h.2⟩⟩

def regular (P : Board) : Prop :=
  ∀ k < 3*P.size, P.mate k < 3*P.size ∧ P.mate (P.mate k) = k ∧ P.mate k/3 ≠ k/3

instance (P : Board) : Decidable (regular P) := by
  unfold regular
  infer_instance

def toRow (P : Board) (i j : ℕ) : Finset ℕ :=
  (range 3).filter fun d => P.mate (3*i+d)/3 = j

variable {v : ℕ → V} {P : Board} {k l : ℕ}

def Matches (R : G.Routes) (P : Board) (v : ℕ → V) : Prop :=
  ∀ i j, i < j → j < P.size → (toRow P i j).card = mult R (v i) (v j)

private theorem forward (hm : Matches R P v) (hr : regular P) :
    ∃ f : ℕ → V,
      (∀ k < 3*P.size, k/3 < P.mate k/3 → f k ∈ G.nb (v (k/3)) ∧
        R.dst (v (k/3)) (f k) = v (P.mate k/3)) ∧
      ∀ k < 3*P.size, ∀ l < 3*P.size, k/3 < P.mate k/3 →
        k/3 = l/3 → P.mate k/3 = P.mate l/3 → f k = f l → k = l := by
  have each (i j : ℕ) : ∃ e : ℕ → V, i < j → j < P.size →
      (∀ d ∈ toRow P i j, e d ∈ G.nb (v i) ∧ R.dst (v i) (e d) = v j) ∧
      Set.InjOn e (↑(toRow P i j) : Set ℕ) := by
    by_cases h : i < j ∧ j < P.size
    · let T := (G.nb (v i)).filter fun a => R.dst (v i) a = v j
      let g : ↥(toRow P i j) ≃ ↥T := equivOfCardEq (hm _ _ h.1 h.2)
      let e := fun d => if hd : d ∈ toRow P i j then (g ⟨d,hd⟩).val else v 0
      have val (d : ℕ) (hd : d ∈ toRow P i j) : e d = (g ⟨d,hd⟩).val := dite_eq_left hd
      refine ⟨e,fun _ _ => ⟨fun d hd => ?_,?_⟩⟩
      · rw [val d hd]
        exact mem_filter.mp (g _).2
      · intro a ha b hb hab
        rw [val a ha,val b hb] at hab
        exact congrArg Subtype.val (g.injective (Subtype.ext hab))
    · exact ⟨fun _ => v 0,fun hi hj => (h ⟨hi,hj⟩).elim⟩
  choose e he using each
  have port (t : ℕ) : t % 3 ∈ toRow P (t/3) (P.mate t/3) :=
    mem_filter.mpr ⟨mem_range.mpr (by omega),by rw [Nat.div_add_mod]⟩
  refine ⟨fun t => e (t/3) (P.mate t/3) (t % 3),fun t ht ho =>
    (he _ _ ho (by have := (hr t ht).1; omega)).1 _ (port t),?_⟩
  intro k hk l _ ho heq hdst h
  have hs := port l
  dsimp only at h
  rw [← heq,← hdst] at hs h
  have := (he _ _ ho (by have := (hr k hk).1; omega)).2 (port k) hs h
  omega

theorem occurs (hm : Matches R P v) (hr : regular P)
    (hv : (range P.size).image v = G.joints)
    (hi : Set.InjOn v (↑(range P.size) : Set ℕ)) :
    ∃ w, ({P with span := w} : Board).Occurs R := by
  obtain ⟨f,hf,hinj⟩ := forward R hm hr
  let p := fun k => if k/3 < P.mate k/3 then f k
    else R.back (v (P.mate k/3)) (f (P.mate k))
  have ep (k : ℕ) (ho : k/3 < P.mate k/3) : p k = f k := ite_eq_left ho
  have rp (k : ℕ) (hk : k < 3*P.size) (ho : k/3 < P.mate k/3) :
      p (P.mate k) = R.back (v (k/3)) (f k) := by
    unfold p
    rw [(hr k hk).2.1,ite_eq_right (not_lt_of_ge ho.le)]
  have prop (k : ℕ) (hk : k < 3*P.size) :
      p k ∈ G.nb (v (k/3)) ∧ R.dst (v (k/3)) (p k) = v (P.mate k/3) ∧
      R.back (v (k/3)) (p k) = p (P.mate k) := by
    obtain ⟨hb,he,ha⟩ := hr k hk
    rcases lt_or_gt_of_ne ha with ho | ho
    · have hm : P.mate k/3 < P.mate (P.mate k)/3 := by rwa [he]
      have hx : v (P.mate k/3) ∈ G.joints := by
        rw [← hv]
        exact mem_image_of_mem v (mem_range.mpr (by omega))
      obtain ⟨hp,ht⟩ := hf _ hb hm
      have eq := rp _ hb hm
      rw [he] at ht eq
      rw [eq,ep _ hm,← ht]
      exact ⟨R.back_mem hx hp,(R.undo hx hp).1,R.back_back hx hp⟩
    · rw [ep _ ho,rp _ hk ho]
      exact ⟨(hf k hk ho).1,(hf k hk ho).2,rfl⟩
  refine ⟨fun k => R.width (v (k/3)) (p k),v,p,hv,hi,
    quad_row (fun k hk => (prop k hk).1) ?_,fun k hk => (hr k hk).1,
    fun k hk => (prop k hk).2.1,fun k hk => (prop k hk).2.2,fun _ _ => rfl⟩
  intro k hk l hl he hp
  obtain ⟨bk,ek,ak⟩ := hr k hk
  obtain ⟨bl,el,_⟩ := hr l hl
  have hu : P.mate k/3 = P.mate l/3 := by
    apply hi (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
    rw [← (prop k hk).2.1,← (prop l hl).2.1,he,hp]
  rcases lt_or_gt_of_ne ak with ho | ho
  · have ok : P.mate k/3 < P.mate (P.mate k)/3 := by rwa [ek]
    have ol : P.mate l/3 < P.mate (P.mate l)/3 := by rwa [el,← hu,← he]
    have eq : f (P.mate k) = f (P.mate l) := by
      rw [← ep _ ok,← ep _ ol,← (prop k hk).2.2,← (prop l hl).2.2,he,hp]
    have eq' := hinj _ bk _ bl ok hu (by rwa [ek,el]) eq
    rw [← ek,eq',el]
  · exact hinj _ hk _ hl ho he hu (by rw [← ep _ ho,← ep l (by rwa [← hu,← he]),hp])

end Chroma.Board.Quad
end

/- QuadLayout -/
section
namespace Chroma.Board.Quad
open Finset

def upper (m : Tri) (i j : ℕ) := (m.getD i []).getD (j-i-1) 0

def cell (m : Tri) (i j : ℕ) := if i < j then upper m i j else if j < i then upper m j i else 0

variable {V : Type} {w : V → V → ℕ} {l : List V} {i j : ℕ}

private theorem upper_tri (d : V) (h : i < j) (hj : j < l.length) :
    upper (tri w l) i j = w (l.getD i d) (l.getD j d) := by
  induction l generalizing i j with
  | nil => contradiction
  | cons x l ih =>
    cases j with
    | zero => contradiction
    | succ j =>
      replace hj := Nat.lt_of_succ_lt_succ hj
      cases i with
      | zero =>
        change (l.map (w x)).getD j 0 = w x (l.getD j d)
        rw [List.getD_eq_getElem _ _ (by simpa using hj),List.getElem_map,List.getD_eq_getElem _ _ hj]
      | succ i =>
        unfold upper
        rw [Nat.succ_sub_succ_eq_sub]
        exact ih (Nat.lt_of_succ_lt_succ h) hj

private theorem cell_tri (sym : ∀ x y, w x y = w y x) (loop : ∀ x, w x x = 0)
    (d : V) (hi : i < l.length) (hj : j < l.length) :
    cell (tri w l) i j = w (l.getD i d) (l.getD j d) := by
  unfold cell
  split
  · exact upper_tri _ ‹_› hj
  · split
    · exact (upper_tri _ ‹_› hi).trans (sym _ _)
    · have : i = j := by omega
      rw [this,loop]

variable [DecidableEq V] {G : Frame V} (R : G.Routes)

structure Layout (n : ℕ) (m : Tri) (v : ℕ → V) : Prop where
  verts : (range n).image v = G.joints
  inj : Set.InjOn v (↑(range n) : Set ℕ)
  entry : ∀ i < n, ∀ j < n, cell m i j = mult R (v i) (v j)

theorem layout_exists (hj : G.joints.Nonempty) :
    ∃ m ∈ grow G.joints.card (List.replicate G.joints.card 3), ∃ v, Layout R G.joints.card m v := by
  obtain ⟨d,_⟩ := hj
  let w := fun x y => if x ∈ G.joints ∧ y ∈ G.joints then mult R x y else 0
  have valid {x y : V} (hx : x ∈ G.joints) (hy : y ∈ G.joints) :
      w x y = mult R x y := ite_eq_left ⟨hx,hy⟩
  have sym (x y : V) : w x y = w y x := by
    by_cases h : x ∈ G.joints ∧ y ∈ G.joints
    · rw [valid h.1 h.2,valid h.2 h.1,mult_symm R h.1 h.2]
    · unfold w
      rw [ite_eq_right h,ite_eq_right (mt And.symm h)]
  have loop (x : V) : w x x = 0 := by
    unfold w
    split
    next h => exact mult_diag R h.1
    next => rfl
  have hd (x : V) (hx : x ∈ G.joints.toList) : deg w G.joints.toList x = 3 := by
    rw [deg,← List.sum_toFinset _ G.joints.nodup_toList,Finset.toList_toFinset]
    replace hx := mem_toList.mp hx
    exact (sum_congr rfl (fun y hy => valid hx hy)).trans (mult_degree R hx)
  obtain ⟨l,hl,hm⟩ := grow_complete w sym loop G.joints.toList hd
  have hn := hl.symm.nodup G.joints.nodup_toList
  have he := hl.length_eq.trans G.joints.length_toList
  let v := fun i => l.getD i d
  have hv (i : ℕ) (hi : i < G.joints.card) : v i ∈ G.joints := by
    have h : i < l.length := he.symm ▸ hi
    unfold v
    rw [List.getD_eq_getElem _ _ h]
    exact mem_toList.mp (hl.mem_iff.mp (List.getElem_mem h))
  have hi : Set.InjOn v (↑(range G.joints.card) : Set ℕ) := by
    intro i h j h' eq
    have ha : i < l.length := he.symm ▸ mem_range.mp h
    have hb : j < l.length := he.symm ▸ mem_range.mp h'
    unfold v at eq
    rw [List.getD_eq_getElem _ _ ha,List.getD_eq_getElem _ _ hb] at eq
    exact congrArg Fin.val (List.nodup_iff_injective_get.mp hn (a₁ := ⟨i,ha⟩) (a₂ := ⟨j,hb⟩) eq)
  rw [G.joints.length_toList] at hm
  refine ⟨tri w l,hm,v,?_,hi,fun i h j h' => ?_⟩
  · apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
      exact hv i (mem_range.mp hi)
    · rw [card_image_of_injOn hi,card_range]
  · exact (cell_tri sym loop d (he.symm ▸ h) (he.symm ▸ h')).trans (valid (hv i h) (hv j h'))

end Chroma.Board.Quad
end

/- QuadChecks -/
section
namespace Chroma.Board.Quad
open Finset

def Good (P : Board) (n : ℕ) (m : Tri) (f : ℕ → ℕ) : Prop :=
  P.size = n ∧ ∀ j < n, f j < n ∧
    ∀ i < j, f i ≠ f j ∧ (toRow P i j).card = cell m (f i) (f j)

instance (P : Board) (n : ℕ) (m : Tri) (f : ℕ → ℕ) : Decidable (Good P n m f) := by
  unfold Good
  infer_instance

def Cut (n : ℕ) (m : Tri) (a : ℕ) : Prop :=
  let s := (range n).filter (fun i => a.testBit i)
  0 < s.card ∧ s.card < n ∧ (∑ i ∈ s, ∑ j ∈ range n \ s, cell m i j) < 2

instance (n : ℕ) (m : Tri) (a : ℕ) : Decidable (Cut n m a) := by
  unfold Cut
  infer_instance

def read (n : ℕ) (m : Tri) (x : ℕ) : Bool :=
  if x % 32 = 0 then decide (Cut n m (x / 32)) else
  match quadCores[x % 32 - 1]? with
  | none => false
  | some p => decide (Good p n m (fun i => (x >>> (5+3*i)) % 8))

def audit (n : ℕ) : List Tri → List ℕ → Bool
  | [], _ => true
  | _::_, [] => false
  | m::ms,x::xs => read n m x && audit n ms xs

theorem all_regular : ∀ P ∈ quadCores, regular P := by decide +kernel

end Chroma.Board.Quad
end

/- QuadDataEight -/
section
namespace Chroma.Board.Quad

theorem acceptedEight :
    audit 8 (grow 8 (List.replicate 8 3))
      [390350701,500723797,499806293,1600,398739053,256555286,500436623,493233459,433328015,264941846,
   427173171,509773165,499388079,257472790,493235251,265859350,432279471,427174963,368877621,367960117,
   1888,518161517,499149518,500196046,1600,398870093,465987672,515393103,312395343,508741193,
   509887850,507135567,467034200,371115599,516081225,245302864,518276202,447235951,524576888,312248175,
   425070479,197849366,435430707,508724841,250548501,361533328,301086035,132833814,282466255,226320663,
   361256912,525616233,509789517,510018890,524698953,2016,525623416,438978415,370968431,198766870,
   424021935,435432499,516064873,132704790,368194643,348526543,167600407,524567913,242176277,294424496,
   294279120,360505397,359587893,1760,178194032,352870352,285892560,2016,518177869,518407242,
   525747273,2016,506598862,514208149,514987214,312443731,371163987,1600,254414733,254283693,
   368675348,160255887,510284563,348526545,518542099,160239535,282466257,218976143,510286355,348397521,
   1504,138045391,2016,518543891,218959791,282337233,204105679,2016,992,416,
   416,416,416,3200,500216206,501262734,388940847,332836920,523928623,516064874,
   447661103,515671087,333883448,254755888,524453226,467043373,518308905,525648937,358676878,359723406,
   1760,188623922,524469578,525648938,2016,518308909,518423594,525763625,2016,452363313,
   397198382,465208366,246296971,2016,992,992,416,3200,388956979,515116686,
   447677235,521544373,523505038,425070481,92903343,516721427,359010193,524978963,92886991,435884308,
   236722093,236591053,329041230,443958609,465061198,1504,236731051,2016,518560019,210573231,
   290594769,203073487,2016,992,992,500998196,218791115,218785741,2016,992,
   352,352,352,352,352,388370318,395584469,396758670,465240627,523960883,
   1760,328894062,396904046,376718961,367267729,524995091,84500431,1504,525914387,300029873,
   143335375,135981007,2016,992,427497748,169615277,169484237,169622443,2016,992,
   492625972,160070859,160065485,2016,992,484237396,92978379,92973005,2016,992,
   480,480,480,224,224,224,224,224,398897426,398954768,
   332837138,465244433,523964689,1664,252794762,252778410,399284267,509958190,466047247,524767502,
   1504,467079439,518330414,525799694,132848152,2016,992,467194123,168009642,167993290,
   525799692,2016,992,518459661,518574346,525914377,2016,992,480,480,
   480,224,224,224,224,224,96,96,96,96,
   96,96,96,96,96,96,96,96,96,96,
   96,96,96,96,96,96,96,96,96,96,
   96,96,96] = true := by
  decide +kernel

end Chroma.Board.Quad
end

/- QuadSound -/
section
namespace Chroma.Board.Quad
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {R : G.Routes}
  {v : ℕ → V} {n : ℕ} {m : Tri}

def Classified (R : G.Routes) : Prop := ∃ P ∈ quadCores, ∃ w, ({P with span := w} : Board).Occurs R

theorem Layout.good (h : Layout R n m v) {P : Board} (hp : P ∈ quadCores)
    {f : ℕ → ℕ} (ha : Good P n m f) : Classified R := by
  obtain ⟨hn,hg⟩ := ha
  have hi : Set.InjOn f (↑(range n) : Set ℕ) := by
    intro i a j b e
    rcases lt_trichotomy i j with lt|eq|gt
    · exact ((hg j (mem_range.mp b)).2 i lt).1.elim e
    · exact eq
    · exact ((hg i (mem_range.mp a)).2 j gt).1.elim e.symm
  have he : (range n).image f = range n := by
    apply eq_of_subset_of_card_le
    · intro i a
      obtain ⟨j,hj,rfl⟩ := mem_image.mp a
      exact mem_range.mpr (hg j (mem_range.mp hj)).1
    · rw [card_image_of_injOn hi]
  have hv : (range P.size).image (v ∘ f) = G.joints := by rw [hn,← image_image,he,h.verts]
  have hz : Set.InjOn (v ∘ f) (↑(range P.size) : Set ℕ) := by
    apply card_image_iff.mp
    rw [hv,← h.verts,card_image_of_injOn h.inj,hn]
  refine ⟨P,hp,occurs R ?_ (all_regular _ hp) hv hz⟩
  intro i j hij hj
  rw [hn] at hj
  have hi' := hij.trans hj
  exact ((hg j hj).2 i hij).2.trans (h.entry _ (hg i hi').1 _ (hg j hj).1)

theorem Layout.not_cut (h : Layout R n m v) (hl : R.Stable 2) (a : ℕ) : ¬ Cut n m a := by
  let s := (range n).filter (fun i => a.testBit i)
  have hs : s ⊆ range n := filter_subset _ _
  have hi : Set.InjOn v (↑s : Set ℕ) := h.inj.mono hs
  have hb : Set.InjOn v (↑(range n \ s) : Set ℕ) := h.inj.mono sdiff_subset
  have hf : G.joints \ s.image v = (range n \ s).image v := by
    rw [← h.verts]
    ext x
    constructor
    · intro e
      obtain ⟨e,g⟩ := mem_sdiff.mp e
      obtain ⟨i,hx,rfl⟩ := mem_image.mp e
      exact mem_image.mpr ⟨i,mem_sdiff.mpr ⟨hx,fun hm => g (mem_image_of_mem v hm)⟩,rfl⟩
    · intro e
      obtain ⟨i,hx,rfl⟩ := mem_image.mp e
      obtain ⟨hx,hx'⟩ := mem_sdiff.mp hx
      refine mem_sdiff.mpr ⟨mem_image_of_mem v hx,fun he => hx' ?_⟩
      obtain ⟨j,hj,hv⟩ := mem_image.mp he
      exact h.inj (hs hj) hx hv ▸ hj
  intro cut
  obtain ⟨hp,hu,hc⟩ := cut
  have hss : s.image v ⊂ G.joints := by
    rw [← h.verts]
    exact Finset.ssubset_iff_subset_ne.mpr ⟨image_mono _ hs,fun e => by
      have := congrArg Finset.card e
      rw [card_image_of_injOn hi,card_image_of_injOn h.inj,card_range] at this
      exact Nat.ne_of_lt hu this⟩
  have hm := hl _ hss ((card_pos.mp hp).image v)
  rw [mult_cross R hss.1,hf,sum_image hi] at hm
  refine Nat.not_lt_of_ge hm (lt_of_eq_of_lt ?_ hc)
  apply sum_congr rfl
  intro i e
  rw [sum_image hb]
  exact sum_congr rfl (fun j g => (h.entry _ (mem_range.mp (hs e)) _
    (mem_range.mp (mem_sdiff.mp g).1)).symm)

theorem checked (hl : R.Stable 2) {ms : List Tri} {xs : List ℕ} (ha : audit n ms xs = true)
    (hm : m ∈ ms) (h : Layout R n m v) : Classified R := by
  induction ms generalizing xs with
  | nil => contradiction
  | cons p ps ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [audit,Bool.and_eq_true] at ha
      rcases List.mem_cons.mp hm with rfl | he
      · have hread := ha.1
        unfold read at hread
        split at hread
        · exact (h.not_cut hl _ (of_decide_eq_true hread)).elim
        · split at hread
          next => contradiction
          next hp => exact h.good (List.mem_of_getElem? hp) (of_decide_eq_true hread)
      · exact ih ha.2 he

end Chroma.Board.Quad
end

/- QuadDataSmall -/
section
namespace Chroma.Board.Quad

theorem acceptedTwo :
    audit 2 (grow 2 (List.replicate 2 3))
      [257] = true := by
  decide +kernel

theorem acceptedFour :
    audit 4 (grow 4 (List.replicate 4 3))
      [53507,53506,96] = true := by
  decide +kernel

theorem acceptedSix :
    audit 6 (grow 6 (List.replicate 6 3))
      [4605252,3498248,5653572,3869191,3754503,416,5555236,5669924,3842086,3696710,
   3756295,3418502,352,2709767,2648166,2500998,1452678,480,224,5704198,
   5705989,5820676,480,224,96,96,96] = true := by
  decide +kernel

end Chroma.Board.Quad
end

/- AtlasInks -/
section
/-! Expanded table colourings in vertex order, with the lower and
upper bounds for the set of ports that read zero. -/
namespace Chroma.PortAtlas

def inkT2x2 : List Ink :=
  [⟨2836,16,16⟩,⟨436,4,4⟩,⟨2332,16,16⟩,
   ⟨1820,48,48⟩,⟨412,4,4⟩,⟨380,12,12⟩,
   ⟨3649,32,32⟩,⟨1249,8,8⟩,⟨1737,8,56⟩,
   ⟨3177,32,44⟩,⟨1581,4,20⟩,⟨621,16,20⟩,
   ⟨918,16,28⟩,⟨2358,4,52⟩,⟨3395,48,48⟩,
   ⟨1603,32,32⟩,⟨1235,12,12⟩,⟨1123,8,8⟩,
   ⟨2439,8,40⟩,⟨2199,32,40⟩]

def inkT2x4 : List Ink :=
  [⟨39700,16,208⟩,⟨37148,64,64⟩,⟨39196,16,112⟩,
   ⟨19740,32,176⟩,⟨18204,16,176⟩,⟨35612,16,176⟩,
   ⟨4508,4,4⟩,⟨4476,12,12⟩,⟨58945,128,176⟩,
   ⟨50281,128,140⟩,⟨7245,32,104⟩,⟨4941,16,24⟩,
   ⟨26157,4,116⟩,⟨8813,16,20⟩,⟨9837,64,116⟩,
   ⟨11885,32,100⟩,⟨5014,16,28⟩,⟨53571,128,208⟩,
   ⟨28995,64,208⟩,⟨57923,128,208⟩,⟨17987,32,32⟩,
   ⟨26179,128,224⟩,⟨17619,12,12⟩,⟨17507,8,8⟩,
   ⟨39303,8,232⟩,⟨50199,128,132⟩,⟨13335,64,100⟩,
   ⟨34967,128,136⟩,⟨39063,32,232⟩,⟨47255,64,104⟩]

def inkT2x6 : List Ink :=
  [⟨629524,16,976⟩,⟨594204,256,256⟩,⟨626972,64,448⟩,
   ⟨291100,64,704⟩,⟨635164,64,320⟩,⟨629020,16,496⟩,
   ⟨281884,32,560⟩,⟨280348,16,560⟩,⟨419612,16,464⟩,
   ⟨943681,512,752⟩,⟨419529,8,1016⟩,⟨803945,512,524⟩,
   ⟨214121,256,396⟩,⟨115789,128,392⟩,⟨78925,64,104⟩,
   ⟨629837,32,424⟩,⟨419373,4,500⟩,⟨140909,64,116⟩,
   ⟨157293,256,500⟩,⟨583277,128,692⟩,⟨72854,32,108⟩,
   ⟨70550,16,28⟩,⟨629046,4,1012⟩,⟨856387,512,784⟩,
   ⟨463171,256,784⟩,⟨315715,128,208⟩,⟨891203,512,736⟩,
   ⟨280131,32,32⟩,⟨288323,128,224⟩,⟨419395,512,992⟩,
   ⟨321091,128,160⟩,⟨629127,8,1000⟩,⟨115735,128,388⟩,
   ⟨78871,64,100⟩,⟨222743,256,356⟩,⟨624791,128,904⟩,
   ⟨628887,32,1000⟩,⟨635543,64,856⟩]

def inkT2x8 : List Ink :=
  [⟨10162612,260,3332⟩,⟨1167796,132,452⟩,⟨10031388,256,1792⟩,
   ⟨5050652,512,2816⟩,⟨10162460,256,1280⟩,⟨4485404,64,2240⟩,
   ⟨6713628,64,1856⟩,⟨10066204,16,2032⟩,⟨6711068,16,2000⟩,
   ⟨4670689,264,904⟩,⟨4515553,136,184⟩,⟨6710985,8,4088⟩,
   ⟨1164365,128,392⟩,⟨10077261,128,1672⟩,⟨1121357,32,104⟩,
   ⟨10067021,32,1960⟩,⟨6710829,4,2036⟩,⟨2238061,64,116⟩,
   ⟨2516589,1024,2036⟩,⟨9332333,512,2804⟩,⟨1271405,256,372⟩,
   ⟨10066230,4,4084⟩,⟨5050691,512,784⟩,⟨4485443,64,208⟩,
   ⟨14260547,2048,3040⟩,⟨5085507,512,736⟩,⟨4482627,128,224⟩,
   ⟨6710851,2048,4064⟩,⟨4515395,128,160⟩,⟨10066311,8,4072⟩,
   ⟨3425303,1024,1540⟩,⟨1262615,256,388⟩,⟨3565079,1024,1508⟩,
   ⟨1271319,256,356⟩,⟨10077335,128,3720⟩,⟨9996439,512,3592⟩,
   ⟨10066071,32,4072⟩,⟨10072727,64,3928⟩]

def inkT2x10 : List Ink :=
  [⟨186789396,4128,4208⟩,⟨185668020,4100,4100⟩,⟨162599348,1028,13316⟩,
   ⟨161157556,260,15620⟩,⟨161067444,68,16196⟩,⟨161291548,544,7024⟩,
   ⟨193498689,4128,14368⟩,⟨82208481,2056,3064⟩,⟨72247009,520,760⟩,
   ⟨71624417,136,184⟩,⟨71585505,40,40⟩,⟨35791433,24,24⟩,
   ⟨35808841,264,504⟩,⟨121914569,4104,6152⟩,⟨113525961,2056,10248⟩,
   ⟨107758793,520,14856⟩,⟨107375817,40,16296⟩,⟨154420301,5120,5640⟩,
   ⟨35841101,160,424⟩,⟨17904717,64,104⟩,⟨71591469,132,8436⟩,
   ⟨71722541,516,9204⟩,⟨107374125,4,8180⟩,⟨20342381,1024,1524⟩,
   ⟨143165462,8196,8196⟩,⟨160991254,516,15876⟩,⟨60397878,4100,6132⟩,
   ⟨18061622,260,372⟩,⟨17905974,68,84⟩,⟨17898806,36,100⟩,
   ⟨122119747,4352,15200⟩,⟨160502151,1032,15384⟩,⟨161026439,264,16152⟩,
   ⟨161061255,8,16360⟩,⟨29639703,2048,6148⟩,⟨28870679,5120,5636⟩,
   ⟨17942039,160,420⟩,⟨161072279,128,16008⟩]

def inkT4x4 : List Ink :=
  [⟨594204,256,256⟩,⟨626972,64,448⟩,⟨315676,128,704⟩,
   ⟨577820,128,704⟩,⟨291100,64,704⟩,⟨71964,16,16⟩,
   ⟨72092,4,28⟩,⟨70876,8,44⟩,⟨120028,136,492⟩,
   ⟨71900,8,44⟩,⟨315868,136,732⟩,⟨70780,4,44⟩,
   ⟨420937,32,992⟩,⟨804457,512,572⟩,⟨115789,128,416⟩,
   ⟨78925,64,96⟩,⟨278989,8,536⟩,⟨418349,4,452⟩,
   ⟨418413,16,476⟩,⟨140909,64,92⟩,⟨157293,256,476⟩,
   ⟨583277,128,668⟩,⟨420077,8,488⟩,⟨278845,4,516⟩,
   ⟨80278,64,124⟩,⟨626998,4,964⟩,⟨857155,512,832⟩,
   ⟨463939,256,832⟩,⟨468035,256,832⟩,⟨287811,128,128⟩,
   ⟨418883,512,896⟩,⟨464707,272,888⟩,⟨281875,32,52⟩,
   ⟨280339,16,52⟩,⟨476947,272,948⟩,⟨280355,16,52⟩,
   ⟨279651,8,8⟩,⟨280163,32,56⟩,⟨72775,32,96⟩,
   ⟨70471,16,88⟩,⟨628871,32,928⟩,⟨629127,8,952⟩,
   ⟨803095,512,516⟩,⟨213271,256,388⟩,⟨559511,512,568⟩,
   ⟨625047,128,952⟩,⟨731543,256,376⟩,⟨629543,16,916⟩]

def inkT4x6 : List Ink :=
  [⟨10072340,64,3904⟩,⟨11676116,1032,1068⟩,⟨5050652,512,2816⟩,
   ⟨9244956,512,2816⟩,⟨10162460,256,1280⟩,⟨10015004,640,1728⟩,
   ⟨1119452,8,44⟩,⟨5050844,520,2844⟩,⟨4657628,264,2844⟩,
   ⟨4510172,136,2268⟩,⟨4658300,260,2860⟩,⟨15098945,2048,3008⟩,
   ⟨8972129,144,180⟩,⟨6710089,16,4056⟩,⟨12863081,2048,2108⟩,
   ⟨2376781,1536,1568⟩,⟨2507853,1152,1952⟩,⟨1164365,128,416⟩,
   ⟨4473293,8,2072⟩,⟨6709869,16,2012⟩,⟨9332333,512,2780⟩,
   ⟨8971885,128,2204⟩,⟨6711533,8,2024⟩,⟨6709565,4,1988⟩,
   ⟨10064326,8,4056⟩,⟨1128854,64,124⟩,⟨4658243,256,832⟩,
   ⟨4662339,256,832⟩,⟨7496771,1280,3456⟩,⟨5137475,512,640⟩,
   ⟨7411523,1040,3192⟩,⟨5052227,528,888⟩,⟨4659011,272,888⟩,
   ⟨5053715,544,884⟩,⟨4474643,16,52⟩,⟨10067015,32,4000⟩,
   ⟨1119047,16,88⟩,⟨10066311,8,4024⟩,⟨3424535,1024,1540⟩,
   ⟨1147159,384,388⟩,⟨1671447,1152,1924⟩,⟨11676055,1024,1144⟩,
   ⟨10168727,256,3448⟩,⟨10066727,16,3988⟩]

def inkT4x8 : List Ink :=
  [⟨17897700,40,44⟩,⟨17897908,4,52⟩,⟨30480668,2064,7184⟩,
   ⟨17897884,4,28⟩,⟨71584545,20,52⟩,⟨71585377,32,44⟩,
   ⟨54806089,4104,6200⟩,⟨107758409,528,14872⟩,⟨107373385,16,16344⟩,
   ⟨71582285,24,8216⟩,⟨18629069,520,1560⟩,⟨17940941,136,408⟩,
   ⟨107373101,4,8132⟩,⟨35791981,72,108⟩,⟨71590509,144,8412⟩,
   ⟨35807853,272,476⟩,⟨71721581,528,9180⟩,⟨36069997,1040,2012⟩,
   ⟨107373165,16,8156⟩,⟨71787117,272,9052⟩,⟨71594605,80,8412⟩,
   ⟨143189613,128,8348⟩,⟨29638973,2052,6148⟩,⟨18628925,516,1540⟩,
   ⟨161059270,8,16344⟩,⟨20550086,1032,1496⟩,⟨17940886,144,412⟩,
   ⟨71779427,264,904⟩,⟨71583331,32,56⟩,⟨20204615,1056,1568⟩,
   ⟨18041927,288,416⟩,⟨54805319,4112,6168⟩,⟨20202311,1040,1560⟩,
   ⟨161060999,32,16288⟩,⟨17895815,24,88⟩,⟨159943047,2056,14392⟩,
   ⟨160991623,520,15928⟩,⟨152115591,4104,12408⟩,⟨219224455,8200,12408⟩,
   ⟨160504199,1032,15480⟩,⟨164698503,2056,11384⟩,⟨161061255,8,16312⟩,
   ⟨143165719,8208,8244⟩,⟨186788247,4096,4216⟩]

def inkT4x10 : List Ink :=
  [⟨2433816860,16400,16400⟩,⟨876889673,16392,24632⟩,⟨572679753,264,504⟩,
   ⟨572940909,1040,2012⟩,⟨1717985901,16,32732⟩,⟨585523821,2064,7132⟩,
   ⟨1145528941,272,33628⟩,⟨2559082902,8208,57372⟩,⟨286376342,144,412⟩,
   ⟨1145332835,136,136⟩,⟨2575862151,2056,63544⟩,⟨2579007879,1032,63032⟩,
   ⟨2635143559,8200,45176⟩,⟨2576980359,8,65464⟩]

def inkT6x6 : List Ink :=
  [⟨186817812,4128,4272⟩,⟨186816980,4104,4332⟩,⟨164737572,2112,11328⟩,
   ⟨161329700,576,15168⟩,⟨74518812,1024,11264⟩,⟨160239900,2560,6912⟩,
   ⟨17909532,16,176⟩,⟨17930460,40,108⟩,⟨143554145,576,732⟩,
   ⟨143542113,528,564⟩,⟨124160225,4104,14088⟩,⟨74877153,1032,3336⟩,
   ⟨107398217,128,16256⟩,⟨205809257,8192,8444⟩,⟨40125517,4608,7808⟩,
   ⟨18629709,512,1664⟩,⟨71575117,72,8312⟩,⟨71569869,8,8216⟩,
   ⟨18616781,520,1560⟩,⟨18048717,264,360⟩,⟨73802349,2064,12060⟩,
   ⟨36062829,1056,1980⟩,⟨107357805,64,8060⟩,⟨40265325,4096,8060⟩,
   ⟨149317229,2048,11132⟩,⟨107384429,32,8108⟩,⟨107745597,516,6660⟩,
   ⟨18061718,256,508⟩,⟨161026358,4,16132⟩,⟨80823363,2048,3328⟩,
   ⟨119948355,5120,13824⟩,⟨71585043,32,52⟩,⟨71594595,80,216⟩,
   ⟨60408903,4224,5760⟩,⟨54801479,4160,6240⟩,⟨17904711,64,352⟩,
   ⟨160536711,1056,15840⟩,⟨17897863,72,376⟩,⟨161061255,8,16120⟩,
   ⟨54792471,4096,6148⟩,⟨26743063,4608,7684⟩,⟨159947031,2064,14580⟩,
   ⟨160995735,512,16120⟩,⟨162699671,1024,13816⟩,⟨205797783,8256,8280⟩,
   ⟨161061671,16,16084⟩]

def inkT6x8 : List Ink :=
  [⟨286365980,16,112⟩,⟨286362012,36,188⟩,⟨572941897,1032,2040⟩,
   ⟨1145316941,72,32888⟩,⟨1717969517,16,32540⟩,⟨572925549,1088,1916⟩,
   ⟨2559056278,8256,57468⟩,⟨1145333283,144,244⟩,⟨1145325155,32,56⟩,
   ⟨2576980103,32,65248⟩,⟨286333319,72,376⟩,⟨2559089031,8200,57592⟩]

def inkT6x10 : List Ink :=
  []

def inkT8x8 : List Ink :=
  [⟨36927770908,36864,192512⟩,⟨4581792028,144,752⟩,⟨27487511149,16,130076⟩,
   ⟨9167070829,4096,7676⟩,⟨18893521987,36864,62464⟩,⟨18325202467,144,244⟩,
   ⟨41231681671,128,260992⟩,⟨40945424791,32768,230392⟩]

def inkT8x10 : List Ink :=
  []

def inkT10x10 : List Ink :=
  []

def inkQ : List Ink :=
  [⟨9924,64,96⟩,⟨42708,16,112⟩,⟨43732,16,112⟩,
   ⟨35124,128,144⟩,⟨43380,32,176⟩,⟨43636,32,176⟩,
   ⟨6732,32,96⟩,⟨18972,16,144⟩,⟨25281,16,144⟩,
   ⟨27345,64,208⟩,⟨43729,64,208⟩,⟨38961,32,96⟩,
   ⟨39537,128,224⟩,⟨43633,128,224⟩,⟨39501,16,112⟩,
   ⟨43597,16,112⟩,⟨27165,32,176⟩,⟨43549,32,176⟩,
   ⟨41283,128,144⟩,⟨42003,64,96⟩,⟨43335,64,208⟩,
   ⟨43591,64,208⟩,⟨42519,128,224⟩,⟨43543,128,224⟩]

def inkB2 : List Ink :=
  []

def inkB4 : List Ink :=
  [⟨1679760,1024,1920⟩,⟨1856368,512,1664⟩,⟨3707760,1024,1664⟩,
   ⟨1676144,1024,1792⟩,⟨289892,192,192⟩,⟨728220,256,832⟩,
   ⟨857308,512,832⟩,⟨2549253,128,1728⟩,⟨2491941,256,1792⟩,
   ⟨2500533,256,1856⟩,⟨2510221,128,896⟩,⟨1691021,128,640⟩,
   ⟨3424717,1024,1536⟩,⟨2377421,512,1536⟩,⟨421165,512,896⟩,
   ⟨564495,64,64⟩,⟨1125791,64,1088⟩,⟨1682847,64,960⟩]

def inkB6 : List Ink :=
  [⟨26845584,4096,8064⟩,⟨31039888,2048,7040⟩,⟨20554128,1024,1408⟩,
   ⟨35889552,256,256⟩,⟨17949072,128,384⟩,⟨54809456,4096,6272⟩,
   ⟨20206448,1024,1664⟩,⟨57037680,4096,5888⟩,⟨18649968,512,1664⟩,
   ⟨26841968,4096,7936⟩,⟨31036272,2048,6912⟩,⟨4484196,192,192⟩,
   ⟨18644084,576,5824⟩,⟨4660380,256,832⟩,⟨46704133,2048,2112⟩,
   ⟨40297989,128,7872⟩,⟨39978533,1024,7168⟩,⟨40240677,256,7936⟩,
   ⟨40764965,512,6912⟩,⟨39987125,1024,7232⟩,⟨48375733,2048,3136⟩,
   ⟨40249269,256,8000⟩,⟨40773557,512,6976⟩,⟨40127885,512,3584⟩,
   ⟨40324493,256,3456⟩,⟨38029005,2048,6144⟩,⟨40257229,128,8064⟩,
   ⟨4615469,512,896⟩,⟨6712621,2048,3968⟩,⟨17903007,64,4160⟩,
   ⟨26848671,64,4032⟩]

def inkB8 : List Ink :=
  [⟨429498768,16384,32640⟩,⟨597270928,4096,6016⟩,⟨747348368,8448,25344⟩,
   ⟨143337572,320,832⟩,⟨71593060,192,192⟩,⟨474249332,8256,8384⟩,
   ⟨121928820,4160,14528⟩,⟨298089588,2112,22720⟩,⟨74742900,1088,3776⟩,
   ⟨287079540,576,18112⟩,⟨644947100,1024,13376⟩,⟨644291740,256,15680⟩,
   ⟨644654597,512,31296⟩,⟨73532965,3072,3072⟩,⟨644220453,256,32512⟩,
   ⟨228165429,8192,12032⟩,⟨639772597,4096,28736⟩,⟨643966901,1024,31808⟩,
   ⟨652355509,2048,27712⟩,⟨644229045,256,32576⟩,⟨644753333,512,31552⟩,
   ⟨644238733,128,16256⟩,⟨107375917,8192,16256⟩,⟨82210093,2048,2944⟩,
   ⟨72248621,512,640⟩,⟨286338463,64,16448⟩,⟨286371231,320,16832⟩,
   ⟨429501855,64,16320⟩]

def inkB10 : List Ink :=
  [⟨1145334884,192,192⟩,⟨3507566708,32832,49216⟩,⟨1292975220,8256,12352⟩,
   ⟨1154563188,2112,3136⟩,⟨1148271732,1088,3136⟩,⟨10303449013,4096,127040⟩,
   ⟨10316031925,2048,126016⟩,⟨5171862799,16448,90176⟩,⟨6585621775,32832,32832⟩,
   ⟨6854057231,8256,57408⟩,⟨6871883023,576,65088⟩,⟨4581305759,64,65600⟩,
   ⟨4581338527,320,65984⟩,⟨4590251423,4160,73664⟩,⟨4724469151,16448,98240⟩,
   ⟨6871952799,64,65472⟩]

def inkD1 : List Ink :=
  [⟨666448,64,576⟩,⟨568144,64,704⟩,⟨335824,256,832⟩,
   ⟨22012,128,192⟩,⟨691009,128,640⟩,⟨568129,128,704⟩,
   ⟨348097,256,896⟩,⟨682237,128,896⟩,⟨21967,64,192⟩,
   ⟨694495,64,832⟩]

def inkD3 : List Ink :=
  [⟨8956752,64,2240⟩,⟨10231248,512,2624⟩,⟨6626000,512,3648⟩,
   ⟨10066708,128,1920⟩,⟨10070804,128,1920⟩,⟨13703380,2048,3392⟩,
   ⟨11606228,1024,3392⟩,⟨10033364,2048,3904⟩,⟨9083092,512,832⟩,
   ⟨10131668,2048,3904⟩,⟨10066900,256,1856⟩,⟨10114556,128,3264⟩,
   ⟨8956737,128,2240⟩,⟨10243521,512,2688⟩,⟨6638273,512,3712⟩,
   ⟨10054405,64,1856⟩,⟨10070789,64,1856⟩,⟨13715653,2048,3456⟩,
   ⟨11618501,1024,3456⟩,⟨10045637,2048,3968⟩,⟨9070789,512,896⟩,
   ⟨10119365,2048,3968⟩,⟨10054597,256,1920⟩,⟨1616757,1024,1600⟩,
   ⟨9070653,64,704⟩,⟨9070845,128,896⟩,⟨1616727,1024,1664⟩,
   ⟨10114511,64,3264⟩,⟨9082911,128,704⟩,⟨9083103,64,832⟩]

def inkD5 : List Ink :=
  [⟨160963024,512,15936⟩,⟨160078288,2048,14400⟩,⟨121903824,4096,6208⟩,
   ⟨108272336,1024,13888⟩,⟨107748048,512,14912⟩,⟨161065748,128,8064⟩,
   ⟨219224276,8192,12608⟩,⟨147921108,2048,3392⟩,⟨145823956,1024,3392⟩,
   ⟨144251092,2048,3904⟩,⟨161028308,8192,16192⟩,⟨228137172,8192,12096⟩,
   ⟨185739476,4096,12608⟩,⟨194652372,4096,14144⟩,⟨161098708,256,8000⟩,
   ⟨161109500,128,15552⟩,⟨160975297,512,16000⟩,⟨160065985,2048,14464⟩,
   ⟨121916097,4096,6272⟩,⟨108284609,1024,13952⟩,⟨107760321,512,14976⟩,
   ⟨161065733,64,8000⟩,⟨219236549,8192,12672⟩,⟨147933381,2048,3456⟩,
   ⟨145836229,1024,3456⟩,⟨144263365,2048,3968⟩,⟨161040581,8192,16256⟩,
   ⟨228149445,8192,12160⟩,⟨185764037,4096,12672⟩,⟨194676933,4096,14208⟩,
   ⟨161123269,256,8064⟩,⟨228131045,8192,12032⟩,⟨18393973,1024,1600⟩,
   ⟨26782581,4096,7744⟩,⟨143288381,64,704⟩,⟨228131030,8192,12032⟩,
   ⟨18393943,1024,1664⟩,⟨26782551,4096,7808⟩,⟨161109455,64,15552⟩,
   ⟨143300639,128,704⟩]

def inkD7 : List Ink :=
  [⟨2579765712,2048,59456⟩,⟨2609387984,4096,55360⟩,⟨2576882128,512,65088⟩,
   ⟨323394000,4096,6208⟩,⟨1950620368,16384,24640⟩,⟨1718885072,1024,63040⟩,
   ⟨2293939056,1088,36416⟩,⟨2577017684,64,32320⟩,⟨2293307604,1024,3392⟩,
   ⟨2308511956,8192,16192⟩,⟨2576947412,32768,65344⟩,⟨3650689236,32768,48960⟩,
   ⟨2375620820,8192,12096⟩,⟨1293064404,8192,12608⟩,⟨2295998676,2048,2880⟩,
   ⟨2577046484,256,32576⟩,⟨2579777985,2048,59520⟩,⟨2609400257,4096,55424⟩,
   ⟨2576894401,512,65152⟩,⟨323381697,4096,6272⟩,⟨1950632641,16384,24704⟩,
   ⟨1718897345,1024,63104⟩,⟨2577042245,128,32384⟩,⟨2293319877,1024,3456⟩,
   ⟨2308524229,8192,16256⟩,⟨2576959685,32768,65408⟩,⟨3650701509,32768,49024⟩,
   ⟨2375633093,8192,12160⟩,⟨2296023237,2048,2944⟩,⟨1293052101,8192,12672⟩,
   ⟨2577034181,256,32640⟩,⟨2433876853,16384,16384⟩,⟨2568094581,4096,28672⟩,
   ⟨2576483189,1024,31744⟩,⟨295218037,4096,7744⟩,⟨429435765,16384,32320⟩,
   ⟨2290772029,64,704⟩,⟨2293951299,1152,36480⟩,⟨2433876823,16384,16384⟩,
   ⟨2568094551,4096,28672⟩,⟨2576483159,1024,31744⟩,⟨295218007,4096,7808⟩,
   ⟨429435735,16384,32384⟩,⟨2290784287,128,704⟩]

def inkD9 : List Ink :=
  [⟨18328338256,1088,134720⟩,⟨41264103248,4160,120896⟩,⟨41234471376,2048,256064⟩,
   ⟨41230539216,2048,260160⟩,⟨41231587792,512,261696⟩,⟨31210085072,65536,98368⟩,
   ⟨27502320336,4096,251968⟩,⟨9538550640,16448,24640⟩,⟨4581763924,1088,1600⟩,
   ⟨4590152532,4160,7744⟩,⟨41231723348,64,130624⟩,⟨36650424532,512,832⟩,
   ⟨36651473108,2048,3904⟩,⟨36936685780,32768,65344⟩,⟨41231653076,131072,261952⟩,
   ⟨18472933588,8192,12608⟩,⟨41231734268,128,261312⟩,⟨18328375105,1152,134784⟩,
   ⟨41264140097,4224,120960⟩,⟨41234483649,2048,256128⟩,⟨41230551489,2048,260224⟩,
   ⟨41231600065,512,261760⟩,⟨31210097345,65536,98432⟩,⟨27502332609,4096,252032⟩,
   ⟨4581788485,1152,1664⟩,⟨4590177093,4224,7808⟩,⟨41231747909,128,130688⟩,
   ⟨36650436805,512,896⟩,⟨36651485381,2048,3968⟩,⟨36936698053,32768,65408⟩,
   ⟨41231665349,131072,262016⟩,⟨18472921285,8192,12672⟩,⟨41231188853,1024,130048⟩,
   ⟨6871886709,65536,130624⟩,⟨4623739765,4096,5696⟩,⟨9538562883,16512,24704⟩,
   ⟨41231188823,1024,130048⟩,⟨6871886679,65536,130688⟩,⟨4623739735,4096,5760⟩,
   ⟨41231734223,64,261312⟩]

def inkD11 : List Ink :=
  [⟨73301240660,1088,1600⟩,⟨73309629268,4160,7744⟩,⟨73443846996,16448,32320⟩,
   ⟨75591330644,65600,130624⟩,⟨109951069012,262208,523840⟩,⟨586407357268,2112,527936⟩,
   ⟨605876721876,131072,196928⟩,⟨73301265221,1152,1664⟩,⟨73309653829,4224,7808⟩,
   ⟨73443871557,16512,32384⟩,⟨75591355205,65664,130688⟩,⟨109951093573,262272,523904⟩,
   ⟨586407381829,2176,528000⟩,⟨605876734149,131072,196992⟩]

def charts : List (Atlas × List Ink) :=
  [(aT2x2,inkT2x2),(aT2x4,inkT2x4),(aT2x6,inkT2x6),(aT2x8,inkT2x8),
   (aT2x10,inkT2x10),(aT4x4,inkT4x4),(aT4x6,inkT4x6),(aT4x8,inkT4x8),
   (aT4x10,inkT4x10),(aT6x6,inkT6x6),(aT6x8,inkT6x8),(aT6x10,inkT6x10),
   (aT8x8,inkT8x8),(aT8x10,inkT8x10),(aT10x10,inkT10x10),(aQ,inkQ),
   (aB2,inkB2),(aB4,inkB4),(aB6,inkB6),(aB8,inkB8),
   (aB10,inkB10),(aD1,inkD1),(aD3,inkD3),(aD5,inkD5),
   (aD7,inkD7),(aD9,inkD9),(aD11,inkD11)]

theorem charts_fst : charts.map Prod.fst = diagrams := rfl

private theorem ink_okT2x2 : inkT2x2.all (Ink.check aT2x2.s) = true := by decide +kernel
private theorem ink_okT2x4 : inkT2x4.all (Ink.check aT2x4.s) = true := by decide +kernel
private theorem ink_okT2x6 : inkT2x6.all (Ink.check aT2x6.s) = true := by decide +kernel
private theorem ink_okT2x8 : inkT2x8.all (Ink.check aT2x8.s) = true := by decide +kernel
private theorem ink_okT2x10 : inkT2x10.all (Ink.check aT2x10.s) = true := by decide +kernel
private theorem ink_okT4x4 : inkT4x4.all (Ink.check aT4x4.s) = true := by decide +kernel
private theorem ink_okT4x6 : inkT4x6.all (Ink.check aT4x6.s) = true := by decide +kernel
private theorem ink_okT4x8 : inkT4x8.all (Ink.check aT4x8.s) = true := by decide +kernel
private theorem ink_okT4x10 : inkT4x10.all (Ink.check aT4x10.s) = true := by decide +kernel
private theorem ink_okT6x6 : inkT6x6.all (Ink.check aT6x6.s) = true := by decide +kernel
private theorem ink_okT6x8 : inkT6x8.all (Ink.check aT6x8.s) = true := by decide +kernel
private theorem ink_okT6x10 : inkT6x10.all (Ink.check aT6x10.s) = true := by decide +kernel
private theorem ink_okT8x8 : inkT8x8.all (Ink.check aT8x8.s) = true := by decide +kernel
private theorem ink_okT8x10 : inkT8x10.all (Ink.check aT8x10.s) = true := by decide +kernel
private theorem ink_okT10x10 : inkT10x10.all (Ink.check aT10x10.s) = true := by decide +kernel
private theorem ink_okQ : inkQ.all (Ink.check aQ.s) = true := by decide +kernel
private theorem ink_okB2 : inkB2.all (Ink.check aB2.s) = true := by decide +kernel
private theorem ink_okB4 : inkB4.all (Ink.check aB4.s) = true := by decide +kernel
private theorem ink_okB6 : inkB6.all (Ink.check aB6.s) = true := by decide +kernel
private theorem ink_okB8 : inkB8.all (Ink.check aB8.s) = true := by decide +kernel
private theorem ink_okB10 : inkB10.all (Ink.check aB10.s) = true := by decide +kernel
private theorem ink_okD1 : inkD1.all (Ink.check aD1.s) = true := by decide +kernel
private theorem ink_okD3 : inkD3.all (Ink.check aD3.s) = true := by decide +kernel
private theorem ink_okD5 : inkD5.all (Ink.check aD5.s) = true := by decide +kernel
private theorem ink_okD7 : inkD7.all (Ink.check aD7.s) = true := by decide +kernel
private theorem ink_okD9 : inkD9.all (Ink.check aD9.s) = true := by decide +kernel
private theorem ink_okD11 : inkD11.all (Ink.check aD11.s) = true := by decide +kernel

theorem charts_checked : ∀ x ∈ charts, x.2.all (Ink.check x.1.s) = true := by
  simp only [charts,List.forall_mem_cons]
  exact ⟨ink_okT2x2,ink_okT2x4,ink_okT2x6,ink_okT2x8,ink_okT2x10,
   ink_okT4x4,ink_okT4x6,ink_okT4x8,ink_okT4x10,ink_okT6x6,
   ink_okT6x8,ink_okT6x10,ink_okT8x8,ink_okT8x10,ink_okT10x10,
   ink_okQ,ink_okB2,ink_okB4,ink_okB6,ink_okB8,
   ink_okB10,ink_okD1,ink_okD3,ink_okD5,ink_okD7,
   ink_okD9,ink_okD11,by simp⟩

end Chroma.PortAtlas
end
