import Conjectures.ArxivProblems.FourHomogeneous.Part33
import Conjectures.ArxivProblems.FourHomogeneous.Part70
import Conjectures.ArxivProblems.FourHomogeneous.Part71
import Conjectures.ArxivProblems.FourHomogeneous.Part74
import Conjectures.ArxivProblems.FourHomogeneous.Part76
import Conjectures.ArxivProblems.FourHomogeneous.Part77
import Conjectures.ArxivProblems.FourHomogeneous.Part79
import Conjectures.ArxivProblems.FourHomogeneous.Part81

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- RootInduction -/
section
namespace Chroma.Bare.Root
open Finset

variable {V : Type} [DecidableEq V] {G : Frame V} {c y f v z : ℕ → V}
    {B S T : Finset V} {U : ℕ → Finset V} {a x p : V} {q i : ℕ}

def Indexed (G : Frame V) (B : Finset V) (f : ℕ → V) (T : Finset V) (x p : V) : Prop :=
  ∃ j < 96, 8 ≤ j ∧ Lives G f T x (item j) ∧
    (p = f 13 → ((item j).pin,13) ∉ (item j).edges) ∧
    ∃ L ⊆ T, (G.restrict B).Block L ∧ x ∈ L ∧ L.card = size j

private theorem direct_port (F : Fault G c y S f B) (h : i ∈ ports) :
    ∃ j < 97, Lives G f ∅ (f i) (item j) ∧ size j = 0 := by
  have choices : ∀ t ∈ ports, ∃ j ∈ [0,1,2,3,4,5,6,7,96],
      j < 97 ∧ item j = ⟨0,t,[]⟩ ∧ size j = 0 := by decide +kernel
  obtain ⟨j,_,hj,he,hs⟩ := choices i h
  refine ⟨j,hj,?_,hs⟩
  rw [he]
  exact ⟨f,fun _ _ => rfl,F.model.inj,fun _ l => (Nat.not_lt_zero _ l).elim,
    rfl,fun e he => (List.not_mem_nil he).elim⟩

private theorem Fork.count (d : Fork G B f a T x p q v z U) :
    ((range q).image v).card = q := by
  rcases d.cycle with rfl|cy
  · simp
  rw [card_image_of_injOn cy.inj,card_range]

private theorem Fork.at_child (F : Fault G c y S f B)
    (d : Fork G B f a T x p q v z U)
    (hi : i < degree q)
    (ih : Piece G B f a (U i) (z i) (v (rootAt q i)) →
      Indexed G B f (U i) (z i) (v (rootAt q i))) :
    ∃ j < 97, Lives G f (U i) (z i) (item j) ∧
      (q = 1 ∨ q = 3 → Root.size j ≠ q) := by
  rcases d.next i hi with ⟨u,t,ht,e⟩|body
  · obtain ⟨j,hj,lv,hz⟩ := direct_port F ht
    rw [u,e]
    exact ⟨j,hj,lv,fun _ => by have := d.size; omega⟩
  obtain ⟨j,hj,_,lv,_,L,sub,b,hx,le⟩ := ih body
  refine ⟨j,by omega,lv,?_⟩
  intro small
  have atv := mem_image_of_mem v (mem_range.mpr (rootAt_lt d.size hi))
  have bn := F.final.toLongStage.block_distinct (F.off.trans sdiff_subset)
    F.linked F.bad d.block b atv hx (Disjoint.mono_right sub (d.away i hi).symm)
    (d.attach i hi) (by rwa [d.count])
  rwa [le,d.count] at bn

theorem Piece.indexed (F : Fault G c y S f B) (tri : G.HasTri (f 14))
    (ha : a ∈ B) (ae : f 13 ∈ G.nb a) (P : Piece G B f a T x p) :
    Indexed G B f T x p := by
  classical
  induction T using Finset.strongInductionOn generalizing x p with
  | _ T ih =>
    obtain ⟨q,v,z,U,d⟩ := P.fork F tri ha ae
    choose! m hm lives hs using fun i (hi : i < degree q) =>
      d.at_child F hi (fun body => ih (U i) (d.sub i hi) body)
    have valid_m := fun i (hi : i < degree q) => And.intro (hm i hi) (lives i hi)
    have active_m := d.unique_active F P ha ae m valid_m
    have result : ∃ j < 96, size j = q ∧ Lives G f T x (item j) ∧
        (p = f 13 → ((item j).pin,13) ∉ (item j).edges) := by
      by_cases small : q = 1 ∨ q = 3
      · exact d.weak F P small m valid_m active_m (fun i hi => hs i hi small)
      have odd := d.odd
      obtain ⟨j,hj,s,lv⟩ := d.strong F P (by omega) m valid_m active_m
      exact ⟨j,hj,s,lv,fun _ => no_edge hj (by omega)⟩
    obtain ⟨j,hj,s,lv,fresh⟩ := result
    have low : ∀ t ∈ List.range 8, size t = 0 := by decide +kernel
    have pos := d.size
    have nj : 8 ≤ j := le_of_not_gt (fun l => by
      have := low j (List.mem_range.mpr l)
      omega)
    exact ⟨j,hj,nj,lv,fresh,_,d.inside,d.block,
      d.center ▸ mem_image_of_mem v (mem_range.mpr d.size),d.count.trans s.symm⟩

end Chroma.Bare.Root
end

/- HighData -/
section
namespace Chroma.HighMark.Tiles

theorem checked_all (k q : ℕ) : BadPages k q (index k q) := by
  unfold index
  split
  · exact done79_1
  · exact done79_3
  · exact done79_5
  · exact done79_7
  · exact done79_9
  · exact done80_1
  · exact done80_3
  · exact done80_5
  · exact done80_7
  · exact done80_9
  · exact done81_1
  · exact done81_3
  · exact done81_5
  · exact done81_7
  · exact done81_9
  · exact done82_1
  · exact done82_3
  · exact done82_5
  · exact done82_7
  · exact done82_9
  · exact nil_pages

end Chroma.HighMark.Tiles

namespace Chroma.HighMark

theorem hits_bad (k q : ℕ) : ∀ ps ∈ hits k q, ¬ clear k (crop k q ps) := by
  intro ps hp
  obtain ⟨L,hL,hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hp
  exact Tiles.checked_all k q L hL z hz

end Chroma.HighMark
end

/- HighClosed -/
section
namespace Chroma.HighMark

theorem sub_closed {k : ℕ} (h₁ : 79 ≤ k) (h₂ : k < 83) : SubClosed k := by
  intro q ids ho hl hi ha hn hw hs hc
  have h : Seek.Ready k q false ids :=
    ⟨ho,hl,hi,ha,hn,by simp only [Bool.false_eq_true,↓reduceIte]; omega,hs,
      fun p hp he => hits_bad k q p hp (hc p he)⟩
  exact h.done (Seek.staged_false h₁ h₂ ho h.bound)

theorem center_closed {k : ℕ} (h₁ : 79 ≤ k) (h₂ : k < 83) : CenterClosed k := by
  intro q ids ho hl hi ha hn hw hh hs hc
  have h : Seek.Ready k q true ids :=
    ⟨ho,hl,hi,ha,hn,hw,⟨hh,hs⟩,fun p hp he => hits_bad k q p hp (hc p he)⟩
  exact h.done (Seek.staged_true h₁ h₂ ho h.bound)

end Chroma.HighMark
end
