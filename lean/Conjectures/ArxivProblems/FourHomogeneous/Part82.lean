import Conjectures.ArxivProblems.FourHomogeneous.Part60
import Conjectures.ArxivProblems.FourHomogeneous.Part63
import Conjectures.ArxivProblems.FourHomogeneous.Part66
import Conjectures.ArxivProblems.FourHomogeneous.Part68
import Conjectures.ArxivProblems.FourHomogeneous.Part72
import Conjectures.ArxivProblems.FourHomogeneous.Part74
import Conjectures.ArxivProblems.FourHomogeneous.Part78
import Conjectures.ArxivProblems.FourHomogeneous.Part80

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctSatellite -/
section
/-! Exclude every small-component alternative in the decomposition.
In a twelve-exit cut a pair of three-exit components can leave a split
exterior. In that case the checks require a direct obstruction. -/
namespace Chroma.Divide
open Finset Oct Satellite

variable {V : Type} [DecidableEq V] {G : Frame V}
    {S A B : Finset V} {k : ℕ} {f : ℕ → V}

private theorem satellite_data (hk : k < 79) :
    (pins (sheet k).rows).length ≤ 8 ∧ cover k 3 (triples k) = true ∧
      ∀ x ∈ triples k, test k [x] true = true := by
  have h := (checks hk).1
  simp only [singles,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1,h.1.2,h.2⟩

private theorem triple_mem (p : Region G k S f) (hk : k < 79)
    (a : Part G S A) (ha : G.cross A = 3) :
    ∃ x ∈ triples k, Installed G k f A x :=
  cover_sound p hk (satellite_data hk).1 a (Draw.bad_of_three p hk a ha)
    ha (by decide) (satellite_data hk).2.1

theorem rejects3 (p : Region G k S f) (hk : k < 79) (a : Part G S A) (ha : G.cross A = 3)
    (h : Good G (G.verts \ (S ∪ A)) ∨ Bad G (G.verts \ (S ∪ A))) : False := by
  obtain ⟨x,hx,w⟩ := triple_mem p hk a ha
  exact one p hk a w ((satellite_data hk).2.2 x hx) (fun _ => h)

theorem rejects33 (p : Region G k S f) (hk : k < 79)
    (a : Part G S A) (b : Part G S B) (hd : Disjoint A B)
    (ha : G.cross A = 3) (hb : G.cross B = 3) (h9 : 9 ≤ G.cross S)
    (h : G.cross S ≤ 11 →
      Good G (G.verts \ (S ∪ (A ∪ B))) ∨ Bad G (G.verts \ (S ∪ (A ∪ B)))) : False := by
  obtain ⟨x,hx,w⟩ := triple_mem p hk a ha
  obtain ⟨y,hy,z⟩ := triple_mem p hk b hb
  have eq : G.cross S = capacity k := p.slots_size
  have hs := (checks hk).2.1
  rw [twice,Bool.or_eq_true,decide_eq_true_eq] at hs
  refine pairs_out p hk a b hd w z hx hy (hs.resolve_left (by omega)) ?_
  rw [decide_eq_true_eq,← eq]
  exact h

theorem rejects34 (p : Region G k S f) (hk : k < 79)
    (a : Part G S A) (b : Part G S B) (hd : Disjoint A B) (ha : G.cross A = 3)
    (bb : Bad G B) (lo : 4 ≤ G.cross B) (hi : 7 + G.cross B ≤ G.cross S) : False := by
  obtain ⟨x,hx,w⟩ := triple_mem p hk a ha
  have eq : G.cross S = capacity k := p.slots_size
  have bound := (p.cut_budget hk).1
  have h := (checks hk).2.2.1
  have hn : (triples k).isEmpty = false := by
    cases he : triples k with
    | nil => rw [he] at hx; contradiction
    | cons => rfl
  simp only [more,hn,Bool.or_false,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := h.resolve_left (by omega)
  rcases (show G.cross B = 4 ∨ G.cross B = 5 by omega) with hb|hb
  · exact mixed_out p hk (satellite_data hk).1 a b hd w hx bb hb (by decide) hh.1
  exact mixed_out p hk (satellite_data hk).1 a b hd w hx bb hb (by decide)
    (hh.2.resolve_left (by omega))

theorem rejects44 (p : Region G k S f) (hk : k < 79)
    (a : Part G S A) (b : Part G S B) (hd : Disjoint A B)
    (ba : Bad G A) (bb : Bad G B) (ha : G.cross A = 4)
    (hb : G.cross B = 4) (h12 : G.cross S = 12) : False := by
  have eq : capacity k = 12 := p.slots_size.symm.trans h12
  have h := (checks hk).2.2.2
  simp only [fours,eq,bne_self_eq_false,Bool.false_or,Bool.and_eq_true] at h
  obtain ⟨x,hx,w⟩ := cover_sound p hk (satellite_data hk).1 a ba ha (by decide) h.1
  obtain ⟨y,hy,z⟩ := cover_sound p hk (satellite_data hk).1 b bb hb (by decide) h.1
  exact pairs_out p hk a b hd w z hx hy h.2 (by simp)

theorem sides_of_split (p : Region G k S f) (hk : k < 79)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1) :
    ∃ A B, Sides G k S f A B :=
  split_sides p hk dis (fun a => rejects3 p hk a) (fun a b => rejects33 p hk a b)
    (fun a b => rejects34 p hk a b) (fun a b => rejects44 p hk a b)

end Chroma.Divide
end

/- DivideEnd -/
section
namespace Chroma.Divide
open Finset Oct
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V} {f : ℕ → V}
    {k : ℕ}

theorem Sides.absurd (s : Sides G k S f A B) (hk : k < 79) : False := by
  have hs : CanLeaf G k S f A B := fun _ hr => s.leaf_choice hk hr
  have right : Bad G B → (code G (sheet k).rows f B,true) ∉ drawn k :=
    fun h => (s.swap h).not_drawn (bad := true) hk s.badA
  rcases s.status with h|h
  · exact s.contra hk (.inl ⟨rfl,h⟩) hs (s.not_drawn (bad := false) hk h) right
  exact s.contra hk (.inr ⟨rfl,h⟩) hs (s.not_drawn (bad := true) hk h) right

theorem small_out (p : Region G k S f) (hk : k < 79)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1) : False := by
  obtain ⟨_,_,s⟩ := sides_of_split p hk dis
  exact s.absurd hk

theorem linked_out (p : Region G k S f) (hk : k < 83)
    (hl : (G.restrict (G.verts \ S)).Linked 1) : False := by
  obtain ⟨_,_,_,_,_,_,_,_,j⟩ := p.center hk hl
  exact j.impossible

theorem prior_79 (z : G.LongStage) : Prior G 79 := by
  classical
  by_contra h
  unfold Prior at h
  push Not at h
  let k := Nat.find h
  obtain ⟨hk,v,c⟩ := Nat.find_spec h
  have pr : Prior G k := fun j hj w e => Nat.find_min h hj ⟨lt_trans hj hk,w,e⟩
  obtain ⟨_,_,p⟩ := of_copy z (by omega) pr c
  exact small_out p hk (linked_out p (by omega))

theorem option_79 (z : G.LongStage) (_h79 : Prior G 79) :
    Prior G 83 ∨ ∃ k, 79 ≤ k ∧ k < 83 ∧
      ∃ S f, Region G k S f ∧ ¬ (G.restrict (G.verts \ S)).Linked 1 := by
  refine (final_or_split z).imp_right ?_
  rintro ⟨j,hj,S,g,p,dis⟩
  have hh : 79 ≤ j := le_of_not_gt (small_out p · dis)
  exact ⟨j,hh,hj,S,g,p,dis⟩

end Chroma.Divide

namespace Chroma.Bare
open Oct Finset
variable {V : Type} [DecidableEq V] {G : Frame V}

def Stuck (G : Frame V) : Prop :=
  ∃ c y S f B, Fault G c y S f B ∧ G.HasTri (f 14) ∧
    ¬ (Mate G c y 1 2 ∧ Mate G c y 4 5)

theorem need_hot (z : G.LongStage) (pr : Prior G 83) : Stuck G := by
  by_contra hn
  have H := final_of_prior z pr
  obtain ⟨c,hc⟩ := z.eight
  obtain ⟨y,b⟩ := H.choose hc
  apply H.no_all_tri b
  apply b.all_tri H
  intro v w n
  obtain ⟨S,f,B,p⟩ := n.fault H
  apply p.rules
  intro hot
  obtain ⟨u,q,t⟩ := p.orient_hot hot
  exact by_contra fun bad => hn ⟨v,w,S,u,B,q,t,bad⟩

end Chroma.Bare
end

/- HighBoth -/
section
namespace Chroma.HighMark
open Finset Oct Divide
variable {V : Type} [DecidableEq V] {G : Frame V} {S T : Finset V} {f g : ℕ → V}

/-- A small obstruction would have the exceptional 269 neighbourhood.
It survives at the same vertex after reflection and there it has the
ordinary 268 neighbourhood. Apply the small case anew in that direction. -/
theorem Mirror.big_side (m : Mirror G S f T g) (sl : Solved G 79 S f)
    (sr : Solved G 79 T g) : ∃ A, Mirror.BigSide G S f A := by
  have dl := linked_out m.left (by decide)
  have dr := linked_out m.right (by decide)
  have none {A : Finset V} (p : Site G 79 S f A) (hs : G.cross A ≤ 6) : False := by
    obtain ⟨q,_,ne⟩ := m.lone p (p.ink79_links (sl A p) hs (rem79 sl dl p hs))
    exact ne (q.ink79_links (sr A q) hs (rem79 sr dr q hs))
  obtain ⟨A,p,sz,r,d,_,l⟩ := large79 m.left sl dl none
  exact ⟨A,p,sz,r,d,l⟩

theorem no79 (z : G.LongStage) (pr : Prior G 79)
    (solved : ∀ S f, Region G 79 S f → Solved G 79 S f) (v : ℕ → V)
    (p : G.Copy (sheet 79).core.rows v) : False := by
  obtain ⟨S,f,T,g,m⟩ := mirror_of_copy z pr p
  have sl := solved _ _ m.left
  have sr := solved _ _ m.right
  obtain ⟨_,a⟩ := m.big_side sl sr
  obtain ⟨_,b⟩ := m.swap.big_side sr sl
  exact m.no_large a b

end Chroma.HighMark
end
