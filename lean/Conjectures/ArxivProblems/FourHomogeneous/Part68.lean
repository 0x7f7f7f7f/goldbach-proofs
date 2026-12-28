import Conjectures.ArxivProblems.FourHomogeneous.Part06
import Conjectures.ArxivProblems.FourHomogeneous.Part32
import Conjectures.ArxivProblems.FourHomogeneous.Part38
import Conjectures.ArxivProblems.FourHomogeneous.Part51
import Conjectures.ArxivProblems.FourHomogeneous.Part53
import Conjectures.ArxivProblems.FourHomogeneous.Part58
import Conjectures.ArxivProblems.FourHomogeneous.Part61
import Conjectures.ArxivProblems.FourHomogeneous.Part63

/-! Cubic graph colourings. Original proofs by the Codex team. -/

/- OctDPacketRows -/
section
/-! For induced models, it suffices to account for every exterior edge of
the component being added. Thus the same list of attachments can be used
after adding a disjoint component with its own incidence list. -/
namespace Chroma.Divide
open Finset Oct Oct.Growth

variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {R W : Table} {f v : ℕ → V} {D : List (ℕ × ℕ)} {i j : ℕ}

namespace DPacket

theorem len_join (R W : Table) (D : List (ℕ × ℕ)) :
    (joinRows R W D).length = R.length + W.length := by
  simp only [joinRows,List.length_append,List.length_mapIdx]

private theorem mem_left (hi : i < R.length) :
    j ∈ typed (joinRows R W D) i ↔ j ∈ typed R i ∨
      ∃ l ∈ D, l.1 = i ∧ R.length + l.2 = j := by
  simp only [typed,List.mem_toFinset,joinRows]
  rw [List.getElem?_append_left (by simpa only [List.length_mapIdx] using hi),
    List.getElem?_mapIdx,List.getElem?_eq_getElem hi]
  simp only [Option.map_some,Option.getD_some,List.mem_append,List.mem_map,
    List.mem_filter,beq_iff_eq,and_assoc]

private theorem mem_right (hi : i < W.length) :
    j ∈ typed (joinRows R W D) (R.length + i) ↔
      (∃ t ∈ typed W i, R.length + t = j) ∨ ∃ l ∈ D, l.2 = i ∧ l.1 = j := by
  simp only [typed,List.mem_toFinset,joinRows]
  rw [List.getElem?_append_right (by rw [List.length_mapIdx]; omega),
    List.length_mapIdx,Nat.add_sub_cancel_left,List.getElem?_mapIdx,
    List.getElem?_eq_getElem hi]
  simp only [Option.map_some,Option.getD_some,List.mem_append,List.mem_map,
    List.mem_filter,beq_iff_eq,and_assoc]

theorem wf_join (hr : WellFormed R) (hw : WellFormed W)
    (hd : ∀ l ∈ D, l.1 < R.length ∧ l.2 < W.length) :
    WellFormed (joinRows R W D) := by
  intro i hi j hj
  rw [len_join] at hi
  rw [mem_range,len_join]
  rcases lt_or_ge i R.length with h|h
  · rcases (mem_left h).mp hj with ho|⟨l,hl,_,rfl⟩
    · have := mem_range.mp (hr _ h ho)
      omega
    have := (hd l hl).2
    omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  have ht : t < W.length := by omega
  rcases (mem_right ht).mp hj with ⟨x,hx,rfl⟩|⟨l,hl,_,rfl⟩
  · have := mem_range.mp (hw _ ht hx)
    omega
  have := (hd l hl).1
  omega

private theorem verts_join (hs : S ⊆ G.verts) (ha : A ⊆ G.verts)
    (m : (G.restrict S).Models R f) (n : (G.restrict A).Models W v) :
    S ∪ A = (range (joinRows R W D).length).image (extend R.length f v) := by
  rw [len_join]
  ext x
  constructor
  · intro hx
    rcases mem_union.mp hx with h|h
    · rw [← G.restrict_verts hs,m.verts] at h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      have := mem_range.mp hi
      exact mem_image.mpr ⟨i,mem_range.mpr (by omega),old this⟩
    rw [← G.restrict_verts ha,n.verts] at h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have := mem_range.mp hi
    exact mem_image.mpr ⟨R.length+i,mem_range.mpr (by omega),new _ _⟩
  intro hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  have := mem_range.mp hi
  rcases lt_or_ge i R.length with h|h
  · rw [old h]
    exact mem_union_left _ (m.on_shore h)
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [new]
  exact mem_union_right _ (n.on_shore (by omega))

end DPacket

open DPacket

structure AllLinks (G : Frame V) (A : Finset V) (R W : Table)
    (f v : ℕ → V) (D : List (ℕ × ℕ)) : Prop where
  valid : ∀ l ∈ D, l.1 < R.length ∧ l.2 < W.length ∧ v l.2 ∈ G.nb (f l.1)
  full : ∀ x ∈ A, ∀ y ∈ G.nb x, y ∉ A → ∃ l ∈ D, f l.1 = y ∧ v l.2 = x

omit [DecidableEq V] in
theorem AllLinks.lift {R' : Table} {f' : ℕ → V} (d : AllLinks G A R W f v D)
    (len : R.length ≤ R'.length) (eq : ∀ i < R.length, f' i = f i) :
    AllLinks G A R' W f' v D := by
  constructor
  · intro l hl
    obtain ⟨h,h',e⟩ := d.valid l hl
    rw [eq l.1 h]
    exact ⟨h.trans_le len,h',e⟩
  intro x hx y hy hy'
  obtain ⟨l,hl,h,h'⟩ := d.full x hx y hy hy'
  exact ⟨l,hl,(eq l.1 (d.valid l hl).1).trans h,h'⟩

theorem models_joinRows (hs : S ⊆ G.verts) (ha : A ⊆ G.verts) (apart : Disjoint S A)
    (hr : WellFormed R) (hw : WellFormed W)
    (m : (G.restrict S).Models R f) (n : (G.restrict A).Models W v)
    (d : AllLinks G A R W f v D) :
    (G.restrict (S ∪ A)).Models (joinRows R W D) (extend R.length f v) := by
  have copy := copy_joinRows (D := D) hr m.copy.lift_restrict n.copy.lift_restrict
    (fun _ hi _ hj eq => disjoint_left.mp apart (m.on_shore hi) (eq.symm ▸ n.on_shore hj))
    (fun l hl => ⟨(d.valid l hl).1,(d.valid l hl).2.2⟩)
  have wf := wf_join (D := D) hr hw (fun l hl => ⟨(d.valid l hl).1,(d.valid l hl).2.1⟩)
  have verts := verts_join (D := D) hs ha m n
  refine ⟨(G.restrict_verts (union_subset hs ha)).trans verts,copy.inj,?_⟩
  intro i hi
  apply Subset.antisymm
  · intro x hrst
    obtain ⟨_,h,belongs⟩ := G.restrict_mem.mp hrst
    rw [len_join] at hi
    rcases lt_or_ge i R.length with e|e
    · rw [old e] at h
      rcases mem_union.mp belongs with hx|hx
      · have he := G.restrict_mem.mpr ⟨m.on_shore e,h,hx⟩
        rw [m.nb i e] at he
        obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        exact mem_image.mpr ⟨j,(mem_left e).mpr (.inl hj),old (mem_range.mp (hr _ e hj))⟩
      obtain ⟨l,hl,ef,ev⟩ := d.full x hx (f i) (G.symm h)
        (disjoint_left.mp apart (m.on_shore e))
      have el := m.inj (mem_range.mpr (d.valid l hl).1) (mem_range.mpr e) ef
      exact mem_image.mpr ⟨R.length + l.2,(mem_left e).mpr (.inr ⟨l,hl,el,rfl⟩),
        (new _ _).trans ev⟩
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le e
    have ht : t < W.length := by omega
    rw [new] at h
    rcases mem_union.mp belongs with hx|hx
    · obtain ⟨l,hl,ef,ev⟩ := d.full _ (n.on_shore ht) x h (disjoint_left.mp apart hx)
      have el := n.inj (mem_range.mpr (d.valid l hl).2.1) (mem_range.mpr ht) ev
      exact mem_image.mpr ⟨l.1,(mem_right ht).mpr (.inr ⟨l,hl,el,rfl⟩),
        (old (d.valid l hl).1).trans ef⟩
    have he := G.restrict_mem.mpr ⟨n.on_shore ht,h,hx⟩
    rw [n.nb t ht] at he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨R.length+j,(mem_right ht).mpr (.inl ⟨j,hj,rfl⟩),new _ _⟩
  intro x hx
  rw [G.restrict_mem,verts]
  exact ⟨mem_image_of_mem _ (mem_range.mpr hi),copy.nb i hi hx,image_subset_image (wf i hi) hx⟩

end Chroma.Divide
end

/- BudBan -/
section
namespace Chroma.Oct
open Finset
variable {V : Type} [DecidableEq V] {G : Frame V}
    {S : Finset V} {f : ℕ → V} {k y q : ℕ} {a b : V}
    {h : Bool} {v r : ℕ → V} {U : ℕ → Finset V}

private theorem Central.permit_from (p : Central G k S f y a b q h v r U)
    {i : ℕ} (hi : i < room q h)
    {A : Finset V} (sub : A ⊆ (G.restrict (G.verts \ S)).verts)
    (hub : hubSet q h v ⊆ A) {x : ℕ → V} (old : ∀ j < room q h, x j = v j)
    (m : ((G.restrict (G.verts \ S)).restrict A).Models (Coarse.stem q h [i]) x)
    (out : ∀ u ∈ A, ∀ w ∈ (G.restrict (G.verts \ S)).nb u, w ∉ A →
      ∃ D, (G.restrict (G.verts \ S)).Bridge D w u ∧ Disjoint D A) :
    2 ≤ i ∧ i < q ∧ i % 2 = 1 ∧ h = false := by
  let W := G.restrict (G.verts \ S)
  obtain ⟨lo,tot,base,_⟩ := p.costs
  obtain ⟨ht,bound⟩ := port_bounds p.index p.root
  have high : room q h ≤ 14 :=
    base.trans ((tot.symm.trans ht).le.trans (bound.trans (by split <;> decide)))
  have kr : knee q h+1 < room q h := by
    have := p.sides.size
    unfold knee room
    split_ifs <;> omega
  have kl : knee q h < room q h := by omega
  have left : x (knee q h) = a := (old _ kl).trans p.sides.left
  have right : x (knee q h+1) = b := (old _ kr).trans p.sides.right
  have ha : a ∈ A := hub (mem_image.mpr ⟨_,mem_range.mpr kl,p.sides.left⟩)
  have hb : b ∈ A := hub (mem_image.mpr ⟨_,mem_range.mpr kr,p.sides.right⟩)
  have low (w : V) (hw : (W.nb w).card ≤ 2) : ((W.restrict A).nb w).card ≤ 2 :=
    (card_le_card (W.restrict_sub A w)).trans hw
  have chk := BudBan.small lo p.sides.odd high hi m
    (by rw [left,right]; exact p.ne)
    (by rw [left]; exact low a p.ports.2.2.1)
    (by rw [right]; exact low b p.ports.2.2.2.1)
  rw [left,right] at chk
  have hy := p.chart.on_shore (positive_table k p.index p.root).1
  have sh : W.Shade := p.stage.shade
    ⟨sdiff_subset,fun h => (mem_sdiff.mp (h (p.sub hy))).2 hy⟩
  rcases chk with ok|fill|panel
  · exact ok
  · exact (p.bad (lift_fill p.linked sh sub ⟨a,ha⟩ out fill)).elim
  · exact (p.avoid ((lift_panel p.linked sh sub ha hb p.ports out).good panel)).elim

/-- Every extra singleton branch of a central hub is on an odd position
strictly past the two contacts, with both contacts on the cycle itself. -/
theorem Central.permit (p : Central G k S f y a b q h v r U) :
    ∀ i < room q h, ∀ z ∈ (G.restrict (G.verts \ S)).nb (v i),
      z ∉ hubSet q h v → (G.restrict (G.verts \ S)).Block {z} →
      2 ≤ i ∧ i < q ∧ i % 2 = 1 ∧ h = false := by
  intro i hi z he hn hz
  obtain ⟨x,old,_,m,out⟩ := p.sides.toHub.single_stem p.linked hi he hn hz
  exact p.permit_from hi (insert_subset ((G.restrict (G.verts \ S)).sub he) p.sides.sub)
    (subset_insert _ _) old m out

end Chroma.Oct
end

/- DivideAutoDef -/
section
namespace Chroma.Divide.Draw
namespace Symmetry

/-- Pullbacks on slots and on vertices, in that order. -/
def actions : ℕ → List (List ℕ × List ℕ)
  | 0 => []
  | 1 => [([2,1,0],[2,1,0]),([2,0,1],[2,0,1]),([1,2,0],[1,2,0]),([1,0,2],[1,0,2]),([0,2,1],[0,2,1])]
  | 2 => [([0,1,3,2],[0,2,1,3])]
  | 3 => [([4,3,2,1,0],[4,3,2,1,0]),([4,2,3,0,1],[4,2,3,0,1]),([3,4,1,2,0],[3,4,1,2,0]),([3,1,4,0,2],[3,1,4,0,2]),([2,4,0,3,1],[2,4,0,3,1]),([2,0,4,1,3],[2,0,4,1,3]),([1,3,0,4,2],[1,3,0,4,2]),([1,0,3,2,4],[1,0,3,2,4]),([0,2,1,4,3],[0,2,1,4,3])]
  | 4 => [([3,2,1,0,4],[3,2,1,0,4,6,5]),([3,2,0,1,4],[3,2,0,1,4,6,5]),([2,3,1,0,4],[2,3,1,0,4,6,5]),([2,3,0,1,4],[2,3,0,1,4,6,5]),([1,0,3,2,4],[1,0,3,2,4,5,6]),([1,0,2,3,4],[1,0,2,3,4,5,6]),([0,1,3,2,4],[0,1,3,2,4,5,6])]
  | 5 => [([2,3,0,1,4],[1,0,2,4,3])]
  | 6 => [([1,0,3,2,5,4],[1,0,3,2,5,4,6,7]),([1,0,3,2,4,5],[1,0,3,2,4,5,6,7]),([0,1,2,3,5,4],[0,1,2,3,5,4,6,7])]
  | 7 => [([5,4,3,2,1,0],[5,4,3,2,1,0,8,7,6,9]),([5,4,3,2,0,1],[5,4,3,2,0,1,8,7,6,9]),([5,4,2,3,1,0],[5,4,2,3,1,0,8,7,6,9]),([5,4,2,3,0,1],[5,4,2,3,0,1,8,7,6,9]),([5,4,1,0,3,2],[5,4,1,0,3,2,8,6,7,9]),([5,4,1,0,2,3],[5,4,1,0,2,3,8,6,7,9]),([5,4,0,1,3,2],[5,4,0,1,3,2,8,6,7,9]),([5,4,0,1,2,3],[5,4,0,1,2,3,8,6,7,9]),([4,5,3,2,1,0],[4,5,3,2,1,0,8,7,6,9]),([4,5,3,2,0,1],[4,5,3,2,0,1,8,7,6,9]),([4,5,2,3,1,0],[4,5,2,3,1,0,8,7,6,9]),([4,5,2,3,0,1],[4,5,2,3,0,1,8,7,6,9]),([4,5,1,0,3,2],[4,5,1,0,3,2,8,6,7,9]),([4,5,1,0,2,3],[4,5,1,0,2,3,8,6,7,9]),([4,5,0,1,3,2],[4,5,0,1,3,2,8,6,7,9]),([4,5,0,1,2,3],[4,5,0,1,2,3,8,6,7,9]),([3,2,5,4,1,0],[3,2,5,4,1,0,7,8,6,9]),([3,2,5,4,0,1],[3,2,5,4,0,1,7,8,6,9]),([3,2,4,5,1,0],[3,2,4,5,1,0,7,8,6,9]),([3,2,4,5,0,1],[3,2,4,5,0,1,7,8,6,9]),([3,2,1,0,5,4],[3,2,1,0,5,4,7,6,8,9]),([3,2,1,0,4,5],[3,2,1,0,4,5,7,6,8,9]),([3,2,0,1,5,4],[3,2,0,1,5,4,7,6,8,9]),([3,2,0,1,4,5],[3,2,0,1,4,5,7,6,8,9]),([2,3,5,4,1,0],[2,3,5,4,1,0,7,8,6,9]),([2,3,5,4,0,1],[2,3,5,4,0,1,7,8,6,9]),([2,3,4,5,1,0],[2,3,4,5,1,0,7,8,6,9]),([2,3,4,5,0,1],[2,3,4,5,0,1,7,8,6,9]),([2,3,1,0,5,4],[2,3,1,0,5,4,7,6,8,9]),([2,3,1,0,4,5],[2,3,1,0,4,5,7,6,8,9]),([2,3,0,1,5,4],[2,3,0,1,5,4,7,6,8,9]),([2,3,0,1,4,5],[2,3,0,1,4,5,7,6,8,9]),([1,0,5,4,3,2],[1,0,5,4,3,2,6,8,7,9]),([1,0,5,4,2,3],[1,0,5,4,2,3,6,8,7,9]),([1,0,4,5,3,2],[1,0,4,5,3,2,6,8,7,9]),([1,0,4,5,2,3],[1,0,4,5,2,3,6,8,7,9]),([1,0,3,2,5,4],[1,0,3,2,5,4,6,7,8,9]),([1,0,3,2,4,5],[1,0,3,2,4,5,6,7,8,9]),([1,0,2,3,5,4],[1,0,2,3,5,4,6,7,8,9]),([1,0,2,3,4,5],[1,0,2,3,4,5,6,7,8,9]),([0,1,5,4,3,2],[0,1,5,4,3,2,6,8,7,9]),([0,1,5,4,2,3],[0,1,5,4,2,3,6,8,7,9]),([0,1,4,5,3,2],[0,1,4,5,3,2,6,8,7,9]),([0,1,4,5,2,3],[0,1,4,5,2,3,6,8,7,9]),([0,1,3,2,5,4],[0,1,3,2,5,4,6,7,8,9]),([0,1,3,2,4,5],[0,1,3,2,4,5,6,7,8,9]),([0,1,2,3,5,4],[0,1,2,3,5,4,6,7,8,9])]
  | 8 => [([4,5,2,3,0,1],[2,1,0,5,4,3]),([4,5,0,1,2,3],[2,0,1,5,3,4]),([2,3,4,5,0,1],[1,2,0,4,5,3]),([2,3,0,1,4,5],[1,0,2,4,3,5]),([0,1,4,5,2,3],[0,2,1,3,5,4])]
  | 9 => [([0,1,3,2,5,4],[0,2,1,4,3,5])]
  | 10 => [([0,1,3,2,4,5],[0,2,1,3,4,5,6,7])]
  | 11 => [([6,5,4,3,2,1,0],[6,5,4,3,2,1,0]),([6,4,5,2,3,0,1],[6,4,5,2,3,0,1]),([5,6,3,4,1,2,0],[5,6,3,4,1,2,0]),([5,3,6,1,4,0,2],[5,3,6,1,4,0,2]),([4,6,2,5,0,3,1],[4,6,2,5,0,3,1]),([4,2,6,0,5,1,3],[4,2,6,0,5,1,3]),([3,5,1,6,0,4,2],[3,5,1,6,0,4,2]),([3,1,5,0,6,2,4],[3,1,5,0,6,2,4]),([2,4,0,6,1,5,3],[2,4,0,6,1,5,3]),([2,0,4,1,6,3,5],[2,0,4,1,6,3,5]),([1,3,0,5,2,6,4],[1,3,0,5,2,6,4]),([1,0,3,2,5,4,6],[1,0,3,2,5,4,6]),([0,2,1,4,3,6,5],[0,2,1,4,3,6,5])]
  | 12 => [([1,0,3,2,5,4,6],[1,0,3,2,5,4,6,7,8]),([1,0,3,2,4,5,6],[1,0,3,2,4,5,6,7,8]),([0,1,2,3,5,4,6],[0,1,2,3,5,4,6,7,8])]
  | 13 => [([0,2,1,6,5,4,3],[0,2,1,6,5,4,3,8,7,10,9]),([0,2,1,6,5,3,4],[0,2,1,6,5,3,4,8,7,10,9]),([0,2,1,5,6,4,3],[0,2,1,5,6,4,3,8,7,10,9]),([0,2,1,5,6,3,4],[0,2,1,5,6,3,4,8,7,10,9]),([0,1,2,4,3,6,5],[0,1,2,4,3,6,5,7,8,9,10]),([0,1,2,4,3,5,6],[0,1,2,4,3,5,6,7,8,9,10]),([0,1,2,3,4,6,5],[0,1,2,3,4,6,5,7,8,9,10])]
  | 14 => [([3,2,1,0,5,4,6],[3,2,1,0,5,4,6,8,7,10,9]),([3,2,0,1,5,4,6],[3,2,0,1,5,4,6,8,7,10,9]),([2,3,1,0,5,4,6],[2,3,1,0,5,4,6,8,7,10,9]),([2,3,0,1,5,4,6],[2,3,0,1,5,4,6,8,7,10,9]),([1,0,3,2,4,5,6],[1,0,3,2,4,5,6,7,8,9,10]),([1,0,2,3,4,5,6],[1,0,2,3,4,5,6,7,8,9,10]),([0,1,3,2,4,5,6],[0,1,3,2,4,5,6,7,8,9,10])]
  | 15 => [([3,2,1,0,5,4,6],[3,2,1,0,5,4,6,8,7,10,9]),([3,2,0,1,5,4,6],[3,2,0,1,5,4,6,8,7,10,9]),([2,3,1,0,5,4,6],[2,3,1,0,5,4,6,8,7,10,9]),([2,3,0,1,5,4,6],[2,3,0,1,5,4,6,8,7,10,9]),([1,0,3,2,4,5,6],[1,0,3,2,4,5,6,7,8,9,10]),([1,0,2,3,4,5,6],[1,0,2,3,4,5,6,7,8,9,10]),([0,1,3,2,4,5,6],[0,1,3,2,4,5,6,7,8,9,10])]
  | 16 => [([2,3,0,1,4,6,5],[1,0,2,4,3,6,5])]
  | 17 => [([2,3,0,1,5,4,6],[1,0,3,2,4,6,5])]
  | 18 => [([2,3,0,1,5,4,6],[1,0,3,2,4,6,5,7,8]),([2,3,0,1,4,5,6],[1,0,2,3,4,6,5,7,8]),([0,1,2,3,5,4,6],[0,1,3,2,4,5,6,7,8])]
  | 19 => [([2,3,0,1,5,4,6],[1,0,3,2,4,6,5,8,7])]
  | 20 => [([0,1,3,2,5,4,6],[0,2,1,4,3,5,6,7,8])]
  | 21 => [([0,1,2,3,4,6,5],[0,1,2,3,5,4,6,7,8])]
  | 22 => [([0,1,2,3,5,4,6],[0,1,2,4,3,5,6,7,8])]
  | 23 => [([0,1,5,4,3,2,6],[0,4,3,2,1,5,6,8,7,9,10]),([0,1,5,4,2,3,6],[0,4,3,1,2,5,6,8,7,9,10]),([0,1,4,5,3,2,6],[0,3,4,2,1,5,6,8,7,9,10]),([0,1,4,5,2,3,6],[0,3,4,1,2,5,6,8,7,9,10]),([0,1,3,2,5,4,6],[0,2,1,4,3,5,6,7,8,9,10]),([0,1,3,2,4,5,6],[0,2,1,3,4,5,6,7,8,9,10]),([0,1,2,3,5,4,6],[0,1,2,4,3,5,6,7,8,9,10])]
  | 24 => [([1,0,3,2,5,4,7,6],[1,0,3,2,5,4,7,6,8,9]),([1,0,3,2,5,4,6,7],[1,0,3,2,5,4,6,7,8,9]),([0,1,2,3,4,5,7,6],[0,1,2,3,4,5,7,6,8,9])]
  | 25 => [([1,0,3,2,7,6,5,4],[1,0,3,2,7,6,5,4,8,10,9,11]),([1,0,3,2,7,6,4,5],[1,0,3,2,7,6,4,5,8,10,9,11]),([1,0,3,2,6,7,5,4],[1,0,3,2,6,7,5,4,8,10,9,11]),([1,0,3,2,6,7,4,5],[1,0,3,2,6,7,4,5,8,10,9,11]),([1,0,3,2,5,4,7,6],[1,0,3,2,5,4,7,6,8,9,10,11]),([1,0,3,2,5,4,6,7],[1,0,3,2,5,4,6,7,8,9,10,11]),([1,0,3,2,4,5,7,6],[1,0,3,2,4,5,7,6,8,9,10,11]),([1,0,3,2,4,5,6,7],[1,0,3,2,4,5,6,7,8,9,10,11]),([0,1,2,3,7,6,5,4],[0,1,2,3,7,6,5,4,8,10,9,11]),([0,1,2,3,7,6,4,5],[0,1,2,3,7,6,4,5,8,10,9,11]),([0,1,2,3,6,7,5,4],[0,1,2,3,6,7,5,4,8,10,9,11]),([0,1,2,3,6,7,4,5],[0,1,2,3,6,7,4,5,8,10,9,11]),([0,1,2,3,5,4,7,6],[0,1,2,3,5,4,7,6,8,9,10,11]),([0,1,2,3,5,4,6,7],[0,1,2,3,5,4,6,7,8,9,10,11]),([0,1,2,3,4,5,7,6],[0,1,2,3,4,5,7,6,8,9,10,11])]
  | 26 => [([1,0,3,2,5,4,6,7],[1,0,3,2,5,4,6,7,8,9,10,11]),([1,0,3,2,4,5,6,7],[1,0,3,2,4,5,6,7,8,9,10,11]),([0,1,2,3,5,4,6,7],[0,1,2,3,5,4,6,7,8,9,10,11])]
  | 27 => [([0,1,2,4,3,6,5,7],[0,1,2,4,3,6,5,7,8,9,10,11]),([0,1,2,4,3,5,6,7],[0,1,2,4,3,5,6,7,8,9,10,11]),([0,1,2,3,4,6,5,7],[0,1,2,3,4,6,5,7,8,9,10,11])]
  | 28 => [([3,2,1,0,7,6,5,4],[3,2,1,0,7,6,5,4,9,8]),([3,2,0,1,7,6,4,5],[3,2,0,1,7,6,4,5,9,8]),([2,3,1,0,6,7,5,4],[2,3,1,0,6,7,5,4,9,8]),([2,3,0,1,6,7,4,5],[2,3,0,1,6,7,4,5,9,8]),([1,0,3,2,5,4,7,6],[1,0,3,2,5,4,7,6,8,9]),([1,0,2,3,5,4,6,7],[1,0,2,3,5,4,6,7,8,9]),([0,1,3,2,4,5,7,6],[0,1,3,2,4,5,7,6,8,9])]
  | 29 => [([3,2,1,0,5,4,7,6],[3,2,1,0,5,4,7,6,9,8,10,12,11,13]),([3,2,1,0,4,5,7,6],[3,2,1,0,4,5,7,6,9,8,10,12,11,13]),([3,2,0,1,5,4,7,6],[3,2,0,1,5,4,7,6,9,8,10,12,11,13]),([3,2,0,1,4,5,7,6],[3,2,0,1,4,5,7,6,9,8,10,12,11,13]),([2,3,1,0,5,4,7,6],[2,3,1,0,5,4,7,6,9,8,10,12,11,13]),([2,3,1,0,4,5,7,6],[2,3,1,0,4,5,7,6,9,8,10,12,11,13]),([2,3,0,1,5,4,7,6],[2,3,0,1,5,4,7,6,9,8,10,12,11,13]),([2,3,0,1,4,5,7,6],[2,3,0,1,4,5,7,6,9,8,10,12,11,13]),([1,0,3,2,5,4,6,7],[1,0,3,2,5,4,6,7,8,9,10,11,12,13]),([1,0,3,2,4,5,6,7],[1,0,3,2,4,5,6,7,8,9,10,11,12,13]),([1,0,2,3,5,4,6,7],[1,0,2,3,5,4,6,7,8,9,10,11,12,13]),([1,0,2,3,4,5,6,7],[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),([0,1,3,2,5,4,6,7],[0,1,3,2,5,4,6,7,8,9,10,11,12,13]),([0,1,3,2,4,5,6,7],[0,1,3,2,4,5,6,7,8,9,10,11,12,13]),([0,1,2,3,5,4,6,7],[0,1,2,3,5,4,6,7,8,9,10,11,12,13])]
  | 30 => [([1,0,5,4,3,2,6,7],[1,0,5,4,3,2,6,7,8,10,9,11,12,13]),([1,0,5,4,2,3,6,7],[1,0,5,4,2,3,6,7,8,10,9,11,12,13]),([1,0,4,5,3,2,6,7],[1,0,4,5,3,2,6,7,8,10,9,11,12,13]),([1,0,4,5,2,3,6,7],[1,0,4,5,2,3,6,7,8,10,9,11,12,13]),([1,0,3,2,5,4,6,7],[1,0,3,2,5,4,6,7,8,9,10,11,12,13]),([1,0,3,2,4,5,6,7],[1,0,3,2,4,5,6,7,8,9,10,11,12,13]),([1,0,2,3,5,4,6,7],[1,0,2,3,5,4,6,7,8,9,10,11,12,13]),([1,0,2,3,4,5,6,7],[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),([0,1,5,4,3,2,6,7],[0,1,5,4,3,2,6,7,8,10,9,11,12,13]),([0,1,5,4,2,3,6,7],[0,1,5,4,2,3,6,7,8,10,9,11,12,13]),([0,1,4,5,3,2,6,7],[0,1,4,5,3,2,6,7,8,10,9,11,12,13]),([0,1,4,5,2,3,6,7],[0,1,4,5,2,3,6,7,8,10,9,11,12,13]),([0,1,3,2,5,4,6,7],[0,1,3,2,5,4,6,7,8,9,10,11,12,13]),([0,1,3,2,4,5,6,7],[0,1,3,2,4,5,6,7,8,9,10,11,12,13]),([0,1,2,3,5,4,6,7],[0,1,2,3,5,4,6,7,8,9,10,11,12,13])]
  | 31 => [([1,0,5,4,3,2,7,6],[1,0,5,4,3,2,7,6,8,10,9,11,13,12]),([1,0,5,4,2,3,7,6],[1,0,5,4,2,3,7,6,8,10,9,11,13,12]),([1,0,4,5,3,2,7,6],[1,0,4,5,3,2,7,6,8,10,9,11,13,12]),([1,0,4,5,2,3,7,6],[1,0,4,5,2,3,7,6,8,10,9,11,13,12]),([1,0,3,2,5,4,6,7],[1,0,3,2,5,4,6,7,8,9,10,11,12,13]),([1,0,3,2,4,5,6,7],[1,0,3,2,4,5,6,7,8,9,10,11,12,13]),([1,0,2,3,5,4,6,7],[1,0,2,3,5,4,6,7,8,9,10,11,12,13]),([1,0,2,3,4,5,6,7],[1,0,2,3,4,5,6,7,8,9,10,11,12,13]),([0,1,5,4,3,2,7,6],[0,1,5,4,3,2,7,6,8,10,9,11,13,12]),([0,1,5,4,2,3,7,6],[0,1,5,4,2,3,7,6,8,10,9,11,13,12]),([0,1,4,5,3,2,7,6],[0,1,4,5,3,2,7,6,8,10,9,11,13,12]),([0,1,4,5,2,3,7,6],[0,1,4,5,2,3,7,6,8,10,9,11,13,12]),([0,1,3,2,5,4,6,7],[0,1,3,2,5,4,6,7,8,9,10,11,12,13]),([0,1,3,2,4,5,6,7],[0,1,3,2,4,5,6,7,8,9,10,11,12,13]),([0,1,2,3,5,4,6,7],[0,1,2,3,5,4,6,7,8,9,10,11,12,13])]
  | 32 => [([1,0,2,3,5,4,6,7],[1,0,2,3,5,4,6,7,8,9,10,11]),([1,0,2,3,4,5,6,7],[1,0,2,3,4,5,6,7,8,9,10,11]),([0,1,2,3,5,4,6,7],[0,1,2,3,5,4,6,7,8,9,10,11])]
  | 33 => [([2,3,0,1,4,5,7,6],[1,0,2,4,3,6,5,7])]
  | 34 => [([0,1,4,5,2,3,7,6],[0,2,1,4,3,5,7,6])]
  | 35 => [([0,1,4,5,2,3,6,7],[0,2,1,3,4,5,7,6,8,9])]
  | 36 => [([2,3,0,1,5,4,7,6],[1,0,3,2,5,4,7,6,8,9]),([2,3,0,1,4,5,6,7],[1,0,2,3,4,5,7,6,8,9]),([0,1,2,3,5,4,7,6],[0,1,3,2,5,4,6,7,8,9])]
  | 37 => []
  | 38 => [([2,3,0,1,5,4,7,6],[1,0,3,2,5,4,7,6,8,9]),([2,3,0,1,5,4,6,7],[1,0,3,2,4,5,7,6,8,9]),([0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7,8,9])]
  | 39 => []
  | 40 => [([2,3,0,1,7,6,5,4],[1,0,5,4,3,2,7,6,9,8,10,11]),([2,3,0,1,7,6,4,5],[1,0,5,4,2,3,7,6,9,8,10,11]),([2,3,0,1,6,7,5,4],[1,0,4,5,3,2,7,6,9,8,10,11]),([2,3,0,1,6,7,4,5],[1,0,4,5,2,3,7,6,9,8,10,11]),([2,3,0,1,5,4,7,6],[1,0,3,2,5,4,7,6,8,9,10,11]),([2,3,0,1,5,4,6,7],[1,0,3,2,4,5,7,6,8,9,10,11]),([2,3,0,1,4,5,7,6],[1,0,2,3,5,4,7,6,8,9,10,11]),([2,3,0,1,4,5,6,7],[1,0,2,3,4,5,7,6,8,9,10,11]),([0,1,2,3,7,6,5,4],[0,1,5,4,3,2,6,7,9,8,10,11]),([0,1,2,3,7,6,4,5],[0,1,5,4,2,3,6,7,9,8,10,11]),([0,1,2,3,6,7,5,4],[0,1,4,5,3,2,6,7,9,8,10,11]),([0,1,2,3,6,7,4,5],[0,1,4,5,2,3,6,7,9,8,10,11]),([0,1,2,3,5,4,7,6],[0,1,3,2,5,4,6,7,8,9,10,11]),([0,1,2,3,5,4,6,7],[0,1,3,2,4,5,6,7,8,9,10,11]),([0,1,2,3,4,5,7,6],[0,1,2,3,5,4,6,7,8,9,10,11])]
  | 41 => [([0,1,2,3,5,4,6,7],[0,1,3,2,4,5,6,7,8,9])]
  | 42 => [([2,3,0,1,5,4,7,6],[1,0,3,2,5,4,7,6,8,9]),([2,3,0,1,4,5,7,6],[1,0,2,3,5,4,7,6,8,9]),([0,1,2,3,5,4,6,7],[0,1,3,2,4,5,6,7,8,9])]
  | 43 => [([2,3,0,1,5,4,7,6],[1,0,3,2,5,4,7,6,8,10,9,11]),([2,3,0,1,4,5,7,6],[1,0,2,3,5,4,7,6,8,10,9,11]),([0,1,2,3,5,4,6,7],[0,1,3,2,4,5,6,7,8,9,10,11])]
  | 44 => [([0,1,2,3,4,6,5,7],[0,1,2,4,3,5,6,7,8,9])]
  | 45 => [([0,1,3,2,5,4,7,6],[0,2,1,4,3,6,5,7])]
  | 46 => [([0,1,3,2,5,4,6,7],[0,2,1,4,3,5,6,7,8,9])]
  | 47 => [([0,1,2,3,4,6,5,7],[0,1,2,3,5,4,6,7,8,9])]
  | 48 => [([0,1,2,3,4,6,5,7],[0,1,2,3,5,4,6,7,8,9,10,11])]
  | 49 => [([0,1,2,3,5,4,6,7],[0,1,2,4,3,5,6,7,8,9])]
  | 50 => [([0,1,5,4,3,2,7,6],[0,4,3,2,1,6,5,7,9,8,11,10]),([0,1,5,4,2,3,7,6],[0,4,3,1,2,6,5,7,9,8,11,10]),([0,1,4,5,3,2,7,6],[0,3,4,2,1,6,5,7,9,8,11,10]),([0,1,4,5,2,3,7,6],[0,3,4,1,2,6,5,7,9,8,11,10]),([0,1,3,2,5,4,6,7],[0,2,1,4,3,5,6,7,8,9,10,11]),([0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7,8,9,10,11]),([0,1,2,3,5,4,6,7],[0,1,2,4,3,5,6,7,8,9,10,11])]
  | 51 => [([0,1,5,4,3,2,7,6],[0,4,3,2,1,6,5,7,9,8,11,10]),([0,1,5,4,2,3,7,6],[0,4,3,1,2,6,5,7,9,8,11,10]),([0,1,4,5,3,2,7,6],[0,3,4,2,1,6,5,7,9,8,11,10]),([0,1,4,5,2,3,7,6],[0,3,4,1,2,6,5,7,9,8,11,10]),([0,1,3,2,5,4,6,7],[0,2,1,4,3,5,6,7,8,9,10,11]),([0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7,8,9,10,11]),([0,1,2,3,5,4,6,7],[0,1,2,4,3,5,6,7,8,9,10,11])]
  | 52 => [([0,1,3,2,5,4,6,7],[0,2,1,4,3,5,6,7,8,9,10,11]),([0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7,8,9,10,11]),([0,1,2,3,5,4,6,7],[0,1,2,4,3,5,6,7,8,9,10,11])]
  | 53 => [([0,1,5,4,3,2,7,6],[0,4,3,2,1,6,5,7,9,8,11,10]),([0,1,5,4,2,3,7,6],[0,4,3,1,2,6,5,7,9,8,11,10]),([0,1,4,5,3,2,7,6],[0,3,4,2,1,6,5,7,9,8,11,10]),([0,1,4,5,2,3,7,6],[0,3,4,1,2,6,5,7,9,8,11,10]),([0,1,3,2,5,4,6,7],[0,2,1,4,3,5,6,7,8,9,10,11]),([0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7,8,9,10,11]),([0,1,2,3,5,4,6,7],[0,1,2,4,3,5,6,7,8,9,10,11])]
  | 54 => [([0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7,8,9,10,11])]
  | 55 => [([0,1,3,2,4,5,6,7],[0,2,1,3,4,5,6,7,8,9,10,11])]
  | 56 => [([0,1,2,4,3,6,5,7],[0,1,3,2,5,4,6,7,8,9,10,11]),([0,1,2,4,3,5,6,7],[0,1,3,2,4,5,6,7,8,9,10,11]),([0,1,2,3,4,6,5,7],[0,1,2,3,5,4,6,7,8,9,10,11])]
  | _ => []

def pull (I q : List ℕ) : List ℕ := q.map fun j => I.getD j 0

def before : List ℕ → List ℕ → Bool
  | [], _ => true
  | _ :: _, [] => false
  | i :: I, j :: J => if i == j then before I J else i < j

end Symmetry

def canonical (s : ℕ) (I : List ℕ) : Bool :=
  (Symmetry.actions s).all fun t => Symmetry.before I (Symmetry.pull I t.1)

end Chroma.Divide.Draw
end

/- DivideAutoChecks -/
section
namespace Chroma.Divide.Draw.Symmetry

def label (p : List ℕ) (i : ℕ) : ℕ := p.getD i 0

/-- Check both permutations, incidence and order on each repeated port. -/
def compatible (S : Table) (P q p : List ℕ) : Bool :=
  decide (q.Perm (List.range P.length)) &&
  decide (p.Perm (List.range S.length)) &&
  ((List.range S.length).all fun i =>
    decide (((S.getD i []).map (label p)).Perm (S.getD (label p i) []))) &&
  ((List.range P.length).all fun b =>
    (P.getD (label q b) 0 == label p (P.getD b 0)) &&
    ((List.range b).all fun a =>
      !(P.getD a 0 == P.getD b 0) || decide (label q a < label q b)))

def audit (s : ℕ) : Bool :=
  (actions s).all fun t => compatible (shape s) (ports s) t.1 t.2

theorem audited : (List.range 57).all audit = true := by decide +kernel

end Chroma.Divide.Draw.Symmetry
end

/- DivideShapes -/
section
/-! Identify the small connected bad graphs with the labelled shapes.
The extra eight-exit forest contains a forbidden six-cycle. -/
namespace Chroma.Divide.Draw
open Finset Oct

variable {s : ℕ}

theorem shape_wf (sid : s < 57) : WellFormed (shape s) := by
  have h : ∀ t < 57, ∀ l ∈ shape t, ∀ i ∈ l, i < (shape t).length := by
    decide +kernel
  intro i hi j hj
  rw [typed,List.getElem?_eq_getElem hi,Option.getD_some,List.mem_toFinset] at hj
  exact mem_range.mpr (h _ sid _ (List.getElem_mem hi) _ hj)

theorem shape_ports (sid : s < 57) : ports s = OS.slots (shape s) := by
  have h : ∀ t < 57, ports t = OS.slots (shape t) := by decide +kernel
  exact h _ sid

theorem port_lt {j : ℕ} (sid : s < 57) (h : j ∈ ports s) : j < (shape s).length :=
  OS.slot_lt (by rwa [← shape_ports sid])

private theorem forest_cover : ∀ n < 9, ∀ W ∈ Short.forests true n,
    W = Short.Forest.w8_19 ∨ ∃ s < 57, shape s = W := by
  decide +kernel

variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {k : ℕ} {f v : ℕ → V}

private theorem extra_six (p : Region G k S f)
    (m : (G.restrict A).Models Short.Forest.w8_19 v) : False := by
  have c := Reject.fits_sound (S := [[1],[2],[3],[4],[5],[0]]) (w := [0,2,6,9,8,4])
    m.copy.lift_restrict (by decide +kernel)
  exact p.stage.six_free (Reject.circle c rfl (by decide) (by decide +kernel))

theorem model_shape (p : Region G k S f) (a : Part G S A) (b : Bad G A)
    (hm : 3 ≤ G.cross A) (hn : G.cross A ≤ 8) :
    ∃ s < 57, (G.restrict A).Has (shape s) := by
  have hs : A ⊂ G.verts := by
    refine ⟨a.sub.trans sdiff_subset,fun h => ?_⟩
    have he : G.cross A = 0 :=
      Frame.cross_zero_iff_closed.mpr fun x _ => (G.nb_sub x).trans h
    omega
  have he : (G.restrict A).holes = G.cross A := by
    rw [G.holes_restrict hs.1,p.stage.cubic.boundary hs.1]
  obtain ⟨W,hw,v,m⟩ := p.stage.toHigh.forests (no4 := true) hs b.1 b.2
    (by simp only [ite_true]; omega) (fun _ => p.stage.four_free)
  rcases forest_cover _ (by omega : (G.restrict A).holes < 9) W hw with rfl|⟨s,sid,rfl⟩
  · exact (extra_six p m).elim
  exact ⟨s,sid,v,m⟩

theorem bad_of_three (p : Region G k S f) (hk : k < 79) (a : Part G S A)
    (hm : G.cross A = 3) : Bad G A := by
  have hs := a.sub.trans sdiff_subset
  refine ⟨p.stage.linked.restrict_small_cross hs (by omega),p.stage.toLevel.bad_three hs ?_ hm⟩
  have sub : range 4 ⊆ range (sheet k).rows.length :=
    fun _ h => mem_range.mpr (core_four hk (mem_range.mp h)).1
  have far : (range 4).image f ⊆ G.verts \ A := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have hv := p.chart.on_shore (mem_range.mp (sub hi))
    exact mem_sdiff.mpr ⟨p.sub hv,fun ha => (mem_sdiff.mp (a.sub ha)).2 hv⟩
  have h := card_le_card far
  rwa [card_image_of_injOn (p.chart.inj.mono sub),card_range] at h

theorem ports_size (p : Region G k S f) (a : Part G S A) (sid : s < 57)
    (m : (G.restrict A).Models (shape s) v) :
    (ports s).length = G.cross A := by
  have hs := a.sub.trans sdiff_subset
  have h : (G.restrict A).Has (shape s) := ⟨v,m⟩
  have ho := h.holes (shape_wf sid)
  rw [G.holes_restrict hs,p.stage.cubic.boundary hs,← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range] at ho
  rw [shape_ports sid,OS.slots,List.length_flatMap,ho]
  simp only [List.length_replicate]

end Chroma.Divide.Draw
end

/- DivideWired -/
section
/-! Ordered exterior attachments. As in SplitCable, order the actual
crossing edges by exterior vertex, then by the position of the pin. -/
namespace Chroma.Divide.Draw
open Finset Oct

variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {k s i j : ℕ} {f v : ℕ → V}

private def anchor (k : ℕ) (f : ℕ → V) (i : ℕ) :=
  f ((pins (sheet k).rows).getD i 0)

private def atVertex (G : Frame V) (k : ℕ) (f : ℕ → V) (x : V) : List ℕ :=
  (List.range (pins (sheet k).rows).length).filter fun i => decide (anchor k f i ∈ G.nb x)

private def wires (G : Frame V) (k : ℕ) (f : ℕ → V) (s : ℕ) (v : ℕ → V) :
    List (ℕ × ℕ) :=
  (List.range (shape s).length).flatMap fun j => (atVertex G k f (v j)).map (Prod.mk j)

private theorem mem_wires :
    (j,i) ∈ wires G k f s v ↔
    j < (shape s).length ∧ i < (pins (sheet k).rows).length ∧ anchor k f i ∈ G.nb (v j) := by
  simp [wires,atVertex]

private theorem sorted_wires :
    (wires G k f s v).Pairwise (fun a b => a.1 < b.1 ∨ a.2 < b.2) := by
  refine List.pairwise_flatMap.mpr ⟨?_,List.pairwise_lt_range.imp ?_⟩
  · intro j _
    exact List.pairwise_map.mpr ((List.pairwise_lt_range.filter _).imp fun h => .inr h)
  intro i j h x hx y hy
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hy
  exact .inl h

private theorem distinct_wires : (wires G k f s v).Nodup := by
  refine List.Pairwise.imp ?_ sorted_wires
  rintro a b h rfl
  exact h.elim (lt_irrefl _) (lt_irrefl _)

private theorem atVertex_size (p : Region G k S f) (hk : k < 79) (a : Part G S A)
    {x : V} (hx : x ∈ A) :
    (atVertex G k f x).length = (G.nb x \ A).card := by
  rw [atVertex,← List.toFinset_card_of_nodup (List.nodup_range.filter _),
    ← List.filter_toFinset,List.toFinset_range]
  have pin (i : ℕ) (hi : i < (pins (sheet k).rows).length) :
      (pins (sheet k).rows).getD i 0 < (sheet k).rows.length := by
    rw [List.getD_eq_getElem _ _ hi]
    exact pin_lt (List.getElem_mem hi)
  refine card_bij (fun i _ => anchor k f i) ?_ ?_ ?_
  · intro i hi
    obtain ⟨hi,he⟩ := mem_filter.mp hi
    exact mem_sdiff.mpr ⟨he,fun h =>
      (mem_sdiff.mp (a.sub h)).2 (p.chart.on_shore (pin _ (mem_range.mp hi)))⟩
  · intro i hi j hj he
    replace hi := mem_range.mp (mem_filter.mp hi).1
    replace hj := mem_range.mp (mem_filter.mp hj).1
    have eq := p.chart.inj (mem_range.mpr (pin _ hi)) (mem_range.mpr (pin _ hj)) he
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj] at eq
    exact (pins_nodup _).getElem_inj_iff.mp eq
  intro y hy
  obtain ⟨he,ho⟩ := mem_sdiff.mp hy
  obtain ⟨r,hr,rfl⟩ := a.pin_exit p hk hx he ho
  obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp hr
  have h : anchor k f i = f r := congrArg f ((List.getD_eq_getElem _ _ hi).trans eq)
  exact ⟨i,mem_filter.mpr ⟨mem_range.mpr hi,h.symm ▸ he⟩,h⟩

private theorem wires_left (p : Region G k S f) (hk : k < 79) (a : Part G S A)
    (sid : s < 57) (m : (G.restrict A).Models (shape s) v) :
    (wires G k f s v).map Prod.fst = ports s := by
  rw [wires,List.map_flatMap,shape_ports sid,OS.slots]
  refine List.flatMap_congr fun j hj => ?_
  have hl := List.mem_range.mp hj
  rw [List.map_map]
  change (atVertex G k f (v j)).map (fun _ => j) = _
  rw [List.map_const',atVertex_size p hk a (m.on_shore hl),
    OS.outside_card p.stage.cubic m (shape_wf sid) hl]

private theorem wires_count (a : Part G S A) (m : (G.restrict A).Models (shape s) v)
    (hi : i < (pins (sheet k).rows).length) (f : ℕ → V) :
    ((wires G k f s v).map Prod.snd).count i =
      take G f A ((pins (sheet k).rows).getD i 0) := by
  let E := (wires G k f s v).filter ((· == i) ∘ Prod.snd)
  have spec (d : ℕ × ℕ) : d ∈ E.toFinset ↔
      d.1 < (shape s).length ∧ d.2 = i ∧ anchor k f i ∈ G.nb (v d.1) := by
    rcases d with ⟨j,l⟩
    simp only [E,List.mem_toFinset,List.mem_filter,mem_wires,Function.comp_apply,beq_iff_eq]
    exact ⟨fun h => ⟨h.1.1,h.2,h.2 ▸ h.1.2.2⟩,fun h => ⟨⟨h.1,h.2.1.symm ▸ hi,
      h.2.1.symm ▸ h.2.2⟩,h.2.1⟩⟩
  rw [List.count_eq_length_filter,List.filter_map,List.length_map,
    ← List.toFinset_card_of_nodup (distinct_wires.filter _)]
  change E.toFinset.card = (G.nb (anchor k f i) ∩ A).card
  refine card_bij (fun d _ => v d.1) ?_ ?_ ?_
  · intro d hd
    obtain ⟨hl,_,he⟩ := (spec d).mp hd
    exact mem_inter.mpr ⟨G.symm he,m.on_shore hl⟩
  · intro d hd e he eq
    obtain ⟨hl,hi,_⟩ := (spec d).mp hd
    obtain ⟨hm,hj,_⟩ := (spec e).mp he
    exact Prod.ext (m.inj (mem_range.mpr hl) (mem_range.mpr hm) eq) (hi.trans hj.symm)
  intro y hy
  obtain ⟨he,ha⟩ := mem_inter.mp hy
  have hv := m.verts
  rw [G.restrict_verts (a.sub.trans sdiff_subset)] at hv
  rw [hv] at ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
  exact ⟨(j,i),(spec _).mpr ⟨mem_range.mp hj,rfl,G.symm he⟩,rfl⟩

theorem wired_from_model (p : Region G k S f) (hk : k < 79) (a : Part G S A)
    (sid : s < 57) (m : (G.restrict A).Models (shape s) v) :
    ∃ I, Wiring G k f A s I := by
  let E := wires G k f s v
  let I := E.map Prod.snd
  have left : E.map Prod.fst = ports s := wires_left p hk a sid m
  have len : I.length = (ports s).length := by rw [← left,List.length_map,List.length_map]
  have zip : (ports s).zip I = E := by
    rw [← left]
    simpa only [List.unzip_eq_map] using List.zip_unzip E
  refine ⟨I,sid,ports_size p a sid m,len,?_,fun _ hi => wires_count a m hi f,?_,v,m,?_⟩
  · intro i hi
    obtain ⟨⟨j,l⟩,hl,rfl⟩ := List.mem_map.mp hi
    exact (mem_wires.mp hl).2.1
  · intro i j hij hj he
    have hl : ((ports s).zip I).length = I.length := by simp [len]
    have ord : ((ports s).zip I).Pairwise (fun a b => a.1 < b.1 ∨ a.2 < b.2) := by
      rw [zip]
      exact sorted_wires
    have hi := hij.trans hj
    have ht := List.pairwise_iff_getElem.mp ord i j (hl.symm ▸ hi) (hl.symm ▸ hj) hij
    rw [List.getElem_zip,List.getElem_zip] at ht
    rw [List.getD_eq_getElem _ _ (len ▸ hi),List.getD_eq_getElem _ _ (len ▸ hj)] at he
    rw [List.getD_eq_getElem _ _ hi,List.getD_eq_getElem _ _ hj]
    exact ht.resolve_left (not_lt_of_ge he.ge)
  intro i hi
  have e := (Short.gate_zip (i := (ports s).getD i 0) (j := I.getD i 0) len).mpr ⟨i,hi,rfl,rfl⟩
  rw [zip] at e
  exact (mem_wires.mp e).2.2

theorem wired (p : Region G k S f) (hk : k < 79) (a : Part G S A) (b : Bad G A)
    (hm : 4 ≤ G.cross A) (hn : G.cross A ≤ 8) : ∃ s I, Wiring G k f A s I := by
  obtain ⟨s,sid,v,m⟩ := model_shape p a b (by omega) hn
  exact ⟨s,wired_from_model p hk a sid m⟩

theorem wired3 (p : Region G k S f) (hk : k < 79) (a : Part G S A)
    (hm : G.cross A = 3) : ∃ s I, Wiring G k f A s I := by
  obtain ⟨s,sid,v,m⟩ := model_shape p a (bad_of_three p hk a hm) hm.ge (by omega)
  exact ⟨s,wired_from_model p hk a sid m⟩

end Chroma.Divide.Draw
end

/- DivideSizes -/
section
/-! Total number of exits, and the maximum number held by either side. -/
namespace Chroma
open Finset Oct
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {k : ℕ} {f : ℕ → V}

theorem Oct.Region.slots_size (p : Region G k S f) :
    G.cross S = (OS.slots (sheet k).rows).length := by
  have h : (G.restrict S).Has (sheet k).rows := ⟨f,p.chart⟩
  have ho := h.holes (chartWF p.index)
  rw [G.holes_restrict p.sub,p.stage.cubic.boundary p.sub,← List.toFinset_range,
    List.sum_toFinset _ List.nodup_range] at ho
  rw [OS.slots,List.length_flatMap,ho]
  simp only [List.length_replicate]

theorem Oct.Region.cut_budget (p : Region G k S f) (hk : k < 79) :
    G.cross S ≤ 12 ∧ (G.cross S = 12 → k ∈ [35,56,61,71,74]) := by
  have h : ∀ i < 79, (OS.slots (sheet i).rows).length ≤ 12 ∧
      ((OS.slots (sheet i).rows).length = 12 → i ∈ [35,56,61,71,74]) := by
    decide +kernel
  rw [p.slots_size]
  exact h _ hk

namespace Divide

theorem Part.closed_cut (a : Part G S A) :
    (G.restrict (G.verts \ S)).cross A = 0 := by
  apply Frame.cross_zero_iff_closed.mpr
  intro x hx y he
  by_contra ho
  have e := G.restrict_mem.mp he
  exact (mem_sdiff.mp e.2.2).2 (a.closed x hx y e.2.1 ho)

theorem Part.cut_rest (a : Part G S A) (hs : S ⊆ G.verts) :
    G.cross A + G.cross ((G.verts \ S) \ A) = G.cross S := by
  rw [G.cross_partition sdiff_subset a.sub,a.closed_cut,G.cross_compl hs]
  simp

theorem Sides.cut_sum (d : Sides G k S f A B) : G.cross A + G.cross B = G.cross S := by
  have eq := d.left.cut_rest d.sub
  rwa [← d.cover,union_sdiff_cancel_left d.apart] at eq

theorem Sides.cap (d : Sides G k S f A B) (hk : k < 79) :
    G.cross A ≤ 8 ∧ G.cross B ≤ 8 := by
  have := d.cut_sum
  have := (d.toRegion.cut_budget hk).1
  have := d.sizeA
  have := d.sizeB
  omega

end Divide
end Chroma
end

/- DivideThree -/
section
namespace Chroma.Divide.Draw
open Finset Oct
variable {V : Type} [DecidableEq V] {G : Frame V} {S A : Finset V}
    {k s : ℕ} {f : ℕ → V} {I : List ℕ}

/-- The three edges of a three-cut go to distinct pins. Otherwise adding
a repeated pin reduces the cut to at most two. -/
theorem Wiring.three (w : Wiring G k f A s I) (p : Region G k S f) (a : Part G S A)
    (hm : G.cross A = 3) : (s = 0 ∨ s = 1) ∧ I.Nodup := by
  have low : ∀ j < 57, (ports j).length = 3 → (j = 0 ∨ j = 1) ∧ (shape j).length ≤ 3 := by
    decide +kernel
  obtain ⟨sid,sz⟩ := low s w.sid (w.size.trans hm)
  have hs := a.sub.trans sdiff_subset
  have model : (G.restrict A).Has (shape s) := ⟨_,w.graph.choose_spec.1⟩
  have hc := model.verts_card
  rw [G.restrict_verts hs] at hc
  refine ⟨sid,List.nodup_iff_count_le_one.mpr fun i => ?_⟩
  by_contra! hi
  have h := w.valid i (List.count_pos_iff.mp (by omega))
  rw [w.count i h,take] at hi
  let x := f ((pins (sheet k).rows).getD i 0)
  have hx : x ∈ S := p.chart.on_shore (pin_lt (by
    rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_mem h))
  have ho : x ∉ A := fun e => (mem_sdiff.mp (a.sub e)).2 hx
  have cut := G.cross_insert_balance hs (p.sub hx) ho
  have h3 := p.stage.linked (insert x A) ⟨insert_subset (p.sub hx) hs,fun e => by
    have hd := card_le_card e
    rw [card_insert_of_notMem ho] at hd
    have := p.stage.many
    omega⟩ (insert_nonempty _ _)
  have := G.bound x
  change 1 < (G.nb x ∩ A).card at hi
  omega

theorem wired_three_distinct (p : Region G k S f) (hk : k < 79) (a : Part G S A)
    (hm : G.cross A = 3) :
    ∃ s I, Wiring G k f A s I ∧ (s = 0 ∨ s = 1) ∧ I.Nodup := by
  obtain ⟨s,I,w⟩ := wired3 p hk a hm
  exact ⟨s,I,w,w.three p a hm⟩

end Chroma.Divide.Draw
end

/- DivideShore -/
section
/-! Adjoin every receiving pin with two neighbours on the chosen side.
The resulting cut has lost at least one edge per added pin. -/
namespace Chroma.Divide
open Finset Oct

variable {V : Type} [DecidableEq V] {G : Frame V} {S A T : Finset V}
    {k r : ℕ} {f : ℕ → V}

private theorem strict_side (a : Part G S A) (hm : 4 ≤ G.cross A) : A ⊂ G.verts := by
  refine ⟨a.sub.trans sdiff_subset,fun h => ?_⟩
  have he : G.cross A = 0 :=
    Frame.cross_zero_iff_closed.mpr fun x _ => (G.nb_sub x).trans h
  omega

/-- A bad side with more than three exits contains a nontrivial block.
If the whole side had only three vertices then that block would have
at most three exits. -/
theorem Part.bad_bounds (a : Part G S A) (p : Region G k S f)
    (hb : Bad G A) (hm : 4 ≤ G.cross A) :
    4 ≤ A.card ∧ A.card + 6 < 3 * G.cross A ∧ G.cross A % 2 = A.card % 2 := by
  have hs := strict_side a hm
  refine ⟨?_,p.stage.bad_size_lt hs hb.1 hb.2 hm,p.stage.cubic.cross_parity hs.1⟩
  have hv := congrArg Finset.card (G.restrict_verts hs.1)
  have hh : (G.restrict A).holes = G.cross A := by
    rw [G.holes_restrict hs.1,p.stage.cubic.boundary hs.1]
  have hm' := (G.restrict A).mass_holes
  have hn : 1 < (G.restrict A).verts.card := by omega
  have hi := hb.1.noAdjacentSingletons (p.stage.shade hs).live hb.2
  obtain ⟨T,ht,hc⟩ := hb.1.nontrivial_block hn hi
  have ht3 := ht.three hc
  rw [(G.restrict A).restrict_verts ht.2.1] at ht3
  by_contra! he
  have eq := eq_of_subset_of_card_le ht.2.1 (by omega)
  have hl := ht.2.2.1
  rw [eq,Frame.restrict_self] at hl
  rw [eq] at ht3
  have := hl.card_eq_holes_add_joints ht3
  omega

theorem Part.card_four (a : Part G S A) (p : Region G k S f)
    (hb : Bad G A) (hm : G.cross A = 4) : A.card = 4 := by
  obtain ⟨lo,hi,parity⟩ := a.bad_bounds p hb hm.ge
  omega

private theorem adjoin (a : Part G S A) (hs : S ⊆ G.verts) (ht : T ⊆ S)
    (hp : ∀ x ∈ T, (G.nb x ∩ A).card = 2) :
    G.cross (A ∪ T) + T.card ≤ G.cross A := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert x T hno ih =>
    obtain ⟨hx,ht'⟩ := insert_subset_iff.mp ht
    have small := ih ht' (fun y hy => hp y (mem_insert_of_mem hy))
    have sub := union_subset (a.sub.trans sdiff_subset) (ht'.trans hs)
    have ho : x ∉ A ∪ T :=
      fun h => (mem_union.mp h).elim (fun h' => (mem_sdiff.mp (a.sub h')).2 hx) hno
    have cut := G.cross_insert_balance sub (hs hx) ho
    have deg := G.bound x
    have more : 2 ≤ (G.nb x ∩ (A ∪ T)).card := by
      rw [← hp x (mem_insert_self _ _)]
      exact card_le_card (inter_subset_inter_left subset_union_left)
    rw [union_insert,card_insert_of_notMem hno]
    omega

private theorem double_pins (a : Part G S A) (p : Region G k S f) (hk : k < 79) :
    ∃ T ⊆ S, T.card = ((pins (sheet k).rows).map (take G f A)).count 2 ∧
      (∀ x ∈ T, (G.nb x ∩ A).card = 2) ∧ 4 ≤ (G.verts \ (A ∪ T)).card := by
  let D := ((pins (sheet k).rows).filter (fun i => take G f A i == 2)).toFinset
  have mem (i : ℕ) : i ∈ D ↔ i ∈ pins (sheet k).rows ∧ take G f A i = 2 := by
    simp only [D,List.mem_toFinset,List.mem_filter,beq_iff_eq]
  have sub : D ⊆ range (sheet k).rows.length :=
    fun _ hi => mem_range.mpr (pin_lt ((mem _).mp hi).1)
  have recvs (x : V) (hx : x ∈ D.image f) : x ∈ S ∧ (G.nb x ∩ A).card = 2 := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact ⟨p.chart.on_shore (mem_range.mp (sub hi)),((mem i).mp hi).2⟩
  refine ⟨D.image f,fun x hx => (recvs x hx).1,?_,fun x hx => (recvs x hx).2,?_⟩
  · rw [card_image_of_injOn (p.chart.inj.mono sub),List.count_eq_length_filter,
      List.filter_map,List.length_map,← List.toFinset_card_of_nodup ((pins_nodup _).filter _)]
    rfl
  have sub4 : range 4 ⊆ range (sheet k).rows.length :=
    fun _ hi => mem_range.mpr (core_four hk (mem_range.mp hi)).1
  have keep : (range 4).image f ⊆ G.verts \ (A ∪ D.image f) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hl,hd⟩ := core_four hk (mem_range.mp hi)
    have hs := p.chart.on_shore hl
    refine mem_sdiff.mpr ⟨p.sub hs,fun h => ?_⟩
    rcases mem_union.mp h with h|h
    · exact (mem_sdiff.mp (a.sub h)).2 hs
    have he : take G f A i = 2 := (recvs _ h).2
    have := a.take_add_degree p hl
    omega
  have h := card_le_card keep
  rwa [card_image_of_injOn (p.chart.inj.mono sub4),card_range] at h

theorem Part.shore3 (a : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hm : 4 ≤ G.cross A) :
    4 + ((pins (sheet k).rows).map (take G f A)).count 2 ≤ G.cross A ∨
      G.cross A = 4 ∧ ((pins (sheet k).rows).map (take G f A)).count 2 = 1 ∧ Good G A := by
  obtain ⟨T,ht,hc,hp,far⟩ := double_pins a p hk
  rw [← hc]
  by_cases he : 4 + T.card ≤ G.cross A
  · exact .inl he
  have cut := adjoin a p.sub ht hp
  have sub := union_subset (a.sub.trans sdiff_subset) (ht.trans p.sub)
  have low := p.stage.linked (A ∪ T) ⟨sub,fun h => by
    rw [sdiff_eq_empty_iff_subset.mpr h,card_empty] at far
    contradiction⟩ (a.nonempty.mono subset_union_left)
  have small := p.stage.toLevel.small_shore sub far (by omega)
  have dis : Disjoint A T :=
    disjoint_left.mpr fun _ ha ht' => (mem_sdiff.mp (a.sub ha)).2 (ht ht')
  rw [card_union_of_disjoint dis] at small
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < T.card by omega)
  have bound : 2 ≤ A.card := by
    rw [← hp x hx]
    exact card_le_card inter_subset_right
  refine .inr ⟨by omega,by omega,?_⟩
  by_contra h
  have hl := p.stage.linked.restrict_small_cross (a.sub.trans sdiff_subset) (by omega)
  have := (a.bad_bounds p ⟨hl,h⟩ hm).1
  omega

theorem Part.shore4 (a : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hb : Bad G A) (hm : G.cross A = 5 ∨ G.cross A = 6) :
    4 + ((pins (sheet k).rows).map (take G f A)).count 2 ≠ G.cross A := by
  intro he
  obtain ⟨lo,hi,parity⟩ := a.bad_bounds p hb (by omega)
  obtain ⟨T,ht,hc,hp,_⟩ := double_pins a p hk
  rw [← hc] at he
  have cut := adjoin a p.sub ht hp
  have sub := union_subset (a.sub.trans sdiff_subset) (ht.trans p.sub)
  have dis : Disjoint A T :=
    disjoint_left.mpr fun _ ha ht' => (mem_sdiff.mp (a.sub ha)).2 (ht ht')
  have size := card_union_of_disjoint dis
  have := p.stage.tight _ sub (by omega) (by omega)
  omega

theorem Part.take_four (a : Part G S A) (p : Region G k S f) (hk : k < 79)
    (hb : Bad G A) (hm : G.cross A = 4) (hr : r ∈ pins (sheet k).rows) :
    take G f A r ≤ 1 := by
  have h := (a.shore3 p hk hm.ge).resolve_right (fun h => hb.2 h.2.2)
  have h2 := a.take_le p hk hr
  by_contra! he
  have pos : 0 < ((pins (sheet k).rows).map (take G f A)).count 2 :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨r,hr,by omega⟩)
  omega

end Chroma.Divide
end

/- DivideTwin -/
section
/-! The small labelled components in a joint attachment fit the same
pin capacities, and none of them repeats a pin. -/
namespace Chroma.Divide
open Finset Oct
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {k s t : ℕ} {f : ℕ → V} {I J : List ℕ}

theorem Part.strict (a : Part G S A) (p : Region G k S f) (hk : k < 79) :
    A ⊂ G.verts := by
  have hs := p.chart.on_shore (core_four hk (by decide : 0 < 4)).1
  exact ⟨a.sub.trans sdiff_subset,fun e => (mem_sdiff.mp (a.sub (e (p.sub hs)))).2 hs⟩

theorem Part.lower (a : Part G S A) (p : Region G k S f) (hk : k < 79) :
    3 ≤ G.cross A :=
  p.stage.linked _ (a.strict p hk) a.nonempty

theorem Part.cap (a : Part G S A) (b : Part G S B) (p : Region G k S f)
    (hd : Disjoint A B) (r : ℕ) (hr : r ∈ pins (sheet k).rows) :
    take G f A r + take G f B r ≤ 3 - (typed (sheet k).rows r).card := by
  have d : Disjoint (G.nb (f r) ∩ A) (G.nb (f r) ∩ B) :=
    hd.mono inter_subset_right inter_subset_right
  have h := card_le_card (union_subset (a.take_subset (f r)) (b.take_subset (f r)))
  rw [card_union_of_disjoint d] at h
  have := p.chart.far_count p.stage.cubic (chartWF p.index) (pin_lt hr)
  unfold take
  omega

namespace Draw

theorem Wiring.nodup_small (w : Wiring G k f A s I) (p : Region G k S f) (hk : k < 79)
    (a : Part G S A) (hb : Bad G A) (hm : G.cross A ≤ 5) : I.Nodup := by
  have hl := a.lower p hk
  by_cases h3 : G.cross A = 3
  · exact (w.three p a h3).2
  have h := (a.shore3 p hk (by omega)).resolve_right (fun h => hb.2 h.2.2)
  have zero : ((pins (sheet k).rows).map (take G f A)).count 2 = 0 := by
    by_cases h5 : G.cross A = 5
    · have := a.shore4 p hk hb (.inl h5)
      omega
    omega
  apply List.nodup_iff_count_le_one.mpr
  intro i
  by_contra! hi
  have hlt := w.valid i (List.count_pos_iff.mp (by omega))
  rw [w.count i hlt,List.getD_eq_getElem _ _ hlt] at hi
  have ht := a.take_le p hk (List.getElem_mem hlt)
  exact (List.count_pos_iff.mpr (List.mem_map.mpr ⟨_,List.getElem_mem hlt,
    show take G f A (pins (sheet k).rows)[i] = 2 by omega⟩)).ne' zero

theorem Wiring.cap (w : Wiring G k f A s I) (z : Wiring G k f B t J) (p : Region G k S f)
    (a : Part G S A) (b : Part G S B) (hd : Disjoint A B) (i : ℕ)
    (hi : i < (pins (sheet k).rows).length) :
    I.count i + J.count i ≤ 3 - (typed (sheet k).rows ((pins (sheet k).rows).getD i 0)).card := by
  rw [w.count i hi,z.count i hi,List.getD_eq_getElem _ _ hi]
  exact a.cap b p hd _ (List.getElem_mem hi)

end Draw
end Chroma.Divide
end

/- DividePeel -/
section
/-! Peel a connected bad component off any closed union which is
neither fillable nor itself a connected obstruction. -/
namespace Chroma.Divide
open Finset Oct
variable {V : Type} [DecidableEq V] {G : Frame V} {S A B : Finset V}
    {k : ℕ} {f : ℕ → V}

theorem Part.of_closed (hs : A ⊆ G.verts \ S) (hn : A.Nonempty)
    (hz : (G.restrict (G.verts \ S)).cross A = 0) : Part G S A := by
  refine ⟨hs,hn,?_⟩
  intro x hx y he ho
  by_contra hw
  exact ho (Frame.cross_zero_iff_closed.mp hz x hx
    (G.restrict_mem.mpr ⟨hs hx,he,mem_sdiff.mpr ⟨G.sub he,hw⟩⟩))

theorem Part.exterior (p : Region G k S f) : Part G S (G.verts \ S) := by
  refine ⟨Subset.refl _,?_,fun _ _ _ he ho => by_contra fun h =>
    ho (mem_sdiff.mpr ⟨G.sub he,h⟩)⟩
  by_contra hn
  exact p.bad ⟨fun _ => 0,fun _ _ he => (hn ⟨_,(G.restrict_mem.mp he).1⟩).elim,
    fun _ hx => (hn ⟨_,(mem_inter.mp hx).2⟩).elim⟩

theorem Part.complement (a : Part G S A) (hb : Bad G A)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1) :
    Part G S ((G.verts \ S) \ A) := by
  refine of_closed sdiff_subset (sdiff_nonempty.mpr fun h => ?_)
    (Frame.closed_sdiff sdiff_subset a.sub a.closed_cut)
  exact dis ((Subset.antisymm a.sub h) ▸ hb.1)

theorem Part.peel (a : Part G S A) (p : Region G k S f) (hu : ¬ (Good G A ∨ Bad G A)) :
    ∃ B ⊆ A, Part G S B ∧ Part G S (A \ B) ∧ Bad G B ∧
      G.cross B + G.cross (A \ B) = G.cross A := by
  have hs := a.sub.trans sdiff_subset
  have hb : ¬ (G.restrict A).Filled := fun h => hu (.inl h)
  obtain ⟨B,ht,hn,hz,hl,hb',_⟩ := p.stage.linked.min_bad hs hb
  have hne : (A \ B).Nonempty := by
    refine sdiff_nonempty.mpr fun h => hu (.inr ?_)
    exact (Subset.antisymm ht h) ▸ (show Bad G B from ⟨hl,hb'⟩)
  have b := of_closed (ht.trans a.sub) hn (Frame.closed_trans a.closed_cut ht hz)
  have c := of_closed (sdiff_subset.trans a.sub) hne
    (Frame.closed_trans a.closed_cut sdiff_subset (Frame.closed_sdiff hs ht hz))
  refine ⟨B,ht,b,c,⟨hl,hb'⟩,?_⟩
  rw [G.cross_partition hs ht,hz]
  simp

theorem Part.small_status (a : Part G S A) (p : Region G k S f)
    (hm : G.cross A ≤ 5) : Good G A ∨ Bad G A := by
  by_cases h : Good G A
  · exact .inl h
  exact .inr ⟨p.stage.linked.restrict_small_cross (a.sub.trans sdiff_subset) (by omega),h⟩

private theorem rest_one (G : Frame V) (S A : Finset V) :
    G.verts \ (S ∪ A) = (G.verts \ S) \ A := by
  ext x
  simp only [mem_sdiff,mem_union]
  tauto

private theorem rest_two (G : Frame V) (S A B : Finset V) :
    G.verts \ (S ∪ (A ∪ B)) = ((G.verts \ S) \ A) \ B := by
  ext x
  simp only [mem_sdiff,mem_union]
  tauto

/-- If one three-exit component has been chosen, either its complement
can be treated as a whole, or it contains another three-exit component,
or a bad component with four or five exits. In the double-three case
only the charts with at most eleven exits force a connected remainder. -/
theorem after_three (p : Region G k S f) (hk : k < 79)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1)
    (a : Part G S A) (ha : G.cross A = 3) :
    (Good G (G.verts \ (S ∪ A)) ∨ Bad G (G.verts \ (S ∪ A))) ∨
    ∃ B, Part G S B ∧ Disjoint A B ∧
      ((G.cross B = 3 ∧ 9 ≤ G.cross S ∧
          (G.cross S ≤ 11 →
            Good G (G.verts \ (S ∪ (A ∪ B))) ∨ Bad G (G.verts \ (S ∪ (A ∪ B))))) ∨
        (Bad G B ∧ 4 ≤ G.cross B ∧ 7 + G.cross B ≤ G.cross S)) := by
  rw [rest_one G S A]
  by_cases h : Good G ((G.verts \ S) \ A) ∨ Bad G ((G.verts \ S) \ A)
  · exact .inl h
  have u := a.complement (Draw.bad_of_three p hk a ha) dis
  obtain ⟨B,ht,b,c,bad,sum⟩ := u.peel p h
  have h1 := a.cut_rest p.sub
  have h2 := b.lower p hk
  have h3 := c.lower p hk
  have apart : Disjoint A B :=
    disjoint_left.mpr fun _ hA hB => (mem_sdiff.mp (ht hB)).2 hA
  right
  by_cases hb : G.cross B = 3
  · refine ⟨B,b,apart,.inl ⟨hb,by omega,fun h11 => ?_⟩⟩
    rw [rest_two]
    exact c.small_status p (by omega)
  by_cases hc : G.cross (((G.verts \ S) \ A) \ B) = 3
  · refine ⟨_,c,disjoint_left.mpr fun _ hA hC =>
      (mem_sdiff.mp (mem_sdiff.mp hC).1).2 hA,.inl ⟨hc,by omega,fun _ => ?_⟩⟩
    rw [rest_two,Finset.sdiff_sdiff_eq_self ht]
    exact .inr bad
  exact ⟨B,b,apart,.inr ⟨bad,by omega,by omega⟩⟩

/-- If no three-exit component exists, peeling twice from a still
unsettled complement uses all twelve exits. -/
theorem without_three (p : Region G k S f) (hk : k < 79)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1)
    (no3 : ∀ {A}, Part G S A → G.cross A ≠ 3) :
    (∃ A B, Sides G k S f A B) ∨
    ∃ A B, Part G S A ∧ Part G S B ∧ Disjoint A B ∧ Bad G A ∧ Bad G B ∧
      G.cross A = 4 ∧ G.cross B = 4 ∧ G.cross S = 12 := by
  have lower {T} (d : Part G S T) : 4 ≤ G.cross T := by
    have := no3 d
    have := d.lower p hk
    omega
  have unsettled : ¬ (Good G (G.verts \ S) ∨ Bad G (G.verts \ S)) :=
    fun h => h.elim p.bad (fun b => dis b.1)
  obtain ⟨A,ht,a,u,ba,sumA⟩ := (Part.exterior p).peel p unsettled
  rw [G.cross_compl p.sub] at sumA
  by_cases h : Good G ((G.verts \ S) \ A) ∨ Bad G ((G.verts \ S) \ A)
  · exact .inl ⟨A,_,p,a,u,disjoint_left.mpr (fun _ ha h => (mem_sdiff.mp h).2 ha),
      union_sdiff_of_subset ht,lower a,lower u,ba,h⟩
  obtain ⟨B,hs,b,c,bb,sumB⟩ := u.peel p h
  have := lower a
  have := lower b
  have := lower c
  have := (p.cut_budget hk).1
  exact .inr ⟨A,B,a,b,disjoint_left.mpr (fun _ ha hb => (mem_sdiff.mp (hs hb)).2 ha),
    ba,bb,by omega,by omega,by omega⟩

end Chroma.Divide
end

/- DivideSplit -/
section
namespace Chroma.Divide
open Finset Oct
variable {V : Type} [DecidableEq V] {G : Frame V} {S : Finset V}
    {k : ℕ} {f : ℕ → V}

/-- The only remaining case after the four small-attachment checks
is precisely the two-sided problem. -/
theorem split_sides (p : Region G k S f) (hk : k < 79)
    (dis : ¬ (G.restrict (G.verts \ S)).Linked 1)
    (reject3 : ∀ {A}, Part G S A → G.cross A = 3 →
      Good G (G.verts \ (S ∪ A)) ∨ Bad G (G.verts \ (S ∪ A)) → False)
    (reject33 : ∀ {A B}, Part G S A → Part G S B → Disjoint A B →
      G.cross A = 3 → G.cross B = 3 → 9 ≤ G.cross S →
      (G.cross S ≤ 11 →
        Good G (G.verts \ (S ∪ (A ∪ B))) ∨ Bad G (G.verts \ (S ∪ (A ∪ B)))) → False)
    (reject34 : ∀ {A B}, Part G S A → Part G S B → Disjoint A B →
      G.cross A = 3 → Bad G B → 4 ≤ G.cross B → 7 + G.cross B ≤ G.cross S → False)
    (reject44 : ∀ {A B}, Part G S A → Part G S B → Disjoint A B →
      Bad G A → Bad G B → G.cross A = 4 → G.cross B = 4 → G.cross S = 12 → False) :
    ∃ A B, Sides G k S f A B := by
  have no3 {A} (a : Part G S A) (ha : G.cross A = 3) : False := by
    rcases after_three p hk dis a ha with h|⟨B,b,hd,h⟩
    · exact reject3 a ha h
    rcases h with ⟨hb,h9,h⟩|⟨bb,lo,hi⟩
    · exact reject33 a b hd ha hb h9 h
    exact reject34 a b hd ha bb lo hi
  refine (without_three p hk dis no3).resolve_right ?_
  rintro ⟨A,B,a,b,hd,ba,bb,ha,hb,h12⟩
  exact reject44 a b hd ba bb ha hb h12

end Chroma.Divide
end

/- DivideSupplyDef -/
section
namespace Chroma.Divide
variable {V : Type}

def ZPaint (W : Frame V) (x : V) (c : V → Hue) : Prop :=
  c x = 0 ∧ ∀ t : Hue, (t = 1 ∨ t = 2) → W.Rooted c x t

structure ZSupply (W : Frame V) (x : V) : Prop where
  start : ∃ c, ZPaint W x c
  single : ∀ z ∈ W.verts, z ≠ x → (W.nb z).card ≤ 2 →
    ∀ d : Hue, d ≠ topHue → ∃ c, ZPaint W x c ∧ c z = d
  pair : ∀ z ∈ W.verts, ∀ v ∈ W.verts, z ≠ v →
    (W.nb z).card ≤ 2 → (W.nb v).card ≤ 2 → ∀ a : ℕ,
      ∃ c, ZPaint W x c ∧ ((c z).val + (c v).val) % 3 ≠ a

end Chroma.Divide
end

/- DivideSupply -/
section
/-! For a deficient vertex of a bad side with at most eight exits, the
small forest tables supply one of two families of rooted colourings. -/
namespace Chroma.Divide
open Finset Chroma.Frame Short

namespace SupplyProof

/-- Test properness at every row. At the root the parent occupies one
missing edge. Any other missing edge is supplied by the top hue. -/
private def good (s : Table) (i : ℕ) (c : ℕ → Hue) (t : Hue) : Prop :=
  ∀ j < s.length, let r := typed s j
    c j ∉ r.image c ∧
    if j = i then c j ≠ t ∧
      if r.card = 2 then (insert t (r.image c)).card = 2
      else c j ≠ topHue ∧ (insert t (insert topHue (r.image c))).card = 2
    else if r.card = 3 then (r.image c).card = 2
    else c j ≠ topHue ∧ (insert topHue (r.image c)).card = 2

private instance (s : Table) (i : ℕ) (c : ℕ → Hue) (t : Hue) : Decidable (good s i c t) := by
  unfold good
  infer_instance

/-- The parent and the prescribed second vertex can both take zero. -/
private def tuneCover (s : Table) (i : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧
  (∀ z ∈ l, Graft.hue z i = topHue ∧ good s i (Graft.hue z) 0) ∧
  ∀ j < s.length, j ≠ i → (typed s j).card ≤ 2 → ∃ z ∈ l, Graft.hue z j = 0

private instance (s : Table) (i : ℕ) (l : List ℕ) : Decidable (tuneCover s i l) := by
  unfold tuneCover
  infer_instance

private def residue (z j k : ℕ) : ℕ := ((Graft.hue z j).val + (Graft.hue z k).val) % 3

private def singles (s : Table) (i : ℕ) (l : List ℕ) : Prop :=
  ∀ j < s.length, j ≠ i → (typed s j).card ≤ 2 →
    ∀ d < 3, ∃ z ∈ l, (Graft.hue z j).val = d

private instance (s : Table) (i : ℕ) (l : List ℕ) : Decidable (singles s i l) := by
  unfold singles
  infer_instance

private def varies (l : List ℕ) (j k : ℕ) : Prop :=
  ∃ z ∈ l, residue z j k ≠ residue (l.headD 0) j k

private instance (l : List ℕ) (j k : ℕ) : Decidable (varies l j k) := by
  unfold varies
  infer_instance

private def pairsAt (s : Table) (l : List ℕ) (j : ℕ) : Prop :=
  ∀ k < s.length, j ≠ k → (typed s k).card ≤ 2 → varies l j k

private instance (s : Table) (l : List ℕ) (j : ℕ) : Decidable (pairsAt s l j) := by
  unfold pairsAt
  infer_instance

private def pairs (s : Table) (l : List ℕ) : Prop :=
  ∀ j < s.length, (typed s j).card ≤ 2 → pairsAt s l j

private instance (s : Table) (l : List ℕ) : Decidable (pairs s l) := by
  unfold pairs
  infer_instance

/-- With root zero, the same word works for both possible parent hues.
Each pair of different deficient vertices gives at least two residues. -/
private def zeroCover (s : Table) (i : ℕ) (l : List ℕ) : Prop :=
  l ≠ [] ∧
  (∀ z ∈ l, Graft.hue z i = 0 ∧ good s i (Graft.hue z) 1 ∧ good s i (Graft.hue z) 2) ∧
  singles s i l ∧ pairs s l

private instance (s : Table) (i : ℕ) (l : List ℕ) : Decidable (zeroCover s i l) := by
  unfold zeroCover
  infer_instance

private def ready (s p : Table) : Prop :=
  ∀ i < s.length, (typed s i).card ≤ 2 →
    tuneCover s i (p[i]?.getD []) ∨ zeroCover s i (p[i]?.getD [])

private instance (s p : Table) : Decidable (ready s p) := by
  unfold ready
  infer_instance

private def book : ℕ → List Table
  | 3 =>
    [[[0]],
     [[19,7],[28,13],[52,49]]]
  | 4 =>
    [[[208,200,224,196],[76],[112]]]
  | 5 =>
    [[[83,263],[92,269],[308,113],[449,212],[833,788]],
     [[13379,13331],[13388,13340],[7220,7217],[7364,7361],[15428,15394,15496,15377]],
     [[448,212,232],[832,785,802],[305,116]]]
  | 6 =>
    [[[54279,49491],[54285,49500],[54324,49521],[54465,49620],[29505,29460],[31809,31764]],
     [[250947,250131],[250956,250140],[226356,225585],[226500,225729],[127812,127761],[130116,130065]],
     [[3332,3232,3592,3152],[1054,334,1564],[1078,370,1204],[1232,453],[1796,849]],
     [[31760,15716,16008],[54284],[54320],[28881,13764],[62480,61578,61537,62468]]]
  | 7 =>
    [[[4179,1287],[4188,1293],[1332,4209],[1473,4308],[4929,1812],[7188,3393],[13332,12609]],
     [[223239,205395,214151],[223245,205404,214061],[214068,201073],[214209,201172],[115521,115476],[117825,117780],[246849,246312,247938,246036]],
     [[512275,1295431],[512284,1295437],[1298740,509041],[2052289,1000660],[2052865,1001236],[3525889,3263572],[3535105,3272788]],
     [[2048323,1004563],[2048332,1004572],[3523636,3264817],[3523780,3264961],[1557316,1557265],[1559620,1559569],[1306948,521233]],
     [[2048067,2048019],[2048076,2048028],[3522612,3522609],[3522756,3522753],[2080836,1042466,1037464,2080833],[3653700,3400226,3395977,3653652],[1306948,521233]],
     [[7184,3720,3396,11296],[13328,12930,12609,14368],[9520,4218],[1480,4313,4817],[4930,1814,1940]],
     [[3400,11300,7312,3652],[12562,14465,13408,12817],[5176,5682],[5314,5832],[4881,1860]],
     [[220160,200020,200360],[128000,61777,62114],[217137,202032],[115908,54720],[250880,245845,245930]],
     [[127236,63648,127576,62724],[217116,201036],[217140,201072],[217296,201156],[217860,201552],[56580,117841]],
     [[128004,62112,194824,62544],[186444,114974],[54384,114997],[115922,53702,54500],[217860,213841],[220164,216145]],
     [[62736,192648,64032,127044],[119052,118860],[121136,118898],[217298,214214,219344],[217874,214790,219920],[56592,117829]],
     [[520464,1308260,2357384],[1003788,1003596],[1003824,1003632],[905424,905412],[906000,905988],[1301776,511045]]]
  | 8 =>
    [[[868435,791815],[868444,791821],[868465,791860],[868564,792001],[869185,792340],[871444,793921],[472084,471361],[508948,508225]],
     [[12421127,12329555],[12421133,12329564],[4015156,8130929],[4015297,8131028],[3621697,3609364],[3624001,3611668],[2044993,2044180],[2081857,2081044]],
     [[14091271,13828435],[14091277,13828444],[14091316,13828465],[14091457,13828564],[8192833,8192788],[8195137,8195092],[8324161,4162088,8325270,4145473],[2081857,5230868]],
     [[10428691,5211271],[2035996,5194829],[5214772,2065585,2036025],[8196289,3998932],[8196865,3999508],[14093569,13061204],[14102785,13070420],[8327425,4130984,12527106,4132948]],
     [[868375,791875],[868381,791884],[459889,217396],[459985,217540],[869140,792385],[871441,793924],[472129,225556],[508945,250180]],
     [[83706947,33362195],[83706956,33362204],[121050164,58147121],[121050308,58147265],[220140356,207569681],[220142660,207571985],[25113668,25112849],[25150532,25149713]],
     [[33358915,33358099],[33358924,33358108],[58131508,58130737],[58131652,58130881],[56558404,56558353],[56560708,56560657],[33489988,150962722,83839384,33489985],[75482180,20959505]],
     [[33375299,83693843],[33375308,83693852],[125240372,125239601],[125240516,125239745],[224330564,224330513],[224332868,224332817],[75445316,20934929],[25150532,71291153]],
     [[8193043,4014403],[8193052,4014412],[7799860,7799089],[7832772,7807426],[14099272,13853458,14123844],[14101576,13855762,14126148],[4146244,12517922,4163720,8323345],[3654724,7590161]],
     [[868375,791875],[856141,804124],[459889,217396],[459220,218305],[869140,792385],[859201,806164],[472129,225556],[508180,250945]],
     [[7464,35988,28160,19560],[30240,12690,47105,12897],[54408,49734,59393,49545],[17636,4577,18118],[5912,17225,6034]],
     [[472084,735592,225920],[508945,772450,250496],[606321,529716],[606417,529860],[103232,296721],[105488,298305]],
     [[880656,801416,800068,962592],[512016,248450,516449,250896],[954672,868466],[807360,868561],[869186,807698,807824],[220176,462149]],
     [[472136,242212,227472,471368],[508946,254593,252000,508178],[218168,741938],[743624,217538],[103264,869137,856900],[105568,871441,859204]],
     [[815424,931880,800388,880656],[508178,256129,512608,247058],[872496],[873152,872642],[807744,869137],[220226,462102,466500]],
     [[226376,733732,506000,471368],[514112,247330,778385,248129],[872498,873016],[872642,873160],[463684,214801],[220232,220690]],
     [[487488,211496,210308,487440],[512064,248354,247169,512016],[888880],[889024],[478017,475929,203588],[466500,465942,216641]],
     [[3633216,7550356,11745832],[2084928,5227921,9423394],[4018224],[4018368],[7557952,3621649],[5200960,2038804]],
     [[226560,733352,471636,243968],[508177,256128,770658,251136],[463160,738481],[103616,868562],[104192,869138],[498944,498752]],
     [[53328,51720,57504,50436],[16718,5150,18764],[16754,5174,24944],[16838,5330,25060],[17234,5894,19288],[19716,7249],[28752,13573]],
     [[508164,251480,256160],[892956,827724,868892],[892980,827760,868532],[868560,807364],[869124,807760],[462085,220240],[999684,985250,984585,999504]],
     [[508932,254624,252240,771080],[738380,467486],[223344,467509,459957],[459986,217542,218340],[869124,852817],[871428,855121],[1000452,983714,985169,1016072]],
     [[7848964,3400352,8112472,3658756],[13059148,13844764],[13059184,13844788],[13845712,13058500],[14500612,13452112],[14502916,13454416],[3634180,7549265]],
     [[255504,774536,508004,252176],[483852,477262],[475442,485552],[868562,853190,868568],[869138,853766,869144],[462085,220240],[984326,1015969,999960,985157]],
     [[5227792,3137672,9423456,2085124],[4018444,8193101],[4018480,8193137],[13059280,14094533],[13059856,14095109],[6229266,9395332],[6238482,3109960]],
     [[2085136,9422984,3138084,5227600],[8216844,8208462],[8216880,8208498],[14108880,14106822],[14109456,14107398],[5197072,2038853],[2060560,5190725]],
     [[6275344,1042568,6275684,1037584],[12407308,8193102],[12407344,8193138],[14106832,14106820],[14107408,14107396],[6229265,1006660],[2060562,2062404]],
     [[7589968,3918344,7856548,3396688],[14499916,13455628],[14499952,13455664],[14106832,14106820],[14107408,14107396],[3624208,7543877],[13856848,13070596]],
     [[14139408,12834148,12839560],[8208396],[8208432],[14090449,13845700],[8339472,4139146,4133985,8339460],[14630928,13570405,13574794],[5206288,2061316]],
     [[5231680,3129896,9431424,2081812],[2049100,2048284],[12408880,8192310],[12409024,8192454],[13062976,14091029],[13065280,14093333],[10451008,10449424]]]
  | _ => []

private theorem checked : ∀ b < 9, ∀ k < (forests true b).length,
    ready ((forests true b)[k]?.getD []) ((book b)[k]?.getD []) := by
  decide +kernel

variable {V : Type} [DecidableEq V] {W : Frame V} {s : Table} {f : ℕ → V}
    {i : ℕ} {l : List ℕ}

/-- The lifted word depends only on the index colours, so both choices
of parent hue will use exactly the same colouring of the side. -/
private theorem realize (m : W.Models s f) (hw : WellFormed s) (hi : i < s.length)
    (c : ℕ → Hue) :
    ∃ d, (∀ t, good s i c t → W.Rooted d (f i) t) ∧ ∀ j < s.length, d (f j) = c j := by
  classical
  let d := c ∘ Function.invFunOn f (↑(range s.length) : Set ℕ)
  have at_f (j : ℕ) (hj : j < s.length) : d (f j) = c j :=
    congrArg c (m.inj.leftInvOn_invFunOn (mem_range.mpr hj))
  have row (j : ℕ) (hj : j < s.length) :
      (W.nb (f j)).image d = (typed s j).image c := by
    rw [m.nb j hj,image_image]
    exact image_congr fun k hk => at_f _ (mem_range.mp (hw j hj hk))
  refine ⟨d,?_,at_f⟩
  intro t h
  refine ⟨?_,?_,?_⟩
  · intro x y hy eq
    have hx := W.src hy
    rw [m.verts] at hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    replace hj := mem_range.mp hj
    apply (h j hj).1
    rw [← at_f j hj,← row j hj,eq]
    exact mem_image_of_mem d hy
  · rw [Front,at_f i hi,row i hi,m.nb i hi,m.copy.card hi hw]
    simpa only [ite_true] using (h i hi).2
  · intro x hx hne
    rw [m.verts] at hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    replace hj := mem_range.mp hj
    have ne : j ≠ i := fun e => hne (congrArg f e)
    rw [Local,at_f j hj,row j hj,m.nb j hj,m.copy.card hj hw]
    simpa only [ite_eq_right ne] using (h j hj).2

private theorem apply_tune (m : W.Models s f) (hw : WellFormed s) (hi : i < s.length)
    (h : tuneCover s i l) : Oct.Tunable W (f i) := by
  obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil l h.1
  obtain ⟨c,hc,he⟩ := realize m hw hi (Graft.hue z)
  have root : W.TopRoot (f i) :=
    ⟨c,0,by decide,(he i hi).trans (h.2.1 z hz).1,hc 0 (h.2.1 z hz).2⟩
  refine ⟨root,?_⟩
  intro t ht x hx hn dx u hu
  by_cases eq : t = u
  · subst u
    rw [m.verts] at hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    replace hj := mem_range.mp hj
    rw [m.nb j hj,m.copy.card hj hw] at dx
    obtain ⟨a,ha,ha'⟩ := h.2.2 j hj (fun e => hn (congrArg f e)) dx
    obtain ⟨d,hr,hd⟩ := realize m hw hi (Graft.hue a)
    let e := Equiv.swap (0 : Hue) t
    have fix : e topHue = topHue := Equiv.swap_apply_of_ne_of_ne (by decide) ht.symm
    have et : e 0 = t := Equiv.swap_apply_left _ _
    have hp := (hr 0 (h.2.1 a ha).2).permute e fix
    rw [et] at hp
    exact ⟨e ∘ d,hp,by rw [Function.comp_apply,hd i hi,(h.2.1 a ha).1,fix],
      by rw [Function.comp_apply,hd j hj,ha',et]⟩
  exact root.with_finite hx hn dx ht hu eq

private theorem apply_zero (m : W.Models s f) (hw : WellFormed s) (hi : i < s.length)
    (h : zeroCover s i l) : ZSupply W (f i) := by
  obtain ⟨hn,hc,one,two⟩ := h
  have head : l.headD 0 ∈ l := by
    cases l with
    | nil => contradiction
    | cons => simp
  have use (z : ℕ) (hz : z ∈ l) :
      ∃ c, ZPaint W (f i) c ∧ ∀ j < s.length, c (f j) = Graft.hue z j := by
    obtain ⟨c,hr,he⟩ := realize m hw hi (Graft.hue z)
    obtain ⟨hz0,hz1,hz2⟩ := hc z hz
    refine ⟨c,⟨(he i hi).trans hz0,?_⟩,he⟩
    rintro t (rfl|rfl)
    · exact hr 1 hz1
    · exact hr 2 hz2
  refine ⟨?_,?_,?_⟩
  · obtain ⟨c,hp,_⟩ := use _ head
    exact ⟨c,hp⟩
  · intro x hx hne dx d hd
    rw [m.verts] at hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    replace hj := mem_range.mp hj
    rw [m.nb j hj,m.copy.card hj hw] at dx
    have hd' : ∀ u : Hue, u ≠ topHue → u.val < 3 := by decide +kernel
    obtain ⟨z,hz,he⟩ := one j hj (fun e => hne (congrArg f e)) dx d.val (hd' d hd)
    obtain ⟨c,hp,hc'⟩ := use z hz
    exact ⟨c,hp,(hc' j hj).trans (Fin.ext he)⟩
  · intro x hx y hy hne dx dy a
    rw [m.verts] at hx hy
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hy
    replace hj := mem_range.mp hj
    replace hk := mem_range.mp hk
    rw [m.nb j hj,m.copy.card hj hw] at dx
    rw [m.nb k hk,m.copy.card hk hw] at dy
    obtain ⟨z,hz,he⟩ : ∃ z ∈ l, residue z j k ≠ a := by
      by_cases e : residue (l.headD 0) j k = a
      · rw [← e]
        exact two j hj dx k hk (fun h => hne (congrArg f h)) dy
      exact ⟨_,head,e⟩
    obtain ⟨c,hp,hc'⟩ := use z hz
    refine ⟨c,hp,?_⟩
    rw [hc' j hj,hc' k hk]
    exact he

theorem sound {b : ℕ} (hb : b ≤ 8) (hs : s ∈ forests true b) (m : W.Models s f)
    {x : V} (hx : x ∈ W.verts) (hd : (W.nb x).card ≤ 2) :
    Oct.Tunable W x ∨ ZSupply W x := by
  rw [m.verts] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  replace hi := mem_range.mp hi
  have hw := forest_wf (by omega) hs
  rw [m.nb i hi,m.copy.card hi hw] at hd
  obtain ⟨k,hk,ek⟩ := List.getElem_of_mem hs
  have h := checked b (by omega) k hk
  rw [List.getElem?_eq_getElem hk,Option.getD_some,ek] at h
  exact (h i hi hd).imp (apply_tune m hw hi) (apply_zero m hw hi)

end SupplyProof

variable {V : Type} [DecidableEq V] {G : Frame V} {A : Finset V} {x : V}

theorem supply (H : G.LongStage) (hs : A ⊂ G.verts) (bad : Bad G A)
    (hm : 4 ≤ G.cross A) (hu : G.cross A ≤ 8) (hx : x ∈ A)
    (hd : ((G.restrict A).nb x).card ≤ 2) :
    Oct.Tunable (G.restrict A) x ∨ ZSupply (G.restrict A) x := by
  have he : (G.restrict A).holes = G.cross A := by
    rw [G.holes_restrict hs.1,H.cubic.boundary hs.1]
  obtain ⟨_,ha,_,m⟩ := H.toHigh.forests (no4 := true) hs bad.1 bad.2
    (by simp only [ite_true]; omega) (fun _ => H.four_free)
  exact SupplyProof.sound (by omega) ha m (mem_inter.mpr ⟨hs.1 hx,hx⟩) hd

end Chroma.Divide
end
